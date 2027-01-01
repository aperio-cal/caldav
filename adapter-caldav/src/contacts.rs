//! CardDAV contacts client (RFC 6352).
//!
//! Layered on top of the same WebDAV plumbing the CalDAV calendars
//! and VTODO tasks use:
//!
//!   - `list_contact_lists` — PROPFIND Depth: 1 on the
//!     addressbook-home-set, kept to collections that advertise
//!     `<CR:addressbook/>` as a resourcetype.
//!   - `get_contacts` — Depth-1 PROPFIND to enumerate the vCard
//!     resource hrefs, then `addressbook-multiget` to pull the
//!     bodies. We do NOT ask for inline `<CR:address-data/>` in a
//!     plain PROPFIND: that shortcut is non-standard and several
//!     servers (iCloud, Synology Contacts) silently ignore it,
//!     returning resources with no body — which yielded an empty
//!     contact list. multiget is the RFC 6352 way and the same
//!     two-step the sync-collection delta path uses.
//!   - `create_contact` / `update_contact` / `delete_contact` —
//!     PUT / PUT (with `If-Match`) / DELETE on the resource URL.
//!     Resource URLs follow the same `{href}|{uid}` encoding the
//!     tasks module uses so PUT / DELETE land on the path the
//!     server actually stored under, even when iCloud (or others)
//!     renames the resource away from `{home}/{uid}.vcf`.
//!   - `rename_contact_list` — reuses `calendars::proppatch_displayname`
//!     (DAV:displayname is namespace-agnostic and the existing
//!     helper handles the 207-inside-failed-propstat case).

use std::collections::{HashMap, HashSet};

use cal_core::{Contact, ContactList, ContactPhoto, ContainerColor, GroupMember, NewContact};
use reqwest::{
    header::{HeaderName, HeaderValue, ACCEPT, CONTENT_TYPE, ETAG, IF_MATCH, IF_NONE_MATCH},
    Client, Method, StatusCode,
};
use url::Url;

use crate::auth::auth_header;
use crate::card::Card;
use crate::config::Credentials;
use crate::created::{created_under, minted_uid, put_new, Holds};
use crate::error::{CaldavError, CaldavResult};
use crate::events::{seen_or_read, strong, urlencoding};
use crate::http::{expect_write, SendRetrying};
// A contact id has the same `{href}|{uid}` shape as an event id.
use crate::mapping::decode_event_id as decode_id;
use crate::vcard::{bare_uid, build_vcard, member_key, parse_vcard, parse_vcard_photo};
use crate::xml::{parse_multistatus, ResponseEntry};

const PROPFIND: &str = "PROPFIND";

/// PROPFIND body for the addressbook-home listing. Asks for
/// `<displayname>`, `<resourcetype>` (to filter on
/// `<CR:addressbook/>`), and an Apple-specific colour property
/// some servers (iCloud, Nextcloud's Contacts app) attach to the
/// collection. Servers that don't know the property answer with a
/// 404-status `<propstat>` — we ignore those and keep walking.
const ADDRESSBOOK_LIST_PROPFIND_BODY: &str = r#"<?xml version="1.0" encoding="utf-8"?>
<d:propfind xmlns:d="DAV:" xmlns:cr="urn:ietf:params:xml:ns:carddav"
            xmlns:ical="http://apple.com/ns/ical/">
  <d:prop>
    <d:displayname/>
    <d:resourcetype/>
    <ical:calendar-color/>
  </d:prop>
</d:propfind>"#;

/// `PROPFIND Depth: 1` on the addressbook-home, keep collections
/// that declare `<CR:addressbook/>` as a resourcetype.
pub async fn list_contact_lists(
    client: &Client,
    home_url: &Url,
    credentials: &Credentials,
) -> CaldavResult<Vec<ContactList>> {
    let entries = propfind(
        client,
        home_url,
        ADDRESSBOOK_LIST_PROPFIND_BODY,
        credentials,
        1,
    )
    .await?;
    Ok(entries
        .into_iter()
        .filter(|e| e.is_addressbook)
        .map(|entry| to_contact_list(home_url, entry))
        .collect())
}

fn to_contact_list(home_url: &Url, entry: ResponseEntry) -> ContactList {
    let id = home_url
        .join(&entry.href)
        .map(|u| u.to_string())
        .unwrap_or(entry.href.clone());

    let color = entry.calendar_color.and_then(|raw| {
        let trimmed = raw.trim();
        if trimmed.starts_with('#') && (trimmed.len() == 7 || trimmed.len() == 9) {
            // Apple emits `#RRGGBBAA`; we keep only the visible
            // RGB and discard the alpha so the Aperio hex parser
            // (which only understands `#RRGGBB`) doesn't choke.
            Some(ContainerColor {
                hex: trimmed[..7].to_string(),
                source: cal_core::ColorSource::Native,
            })
        } else {
            None
        }
    });

    ContactList {
        name_key: None,
        color_label: None,
        id,
        name: entry
            .displayname
            .unwrap_or_else(|| "Unnamed address book".into()),
        color,
        read_only: false,
        limits: Default::default(),
    }
}

/// Read every contact in an address book in two steps: a Depth-1
/// PROPFIND to enumerate the vCard resource hrefs, then an
/// `addressbook-multiget` to pull their bodies. A malformed vCard is
/// left out.
pub async fn get_contacts(
    client: &Client,
    addressbook_url: &Url,
    credentials: &Credentials,
) -> CaldavResult<InBook> {
    // Two-step robust read (see module docs): enumerate the resource
    // hrefs, then multiget the vCard bodies.
    let hrefs = crate::sync::list_resource_hrefs(client, addressbook_url, credentials).await?;
    let told = read_cards(client, addressbook_url, hrefs, credentials).await?;
    let mut contacts = parse_contact_entries(&told.entries, addressbook_url.as_str());
    name_members(&mut contacts);
    let unread = told.unread;
    Ok(InBook { contacts, unread })
}

/// What a server tells of cards it was asked for.
#[derive(Debug, Default)]
pub struct Cards {
    /// Those it told, and those it says are gone, each by the name it was asked for.
    pub entries: Vec<ResponseEntry>,
    /// The names of those it told neither of.
    pub unread: Vec<String>,
}

/// Asks for the cards `hrefs` name, as the server lists them, and [again](read_again) for what it
/// leaves out.
pub async fn read_cards(
    client: &Client,
    addressbook_url: &Url,
    mut hrefs: Vec<String>,
    credentials: &Credentials,
) -> CaldavResult<Cards> {
    // The book itself may be listed too.
    let book = resource_of(addressbook_url.as_str());
    let book = book.trim_end_matches('/');
    hrefs.retain(|href| resource_of(href).trim_end_matches('/') != book);
    let told = crate::sync::addressbook_multiget(client, addressbook_url, &hrefs, credentials);
    let told = told.await?;
    let mut entries = take_told(&mut hrefs, told);
    // Nothing of it came: the same once more would bring the same.
    let unread = match entries.is_empty() {
        true => hrefs,
        false => {
            let again = read_again(client, addressbook_url, hrefs, credentials).await?;
            entries.extend(again.entries);
            again.unread
        }
    };
    if !unread.is_empty() {
        tracing::warn!(
            count = unread.len(),
            "the server did not tell some cards of an address book"
        );
    }
    Ok(Cards { entries, unread })
}

/// Asks for cards the server did not tell, for as long as some of them come. A card it cannot
/// answer for may be why it answers with an error: they stay unread then, and nothing else
/// fails for them.
pub async fn read_again(
    client: &Client,
    addressbook_url: &Url,
    mut unread: Vec<String>,
    credentials: &Credentials,
) -> CaldavResult<Cards> {
    let mut entries = Vec::new();
    while !unread.is_empty() {
        let asked = unread.len();
        let told = crate::sync::addressbook_multiget(client, addressbook_url, &unread, credentials);
        match told.await {
            Ok(told) => entries.extend(take_told(&mut unread, told)),
            Err(err @ CaldavError::Http { status: 401, .. }) => return Err(err),
            Err(err @ (CaldavError::Http { .. } | CaldavError::Protocol(_))) => {
                tracing::warn!(?err, "no answer for the cards the server kept back");
            }
            Err(err) => return Err(err),
        }
        if unread.len() == asked {
            break;
        }
    }
    Ok(Cards { entries, unread })
}

/// Takes those of `hrefs` out of which `entries` tell a card or that it is gone. Answers these
/// entries, by the names asked for.
fn take_told(hrefs: &mut Vec<String>, entries: Vec<ResponseEntry>) -> Vec<ResponseEntry> {
    let mut asked: HashMap<String, String> = hrefs
        .drain(..)
        .map(|href| (resource_of(&href), href))
        .collect();
    let told = entries
        .into_iter()
        .filter(|it| it.address_data.is_some() || it.is_gone);
    let told = told.filter_map(|entry| {
        let href = asked.remove(&resource_of(&entry.href))?;
        Some(ResponseEntry { href, ..entry })
    });
    let told = told.collect();
    hrefs.extend(asked.into_values());
    hrefs.sort_unstable();
    told
}

/// What a server tells of an address book.
#[derive(Debug, Default)]
pub struct InBook {
    pub contacts: Vec<Contact>,
    /// The resources it lists and did not tell.
    pub unread: Vec<String>,
}

/// The resource `href` names, however it is spelled: with its server or without, and with more or
/// fewer characters escaped.
fn resource_of(href: &str) -> String {
    let path = match Url::parse(href) {
        Ok(url) => url.path().to_owned(),
        Err(_) => href.to_owned(),
    };
    let mut plain = Vec::with_capacity(path.len());
    let mut rest = path.as_bytes();
    while let [first, after @ ..] = rest {
        let escaped = after.get(..2).filter(|_| *first == b'%');
        let escaped = escaped.and_then(|it| std::str::from_utf8(it).ok());
        match escaped.and_then(|it| u8::from_str_radix(it, 16).ok()) {
            Some(byte) => {
                plain.push(byte);
                rest = &after[2..];
            }
            None => {
                plain.push(*first);
                rest = after;
            }
        }
    }
    String::from_utf8_lossy(&plain).into_owned()
}

/// The UID of the card `contact` was read from, if it has one.
fn uid_of(contact: &Contact) -> Option<&str> {
    // The id of a card without a UID has the resource's name in its place.
    let (href, uid) = decode_id(&contact.id);
    (href != Some(uid)).then_some(uid)
}

/// Whether a group names one of its members by a card of the book, and not by an address.
pub fn names_a_card(contact: &Contact) -> bool {
    let mut members = contact.members.iter().flatten();
    members.any(|member| member.reference.is_some())
}

/// Gives the members their groups name by a card the name and the address that stand in it.
/// `contacts` are all of a book. Whoever has no card in it goes to the end.
fn name_members(contacts: &mut [Contact]) {
    if !contacts.iter().any(names_a_card) {
        return;
    }
    let cards: HashMap<String, (String, String)> = contacts
        .iter()
        .filter_map(|it| {
            let email = it.emails.first().map(|email| email.value.clone());
            let card = (it.display_name.clone(), email.unwrap_or_default());
            Some((bare_uid(uid_of(it)?).to_lowercase(), card))
        })
        .collect();
    for members in contacts.iter_mut().filter_map(|it| it.members.as_mut()) {
        for member in members.iter_mut().filter(|it| it.reference.is_some()) {
            if let Some((name, email)) = cards.get(&member_key(member)) {
                member.name = Some(name.clone());
                member.email = email.clone();
            }
        }
        members.sort_by_key(|member| member.called().is_empty());
    }
}

/// `members` as a group is to name them. Whoever was typed and is one person in the book is
/// named by that card: it is the only way Apple knows a member. Of several with the address it
/// is the one of that name. Somebody asked for twice is answered twice, so nobody takes them for
/// missing; a card names them once. `stood` are the group's own, who stay named as they are.
async fn known_members(
    client: &Client,
    addressbook_url: &Url,
    members: Vec<GroupMember>,
    stood: &[GroupMember],
    credentials: &Credentials,
) -> CaldavResult<Vec<GroupMember>> {
    let is_new = |member: &GroupMember| {
        let key = member_key(member);
        member.reference.is_none() && !stood.iter().any(|it| member_key(it) == key)
    };
    if !members.iter().any(is_new) {
        return Ok(members);
    }
    let book = get_contacts(client, addressbook_url, credentials).await;
    let book = book.map_err(CaldavError::of_a_read)?.contacts;
    let mut taken: HashSet<String> = members.iter().map(member_key).collect();
    let mut known = Vec::with_capacity(members.len());
    for member in members {
        if !is_new(&member) {
            known.push(member);
            continue;
        }
        let address = member.email.trim();
        let people = book.iter().filter(|person| {
            let mut theirs = person.emails.iter();
            person.members.is_none()
                && theirs.any(|it| it.value.trim().eq_ignore_ascii_case(address))
        });
        let people = people.filter_map(|person| {
            let uid = uid_of(person)?;
            let email = person.emails.first().map(|email| email.value.clone());
            Some(GroupMember {
                name: Some(person.display_name.clone()),
                email: email.unwrap_or_default(),
                reference: Some(match uid.contains(':') {
                    true => uid.to_owned(),
                    false => format!("urn:uuid:{uid}"),
                }),
            })
        });
        let people: Vec<_> = people.collect();
        // Nobody of another name while there is one of that name.
        let so_called: Vec<_> = people.iter().filter(|it| it.name == member.name).collect();
        let may_be = match so_called.is_empty() {
            true => people.iter().collect(),
            false => so_called,
        };
        let mut free = may_be.iter().filter(|it| !taken.contains(&member_key(it)));
        let one = match (free.next(), free.next()) {
            (Some(one), None) => Some(one),
            (None, _) => may_be.first(),
            _ => None,
        };
        match one {
            Some(one) => {
                taken.insert(member_key(one));
                known.push((*one).clone());
            }
            None => known.push(member),
        }
    }
    Ok(known)
}

/// Map multistatus entries carrying `address-data` (from `get_contacts`'s
/// addressbook query or a sync-collection `addressbook-multiget`) into
/// contacts. Tolerant — a single malformed vCard is skipped. The
/// `{href}|{uid}` id shape matches `get_contacts` so the cache stays
/// consistent across the full and incremental read paths.
pub fn parse_contact_entries(entries: &[ResponseEntry], list_id: &str) -> Vec<Contact> {
    let mut out = Vec::new();
    for entry in entries {
        let Some(body) = entry.address_data.as_deref() else {
            continue;
        };
        if body.trim().is_empty() {
            continue;
        }
        let uid = extract_vcard_uid(body).unwrap_or_else(|| entry.href.clone());
        let id = format!("{}|{}", entry.href, uid);
        if let Ok(contact) = parse_vcard(body, list_id, id, entry.etag.clone()) {
            out.push(contact);
        }
    }
    out
}

pub async fn create_contact(
    client: &Client,
    addressbook_url: &Url,
    mut new: NewContact,
    credentials: &Credentials,
) -> CaldavResult<Contact> {
    if let Some(members) = new.members.take() {
        let members = known_members(client, addressbook_url, members, &[], credentials).await?;
        new.members = Some(members);
    }
    let uid = minted_uid(new.key.as_deref());
    let resource = resource_url(addressbook_url, &uid)?;
    let body = build_vcard(&uid, &new);
    let mut headers = auth_header(credentials)?;
    headers.insert(
        CONTENT_TYPE,
        HeaderValue::from_static("text/vcard; charset=utf-8"),
    );
    // `If-None-Match: *` makes the PUT a create-only — if a
    // resource already lives at this UID the server answers 412
    // and we don't accidentally overwrite somebody else's row.
    headers.insert(IF_NONE_MATCH, HeaderValue::from_static("*"));
    let etag = put_new(client, &resource, Holds::Card, headers, body, credentials).await?;
    let now = chrono::Utc::now();
    // Mint the composite id so subsequent updates / deletes find
    // the same resource path the server stored under. We use the
    // relative resource path as the href half — that's what
    // `resource_url_for_contact` re-joins against the address
    // book URL.
    let id = encode_contact_id(&resource, &uid);
    // `has_photo` mirrors what the build emitter actually wrote:
    // if NewContact carried a non-empty photo, the vCard has a
    // PHOTO line and a subsequent listing pass would flip the
    // flag. Computing it here saves the caller a round-trip just
    // to re-read the new resource.
    let has_photo = new
        .photo
        .as_ref()
        .map(|p| !p.data.is_empty())
        .unwrap_or(false);
    Ok(Contact {
        id,
        list_id: addressbook_url.to_string(),
        display_name: new.display_name,
        given_name: new.given_name,
        family_name: new.family_name,
        name_prefix: new.name_prefix,
        name_suffix: new.name_suffix,
        organization: new.organization,
        emails: new.emails,
        phone_numbers: new.phone_numbers,
        urls: new.urls,
        birthday: new.birthday,
        anniversary: new.anniversary,
        job_title: new.job_title,
        department: new.department,
        notes: new.notes,
        addresses: new.addresses,
        members: new.members,
        has_photo,
        created_at: now,
        updated_at: now,
        etag,
        pending: None,
        was: None,
        original_left_in: None,
    })
}

/// A PUT replaces the whole card, so the one that stands is read first, and only what the user
/// changed is changed in it. Where that read fails nothing is written. A card that changed since
/// the user saw it is turned down by the version they saw.
pub async fn update_contact(
    client: &Client,
    mut contact: Contact,
    credentials: &Credentials,
) -> CaldavResult<Contact> {
    let list_url = Url::parse(&contact.list_id)
        .map_err(|e| CaldavError::Config(format!("contact.list_id is not a URL: {e}")))?;
    let resource = resource_url_for_contact(&list_url, &contact.id)?;
    let (body, standing) = fetch_vcard_body(client, &resource, credentials).await?;
    let mut card = Card::read(&body)?;
    card.set_contact(&contact)?;
    if let Some(members) = contact.members.take() {
        let stood = parse_vcard(&body, &contact.list_id, contact.id.clone(), None)?;
        let stood = stood.members.unwrap_or_default();
        let members = known_members(client, &list_url, members, &stood, credentials).await?;
        contact.members = Some(members);
    }
    card.set_members(contact.members.as_deref());
    let mut headers = auth_header(credentials)?;
    headers.insert(
        CONTENT_TYPE,
        HeaderValue::from_static("text/vcard; charset=utf-8"),
    );
    if let Some(etag) = seen_or_read(&contact.etag, &standing) {
        let value = HeaderValue::from_str(etag).map_err(|e| CaldavError::Config(e.to_string()))?;
        headers.insert(IF_MATCH, value);
    }
    let response = client
        .put(resource.clone())
        .headers(headers)
        .body(card.text())
        .send_write()
        .await?
        .settled(resource.as_str())
        .await?;
    // A server that writes the card its own way names no version for it.
    let new_etag = match expect_write(&response)? {
        None => fetch_vcard_body(client, &resource, credentials)
            .await
            .ok()
            .and_then(|(_, etag)| etag),
        named => named,
    };
    Ok(Contact {
        etag: new_etag.or(contact.etag.clone()),
        updated_at: chrono::Utc::now(),
        ..contact
    })
}

fn encode_contact_id(resource: &Url, uid: &str) -> String {
    format!("{}|{uid}", resource.path())
}

/// Under which id the contact stands that [`create_contact`] made under `key`, the one it
/// returns.
pub async fn created_contact_id(
    client: &Client,
    addressbook_url: &Url,
    key: &str,
    credentials: &Credentials,
) -> CaldavResult<Option<String>> {
    let resource = |uid: &str| resource_url(addressbook_url, uid);
    let made = created_under(client, key, resource, Holds::Card, credentials).await?;
    Ok(made.map(|(resource, uid)| encode_contact_id(&resource, &uid)))
}

/// GET a vCard resource and return its body as text, with its ETag.
/// Shared by the photo-CRUD helpers, which all need the current vCard
/// state (current PHOTO bytes, current etag) before re-PUTting a
/// mutated version: both from this one GET, so a busy server is asked
/// nothing more, and a PUT is never sent unguarded because a second read
/// was throttled (decision 270, review round 23 of #128).
async fn fetch_vcard_body(
    client: &Client,
    resource: &Url,
    credentials: &Credentials,
) -> CaldavResult<(String, Option<String>)> {
    let mut headers = auth_header(credentials)?;
    headers.insert(
        ACCEPT,
        HeaderValue::from_static("text/vcard, text/x-vcard, */*"),
    );
    let response = client
        .get(resource.clone())
        .headers(headers)
        .send_retrying()
        .await?;
    let status = response.status();
    if !status.is_success() {
        return Err(crate::http::read_failure(response).await.of_a_read());
    }
    let etag = response
        .headers()
        .get(ETAG)
        .and_then(|v| v.to_str().ok())
        .map(str::to_string);
    Ok((response.text().await?, etag))
}

/// Fetch a contact's avatar by re-reading the vCard and pulling
/// out the inline PHOTO body. The byte path costs one GET; an
/// absent or URL-only PHOTO yields `Ok(None)`.
pub async fn get_contact_photo(
    client: &Client,
    list_url: &Url,
    contact_id: &str,
    credentials: &Credentials,
) -> CaldavResult<Option<ContactPhoto>> {
    let resource = resource_url_for_contact(list_url, contact_id)?;
    let (body, _) = fetch_vcard_body(client, &resource, credentials).await?;
    Ok(parse_vcard_photo(&body))
}

/// Write or replace a contact's avatar. CardDAV doesn't have a
/// dedicated photo endpoint — the PHOTO property lives inside
/// the vCard — so the card is read, its picture exchanged, and the
/// whole PUT back with `If-Match` so a concurrent edit doesn't get
/// silently clobbered.
pub async fn set_contact_photo(
    client: &Client,
    list_url: &Url,
    contact_id: &str,
    photo: ContactPhoto,
    credentials: &Credentials,
) -> CaldavResult<()> {
    put_photo(client, list_url, contact_id, Some(&photo), credentials).await
}

/// Strip the avatar without touching any other field.
pub async fn delete_contact_photo(
    client: &Client,
    list_url: &Url,
    contact_id: &str,
    credentials: &Credentials,
) -> CaldavResult<()> {
    put_photo(client, list_url, contact_id, None, credentials).await
}

async fn put_photo(
    client: &Client,
    list_url: &Url,
    contact_id: &str,
    photo: Option<&ContactPhoto>,
    credentials: &Credentials,
) -> CaldavResult<()> {
    let resource = resource_url_for_contact(list_url, contact_id)?;
    let (body, etag_header_value) = fetch_vcard_body(client, &resource, credentials).await?;
    let mut card = Card::read(&body)?;
    card.set_photo(photo);
    put_vcard(
        client,
        &resource,
        &card.text(),
        etag_header_value,
        credentials,
    )
    .await
}

/// Shared PUT helper for the photo-mutation paths. Adds
/// `If-Match` when we managed to recover an etag, fails if the
/// server rejects the write.
async fn put_vcard(
    client: &Client,
    resource: &Url,
    body: &str,
    if_match: Option<String>,
    credentials: &Credentials,
) -> CaldavResult<()> {
    let mut headers = auth_header(credentials)?;
    headers.insert(
        CONTENT_TYPE,
        HeaderValue::from_static("text/vcard; charset=utf-8"),
    );
    if let Some(etag) = if_match.as_deref().and_then(strong) {
        if let Ok(value) = HeaderValue::from_str(etag) {
            headers.insert(IF_MATCH, value);
        }
    }
    let response = client
        .put(resource.clone())
        .headers(headers)
        .body(body.to_string())
        .send_write()
        .await?
        .settled(resource.as_str())
        .await?;
    expect_write(&response)?;
    Ok(())
}

pub async fn delete_contact(
    client: &Client,
    addressbook_url: &Url,
    contact_id: &str,
    etag: Option<&str>,
    credentials: &Credentials,
) -> CaldavResult<()> {
    let resource = resource_url_for_contact(addressbook_url, contact_id)?;
    let mut headers = auth_header(credentials)?;
    if let Some(etag) = etag {
        let value = HeaderValue::from_str(etag).map_err(|e| CaldavError::Config(e.to_string()))?;
        headers.insert(IF_MATCH, value);
    }
    let what = resource.to_string();
    let answer = client
        .delete(resource)
        .headers(headers)
        .send_write()
        .await?;
    // A 404 is gone, a replay's too.
    if answer.response.status() == StatusCode::NOT_FOUND {
        return Ok(());
    }
    let response = answer.settled(&what).await?;
    let status = response.status();
    if !status.is_success() {
        return Err(crate::http::write_failure(response).await);
    }
    Ok(())
}

// ── Internal helpers ───────────────────────────────────────────────────

async fn propfind(
    client: &Client,
    url: &Url,
    body: &'static str,
    credentials: &Credentials,
    depth: u8,
) -> CaldavResult<Vec<ResponseEntry>> {
    let method = Method::from_bytes(PROPFIND.as_bytes()).expect("PROPFIND");
    let mut headers = auth_header(credentials)?;
    headers.insert(
        CONTENT_TYPE,
        HeaderValue::from_static("application/xml; charset=utf-8"),
    );
    headers.insert(
        HeaderName::from_static("depth"),
        HeaderValue::from_str(&depth.to_string()).expect("digit"),
    );
    let response = client
        .request(method, url.clone())
        .headers(headers)
        .body(body)
        .send_retrying()
        .await?;
    let status = response.status();
    if status != StatusCode::from_u16(207).unwrap() && !status.is_success() {
        return Err(crate::http::read_failure(response).await);
    }
    let text = response.text().await?;
    parse_multistatus(&text)
}

fn resource_url(list_url: &Url, uid: &str) -> CaldavResult<Url> {
    let slug = format!("{}.vcf", urlencoding(uid));
    list_url.join(&slug).map_err(Into::into)
}

/// Resolve the absolute URL of the vCard resource. Prefers the
/// server-provided href encoded into the id by `get_contacts`;
/// falls back to `{list}/{uid}.vcf` when only a bare UID is
/// available. Same shape the tasks module uses for VTODO
/// resources.
fn resource_url_for_contact(list_url: &Url, contact_id: &str) -> CaldavResult<Url> {
    let (href, uid) = decode_id(contact_id);
    if let Some(href) = href {
        return list_url.join(href).map_err(Into::into);
    }
    resource_url(list_url, uid)
}

/// Peek at a vCard body's `UID:` line. Used to mint the composite
/// id so subsequent updates / deletes can find the same resource
/// even when the server's href doesn't follow our `.vcf`
/// convention. Returns `None` when no `UID:` is present (rare —
/// the RFC requires it — but we tolerate the absence and fall
/// back to the server href).
fn extract_vcard_uid(body: &str) -> Option<String> {
    for raw_line in body.lines() {
        let line = raw_line.trim_end_matches(['\r', '\n']);
        // The `UID:` property has no useful parameters in
        // practice; tolerate `UID;PARAM=val:value` by splitting at
        // the first `:` after a name match.
        let upper = line.to_ascii_uppercase();
        if let Some(rest) = upper.strip_prefix("UID") {
            let after_name = rest.split(':').nth(1)?;
            // We matched on the upper-cased version — pull the
            // value out of the original line at the same offset.
            let offset = upper.len() - after_name.len();
            if let Some(value) = line.get(offset..) {
                let trimmed = value.trim();
                if !trimmed.is_empty() {
                    return Some(trimmed.to_string());
                }
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn extract_uid_pulls_canonical_value() {
        let body =
            "BEGIN:VCARD\r\nVERSION:3.0\r\nFN:Test\r\nUID:abc-123@example.org\r\nEND:VCARD\r\n";
        assert_eq!(
            extract_vcard_uid(body).as_deref(),
            Some("abc-123@example.org"),
        );
    }

    #[test]
    fn extract_uid_tolerates_missing() {
        let body = "BEGIN:VCARD\r\nVERSION:3.0\r\nFN:Test\r\nEND:VCARD\r\n";
        assert!(extract_vcard_uid(body).is_none());
    }

    #[test]
    fn resource_url_appends_vcf_extension() {
        let base = Url::parse("https://example.org/addressbooks/alice/main/").unwrap();
        let url = resource_url(&base, "abc@aperio").unwrap();
        // URL-encoded `@` should be `%40`.
        assert_eq!(url.path(), "/addressbooks/alice/main/abc%40aperio.vcf",);
    }

    #[test]
    fn resource_url_for_contact_prefers_server_href() {
        let base = Url::parse("https://example.org/addressbooks/alice/main/").unwrap();
        let url = resource_url_for_contact(&base, "/addressbooks/alice/main/server-chosen.vcf|abc")
            .unwrap();
        assert_eq!(url.path(), "/addressbooks/alice/main/server-chosen.vcf",);
    }

    #[test]
    fn to_contact_list_strips_alpha_from_hex() {
        let entry = ResponseEntry {
            href: "/addressbooks/alice/main/".into(),
            displayname: Some("Main".into()),
            calendar_color: Some("#1e88e5ff".into()),
            is_addressbook: true,
            ..ResponseEntry::default()
        };
        let home = Url::parse("https://example.org/addressbooks/alice/").unwrap();
        let list = to_contact_list(&home, entry);
        assert_eq!(list.name, "Main");
        assert_eq!(list.color.unwrap().hex, "#1e88e5");
    }

    // ── End-to-end via mockito ──────────────────────────────────────

    use crate::config::{AuthKind, CaldavAccountConfig};
    use mockito::Server;

    fn creds(server_url: &str) -> Credentials {
        Credentials::new(
            CaldavAccountConfig {
                server_url: server_url.into(),
                username: "alice".into(),
                auth_kind: AuthKind::Basic,
            },
            "hunter2".into(),
        )
    }

    fn client() -> Client {
        Client::builder()
            .redirect(reqwest::redirect::Policy::limited(5))
            .build()
            .unwrap()
    }

    const HOME_RESPONSE: &str = r#"<?xml version="1.0"?>
<d:multistatus xmlns:d="DAV:" xmlns:cr="urn:ietf:params:xml:ns:carddav"
               xmlns:ical="http://apple.com/ns/ical/">
  <d:response>
    <d:href>/addressbooks/alice/</d:href>
    <d:propstat><d:prop>
      <d:resourcetype><d:collection/></d:resourcetype>
    </d:prop></d:propstat>
  </d:response>
  <d:response>
    <d:href>/addressbooks/alice/main/</d:href>
    <d:propstat><d:prop>
      <d:displayname>Main</d:displayname>
      <d:resourcetype><d:collection/><cr:addressbook/></d:resourcetype>
      <ical:calendar-color>#4286f4</ical:calendar-color>
    </d:prop></d:propstat>
  </d:response>
  <d:response>
    <d:href>/addressbooks/alice/work/</d:href>
    <d:propstat><d:prop>
      <d:displayname>Work</d:displayname>
      <d:resourcetype><d:collection/><cr:addressbook/></d:resourcetype>
    </d:prop></d:propstat>
  </d:response>
</d:multistatus>"#;

    #[tokio::test]
    async fn list_contact_lists_filters_to_addressbooks_only() {
        let mut server = Server::new_async().await;
        let _m = server
            .mock("PROPFIND", "/addressbooks/alice/")
            .with_status(207)
            .with_body(HOME_RESPONSE)
            .create_async()
            .await;

        let home = Url::parse(&format!("{}/addressbooks/alice/", server.url())).unwrap();
        let lists = list_contact_lists(&client(), &home, &creds(&server.url()))
            .await
            .unwrap();
        // The root collection (no <addressbook/> resourcetype) is
        // filtered out; both books survive.
        assert_eq!(lists.len(), 2);
        let names: Vec<_> = lists.iter().map(|l| l.name.as_str()).collect();
        assert!(names.contains(&"Main"));
        assert!(names.contains(&"Work"));
        let main = lists.iter().find(|l| l.name == "Main").unwrap();
        assert_eq!(main.color.as_ref().unwrap().hex, "#4286f4");
    }

    const VCARDS_RESPONSE: &str = r#"<?xml version="1.0"?>
<d:multistatus xmlns:d="DAV:" xmlns:cr="urn:ietf:params:xml:ns:carddav">
  <d:response>
    <d:href>/addressbooks/alice/main/abc.vcf</d:href>
    <d:propstat><d:prop>
      <d:getetag>"etag-abc"</d:getetag>
      <cr:address-data>BEGIN:VCARD&#13;
VERSION:3.0&#13;
UID:abc@aperio&#13;
FN:Max Mustermann&#13;
N:Mustermann;Max;;;&#13;
EMAIL;TYPE=INTERNET:max@example.com&#13;
END:VCARD&#13;
</cr:address-data>
    </d:prop></d:propstat>
  </d:response>
  <d:response>
    <d:href>/addressbooks/alice/main/def.vcf</d:href>
    <d:propstat><d:prop>
      <d:getetag>"etag-def"</d:getetag>
      <cr:address-data>BEGIN:VCARD&#13;
VERSION:3.0&#13;
UID:def@aperio&#13;
FN:Jane Doe&#13;
END:VCARD&#13;
</cr:address-data>
    </d:prop></d:propstat>
  </d:response>
</d:multistatus>"#;

    /// A Depth-1 PROPFIND listing of the two vCard resource hrefs (no
    /// bodies) — what `list_resource_hrefs` parses before the multiget.
    const HREFS_RESPONSE: &str = r#"<?xml version="1.0"?>
<d:multistatus xmlns:d="DAV:">
  <d:response>
    <d:href>/addressbooks/alice/main/abc.vcf</d:href>
    <d:propstat>
      <d:prop><d:getetag>"etag-abc"</d:getetag></d:prop>
      <d:status>HTTP/1.1 200 OK</d:status>
    </d:propstat>
  </d:response>
  <d:response>
    <d:href>/addressbooks/alice/main/def.vcf</d:href>
    <d:propstat>
      <d:prop><d:getetag>"etag-def"</d:getetag></d:prop>
      <d:status>HTTP/1.1 200 OK</d:status>
    </d:propstat>
  </d:response>
</d:multistatus>"#;

    /// A book with Ada, Bo and Di, who share an address, Cy, who has none, and a group that Apple
    /// made: it names Cy, somebody who is not in the book, and Ada.
    const GROUP: &str = "BEGIN:VCARD\r\nVERSION:3.0\r\nUID:G\r\nFN:Team\r\n\
        X-ADDRESSBOOKSERVER-KIND:group\r\n\
        X-ADDRESSBOOKSERVER-MEMBER:urn:uuid:gone\r\n\
        X-ADDRESSBOOKSERVER-MEMBER:urn:uuid:CY\r\n\
        X-ADDRESSBOOKSERVER-MEMBER:urn:uuid:ada\r\nEND:VCARD\r\n";

    async fn book(server: &mut Server) -> (Url, Vec<mockito::Mock>) {
        let person = |uid: &str, name: &str, mails: &[&str]| {
            let mails: String = mails.iter().map(|it| format!("EMAIL:{it}\r\n")).collect();
            format!("BEGIN:VCARD\r\nVERSION:3.0\r\nUID:{uid}\r\nFN:{name}\r\n{mails}END:VCARD\r\n")
        };
        let cards = [
            ("g", GROUP.to_owned()),
            (
                "a",
                person("ADA", "Ada", &["ada@example.com", "a@work.example"]),
            ),
            ("b", person("bo@aperio", "Bo", &["both@example.com"])),
            ("c", person("cy", "Cy", &[])),
            ("d", person("di", "Di", &["both@example.com"])),
        ];
        let listed = |with_cards: bool| {
            let cards = cards.iter().map(|(at, card)| {
                let card = match with_cards {
                    true => format!("<cr:address-data>{card}</cr:address-data>"),
                    false => String::new(),
                };
                format!(
                    "<d:response><d:href>/book/{at}.vcf</d:href><d:propstat><d:prop>\
                     <d:getetag>\"{at}\"</d:getetag>{card}</d:prop>\
                     <d:status>HTTP/1.1 200 OK</d:status></d:propstat></d:response>"
                )
            });
            format!(
                "<d:multistatus xmlns:d=\"DAV:\" xmlns:cr=\"urn:ietf:params:xml:ns:carddav\">\
                 {}</d:multistatus>",
                cards.collect::<String>()
            )
        };
        let mut held = Vec::new();
        for (method, with_cards) in [("PROPFIND", false), ("REPORT", true)] {
            let mock = server.mock(method, "/book/").with_status(207);
            held.push(mock.with_body(listed(with_cards)).create_async().await);
        }
        let url = Url::parse(&format!("{}/book/", server.url())).unwrap();
        (url, held)
    }

    fn typed(name: Option<&str>, email: &str) -> GroupMember {
        GroupMember {
            name: name.map(Into::into),
            email: email.into(),
            reference: None,
        }
    }

    fn named(name: &str, email: &str, uid: &str) -> GroupMember {
        GroupMember {
            reference: Some(format!("urn:uuid:{uid}")),
            ..typed(Some(name).filter(|name| !name.is_empty()), email)
        }
    }

    /// A card the server lists and does not tell is not gone. One it says is gone is, and how it
    /// spells an address does not matter.
    #[test]
    fn a_card_that_was_not_told_is_named() {
        let entry = |href: &str, card: Option<&str>, is_gone| ResponseEntry {
            href: href.into(),
            address_data: card.map(Into::into),
            is_gone,
            ..ResponseEntry::default()
        };
        let entries = [
            entry("https://x.example/book/a@b.vcf", Some("BEGIN:VCARD"), false),
            entry("/book/unasked.vcf", Some("BEGIN:VCARD"), false),
            entry("/book/silent.vcf", None, false),
            entry("/book/gone.vcf", None, true),
        ];
        let names = |names: &[&str]| -> Vec<String> {
            let names = names.iter().map(|it| format!("/book/{it}.vcf"));
            names.collect()
        };
        let mut hrefs = names(&["a%40b", "silent", "gone", "100%", "missing"]);
        let told = take_told(&mut hrefs, entries.into());
        let told: Vec<String> = told.into_iter().map(|it| it.href).collect();
        assert_eq!(told, names(&["a%40b", "gone"]));
        assert_eq!(hrefs, names(&["100%", "missing", "silent"]));
    }

    /// Apple names the members of a group by their cards. Each has the name and the first
    /// address that stand there, and somebody unknown comes last.
    #[tokio::test]
    async fn a_group_has_the_members_it_names_by_their_cards() {
        let mut server = Server::new_async().await;
        let (url, _held) = book(&mut server).await;
        let book = get_contacts(&client(), &url, &creds(&server.url())).await;
        let contacts = book.unwrap().contacts;
        let team = contacts.iter().find(|it| it.members.is_some()).unwrap();
        let members = [
            named("Cy", "", "CY"),
            named("Ada", "ada@example.com", "ada"),
            named("", "", "gone"),
        ];
        assert_eq!(team.members.as_deref(), Some(&members[..]));
    }

    /// Whoever was typed goes into the group by the one card with that address, or as the
    /// address where there is none or nothing says which.
    #[tokio::test]
    async fn a_typed_member_is_named_by_a_card() {
        let mut server = Server::new_async().await;
        let (url, _held) = book(&mut server).await;
        let creds = creds(&server.url());
        let known = async |members: &[GroupMember], stood: &[GroupMember]| {
            let members = members.to_vec();
            known_members(&client(), &url, members, stood, &creds)
                .await
                .unwrap()
        };
        let ada = named("Ada", "ada@example.com", "ADA");
        let (bo, di) = ("bo@aperio", "di");
        let both = "both@example.com";
        for (typed, card) in [
            (typed(None, "A@Work.example"), ada.clone()),
            (typed(Some("Bo"), both), named("Bo", both, bo)),
            (typed(Some("Di"), both), named("Di", both, di)),
            (typed(None, both), typed(None, both)),
            (
                typed(Some("X"), "x@example.com"),
                typed(Some("X"), "x@example.com"),
            ),
        ] {
            assert_eq!(
                known(std::slice::from_ref(&typed), &[]).await,
                [card],
                "{typed:?}"
            );
        }
        // Of two without a name it is the one who is left, and of two lines for one person both.
        let asked = [
            named("Di", both, di),
            typed(None, both),
            typed(Some("Ada L."), "ada@example.com"),
            ada.clone(),
            typed(Some("Di"), both),
        ];
        let (di, bo) = (named("Di", both, di), named("Bo", both, bo));
        let answered = [di.clone(), bo, ada.clone(), ada.clone(), di];
        assert_eq!(known(&asked, &[]).await, answered);
        // Whom the group names by an address stays so, and the book is not read.
        let stood = [typed(None, "ada@example.com")];
        assert_eq!(known(&stood, &stood).await, stood);
    }

    /// A group saved under a new name keeps everybody in it, known or not.
    #[tokio::test]
    async fn a_renamed_group_keeps_its_members() {
        let mut server = Server::new_async().await;
        let (url, _held) = book(&mut server).await;
        let creds = creds(&server.url());
        let card = server.mock("GET", "/book/g.vcf").with_body(GROUP);
        let _card = card.with_header("etag", "\"g\"").create_async().await;
        let members: String = GROUP
            .lines()
            .filter(|it| it.contains("MEMBER"))
            .collect::<Vec<_>>()
            .join("\r\n");
        let new = "X-ADDRESSBOOKSERVER-MEMBER;CN=Bo:urn:uuid:bo@aperio\r\n";
        for (add, written) in [
            (None, String::new()),
            (Some(typed(Some("Bo"), "both@example.com")), new.to_owned()),
        ] {
            let put = server
                .mock("PUT", "/book/g.vcf")
                .match_header("if-match", "\"g\"")
                .match_body(mockito::Matcher::AllOf(vec![
                    mockito::Matcher::Regex("FN:Friends\r\n".into()),
                    mockito::Matcher::Regex(format!(
                        "{}\r\nREV:[^\r]*\r\n{}END",
                        regex_of(&members),
                        regex_of(&written)
                    )),
                ]))
                .with_status(204)
                .with_header("etag", "\"h\"")
                .create_async()
                .await;
            let contacts = get_contacts(&client(), &url, &creds)
                .await
                .unwrap()
                .contacts;
            let mut team = contacts
                .into_iter()
                .find(|it| it.members.is_some())
                .unwrap();
            team.display_name = "Friends".into();
            // Without the version the user saw it goes over the one that was read.
            team.etag = team.etag.filter(|_| add.is_none());
            team.members.as_mut().unwrap().extend(add.clone());
            let saved = update_contact(&client(), team, &creds).await.unwrap();
            put.assert_async().await;
            let members = saved.members.unwrap();
            assert_eq!(members.len(), 3 + usize::from(add.is_some()));
            assert!(members.iter().all(|it| it.reference.is_some()));
        }
    }

    const ADA: &str = "BEGIN:VCARD\r\nVERSION:3.0\r\nUID:ADA\r\nFN:Ada\r\nEND:VCARD\r\n";

    /// No `If-Match` meets a weak version (RFC 9110, 13.1.1), so a write that names one never
    /// lands.
    #[tokio::test]
    async fn a_weak_version_read_here_is_not_named() {
        let mut server = Server::new_async().await;
        let card = server.mock("GET", "/book/a.vcf").with_body(ADA);
        let _card = card.with_header("etag", "W/\"1\"").create_async().await;
        let put = server.mock("PUT", "/book/a.vcf").with_status(204);
        let put = put.match_header("if-match", mockito::Matcher::Missing);
        let put = put.with_header("etag", "W/\"2\"").expect(2);
        let put = put.create_async().await;
        let url = Url::parse(&format!("{}/book/", server.url())).unwrap();
        let (id, creds) = ("/book/a.vcf|ADA", creds(&server.url()));
        let ada = parse_vcard(ADA, url.as_str(), id.to_owned(), None).unwrap();
        update_contact(&client(), ada, &creds).await.unwrap();
        delete_contact_photo(&client(), &url, id, &creds)
            .await
            .unwrap();
        put.assert_async().await;
    }

    /// A contact made a group is one, and a group made a person names nobody.
    #[tokio::test]
    async fn a_contact_changes_its_kind() {
        let group =
            mockito::Matcher::Regex("KIND:group\r\n(.*\r\n)*.*MEMBER:mailto:cy@x.org".into());
        let person = mockito::Matcher::Regex("^([^KMX\n][^\n]*\n)*$".into());
        for (body, members, written) in [
            (ADA, Some(vec![typed(None, "cy@x.org")]), group),
            (GROUP, None, person),
        ] {
            let mut server = Server::new_async().await;
            let card = server.mock("GET", "/book/a.vcf").with_body(body);
            let _card = card.create_async().await;
            let _held = book(&mut server).await;
            let put = server.mock("PUT", "/book/a.vcf").match_body(written);
            let put = put.with_status(204).create_async().await;
            let url = Url::parse(&format!("{}/book/", server.url())).unwrap();
            let id = "/book/a.vcf|A".to_owned();
            let mut contact = parse_vcard(body, url.as_str(), id, None).unwrap();
            contact.members = members.clone();
            let creds = creds(&server.url());
            let saved = update_contact(&client(), contact, &creds).await.unwrap();
            assert_eq!(saved.members, members);
            put.assert_async().await;
        }
    }

    fn regex_of(text: &str) -> String {
        text.replace('.', "\\.").replace('+', "\\+")
    }

    #[tokio::test]
    async fn get_contacts_reads_via_multiget() {
        let mut server = Server::new_async().await;
        // Step 1: PROPFIND enumerates the resource hrefs.
        let _hrefs = server
            .mock("PROPFIND", "/addressbooks/alice/main/")
            .with_status(207)
            .with_body(HREFS_RESPONSE)
            .create_async()
            .await;
        // Step 2: addressbook-multiget pulls the vCard bodies. We do NOT
        // ask for inline address-data in the PROPFIND any more.
        let _bodies = server
            .mock("REPORT", "/addressbooks/alice/main/")
            .with_status(207)
            .with_body(VCARDS_RESPONSE)
            .create_async()
            .await;

        let book = Url::parse(&format!("{}/addressbooks/alice/main/", server.url())).unwrap();
        let book = get_contacts(&client(), &book, &creds(&server.url()))
            .await
            .unwrap();
        assert_eq!(book.unread, Vec::<String>::new());
        let contacts = book.contacts;
        assert_eq!(contacts.len(), 2);
        let max = contacts
            .iter()
            .find(|c| c.display_name == "Max Mustermann")
            .unwrap();
        assert_eq!(max.given_name.as_deref(), Some("Max"));
        assert_eq!(max.family_name.as_deref(), Some("Mustermann"));
        assert_eq!(max.emails, vec!["max@example.com".to_string()]);
        assert_eq!(max.etag.as_deref(), Some("\"etag-abc\""));
        // Composite id pairs href and UID so the next update/delete
        // lands on the server's chosen path.
        assert!(max.id.contains('|'));
        assert!(max.id.starts_with("/addressbooks/alice/main/abc.vcf"));
    }

    #[tokio::test]
    async fn delete_contact_against_204_succeeds() {
        let mut server = Server::new_async().await;
        let _m = server
            .mock("DELETE", "/addressbooks/alice/main/abc.vcf")
            .with_status(204)
            .create_async()
            .await;
        let book = Url::parse(&format!("{}/addressbooks/alice/main/", server.url())).unwrap();
        delete_contact(
            &client(),
            &book,
            "/addressbooks/alice/main/abc.vcf|abc@aperio",
            None,
            &creds(&server.url()),
        )
        .await
        .unwrap();
    }

    /// A deletion goes over the version the user saw alone.
    #[tokio::test]
    async fn a_deletion_of_another_version_is_turned_down() {
        let mut server = Server::new_async().await;
        let delete = server
            .mock("DELETE", "/addressbooks/alice/main/abc.vcf")
            .match_header("if-match", "\"seen\"")
            .with_status(412)
            .create_async()
            .await;
        let book = Url::parse(&format!("{}/addressbooks/alice/main/", server.url())).unwrap();
        let err = delete_contact(
            &client(),
            &book,
            "/addressbooks/alice/main/abc.vcf|abc@aperio",
            Some("\"seen\""),
            &creds(&server.url()),
        )
        .await
        .unwrap_err();
        delete.assert_async().await;
        let core = crate::to_core_error(err);
        assert!(matches!(core, cal_core::Error::Conflict(_)), "{core:?}");
    }

    #[tokio::test]
    async fn delete_contact_swallows_404_as_success() {
        let mut server = Server::new_async().await;
        let _m = server
            .mock("DELETE", "/addressbooks/alice/main/ghost.vcf")
            .with_status(404)
            .create_async()
            .await;
        let book = Url::parse(&format!("{}/addressbooks/alice/main/", server.url())).unwrap();
        // 404 ⇒ "already gone" ⇒ treat as success. Same shape the
        // calendars / tasks delete paths use.
        delete_contact(
            &client(),
            &book,
            "/addressbooks/alice/main/ghost.vcf|ghost",
            None,
            &creds(&server.url()),
        )
        .await
        .unwrap();
    }

    /// A replayed contact PUT answered 429 is unsure, as every write's
    /// replay is (P24).
    #[tokio::test]
    async fn a_429_to_a_replayed_contact_put_is_unsure() {
        let base = crate::http::first_attempt_lost_then(
            b"HTTP/1.1 429 Too Many Requests\r\nretry-after: 30\r\ncontent-length: 0\r\n\r\n",
        )
        .await;
        let resource = Url::parse(&format!("{base}/addressbooks/alice/a.vcf")).unwrap();
        let err = put_vcard(
            &client(),
            &resource,
            "BEGIN:VCARD\r\nEND:VCARD\r\n",
            None,
            &creds(&base),
        )
        .await
        .unwrap_err();
        assert!(matches!(err, CaldavError::Network(_)), "{err:?}");
        assert_eq!(crate::to_core_error(err).provider_wait(), None);
    }

    /// A photo write guards its PUT with the ETag of the GET it read the
    /// vCard with, and asks nothing more: a second read a busy server
    /// turned away sent the PUT unguarded (review round 23 of #128).
    #[tokio::test]
    async fn a_photo_write_guards_its_put_with_the_etag_it_read() {
        let mut server = mockito::Server::new_async().await;
        server
            .mock("GET", "/addressbooks/alice/c1.vcf")
            .with_status(200)
            .with_header("ETag", "\"e1\"")
            .with_body("BEGIN:VCARD\r\nVERSION:3.0\r\nUID:c1@aperio\r\nFN:Anna\r\nEND:VCARD\r\n")
            .create_async()
            .await;
        let head = server
            .mock("HEAD", mockito::Matcher::Any)
            .expect(0)
            .create_async()
            .await;
        let put = server
            .mock("PUT", "/addressbooks/alice/c1.vcf")
            .match_header("If-Match", "\"e1\"")
            .with_status(204)
            .expect(2)
            .create_async()
            .await;
        let list = Url::parse(&format!("{}/addressbooks/alice/", server.url())).unwrap();
        let photo = ContactPhoto {
            content_type: "image/png".into(),
            data: vec![0x89, b'P', b'N', b'G'],
        };
        set_contact_photo(
            &client(),
            &list,
            "/addressbooks/alice/c1.vcf|c1@aperio",
            photo,
            &creds(&server.url()),
        )
        .await
        .unwrap();
        delete_contact_photo(
            &client(),
            &list,
            "/addressbooks/alice/c1.vcf|c1@aperio",
            &creds(&server.url()),
        )
        .await
        .unwrap();
        head.assert_async().await;
        put.assert_async().await;
    }

    /// The card is read before a contact's PUT, which replaces the whole
    /// resource. Read while the server is busy, nothing is sent: the PUT
    /// would wipe what Aperio does not know (decision 270).
    #[tokio::test]
    async fn a_busy_read_sends_no_put() {
        let mut server = mockito::Server::new_async().await;
        server
            .mock("GET", mockito::Matcher::Any)
            .with_status(429)
            .with_header("retry-after", "30")
            .create_async()
            .await;
        let put = server
            .mock("PUT", mockito::Matcher::Any)
            .expect(0)
            .create_async()
            .await;
        let contact = anna(&server);
        let err = update_contact(&client(), contact, &creds(&server.url()))
            .await
            .unwrap_err();
        assert_eq!(
            err.busy(),
            Some((
                cal_core::BusyDetail::TooManyRequests,
                Some(std::time::Duration::from_secs(30))
            )),
            "{err:?}"
        );
        put.assert_async().await;
    }

    /// The same for a read that failed in any other way: the update says why,
    /// and the card stays. A refused one is a sign-in failure, never the
    /// server turning the change down.
    #[tokio::test]
    async fn a_failed_read_sends_no_put() {
        for (status, class) in [
            (403, cal_core::ErrorClass::Auth),
            (404, cal_core::ErrorClass::NotFound),
            (500, cal_core::ErrorClass::Protocol),
        ] {
            let mut server = mockito::Server::new_async().await;
            server
                .mock("GET", mockito::Matcher::Any)
                .with_status(status)
                .create_async()
                .await;
            let put = server
                .mock("PUT", mockito::Matcher::Any)
                .expect(0)
                .create_async()
                .await;
            let err = update_contact(&client(), anna(&server), &creds(&server.url()))
                .await
                .unwrap_err();
            assert_eq!(crate::to_write_error(err).class(), class, "{status}");
            put.assert_async().await;
        }
    }

    /// A new contact goes into the card its key names. Where the answer gets lost, that is
    /// asked for, and later on as well.
    #[tokio::test]
    async fn a_contact_is_found_by_its_key() {
        const KEY: &str = "0f8fad5bd9cb469fa16570867728950e";
        const UID: &str = "0f8fad5b-d9cb-469f-a165-70867728950e@aperio";
        let path = format!("/addressbooks/alice/{}.vcf", UID.replace('@', "%40"));
        for (status, body, stands) in [
            (200, "BEGIN:VCARD\r\nEND:VCARD\r\n", Some(true)),
            (200, "<html>Sign in</html>", None),
            (404, "", Some(false)),
            (403, "", None),
        ] {
            let mut server = mockito::Server::new_async().await;
            let put = server
                .mock("PUT", path.as_str())
                .match_header("if-none-match", "*")
                .with_status(500)
                .create_async()
                .await;
            let _get = server
                .mock("GET", path.as_str())
                .match_header("accept", "text/vcard")
                .with_status(status)
                .with_body(body)
                .create_async()
                .await;
            let url = Url::parse(&format!("{}/addressbooks/alice/", server.url())).unwrap();
            let creds = creds(&server.url());
            let id = format!("{path}|{UID}");
            let found = created_contact_id(&client(), &url, KEY, &creds).await;
            let expected = stands.map(|stands| stands.then(|| id.clone()));
            assert_eq!(found.ok(), expected, "{status} {body}");
            let there = anna(&server);
            let new = NewContact {
                key: Some(KEY.into()),
                ..NewContact::copy_of(&there, None)
            };
            let created = create_contact(&client(), &url, new, &creds).await;
            assert_eq!(created.is_ok(), stands == Some(true), "{status} {body}");
            if let Ok(created) = created {
                assert_eq!((created.id, created.etag), (id, None));
            }
            put.assert_async().await;
        }
    }

    /// A server that names no version for what it took is asked for it.
    #[tokio::test]
    async fn a_version_the_put_does_not_name_is_read() {
        for (status, read) in [(200, "\"e2\""), (500, "\"e1\"")] {
            let mut server = mockito::Server::new_async().await;
            let put = server
                .mock("PUT", mockito::Matcher::Any)
                .match_header("if-match", "\"e1\"")
                .with_status(204)
                .create_async()
                .await;
            for (status, etag) in [(200, "\"e1\""), (status, "\"e2\"")] {
                let get = server.mock("GET", mockito::Matcher::Any).expect(1);
                let get = get.with_status(status).with_header("etag", etag);
                get.with_body("BEGIN:VCARD\r\nFN:Anna\r\nEND:VCARD\r\n")
                    .create_async()
                    .await;
            }
            let contact = Contact {
                etag: Some("\"e1\"".into()),
                ..anna(&server)
            };
            let saved = update_contact(&client(), contact, &creds(&server.url())).await;
            assert_eq!(saved.unwrap().etag.as_deref(), Some(read), "{status}");
            put.assert_async().await;
        }
    }

    fn anna(server: &mockito::Server) -> Contact {
        serde_json::from_value(serde_json::json!({
            "id": "/addressbooks/alice/c1.vcf|c1@aperio",
            "list_id": format!("{}/addressbooks/alice/", server.url()),
            "display_name": "Anna", "given_name": "Anna", "family_name": null,
            "organization": null, "emails": [], "phone_numbers": [], "urls": [],
            "birthday": null, "anniversary": null, "notes": null, "addresses": [],
            "members": null, "has_photo": false,
            "created_at": "2026-05-01T00:00:00Z", "updated_at": "2026-05-01T00:00:00Z",
            "etag": null
        }))
        .unwrap()
    }

    /// A contact's create and its delete, answered 429, did nothing: busy,
    /// with the wait the server names.
    #[tokio::test]
    async fn a_busy_contact_write_names_its_wait() {
        let mut server = mockito::Server::new_async().await;
        server
            .mock("PUT", mockito::Matcher::Any)
            .with_status(429)
            .with_header("retry-after", "40")
            .create_async()
            .await;
        server
            .mock("DELETE", mockito::Matcher::Any)
            .with_status(429)
            .with_header("retry-after", "50")
            .create_async()
            .await;
        let book = Url::parse(&format!("{}/addressbooks/alice/", server.url())).unwrap();
        let new: NewContact = serde_json::from_value(serde_json::json!({
            "display_name": "Anna", "given_name": "Anna", "family_name": null,
            "organization": null, "emails": [], "phone_numbers": [], "urls": [],
            "birthday": null, "anniversary": null, "notes": null, "addresses": []
        }))
        .unwrap();
        let created = create_contact(&client(), &book, new, &creds(&server.url()))
            .await
            .unwrap_err();
        assert_eq!(
            crate::to_core_error(created).message(),
            "provider-busy: http-429 wait=40"
        );
        let deleted = delete_contact(&client(), &book, "c1@aperio", None, &creds(&server.url()))
            .await
            .unwrap_err();
        assert_eq!(
            crate::to_core_error(deleted).message(),
            "provider-busy: http-429 wait=50"
        );
    }
}
