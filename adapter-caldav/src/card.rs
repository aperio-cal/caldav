//! A card the server holds, changed line by line.
//!
//! Aperio knows some of a vCard's properties, and a PUT replaces the whole card. So a change
//! starts from the card that stands: what it does not touch goes back as it came, with its
//! parameters, and so does everything Aperio does not read.

use std::collections::HashSet;

use cal_core::{Contact, ContactPhoto, GroupMember, NewContact};
use chrono::{DateTime, Utc};

use crate::error::CaldavResult;
use crate::vcard::{
    join_member, member_key, member_of, member_property, once, parse_vcard, photo_line, properties,
    raw_components, rev_line, split_property, GROUP, KINDS, MEMBERS,
};

/// What a contact has one of. Of several lines the last is read.
const SINGLE: [&str; 8] = [
    "FN",
    "N",
    "ORG",
    "TITLE",
    "BDAY",
    "ANNIVERSARY",
    "X-ANNIVERSARY",
    "NOTE",
];
const SEVERAL: [&str; 4] = ["EMAIL", "TEL", "URL", "ADR"];
/// Two names for the same day.
const ANNIVERSARIES: [&str; 2] = ["ANNIVERSARY", "X-ANNIVERSARY"];
/// Apple's own words about the property they share a group with.
const COMPANIONS: [&str; 2] = ["X-ABLABEL", "X-ABADR"];

/// One property as it is written, folds and all.
#[derive(Debug, Clone)]
struct Line {
    raw: String,
    group: Option<String>,
    name: String,
    /// What is before the value, and the value, unfolded.
    head: String,
    value: String,
}

impl Line {
    fn is(&self, names: &[&str]) -> bool {
        names.contains(&self.name.as_str())
    }

    fn says_group(&self) -> bool {
        self.is(&KINDS) && self.value.trim().eq_ignore_ascii_case("group")
    }

    /// The country of an address.
    fn country(&self) -> &str {
        raw_components(&self.value).get(6).copied().unwrap_or("")
    }
}

/// What a changed card has of a property.
enum Written {
    /// The line with this number, which says it already or has the same label.
    Over(usize, String),
    Anew(String),
}

#[derive(Debug, Clone)]
pub struct Card {
    lines: Vec<Line>,
}

impl Card {
    pub fn read(raw: &str) -> CaldavResult<Self> {
        // A body that is no card is not taken for an empty one.
        reading(raw)?;
        let mut lines = lines(raw);
        if let Some(end) = lines.iter().position(|line| line.is(&["END"])) {
            lines.truncate(end);
        }
        Ok(Self { lines })
    }

    pub fn text(&self) -> String {
        let lines = self.lines.iter().map(|line| line.raw.as_str());
        lines.chain(["END:VCARD\r\n"]).collect()
    }

    /// Has the card say what `contact` does, all but its picture and its members.
    pub fn set_contact(&mut self, contact: &Contact) -> CaldavResult<()> {
        let written = NewContact {
            members: None,
            ..NewContact::copy_of(contact, None)
        };
        let written = lines(&properties(&written, self.highest_item()));
        let mut after = self.after(&written)?;
        let over = after.iter().filter_map(|(_, written)| match written {
            Written::Over(at, _) => Some(*at),
            Written::Anew(_) => None,
        });
        // The lines of which what comes after takes the place.
        let mut goes: HashSet<usize> = over.collect();
        let now: String = written.iter().map(|line| line.raw.as_str()).collect();
        let now = reading(&format!("BEGIN:VCARD\r\n{now}END:VCARD\r\n"))?;
        for name in SINGLE.iter().chain(&SEVERAL) {
            let shown = self.shown(name)?;
            // A day written as words makes room for one.
            if SINGLE.contains(name) && shown.is_empty() && after.iter().any(|(it, _)| it == name) {
                goes.extend(self.lines.iter().rposition(|line| line.name == *name));
            }
            goes.extend(shown);
        }
        // What is cleared does not come back out of an earlier line.
        for (at, line) in self.lines.iter().enumerate() {
            if line.is(&SINGLE) && tells_more(&said(&self.lines, line)?, &now) {
                goes.insert(at);
            }
        }

        let mut text = String::new();
        // What Apple says about a line stands behind it, or behind the first of several.
        let mut told = HashSet::new();
        let mut write = |written: &Written| match written {
            Written::Anew(written) => text.push_str(written),
            Written::Over(at, written) => {
                let line = &self.lines[*at];
                text.push_str(written);
                if told.insert(&line.group) {
                    // Another country has another form of address.
                    let is_there = lines(written)
                        .iter()
                        .any(|it| it.country() == line.country());
                    companions(&self.lines, line)
                        .filter(|it| is_there || !it.is(&["X-ABADR"]))
                        .for_each(|it| text.push_str(&it.raw));
                }
            }
        };
        for (at, line) in self.lines.iter().enumerate() {
            if goes.contains(&at) {
                // All of one name stand where the first did, in the contact's order.
                after.retain(|(name, written)| {
                    let is_here = *name == line.name;
                    if is_here {
                        write(written);
                    }
                    !is_here
                });
                continue;
            }
            let mut all = self.lines.iter();
            let is_told =
                line.is(&COMPANIONS) && all.any(|it| it.group == line.group && !it.is(&COMPANIONS));
            if !is_told && !line.is(&["REV"]) {
                write(&Written::Over(at, line.raw.clone()));
            }
        }
        after.iter().for_each(|(_, written)| write(written));
        text.push_str(&rev_line());
        self.lines = lines(&text);
        Ok(())
    }

    /// What stands in the card once it says what `written` does, by the property.
    fn after(&self, written: &[Line]) -> CaldavResult<Vec<(String, Written)>> {
        let mains = written.iter().filter(|line| !line.is(&COMPANIONS));
        let mains = mains.map(|line| Ok((line, said(written, line)?)));
        let mains: Vec<(&Line, Contact)> = mains.collect::<CaldavResult<_>>()?;
        let mut taken = HashSet::new();
        let mut stays = Vec::new();
        for (line, says) in &mains {
            let at = self.saying(&line.name, says, &taken)?;
            taken.extend(at);
            stays.push(at);
        }
        let mut after = Vec::new();
        for ((line, says), at) in mains.iter().zip(stays) {
            let written = if let Some(at) = at {
                Written::Over(at, self.lines[at].raw.clone())
            } else if let Some((at, text)) = self.labelled_so(line, says, &taken)? {
                taken.insert(at);
                Written::Over(at, text)
            } else if self.has_no_need_of(line, says)? {
                continue;
            } else {
                let old = self.lines.iter().rev().find(|old| old.name == line.name);
                let companions = companions(written, line).map(|it| it.raw.clone());
                let text = std::iter::once(with_unread(line, old)).chain(companions);
                Written::Anew(text.collect())
            };
            after.push((line.name.clone(), written));
        }
        Ok(after)
    }

    /// A line with the label of `line` that is not one of `taken`, as it is with the new value.
    /// It keeps the parameters Aperio does not read.
    fn labelled_so(
        &self,
        line: &Line,
        says: &Contact,
        taken: &HashSet<usize>,
    ) -> CaldavResult<Option<(usize, String)>> {
        if !line.is(&SEVERAL) {
            return Ok(None);
        }
        for at in self.shown(&line.name)? {
            let old = &self.lines[at];
            let head = old.head.to_ascii_uppercase();
            // A value of another kind is not written the same way.
            if taken.contains(&at) || head.contains("VALUE=") || head.contains("ENCODING=") {
                continue;
            }
            let value = match line.is(&["ADR"]) {
                true => with_street(line, old)?,
                false => line.value.clone(),
            };
            let over = Line {
                raw: format!("{}:{value}\r\n", old.head),
                ..old.clone()
            };
            if said(&self.lines, &over)? == *says {
                return Ok(Some((at, over.raw)));
            }
        }
        Ok(None)
    }

    /// Whether the card does without `line`: it says nothing, or a day that stands under its
    /// other name.
    fn has_no_need_of(&self, line: &Line, says: &Contact) -> CaldavResult<bool> {
        if line.is(&ANNIVERSARIES) {
            for name in ANNIVERSARIES {
                if self.saying(name, says, &HashSet::new())?.is_some() {
                    return Ok(true);
                }
            }
        }
        Ok(*says == nothing()? && self.shown(&line.name)?.is_empty())
    }

    /// Has the card be a group that names `members` and nobody else, or be none.
    pub fn set_members(&mut self, members: Option<&[GroupMember]>) {
        let was_group = self.lines.iter().any(Line::says_group);
        let Some(members) = members else {
            if was_group {
                self.lines
                    .retain(|line| !line.says_group() && !line.is(&MEMBERS));
            }
            return;
        };
        if !was_group {
            self.lines.retain(|line| !line.is(&KINDS));
            self.lines.extend(lines(GROUP));
        }
        let members = once(members);
        let used = MEMBERS.iter().filter(|name| self.has(name));
        let used: Vec<&str> = used.copied().collect();
        let names = if used.is_empty() { &MEMBERS[..] } else { &used };
        let mut stood = Vec::new();
        for line in self.lines.iter().filter(|line| line.is(&MEMBERS)) {
            join_member(&mut stood, member_of(&line.head, &line.value));
        }
        // Whoever was typed may have another name now.
        let stays = |it: &GroupMember| {
            let same = stood.iter().find(|old| member_key(old) == member_key(it));
            same.is_some_and(|old| it.reference.is_some() || it.name == old.name)
        };
        let (kept, new): (Vec<_>, Vec<_>) = members.iter().partition(|it| stays(it));
        let kept: HashSet<String> = kept.into_iter().map(member_key).collect();
        self.lines.retain(|line| {
            !line.is(&MEMBERS) || kept.contains(&member_key(&member_of(&line.head, &line.value)))
        });
        for member in new {
            for name in names {
                self.lines.extend(lines(&member_property(name, member)));
            }
        }
    }

    /// The card with this picture, or with none.
    pub fn set_photo(&mut self, photo: Option<&ContactPhoto>) {
        self.lines.retain(|line| !line.is(&["PHOTO", "REV"]));
        let mut versions = self.lines.iter().filter(|line| line.is(&["VERSION"]));
        let is_four = versions.any(|line| line.value.trim() == "4.0");
        let photo = photo.map(|photo| photo_line(photo, is_four));
        let text = photo.unwrap_or_default() + &rev_line();
        self.lines.extend(lines(&text));
    }

    fn has(&self, name: &str) -> bool {
        self.lines.iter().any(|line| line.name == name)
    }

    /// The line `name` that tells a contact this and is not one of `taken`. Of what a contact
    /// has one of it is the last.
    fn saying(
        &self,
        name: &str,
        says: &Contact,
        taken: &HashSet<usize>,
    ) -> CaldavResult<Option<usize>> {
        let mut found = None;
        for (at, line) in self.lines.iter().enumerate() {
            if line.name == name && !taken.contains(&at) && said(&self.lines, line)? == *says {
                found = Some(at);
                if line.is(&SEVERAL) {
                    break;
                }
            }
        }
        Ok(found)
    }

    /// The lines `name` a contact shows something of. What it does not show, nobody meant to
    /// take out.
    fn shown(&self, name: &str) -> CaldavResult<Vec<usize>> {
        let mut shown = Vec::new();
        for (at, line) in self.lines.iter().enumerate() {
            if line.name == name && said(&self.lines, line)? != nothing()? {
                shown.push(at);
            }
        }
        if SINGLE.contains(&name) {
            shown.drain(..shown.len().saturating_sub(1));
        }
        Ok(shown)
    }

    /// The highest of the groups `item1`, `item2`, …
    fn highest_item(&self) -> usize {
        let items = self.lines.iter().filter_map(|line| {
            let group = line.group.as_deref()?;
            group.strip_prefix("item")?.parse().ok()
        });
        items.max().unwrap_or(0)
    }
}

/// The properties of a card, each with the lines it is folded over.
fn lines(raw: &str) -> Vec<Line> {
    let mut all: Vec<Line> = Vec::new();
    for physical in raw.lines() {
        let physical = physical.trim_end_matches('\r');
        if let (Some(rest), Some(line)) = (physical.strip_prefix([' ', '\t']), all.last_mut()) {
            line.raw.push_str(physical);
            line.raw.push_str("\r\n");
            line.value.push_str(rest);
            continue;
        }
        if !physical.is_empty() {
            all.push(Line {
                raw: format!("{physical}\r\n"),
                group: None,
                name: String::new(),
                head: String::new(),
                value: physical.to_owned(),
            });
        }
    }
    for line in &mut all {
        let whole = std::mem::take(&mut line.value);
        let (head, value) = split_property(&whole).unwrap_or((&whole, ""));
        let name = head.split(';').next().unwrap_or("").trim();
        let (group, name) = match name.split_once('.') {
            Some((group, name)) => (Some(group.to_ascii_lowercase()), name),
            None => (None, name),
        };
        line.group = group;
        line.name = name.to_ascii_uppercase();
        line.head = head.to_owned();
        line.value = value.to_owned();
    }
    all
}

/// What Apple says about `line` among `lines`.
fn companions<'a>(lines: &'a [Line], line: &'a Line) -> impl Iterator<Item = &'a Line> {
    let of_it = |it: &&Line| line.group.is_some() && it.group == line.group && it.is(&COMPANIONS);
    lines.iter().filter(of_it)
}

/// What a contact is told by this one of `lines`.
fn said(lines: &[Line], line: &Line) -> CaldavResult<Contact> {
    let companions = companions(lines, line).map(|it| it.raw.as_str());
    let body: String = std::iter::once(line.raw.as_str())
        .chain(companions)
        .collect();
    reading(&format!("BEGIN:VCARD\r\n{body}END:VCARD\r\n"))
}

fn nothing() -> CaldavResult<Contact> {
    reading("BEGIN:VCARD\r\nEND:VCARD\r\n")
}

fn reading(raw: &str) -> CaldavResult<Contact> {
    let read = parse_vcard(raw, "", String::new(), None)?;
    Ok(Contact {
        created_at: DateTime::<Utc>::UNIX_EPOCH,
        updated_at: DateTime::<Utc>::UNIX_EPOCH,
        ..read
    })
}

/// Whether `says` tells something of which there is nothing `now`.
fn tells_more(says: &Contact, now: &Contact) -> bool {
    let texts = |it: &Contact| {
        [
            it.given_name.is_some(),
            it.family_name.is_some(),
            it.name_prefix.is_some(),
            it.name_suffix.is_some(),
            it.organization.is_some(),
            it.department.is_some(),
            it.job_title.is_some(),
            it.notes.is_some(),
            it.birthday.is_some(),
            it.anniversary.is_some(),
        ]
    };
    let both = texts(says).into_iter().zip(texts(now));
    both.into_iter().any(|(says, is)| says && !is)
}

/// The address of `line`, its street written over the three parts it has in `old`, where it is
/// the same.
fn with_street(line: &Line, old: &Line) -> CaldavResult<String> {
    let street = |line: &Line| -> CaldavResult<Option<String>> {
        let bare = Line {
            group: None,
            ..line.clone()
        };
        let said = said(&[], &bare)?;
        Ok(said.addresses.into_iter().next().and_then(|it| it.street))
    };
    let before = raw_components(&old.value);
    if before.len() < 3 || street(line)? != street(old)? {
        return Ok(line.value.clone());
    }
    let now = raw_components(&line.value);
    let parts: Vec<&str> = before[..3].iter().chain(&now[3..]).copied().collect();
    Ok(parts.join(";"))
}

/// The line as it is written over `old`: with the middle names, and the units below a
/// department, which a contact has no field for.
fn with_unread(line: &Line, old: Option<&Line>) -> String {
    let Some(old) = old else {
        return line.raw.clone();
    };
    let before = raw_components(&old.value);
    let mut now = raw_components(&line.value);
    match line.name.as_str() {
        "N" => now[2] = before.get(2).copied().unwrap_or_default(),
        "ORG" => now.extend(before.iter().skip(2)),
        _ => return line.raw.clone(),
    }
    format!("{}:{}\r\n", line.head, now.join(";"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use chrono::NaiveDate;

    /// As Apple writes one, with a folded line, and what Aperio has no field for.
    const ADA: &str = "BEGIN:VCARD\r\n\
        VERSION:3.0\r\n\
        PRODID:-//Apple Inc.//iOS 27.1//EN\r\n\
        UID:AB-1\r\n\
        N;X-SORT=L:Lovelace;Ada;Augusta\\; Byron,King;;\r\n\
        FN:Ada Lovelace\r\n\
        NICKNAME:Countess\r\n\
        ORG:Analytics;Engines;Notes\\; Translations\r\n\
        item1.EMAIL;type=INTERNET;type=pref:ada@example.com\r\n\
        item1.X-ABLabel:Ferienhaus\r\n\
        EMAIL;type=INTERNET;type=WORK:ada@work.example\r\n\
        TEL;type=IPHONE;type=CELL;type=VOICE;type=pref:+44 1\r\n\
        item2.ADR;type=HOME;type=pref:12;;Square;London;;W1;UK\r\n\
        item2.X-ABADR:gb\r\n\
        item7.X-ABDATE;type=pref:1835-07-08\r\n\
        item7.X-ABLabel:_$!<Anniversary>!$_\r\n\
        BDAY;VALUE=date:18151210\r\n\
        X-ANNIVERSARY:1835-07-08\r\n\
        CATEGORIES:friends,work\r\n\
        IMPP;X-SERVICE-TYPE=Jabber:xmpp:ada@example.com\r\n\
        PHOTO;VALUE=uri;X-CROP=1:https://example.com/\r\n ada.jpg\r\n\
        NOTE:Met at Babbage's\r\n\
        REV:2026-01-01T00:00:00Z\r\n\
        END:VCARD\r\n";

    fn without_rev(text: &str) -> Vec<&str> {
        let lines = text.split_inclusive("\r\n");
        lines.filter(|line| !line.starts_with("REV:")).collect()
    }

    /// The lines that go from `card` and those that come, once it says what `change` makes of it.
    fn edited(card: &str, change: impl Fn(&mut Contact)) -> (Vec<String>, Vec<String>) {
        let mut contact = reading(card).unwrap();
        change(&mut contact);
        let mut changed = Card::read(card).unwrap();
        changed.set_contact(&contact).unwrap();
        let text = changed.text();
        assert_eq!(reading(&text).unwrap(), contact, "{text}");
        assert_eq!(text.matches("REV:").count(), 1, "{text}");
        assert!(text.ends_with("\r\nEND:VCARD\r\n"), "{text}");
        let (old, new) = (without_rev(card), without_rev(&text));
        let beside = |these: &[&str], those: &[&str]| {
            let only = these.iter().filter(|line| !those.contains(line));
            only.map(|line| line.trim_end().to_owned()).collect()
        };
        let gone_and_come = (beside(&old, &new), beside(&new, &old));
        // Whatever stays stands in its order.
        let stay = |lines: &[&str], other: &[&str]| -> Vec<String> {
            let both = lines.iter().filter(|line| other.contains(line));
            both.map(|line| (*line).to_owned()).collect()
        };
        assert_eq!(stay(&old, &new), stay(&new, &old), "{text}");
        gone_and_come
    }

    fn as_strs((gone, come): &(Vec<String>, Vec<String>)) -> (Vec<&str>, Vec<&str>) {
        let gone = gone.iter().map(String::as_str).collect();
        (gone, come.iter().map(String::as_str).collect())
    }

    #[test]
    fn a_card_saved_as_it_is_stays_as_it_is() {
        let none = (Vec::new(), Vec::new());
        assert_eq!(edited(ADA, |_| {}), none);
        // Bare line ends are written out.
        let bare = ADA.replace("\r\n", "\n");
        let mut card = Card::read(&bare).unwrap();
        card.set_contact(&reading(&bare).unwrap()).unwrap();
        assert_eq!(without_rev(&card.text()), without_rev(ADA));
    }

    #[test]
    fn a_change_changes_its_own_line() {
        let changed = edited(ADA, |it| it.phone_numbers[0].value = "+44 2".into());
        let gone = vec!["TEL;type=IPHONE;type=CELL;type=VOICE;type=pref:+44 1"];
        let come = vec!["TEL;type=IPHONE;type=CELL;type=VOICE;type=pref:+44 2"];
        assert_eq!(as_strs(&changed), (gone, come));

        // Another label needs another line, and a label in words a group nobody has.
        let changed = edited(ADA, |it| {
            it.phone_numbers[0].label = Some("home".into());
            it.emails[1].label = Some("Schule".into());
        });
        let gone = vec![
            "EMAIL;type=INTERNET;type=WORK:ada@work.example",
            "TEL;type=IPHONE;type=CELL;type=VOICE;type=pref:+44 1",
        ];
        let come = vec![
            "item9.EMAIL;TYPE=INTERNET:ada@work.example",
            "item9.X-ABLabel:Schule",
            "TEL;TYPE=HOME:+44 1",
        ];
        assert_eq!(as_strs(&changed), (gone, come));

        // A number that is an address of its own kind is not one with a plain number in it.
        let card = "BEGIN:VCARD\r\nFN:Ada\r\nTEL;VALUE=uri:tel:+44-1\r\nEND:VCARD\r\n";
        let changed = edited(card, |it| it.phone_numbers[0].value = "+44 2".into());
        let gone = vec!["TEL;VALUE=uri:tel:+44-1"];
        assert_eq!(as_strs(&changed), (gone, vec!["TEL:+44 2"]));

        let changed = edited(ADA, |it| it.notes = None);
        assert_eq!(as_strs(&changed), (vec!["NOTE:Met at Babbage's"], vec![]));

        let changed = edited(ADA, |it| it.job_title = Some("Countess".into()));
        assert_eq!(as_strs(&changed), (vec![], vec!["TITLE:Countess"]));
    }

    /// A contact has no field for the middle names, nor for what is below a department.
    #[test]
    fn a_part_without_a_field_stays_in_its_line() {
        let changed = edited(ADA, |it| {
            it.family_name = Some("Byron; King".into());
            it.department = None;
        });
        let gone = vec![
            "N;X-SORT=L:Lovelace;Ada;Augusta\\; Byron,King;;",
            "ORG:Analytics;Engines;Notes\\; Translations",
        ];
        let come = vec![
            "N:Byron\\; King;Ada;Augusta\\; Byron,King;;",
            "ORG:Analytics;;Notes\\; Translations",
        ];
        assert_eq!(as_strs(&changed), (gone, come));
    }

    /// What Apple says about a line goes with it, and a new group has a number of its own.
    #[test]
    fn a_label_goes_with_its_line() {
        let changed = edited(ADA, |it| {
            it.emails.remove(0);
            it.addresses.clear();
        });
        let gone = vec![
            "item1.EMAIL;type=INTERNET;type=pref:ada@example.com",
            "item1.X-ABLabel:Ferienhaus",
            "item2.ADR;type=HOME;type=pref:12;;Square;London;;W1;UK",
            "item2.X-ABADR:gb",
        ];
        assert_eq!(as_strs(&changed), (gone, vec![]));

        // One label said of two lines stays with the other.
        let two = "BEGIN:VCARD\r\nitem1.EMAIL:a@x.org\r\nitem1.TEL:1\r\n\
            item1.X-ABLabel:Haus\r\nFN:Ada\r\nEND:VCARD\r\n";
        let changed = edited(two, |it| it.emails.clear());
        assert_eq!(as_strs(&changed), (vec!["item1.EMAIL:a@x.org"], vec![]));
    }

    /// An address keeps what Apple says about it, and the parts of its street.
    #[test]
    fn a_corrected_address_keeps_its_words() {
        let card = "BEGIN:VCARD\r\nFN:Ada\r\n\
            item2.ADR;type=pref:12;;Seestr. 1;Ulm;;89073;Germany\r\n\
            item2.X-ABLabel:Ferienhaus\r\nitem2.X-ABADR:de\r\nEND:VCARD\r\n";
        let old = vec!["item2.ADR;type=pref:12;;Seestr. 1;Ulm;;89073;Germany"];
        let changed = edited(card, |it| {
            it.addresses[0].postal_code = Some("89075".into())
        });
        let come = vec!["item2.ADR;type=pref:12;;Seestr. 1;Ulm;;89075;Germany"];
        assert_eq!(as_strs(&changed), (old.clone(), come));
        let changed = edited(card, |it| it.addresses[0].street = Some("Seestr. 2".into()));
        let come = vec!["item2.ADR;type=pref:;;Seestr. 2;Ulm;;89073;Germany"];
        assert_eq!(as_strs(&changed), (old.clone(), come));
        // Another country has another form of address.
        let changed = edited(card, |it| it.addresses[0].country = Some("France".into()));
        let come = vec!["item2.ADR;type=pref:12;;Seestr. 1;Ulm;;89073;France"];
        let gone = vec![old[0], "item2.X-ABADR:de"];
        assert_eq!(as_strs(&changed), (gone, come));
        // Another label is another line.
        let changed = edited(card, |it| it.addresses[0].label = Some("work".into()));
        assert_eq!(
            changed.1,
            ["ADR;TYPE=work:;;12\\nSeestr. 1;Ulm;;89073;Germany"]
        );
    }

    /// Of several lines the last is shown, and with it all goes that is cleared.
    #[test]
    fn what_is_cleared_does_not_come_back() {
        let card = "BEGIN:VCARD\r\nFN:Ada\r\nORG:A;Engines\r\nORG:B\r\nTITLE:Lady\r\n\
            TITLE:Countess\r\nNOTE:one\r\nNOTE:two\r\nEND:VCARD\r\n";
        let changed = edited(card, |it| it.notes = None);
        // The one line that is left says what both did.
        let gone = vec!["ORG:B", "NOTE:one", "NOTE:two"];
        assert_eq!(as_strs(&changed), (gone, vec!["ORG:B;Engines"]));
        let changed = edited(card, |it| {
            it.department = None;
            it.job_title = None;
        });
        let gone = vec!["ORG:A;Engines", "TITLE:Lady", "TITLE:Countess"];
        assert_eq!(as_strs(&changed), (gone, vec![]));

        // A line that says nothing, behind one that does, clears nothing.
        let card = "BEGIN:VCARD\r\nFN:Ada\r\nNOTE:one\r\n\
            NOTE:\r\nBDAY:18151210\r\nBDAY:unknown\r\nEND:VCARD\r\n";
        let changed = edited(card, |it| it.job_title = Some("Countess".into()));
        assert_eq!(as_strs(&changed), (vec![], vec!["TITLE:Countess"]));
    }

    /// Of two addresses the one that goes does not leave its name to the other.
    #[test]
    fn an_address_keeps_its_own_label() {
        let card = "BEGIN:VCARD\r\nFN:Ada\r\nitem2.ADR;type=pref:;;Markt 1;Ulm;;89073;\r\n\
            item2.X-ABLabel:Büro\r\nitem3.ADR:;;Seestr. 1;Ulm;;89073;\r\n\
            item3.X-ABLabel:Ferienhaus\r\nEND:VCARD\r\n";
        let changed = edited(card, |it| {
            it.addresses.remove(0);
            it.addresses[0].postal_code = Some("89075".into());
        });
        let gone = vec![
            "item2.ADR;type=pref:;;Markt 1;Ulm;;89073;",
            "item2.X-ABLabel:Büro",
            "item3.ADR:;;Seestr. 1;Ulm;;89073;",
        ];
        let come = vec!["item3.ADR:;;Seestr. 1;Ulm;;89075;"];
        assert_eq!(as_strs(&changed), (gone, come));

        let new = edited(card, |it| {
            it.addresses.remove(0);
            it.addresses[0].label = Some("Hafen".into());
        });
        let come = vec!["item4.ADR:;;Seestr. 1;Ulm;;89073;", "item4.X-ABLabel:Hafen"];
        assert_eq!(as_strs(&new).1, come);
    }

    /// Of several the order is the contact's, and none is written twice.
    #[test]
    fn lines_follow_the_order_of_the_contact() {
        let mut contact = reading(ADA).unwrap();
        contact.emails.reverse();
        contact.emails.insert(1, "new@example.com".into());
        let mut card = Card::read(ADA).unwrap();
        card.set_contact(&contact).unwrap();
        let text = card.text();
        let mails = text.lines().filter(|it| it.contains("EMAIL"));
        let written = [
            "EMAIL;type=INTERNET;type=WORK:ada@work.example",
            "EMAIL;TYPE=INTERNET:new@example.com",
            "item1.EMAIL;type=INTERNET;type=pref:ada@example.com",
        ];
        assert_eq!(mails.collect::<Vec<_>>(), written);
        assert_eq!(text.matches("item1.X-ABLabel:Ferienhaus").count(), 1);
    }

    /// What Aperio cannot show stays as well, until something takes its place.
    #[test]
    fn what_is_not_shown_stays() {
        let card = "BEGIN:VCARD\r\nVERSION:4.0\r\nFN:Ada\r\nFN;LANGUAGE=en:Ada L.\r\n\
            BDAY;VALUE=text:circa 1815\r\nNOTE:one\r\nNOTE:two\r\nEMAIL:\r\nEND:VCARD\r\n";
        let changed = edited(card, |it| it.notes = Some("three".into()));
        assert_eq!(as_strs(&changed), (vec!["NOTE:two"], vec!["NOTE:three"]));
        let day = NaiveDate::from_ymd_opt(1815, 12, 10);
        let changed = edited(card, |it| it.birthday = day);
        let gone = vec!["BDAY;VALUE=text:circa 1815"];
        assert_eq!(as_strs(&changed), (gone, vec!["BDAY:1815-12-10"]));
    }

    #[test]
    fn a_wedding_day_has_two_names() {
        let day = NaiveDate::from_ymd_opt(1836, 1, 2);
        let changed = edited(ADA, |it| it.anniversary = day);
        let come = vec!["X-ANNIVERSARY:1836-01-02", "ANNIVERSARY:1836-01-02"];
        assert_eq!(as_strs(&changed), (vec!["X-ANNIVERSARY:1835-07-08"], come));
        let both = ADA.replace("X-ANN", "ANNIVERSARY:1835-07-08\r\nX-ANN");
        let changed = edited(&both, |it| it.anniversary = None);
        assert_eq!(changed.0.len(), 2);
        assert!(changed.1.is_empty());
    }

    const TEAM: &str = "BEGIN:VCARD\r\nVERSION:3.0\r\nUID:G\r\nFN:Team\r\nN:Team;;;;\r\n\
        X-ADDRESSBOOKSERVER-KIND:group\r\n\
        X-ADDRESSBOOKSERVER-MEMBER:urn:uuid:AB-1\r\n\
        X-ADDRESSBOOKSERVER-MEMBER;X-A=1:urn:uuid:AB-2\r\n\
        X-ADDRESSBOOKSERVER-MEMBER;CN=Cy:mailto:cy@example.com\r\n\
        END:VCARD\r\n";

    fn members_after(card: &str, members: &[GroupMember]) -> Vec<String> {
        let mut card = Card::read(card).unwrap();
        card.set_members(Some(members));
        let text = card.text();
        let lines = text.lines().filter(|line| line.contains("MEMBER"));
        lines.map(Into::into).collect()
    }

    #[test]
    fn a_group_names_its_members_as_it_did() {
        let member = |name: &str, email: &str, reference: &str| GroupMember {
            name: Some(name.into()),
            email: email.into(),
            reference: Some(reference.to_owned()).filter(|it| !it.is_empty()),
        };
        // Known by what the card says, and named for the list by theirs.
        let ada = member("Ada", "ada@example.com", "urn:uuid:AB-1");
        let bo = member("Bo", "", "urn:uuid:AB-2");
        let cy = member("Cy", "cy@example.com", "");
        let of = |at: usize| {
            TEAM.lines()
                .filter(|it| it.contains("MEMBER"))
                .nth(at)
                .unwrap()
        };

        let all = members_after(TEAM, &[cy.clone(), bo.clone(), ada.clone()]);
        assert_eq!(all, [of(0), of(1), of(2)]);
        assert_eq!(members_after(TEAM, std::slice::from_ref(&bo)), [of(1)]);

        let cyrus = member("Cyrus", "cy@example.com", "");
        let dee = member("Dee", "dee@example.com", "urn:uuid:AB-4");
        let changed = members_after(TEAM, &[bo.clone(), cyrus, dee.clone()]);
        let named = "X-ADDRESSBOOKSERVER-MEMBER;CN";
        let cyrus = format!("{named}=Cyrus:mailto:cy@example.com");
        let fourth = format!("{named}=Dee:urn:uuid:AB-4");
        assert_eq!(changed, [of(1), &cyrus, &fourth]);

        // Whoever is asked for twice is in it once.
        let twice = members_after(TEAM, &[bo.clone(), dee.clone(), dee.clone()]);
        assert_eq!(twice, [of(1), &fourth]);

        // A group without any is told with both properties.
        let empty = members_after(TEAM, &[]);
        assert!(empty.is_empty());
        let bare = "BEGIN:VCARD\r\nFN:Team\r\nKIND:group\r\nEND:VCARD\r\n";
        let named = members_after(bare, &[dee]);
        let both = ["MEMBER", "X-ADDRESSBOOKSERVER-MEMBER"];
        assert_eq!(named, both.map(|it| format!("{it};CN=Dee:urn:uuid:AB-4")));
    }

    #[test]
    fn a_person_becomes_a_group_and_a_group_a_person() {
        let members = |text: &str| reading(text).unwrap().members;
        let bo = GroupMember {
            name: Some("Bo".into()),
            email: "bo@example.com".into(),
            reference: None,
        };
        for person in [ADA.to_owned(), ADA.replace("UID", "KIND:individual\r\nUID")] {
            let mut card = Card::read(&person).unwrap();
            card.set_members(None);
            assert_eq!(card.text(), person);
            card.set_members(Some(std::slice::from_ref(&bo)));
            let text = card.text();
            assert_eq!(members(&text), Some(vec![bo.clone()]), "{text}");
            assert!(!text.contains("individual"), "{text}");
            card.set_members(None);
            assert_eq!(members(&card.text()), None);
            assert!(!card.text().contains("MEMBER"), "{}", card.text());
        }
        // A kind in words Aperio does not know is none of its business.
        let office = ADA.replace("UID", "KIND:org\r\nUID");
        let mut card = Card::read(&office).unwrap();
        card.set_members(None);
        assert_eq!(card.text(), office);
    }

    #[test]
    fn a_picture_alone_is_exchanged() {
        let photo = ContactPhoto {
            content_type: "image/png".into(),
            data: vec![1, 2, 3],
        };
        for (version, written) in [
            ("3.0", "PHOTO;ENCODING=b;TYPE=PNG:AQID\r\n"),
            ("4.0", "PHOTO:data:image/png;base64,AQID\r\n"),
        ] {
            let body = ADA.replace("VERSION:3.0", &format!("VERSION:{version}"));
            let mut card = Card::read(&body).unwrap();
            card.set_photo(Some(&photo));
            let with = card.text();
            assert!(with.contains(written), "{with}");
            card.set_photo(None);
            let without = card.text();
            let others = without_rev(&body).into_iter();
            let others = others.filter(|it| !it.contains("PHOTO") && !it.contains("ada.jpg"));
            assert_eq!(without_rev(&without), others.collect::<Vec<_>>());
        }
    }

    #[test]
    fn a_page_is_no_card() {
        assert!(Card::read("<html>Sign in</html>").is_err());
        // One that was cut off gets its end.
        let card = Card::read("BEGIN:VCARD\r\nFN:Ada\r\n").unwrap();
        assert_eq!(card.text(), "BEGIN:VCARD\r\nFN:Ada\r\nEND:VCARD\r\n");
    }
}
