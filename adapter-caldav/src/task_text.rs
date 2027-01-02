//! A task's resource as the server has it, and what a save changes of its text.
//!
//! A VTODO says more than Aperio reads: the reminders of other programs, whom it was given
//! to, categories, a rule only they understand. So a save replaces the lines that say
//! something else now, and leaves every other byte as it stands.

use std::ops::Range;

use cal_core::{zone_of, Task, TaskRecurrence, TaskStatus, WallPolicy, Zone};
use chrono::{DateTime, Local, NaiveDate, NaiveDateTime, NaiveTime, TimeDelta, TimeZone, Utc};
use icalendar::Calendar as ICalendar;

use crate::events::replace_ranges;
use crate::ical_raw::{
    component_lines, component_ranges, fold, insert_after_head, line_ending, param_value,
    ContentLine,
};
use crate::tasks::{build_vtodo_from_task, map_todo, task_itself, X_SCHEDULED_END};
use crate::unread_rule::moved_by;

/// The lines that say one thing together.
const SAID_TOGETHER: [&[&str]; 9] = [
    &["SUMMARY"],
    &["DESCRIPTION"],
    &["PRIORITY"],
    &["STATUS", "COMPLETED"],
    &["DTSTART"],
    &["DUE", "DURATION", X_SCHEDULED_END],
    &["RRULE"],
    &["X-APERIO-EXTRAS"],
    &[PARENT],
];

const PARENT: &str = "RELATED-TO";

/// The task in a resource.
pub(crate) struct Stored<'a> {
    body: &'a str,
    /// Where its VTODO stands.
    range: Range<usize>,
    /// As Aperio reads it. Its parent is a bare UID.
    pub(crate) task: Task,
}

/// A save of it.
pub(crate) struct Edit<'a> {
    pub(crate) task: &'a Task,
    /// The text of its rule, where the server's own says more than Aperio reads.
    pub(crate) rule: Option<String>,
    /// It completes a turn, and `task` is the next one.
    pub(crate) completes_turn: bool,
    /// Aperio knows no task of the UID the server names as its parent, so that `task` has
    /// none says nothing.
    pub(crate) keeps_parent: bool,
}

impl<'a> Stored<'a> {
    /// `None` where no task can be read in `body`.
    pub(crate) fn of(body: &'a str, list_id: &str) -> Option<Self> {
        let todos = component_ranges(body, "VTODO");
        let is_turn = |range: &Range<usize>| turn_of(&body[range.clone()]).is_some();
        let itself = todos.iter().find(|range| !is_turn(range));
        let range = itself.or(todos.first())?.clone();
        let text = alone(&body[range.clone()]);
        let parsed = text.parse::<ICalendar>().ok()?;
        let task = map_todo(task_itself(&parsed)?, list_id, None, Some(&text))?;
        Some(Self { body, range, task })
    }

    fn block(&self) -> &'a str {
        &self.body[self.range.clone()]
    }

    /// The text of its rule.
    pub(crate) fn rule(&self) -> Option<String> {
        let lines = component_lines(self.block()).into_iter();
        let mut rules = lines.filter(|line| line.name == "RRULE");
        rules.next().map(|line| line.value)
    }

    /// The zone its turns are in: that of its start, or of its deadline where only that has a
    /// time. `None` where the server names none Aperio knows.
    pub(crate) fn zone(&self) -> Option<Zone> {
        let lines = component_lines(self.block());
        let on_time = |name| {
            let line = lines.iter().find(|line: &&ContentLine| line.name == name);
            line.filter(|line| line.value.contains('T'))
        };
        let line = on_time("DTSTART").or_else(|| on_time("DUE"))?;
        match line.param("TZID") {
            Some(tzid) => zone_of(tzid),
            None => line.value.trim().ends_with('Z').then_some(Zone::UTC),
        }
    }

    /// `task`, an edit of it, with the times at midnight that Aperio reads as none: by a rule
    /// that comes again within the day they are times like all others.
    pub(crate) fn with_midnights(&self, task: &Task) -> Task {
        if self.task.unread_repeat.is_none() {
            return task.clone();
        }
        let lines = component_lines(self.block());
        let is_time = |name| {
            let line = lines.iter().find(|line: &&ContentLine| line.name == name);
            line.is_some_and(|line| line.value.contains('T'))
        };
        type At = (Option<NaiveDate>, Option<NaiveTime>);
        let midnight = |is_time: bool, (day, was): At, (stored, there): At| {
            let none = day == stored && there.is_none();
            was.or((is_time && none).then_some(NaiveTime::MIN))
        };
        let there = &self.task;
        Task {
            scheduled_time: midnight(
                is_time("DTSTART"),
                (task.scheduled_date, task.scheduled_time),
                (there.scheduled_date, there.scheduled_time),
            ),
            deadline_time: midnight(
                is_time("DUE"),
                (task.deadline_date, task.deadline_time),
                (there.deadline_date, there.deadline_time),
            ),
            ..task.clone()
        }
    }

    /// The resource with `edit` in it. `None` where it says all of that already.
    pub(crate) fn with(&self, edit: &Edit<'_>) -> Option<String> {
        let (was, now) = (said(&self.task, None), said(edit.task, None));
        let differs = |names: &&[&str]| {
            let of = |lines: &[Said]| -> Vec<Said> {
                let of = lines.iter().filter(|line| names.contains(&line.0.as_str()));
                of.cloned().collect()
            };
            of(&was) != of(&now) && !(edit.keeps_parent && names.contains(&PARENT))
        };
        let changed: Vec<&str> = SAID_TOGETHER
            .into_iter()
            .filter(differs)
            .flatten()
            .copied()
            .collect();
        if changed.is_empty() {
            return None;
        }
        let change = Change {
            stored: self,
            edit,
            has_start: now.iter().any(|(name, _)| name == "DTSTART"),
            ends: now
                .iter()
                .any(|(name, _)| name == "DUE" || name == "DURATION"),
            changed,
        };
        Some(change.written())
    }
}

/// A line by its name and its text.
type Said = (String, String);

/// The lines Aperio writes of `task`, without those a write stamps anew.
fn said(task: &Task, rule: Option<String>) -> Vec<Said> {
    let text = build_vtodo_from_task(task, rule);
    let range = component_ranges(&text, "VTODO").into_iter().next();
    let Some(block) = range.map(|range| &text[range]) else {
        return Vec::new();
    };
    let lines = component_lines(block).into_iter();
    let lines = lines.filter(|line| !matches!(line.name.as_str(), "UID" | "DTSTAMP"));
    lines
        .map(|line| (line.name, block[line.range].to_owned()))
        .collect()
}

/// What a save that changes something does to the text.
struct Change<'a> {
    stored: &'a Stored<'a>,
    edit: &'a Edit<'a>,
    /// The lines that are written anew.
    changed: Vec<&'a str>,
    /// The task has a start and an end afterwards.
    has_start: bool,
    ends: bool,
}

impl Change<'_> {
    fn written(&self) -> String {
        let block = self.stored.block();
        let ending = line_ending(block);
        let lines = component_lines(block);
        let mut edits: Vec<_> = lines
            .iter()
            .filter(|line| self.replaces(line))
            .map(|line| (line.range.clone(), String::new()))
            .collect();
        for range in component_ranges(block, "VALARM") {
            if let Some(alarm) = self.alarm(&block[range.clone()], &lines) {
                edits.push((range, alarm));
            }
        }
        let block = insert_after_head(&replace_ranges(block, edits), &self.lines(&lines, ending));
        let mut edits = vec![(self.stored.range.clone(), block)];
        for range in component_ranges(self.stored.body, "VTODO") {
            let of_turn = turn_of(&self.stored.body[range.clone()]);
            if range != self.stored.range && of_turn.is_some_and(|day| self.leaves_out(day)) {
                edits.push((range, String::new()));
            }
        }
        replace_ranges(self.stored.body, edits)
    }

    fn is_changed(&self, name: &str) -> bool {
        self.changed.contains(&name)
    }

    /// The days of the rule are others, so what names one of the old ones names none.
    fn days_change(&self) -> bool {
        let endless = |task: &Task| {
            let rule = task.recurrence.clone()?;
            Some(TaskRecurrence { end: None, ..rule })
        };
        let other_rule =
            self.is_changed("RRULE") && endless(&self.stored.task) != endless(self.edit.task);
        other_rule || (self.is_changed("DTSTART") && !self.stays_on_its_turn())
    }

    /// The start is another one, and the turn the same: the task went on to the next, or is
    /// planned for another day for now, or for the first time.
    fn stays_on_its_turn(&self) -> bool {
        let turn = |task: &Task| {
            let planned = task.scheduled_date;
            let moved = task.moved_from.scheduled.filter(|it| it.to == planned);
            let its = moved.map_or(planned, |it| it.from);
            its.or(task.deadline_date)
        };
        let (was, now) = (&self.stored.task, self.edit.task);
        let is_moved = was.scheduled_date != now.scheduled_date;
        self.edit.completes_turn || (is_moved && turn(was) == turn(now))
    }

    /// The turn of `day` that another program wrote down for itself goes: the task is past
    /// it, or its rule no longer has that day.
    fn leaves_out(&self, day: Option<NaiveDate>) -> bool {
        let first = self
            .edit
            .task
            .scheduled_date
            .or(self.edit.task.deadline_date);
        let is_past =
            self.edit.completes_turn && day.zip(first).is_some_and(|(day, first)| day < first);
        is_past || self.days_change()
    }

    fn is_reopened(&self) -> bool {
        let done = |task: &Task| task.status == TaskStatus::Completed;
        self.edit.completes_turn || (done(&self.stored.task) && !done(self.edit.task))
    }

    fn completes(&self) -> bool {
        self.is_changed("STATUS") && self.edit.task.status == TaskStatus::Completed
    }

    fn replaces(&self, line: &ContentLine) -> bool {
        match line.name.as_str() {
            "DTSTAMP" | "LAST-MODIFIED" => true,
            "PERCENT-COMPLETE" => self.is_reopened() || self.completes(),
            "EXDATE" | "RDATE" | "EXRULE" => self.days_change(),
            // A length from no start on.
            "DURATION" if !self.has_start => true,
            "DURATION" if self.keeps_length() => false,
            PARENT => self.is_changed(PARENT) && names_parent(line),
            name => self.is_changed(name),
        }
    }

    /// A length Aperio cannot show goes past midnight, and is none the less the turn's.
    fn keeps_length(&self) -> bool {
        self.edit.completes_turn && !self.ends
    }

    /// The lines that are new.
    fn lines(&self, there: &[ContentLine], ending: &str) -> String {
        let stamp = Utc::now().format("%Y%m%dT%H%M%SZ");
        let mut out = format!("DTSTAMP:{stamp}{ending}LAST-MODIFIED:{stamp}{ending}");
        if self.completes() && there.iter().any(|line| line.name == "PERCENT-COMPLETE") {
            out += &format!("PERCENT-COMPLETE:100{ending}");
        }
        for (name, text) in said(self.edit.task, self.edit.rule.clone()) {
            if !self.is_changed(&name) {
                continue;
            }
            let zoned = self.in_its_zone(&name, there, ending);
            out += &zoned.unwrap_or_else(|| text.replace("\r\n", ending));
        }
        out
    }

    /// The start or the deadline in the zone the server has it in, or the days its rule
    /// leaves out and the turns beside it would name other instants than before.
    fn in_its_zone(&self, name: &str, there: &[ContentLine], ending: &str) -> Option<String> {
        let task = self.edit.task;
        let local = match name {
            "DTSTART" => task.scheduled_date.zip(task.scheduled_time),
            "DUE" => task.deadline_date.zip(task.deadline_time),
            _ => None,
        };
        let (day, time) = local?;
        let line = there.iter().find(|line| line.name == name)?;
        let at = Local.from_local_datetime(&day.and_time(time)).earliest()?;
        let at = at.with_timezone(&Utc);
        let Some(tzid) = line.param("TZID") else {
            let line = format!("{name}:{}", at.format("%Y%m%dT%H%M%SZ"));
            let is_utc = there
                .iter()
                .any(|it| it.name == name && it.value.trim().ends_with('Z'));
            return is_utc.then(|| fold(&line, ending));
        };
        let zone = zone_of(tzid)?;
        let wall = zone.wall(at);
        // A time the clock shows twice reads back as the first.
        let reads_back = zone.to_utc(wall, WallPolicy::Strict) == Some(at);
        let wall = wall.format("%Y%m%dT%H%M%S");
        let line = format!("{name};TZID={}:{wall}", param_value(tzid));
        reads_back.then(|| fold(&line, ending))
    }

    /// What becomes of `alarm`: `None` where it stays, and empty where it goes.
    fn alarm(&self, alarm: &str, there: &[ContentLine]) -> Option<String> {
        let gone = Some(String::new());
        let lines = component_lines(alarm);
        let is = |line: &ContentLine, name: &str, value: &str| {
            line.param(name)
                .is_some_and(|it| it.eq_ignore_ascii_case(value))
        };
        let snoozes = |line: &ContentLine| line.name == PARENT && is(line, "RELTYPE", "SNOOZE");
        if self.edit.completes_turn && lines.iter().any(snoozes) {
            return gone;
        }
        let trigger = lines.iter().find(|line| line.name == "TRIGGER")?;
        if let Ok(at) = NaiveDateTime::parse_from_str(trigger.value.trim(), "%Y%m%dT%H%M%SZ") {
            let was = self.stored.with_midnights(&self.stored.task);
            let by = moved_by(&was, self.edit.task);
            let moved = later(at.and_utc(), by.filter(|_| self.edit.completes_turn)?)?;
            let line = format!("TRIGGER;VALUE=DATE-TIME:{}", moved.format("%Y%m%dT%H%M%SZ"));
            let line = fold(&line, line_ending(alarm));
            return Some(replace_ranges(alarm, vec![(trigger.range.clone(), line)]));
        }
        // It rings before the start or the end, and needs one.
        let had = |names: &[&str]| there.iter().any(|line| names.contains(&line.name.as_str()));
        let (had, has) = if is(trigger, "RELATED", "END") {
            let stays = !self.is_changed("DURATION") || self.keeps_length();
            let length_stays = stays && had(&["DURATION"]) && self.has_start;
            (had(&["DUE", "DURATION"]), self.ends || length_stays)
        } else {
            (had(&["DTSTART"]), self.has_start)
        };
        gone.filter(|_| had && !has)
    }
}

/// `at` so much later on the clock here: a day later is the same time of day.
fn later(at: DateTime<Utc>, by: TimeDelta) -> Option<DateTime<Utc>> {
    let there = at
        .with_timezone(&Local)
        .naive_local()
        .checked_add_signed(by)?;
    let there = Local.from_local_datetime(&there).earliest()?;
    Some(there.with_timezone(&Utc))
}

/// A RELATED-TO without a RELTYPE names the parent (RFC 5545 §3.2.15).
fn names_parent(line: &ContentLine) -> bool {
    let kind = line.param("RELTYPE");
    kind.is_none_or(|kind| kind.eq_ignore_ascii_case("PARENT"))
}

/// The day of the turn a VTODO stands for, where it stands for one.
fn turn_of(block: &str) -> Option<Option<NaiveDate>> {
    let lines = component_lines(block);
    let turn = lines.iter().find(|line| line.name == "RECURRENCE-ID")?;
    let day = turn.value.get(..8);
    Some(day.and_then(|day| NaiveDate::parse_from_str(day, "%Y%m%d").ok()))
}

/// `block` in a calendar of its own.
fn alone(block: &str) -> String {
    let ending = line_ending(block);
    format!("BEGIN:VCALENDAR{ending}{block}END:VCALENDAR{ending}")
}

#[cfg(test)]
mod tests {
    use super::*;
    use cal_core::{rrule_to_task_recurrence, UnreadRepeat};
    use chrono::Timelike;

    const LIST: &str = "https://dav.example/tasks/";

    /// A task as Thunderbird and Nextcloud write one between them: in a zone of its own,
    /// with people, reminders, and a turn written down beside it.
    const THEIRS: &str = "BEGIN:VCALENDAR\r\nVERSION:2.0\r\nPRODID:-//test//EN\r\n\
BEGIN:VTIMEZONE\r\nTZID:Asia/Tokyo\r\nBEGIN:STANDARD\r\nDTSTART:19700101T000000\r\n\
TZOFFSETFROM:+0900\r\nTZOFFSETTO:+0900\r\nEND:STANDARD\r\nEND:VTIMEZONE\r\n\
BEGIN:VTODO\r\nUID:t@x\r\nRECURRENCE-ID;TZID=Asia/Tokyo:20260727T180000\r\n\
SUMMARY:Last week\r\nSTATUS:COMPLETED\r\nEND:VTODO\r\n\
BEGIN:VTODO\r\nUID:t@x\r\nDTSTAMP:20260101T000000Z\r\nCREATED:20260101T000000Z\r\n\
LAST-MODIFIED:20260102T000000Z\r\nSUMMARY:Water the\r\n  plants\r\nPRIORITY:2\r\n\
DTSTART;TZID=Asia/Tokyo:20260803T180000\r\nDUE;TZID=Asia/Tokyo:20260804T180000\r\n\
RRULE:FREQ=WEEKLY;WKST=SU\r\nEXDATE;TZID=Asia/Tokyo:20260817T180000\r\n\
PERCENT-COMPLETE:40\r\nCATEGORIES:Garden,Home\r\nX-OC-HIDESUBTASKS:1\r\n\
ORGANIZER:mailto:ada@example.com\r\nATTENDEE;PARTSTAT=ACCEPTED:mailto:ben@example.com\r\n\
RELATED-TO;RELTYPE=CHILD:c@x\r\n\
BEGIN:VALARM\r\nUID:start\r\nACTION:DISPLAY\r\nTRIGGER:-PT15M\r\nEND:VALARM\r\n\
BEGIN:VALARM\r\nUID:end\r\nACTION:AUDIO\r\nTRIGGER;RELATED=END:-PT1H\r\nEND:VALARM\r\n\
BEGIN:VALARM\r\nUID:at\r\nACTION:DISPLAY\r\n\
TRIGGER;VALUE=DATE-TIME:20260803T060000Z\r\nEND:VALARM\r\n\
BEGIN:VALARM\r\nUID:later\r\nACTION:DISPLAY\r\nTRIGGER;VALUE=DATE-TIME:20260803T061000Z\r\n\
RELATED-TO;RELTYPE=SNOOZE:at\r\nEND:VALARM\r\n\
END:VTODO\r\nEND:VCALENDAR\r\n";

    fn read(body: &str) -> Task {
        Stored::of(body, LIST).expect("a task").task
    }

    /// What an edit of `body` writes, its stamps left out.
    fn after(body: &str, change: impl FnOnce(&mut Edit<'_>, &mut Task)) -> Option<String> {
        let stored = Stored::of(body, LIST).unwrap();
        let mut task = stored.task.clone();
        let mut edit = Edit {
            task: &stored.task,
            rule: None,
            completes_turn: false,
            keeps_parent: false,
        };
        change(&mut edit, &mut task);
        edit.task = &task;
        Some(without_stamps(&stored.with(&edit)?))
    }

    fn without_stamps(body: &str) -> String {
        let lines = body.split_inclusive('\n');
        let is_stamp = |line: &&str| line.starts_with("DTSTAMP:") || line.starts_with("LAST-MOD");
        lines.filter(|line| !is_stamp(line)).collect()
    }

    /// [`THEIRS`] with each of `from` written as its `to`.
    fn theirs(changes: &[(&str, &str)]) -> String {
        let text = without_stamps(THEIRS);
        changes.iter().fold(text, |text, (from, to)| {
            assert_eq!(text.matches(from).count(), 1, "{from}");
            text.replacen(from, to, 1)
        })
    }

    /// The lines of `body`, in no order: a save writes its own first.
    fn lines(body: &str) -> Vec<&str> {
        let mut lines: Vec<_> = body.split_inclusive('\n').collect();
        lines.sort_unstable();
        lines
    }

    fn assert_says(body: Option<String>, expected: &str) {
        let body = body.expect("something changed");
        assert_eq!(lines(&body), lines(expected), "{body}");
    }

    fn alarm(uid: &str) -> String {
        let blocks = component_ranges(THEIRS, "VALARM").into_iter();
        let mut blocks = blocks.map(|range| &THEIRS[range]);
        let named = format!("UID:{uid}\r\n");
        blocks.find(|block| block.contains(&named)).unwrap().into()
    }

    #[test]
    fn a_save_writes_what_it_changes_and_nothing_else() {
        assert_eq!(after(THEIRS, |_, _| ()), None);
        let renamed = after(THEIRS, |_, task| task.title = "Water".into());
        let title = ("SUMMARY:Water the\r\n  plants\r\n", "SUMMARY:Water\r\n");
        assert_says(renamed, &theirs(&[title]));
        let low = after(THEIRS, |_, task| {
            task.priority = cal_core::TaskPriority::Low
        });
        assert_says(low, &theirs(&[("PRIORITY:2", "PRIORITY:9")]));
    }

    /// A rule only other programs understand stays with every save, and a turn within the day
    /// moves what stands at a moment of its own by the hours between.
    #[test]
    fn a_rule_aperio_cannot_read_stays_as_it_is() {
        let rule = "FREQ=HOURLY;INTERVAL=4;X-MORE=1";
        let body = THEIRS.replace("FREQ=WEEKLY;WKST=SU", rule);
        let task = read(&body);
        let unread = UnreadRepeat::Rule { rrule: rule.into() };
        assert_eq!(
            (&task.recurrence, &task.unread_repeat),
            (&None, &Some(unread))
        );
        assert_eq!(after(&body, |_, _| ()), None);
        let renamed = after(&body, |_, task| task.title = "Water".into()).unwrap();
        assert!(renamed.contains(&format!("RRULE:{rule}\r\n")), "{renamed}");
        assert!(renamed.contains("EXDATE;TZID=Asia/Tokyo:20260817T180000"));

        let four = TimeDelta::hours(4);
        let next = after(&body, |edit, task| {
            edit.completes_turn = true;
            let on = |day: Option<NaiveDate>, time: Option<NaiveTime>| {
                let at = day.unwrap().and_time(time.unwrap()) + four;
                (Some(at.date()), Some(at.time()))
            };
            (task.scheduled_date, task.scheduled_time) =
                on(task.scheduled_date, task.scheduled_time);
            (task.deadline_date, task.deadline_time) = on(task.deadline_date, task.deadline_time);
        });
        let next = next.unwrap();
        for line in [
            "DTSTART;TZID=Asia/Tokyo:20260803T220000",
            "DUE;TZID=Asia/Tokyo:20260804T220000",
            "TRIGGER;VALUE=DATE-TIME:20260803T100000Z",
            "EXDATE;TZID=Asia/Tokyo:20260817T180000",
        ] {
            assert!(next.contains(line), "{line} is missing in\n{next}");
        }
    }

    #[test]
    fn a_resource_with_bare_line_feeds_keeps_them() {
        let body = THEIRS.replace("\r\n", "\n");
        let renamed = after(&body, |_, task| task.title = "Water".into()).unwrap();
        assert!(!renamed.contains('\r'), "{renamed}");
        assert!(renamed.contains("\nSUMMARY:Water\n"), "{renamed}");
    }

    /// The stamps a read goes by are new, each of them once.
    #[test]
    fn a_save_says_when_it_was_written() {
        let stored = Stored::of(THEIRS, LIST).unwrap();
        let task = Task {
            title: "Water".into(),
            ..stored.task.clone()
        };
        let edit = Edit {
            task: &task,
            rule: None,
            completes_turn: false,
            keeps_parent: false,
        };
        let body = stored.with(&edit).unwrap();
        for stamp in ["\nDTSTAMP:", "\nLAST-MODIFIED:"] {
            assert_eq!(body.matches(stamp).count(), 1, "{body}");
        }
        let read = read(&body);
        assert_eq!(read.created_at, stored.task.created_at);
        assert!(read.updated_at > stored.task.updated_at);
    }

    /// The next turn: in the zone the task has there, without what was done of the last one.
    /// A reminder that names an instant goes along, and one put off for the last turn goes.
    #[test]
    fn a_completed_turn_takes_the_reminders_along() {
        let next = after(THEIRS, |edit, task| {
            edit.completes_turn = true;
            let week = chrono::Duration::days(7);
            task.scheduled_date = task.scheduled_date.map(|day| day + week);
            task.deadline_date = task.deadline_date.map(|day| day + week);
        });
        let last = component_ranges(THEIRS, "VTODO").remove(0);
        let expected = theirs(&[
            (&THEIRS[last], ""),
            (
                "DTSTART;TZID=Asia/Tokyo:20260803",
                "DTSTART;TZID=Asia/Tokyo:20260810",
            ),
            (
                "DUE;TZID=Asia/Tokyo:20260804",
                "DUE;TZID=Asia/Tokyo:20260811",
            ),
            ("PERCENT-COMPLETE:40\r\n", ""),
            (
                "TRIGGER;VALUE=DATE-TIME:20260803T060000Z",
                "TRIGGER;VALUE=DATE-TIME:20260810T060000Z",
            ),
            (&alarm("later"), ""),
        ]);
        assert_says(next, &expected);
    }

    #[test]
    fn done_for_good_it_keeps_its_reminders() {
        let once = theirs(&[("RRULE:FREQ=WEEKLY;WKST=SU\r\n", "")]);
        let at = Utc.with_ymd_and_hms(2026, 8, 3, 12, 0, 0).unwrap();
        let done = after(&once, |_, task| {
            task.status = TaskStatus::Completed;
            task.completed_at = Some(at);
        });
        let done = done.unwrap();
        for line in [
            "STATUS:COMPLETED\r\n",
            "COMPLETED:20260803T120000Z\r\n",
            "PERCENT-COMPLETE:100\r\n",
        ] {
            assert!(done.contains(line), "{line} in {done}");
        }
        for uid in ["start", "end", "at", "later"] {
            assert!(done.contains(&alarm(uid)), "{uid} in {done}");
        }
        let again = after(&done, |_, task| {
            task.status = TaskStatus::Open;
            task.completed_at = None;
        });
        let again = again.unwrap();
        assert!(!again.contains("PERCENT-COMPLETE"), "{again}");
        assert!(!again.contains("COMPLETED:2026"), "{again}");
    }

    /// A reminder that counts from the start has none to count from without it.
    #[test]
    fn a_reminder_goes_with_the_day_it_counts_from() {
        let unplanned = after(THEIRS, |_, task| {
            (task.scheduled_date, task.scheduled_time) = (None, None);
        });
        let unplanned = unplanned.unwrap();
        assert!(!unplanned.contains(&alarm("start")), "{unplanned}");
        assert!(unplanned.contains(&alarm("end")) && unplanned.contains(&alarm("at")));
        let open_end = after(THEIRS, |_, task| {
            (task.deadline_date, task.deadline_time) = (None, None);
        });
        let open_end = open_end.unwrap();
        assert!(!open_end.contains(&alarm("end")), "{open_end}");
        assert!(open_end.contains(&alarm("start")), "{open_end}");
        // One that counted from nothing before is not this save's to judge.
        let strange = theirs(&[("DUE;TZID=Asia/Tokyo:20260804T180000\r\n", "")]);
        let renamed = after(&strange, |_, task| task.title = "Water".into()).unwrap();
        assert!(renamed.contains(&alarm("end")), "{renamed}");
    }

    /// What names days of the old rule goes with it. Another end leaves the days.
    #[test]
    fn what_the_rule_leaves_out_stays_with_the_rule() {
        let named = ["EXDATE;", "RECURRENCE-ID;"];
        let ends = after(THEIRS, |_, task| {
            let rule = task.recurrence.as_mut().unwrap();
            rule.end = Some(cal_core::RecurrenceEnd::After { occurrences: 3 });
        });
        let ends = ends.unwrap();
        assert!(ends.contains("RRULE:FREQ=WEEKLY;COUNT=3"), "{ends}");
        assert!(named.iter().all(|name| ends.contains(name)), "{ends}");
        let once = after(THEIRS, |_, task| task.recurrence = None).unwrap();
        assert!(!once.contains("RRULE"), "{once}");
        assert!(!named.iter().any(|name| once.contains(name)), "{once}");
        let moved = after(THEIRS, |_, task| {
            let later = NaiveTime::from_hms_opt(23, 30, 0);
            task.scheduled_time = later.filter(|it| it.hour() == 23);
        });
        let moved = moved.unwrap();
        assert!(moved.contains("RRULE:FREQ=WEEKLY;WKST=SU"), "{moved}");
        assert!(!named.iter().any(|name| moved.contains(name)), "{moved}");
    }

    /// Planned for another day for now, or for the first time, it is still on its turn.
    #[test]
    fn a_turn_put_off_keeps_what_the_rule_leaves_out() {
        let day = |day| NaiveDate::from_ymd_opt(2026, 8, day);
        let keeps = |body: Option<String>| {
            let body = body.unwrap();
            ["EXDATE;", "RECURRENCE-ID;"]
                .iter()
                .all(|name| body.contains(name))
        };
        let put_off = |from: Option<NaiveDate>| {
            after(THEIRS, |_, task| {
                task.scheduled_date = day(5);
                task.moved_from.scheduled = from.map(|from| cal_core::MovedDay {
                    from: Some(from),
                    to: day(5),
                    due: None,
                });
            })
        };
        assert!(keeps(put_off(read(THEIRS).scheduled_date)));
        assert!(!keeps(put_off(None)));
        let due_only = theirs(&[("DTSTART;TZID=Asia/Tokyo:20260803T180000\r\n", "")]);
        let planned = after(&due_only, |_, task| task.scheduled_date = day(4));
        assert!(keeps(planned));
    }

    /// By a rule that comes once a day at most, midnight is no time: one that is set as the
    /// turn is completed moves no reminder of it.
    #[test]
    fn a_time_set_with_the_turn_moves_no_reminder() {
        let midnight = theirs(&[
            (
                "DTSTART;TZID=Asia/Tokyo:20260803T180000",
                "DTSTART:20260803T000000",
            ),
            ("DUE;TZID=Asia/Tokyo:20260804T180000\r\n", ""),
        ]);
        let done = after(&midnight, |edit, task| {
            edit.completes_turn = true;
            assert_eq!(task.scheduled_time, None);
            task.scheduled_date = NaiveDate::from_ymd_opt(2026, 8, 10);
            task.scheduled_time = NaiveTime::from_hms_opt(9, 0, 0);
        });
        let done = done.unwrap();
        let rings = "TRIGGER;VALUE=DATE-TIME:20260810T060000Z\r\n";
        assert!(done.contains(rings), "{done}");
    }

    /// Or the hours its rule names would be read on another clock.
    #[test]
    fn a_start_in_utc_stays_in_utc() {
        let utc = theirs(&[(
            "DTSTART;TZID=Asia/Tokyo:20260803T180000",
            "DTSTART:20260803T090000Z",
        )]);
        let later = after(&utc, |_, task| {
            let at = Utc.with_ymd_and_hms(2026, 8, 5, 10, 0, 0).unwrap();
            let at = at.with_timezone(&Local).naive_local();
            task.scheduled_date = Some(at.date());
            task.scheduled_time = Some(at.time());
        });
        let later = later.unwrap();
        assert!(later.contains("DTSTART:20260805T100000Z\r\n"), "{later}");
    }

    /// A rule Aperio cannot read is not taken away by a save that says nothing of it.
    #[test]
    fn a_rule_nobody_reads_stays() {
        let hourly = theirs(&[("FREQ=WEEKLY;WKST=SU", "FREQ=HOURLY;INTERVAL=6")]);
        assert_eq!(read(&hourly).recurrence, None);
        let done = after(&hourly, |_, task| task.status = TaskStatus::Completed).unwrap();
        assert!(done.contains("RRULE:FREQ=HOURLY;INTERVAL=6\r\n"), "{done}");
        assert!(done.contains("EXDATE;"), "{done}");
        let daily = after(&hourly, |_, task| {
            task.recurrence = rrule_to_task_recurrence("FREQ=DAILY");
        });
        let daily = daily.unwrap();
        assert!(daily.contains("RRULE:FREQ=DAILY\r\n"), "{daily}");
        assert!(
            !daily.contains("HOURLY") && !daily.contains("EXDATE"),
            "{daily}"
        );
    }

    #[test]
    fn a_length_goes_with_the_start() {
        let long = theirs(&[("DUE;TZID=Asia/Tokyo:20260804T180000", "DURATION:P2D")]);
        let renamed = after(&long, |_, task| task.title = "Water".into()).unwrap();
        assert!(renamed.contains("DURATION:P2D"), "{renamed}");
        assert!(renamed.contains(&alarm("end")), "{renamed}");
        let unplanned = after(&long, |_, task| {
            (task.scheduled_date, task.scheduled_time) = (None, None);
        });
        let unplanned = unplanned.unwrap();
        assert!(!unplanned.contains("DURATION"), "{unplanned}");
        assert!(!unplanned.contains(&alarm("end")), "{unplanned}");
        // Past midnight Aperio shows no end, and the turn has its length all the same.
        let evening = theirs(&[
            (
                "DTSTART;TZID=Asia/Tokyo:20260803T180000",
                "DTSTART:20260803T200000",
            ),
            ("DUE;TZID=Asia/Tokyo:20260804T180000", "DURATION:PT1H"),
        ]);
        let late = after(&evening, |edit, task| {
            edit.completes_turn = true;
            assert!(task.scheduled_end_time.take().is_some());
            task.scheduled_time = NaiveTime::from_hms_opt(23, 30, 0);
        });
        let late = late.unwrap();
        assert!(late.contains("DURATION:PT1H"), "{late}");
        assert!(late.contains(&alarm("end")), "{late}");
        let due = after(&long, |_, task| {
            task.deadline_date = NaiveDate::from_ymd_opt(2026, 8, 9);
        });
        let due = due.unwrap();
        assert!(due.contains("DUE;VALUE=DATE:20260809"), "{due}");
        assert!(!due.contains("DURATION"), "{due}");
    }

    #[test]
    fn only_the_parent_is_taken_away() {
        let child = theirs(&[(
            "RELATED-TO;RELTYPE=CHILD:c@x\r\n",
            "RELATED-TO;RELTYPE=CHILD:c@x\r\nRELATED-TO:p@x\r\n",
        )]);
        assert_eq!(read(&child).parent_id.as_deref(), Some("p@x"));
        let freed = after(&child, |_, task| task.parent_id = None).unwrap();
        assert!(!freed.contains("RELATED-TO:p@x"), "{freed}");
        assert!(freed.contains("RELTYPE=CHILD:c@x"), "{freed}");
        let unknown = after(&child, |edit, task| {
            edit.keeps_parent = true;
            task.parent_id = None;
        });
        assert_eq!(unknown, None);
        let other = after(&child, |_, task| task.parent_id = Some("/p.ics|q@x".into()));
        assert!(other.unwrap().contains("RELATED-TO:q@x\r\n"));
    }
}
