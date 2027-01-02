//! The next turn of a task whose rule Aperio cannot read: one that comes again within the
//! day, as Nextcloud and Tasks.org write for a medicine every four hours.
//!
//! No CalDAV server moves a task on. Whoever completes a turn does, and without this the
//! task would be done for good.

use cal_core::{MovedFrom, Task, TaskStatus, UnreadRepeat, WallPolicy, Zone};
use chrono::{DateTime, Local, NaiveDate, NaiveDateTime, NaiveTime, TimeDelta, TimeZone, Utc};
use rrule::{RRule, RRuleSet, Tz, Unvalidated};

/// What comes after a turn.
#[derive(Debug, PartialEq)]
pub(crate) enum Next {
    Turn(Box<Task>),
    /// It was the last.
    None,
    /// The rule names nothing that can be worked out.
    Unknown,
}

/// What comes after the turn `done` stands on, by the rule `rrule`. That runs on the clock
/// of `zone`, and on the device's where the server names none. Of several turns that were
/// missed it is the last, as with the rules Aperio reads.
pub(crate) fn next_turn(done: &Task, rrule: &str, zone: Option<Zone>) -> Next {
    let (planned, due) = (planned(done), due(done));
    let on_time = |at: &Option<(_, Option<_>)>| at.is_some_and(|(_, time)| time.is_some());
    // A day without a time was put before a deadline that has one by whoever planned it: the
    // turn is the deadline's.
    let of_turn = [planned, due].into_iter().find(on_time).flatten();
    let Some((day, time)) = of_turn.or(planned).or(due) else {
        return Next::Unknown;
    };
    let here = day.and_time(time.unwrap_or_default());
    let at = done.completed_at.unwrap_or_else(Utc::now);
    let walls = wall_of(here, zone).zip(wall_of(at.with_timezone(&Local).naive_local(), zone));
    let Some(((own, now), rule)) = walls.zip(Rule::of(rrule)) else {
        return Next::Unknown;
    };
    // One without a time is on a day, however often the rule comes on it.
    let on = |wall: NaiveDateTime| match time {
        Some(_) => wall,
        None => wall.date().and_time(NaiveTime::MIN),
    };
    let Some(turns) = rule.turns(own, zone) else {
        return Next::Unknown;
    };
    let mut passed = 0;
    let mut next = None;
    for turn in turns {
        let turn = on(turn);
        if turn <= next.unwrap_or(on(own)) {
            continue;
        }
        if next.is_some() && turn > now {
            break;
        }
        next = Some(turn);
        passed += 1;
    }
    let Some(next) = next else {
        return Next::None;
    };
    match local_of(next, zone).and_then(|next| moved(done, here, next)) {
        Some(task) => Next::Turn(Box::new(Task {
            unread_repeat: Some(UnreadRepeat::Rule {
                rrule: rule.after(passed),
            }),
            ..task
        })),
        None => Next::Unknown,
    }
}

/// The day `task` is planned for, and its time.
fn planned(task: &Task) -> Option<(NaiveDate, Option<NaiveTime>)> {
    task.scheduled_date.map(|day| (day, task.scheduled_time))
}

/// The day `task` is due on, and its time.
fn due(task: &Task) -> Option<(NaiveDate, Option<NaiveTime>)> {
    task.deadline_date.map(|day| (day, task.deadline_time))
}

/// `done` open again, moved from `here` to `next`. A day without a time moves by the days
/// between the two, and an end that would be past midnight is none of its day.
fn moved(done: &Task, here: NaiveDateTime, next: NaiveDateTime) -> Option<Task> {
    let (by, days) = (next - here, next.date() - here.date());
    let on = |day: Option<NaiveDate>, time: Option<NaiveTime>| -> Option<_> {
        let Some(day) = day else {
            return Some((None, None));
        };
        Some(match time {
            Some(time) => {
                let at = day.and_time(time).checked_add_signed(by)?;
                (Some(at.date()), Some(at.time()))
            }
            None => (Some(day.checked_add_signed(days)?), None),
        })
    };
    let (scheduled_date, scheduled_time) = on(done.scheduled_date, done.scheduled_time)?;
    let (deadline_date, deadline_time) = on(done.deadline_date, done.deadline_time)?;
    let length = done.scheduled_time.zip(done.scheduled_end_time);
    let length = length.map(|(start, end)| end - start);
    let end = scheduled_time.zip(length);
    let end = end.map(|(start, length)| start.overflowing_add_signed(length));
    Some(Task {
        status: TaskStatus::Open,
        completed_at: None,
        scheduled_date,
        scheduled_time,
        scheduled_end_time: end.and_then(|(end, past)| (past == 0).then_some(end)),
        deadline_date,
        deadline_time,
        moved_from: MovedFrom::default(),
        ..done.clone()
    })
}

/// What the clock of `zone` shows when this device's shows `here`.
fn wall_of(here: NaiveDateTime, zone: Option<Zone>) -> Option<NaiveDateTime> {
    let Some(zone) = zone else {
        return Some(here);
    };
    let at = WallPolicy::Rfc5545.resolve(&Local, here)?;
    Some(zone.wall(at))
}

/// What this device's clock shows when that of `zone` shows `wall`.
fn local_of(wall: NaiveDateTime, zone: Option<Zone>) -> Option<NaiveDateTime> {
    let Some(zone) = zone else {
        return Some(wall);
    };
    let at = zone.to_utc(wall, WallPolicy::Rfc5545)?;
    Some(at.with_timezone(&Local).naive_local())
}

/// The text of a rule, its end taken out: the days it names are counted from where the task
/// stands.
struct Rule<'a> {
    text: &'a str,
    endless: RRule<Unvalidated>,
    /// How many turns are left, the one the task stands on among them.
    count: Option<u32>,
    until: Option<Until>,
}

enum Until {
    Day(NaiveDate),
    Wall(NaiveDateTime),
    At(DateTime<Utc>),
}

impl<'a> Rule<'a> {
    fn of(text: &'a str) -> Option<Self> {
        let (mut count, mut until) = (None, None);
        let mut endless = Vec::new();
        for part in text.split(';') {
            match named(part) {
                Some(("COUNT", left)) => count = Some(left.parse().ok()?),
                Some(("UNTIL", end)) => until = Some(Until::of(end)?),
                _ => endless.push(part),
            }
        }
        Some(Self {
            text,
            endless: endless.join(";").parse().ok()?,
            count,
            until,
        })
    }

    /// Its turns from `own` on, on the clock of `zone`. `None` where it is no rule.
    fn turns(
        &self,
        own: NaiveDateTime,
        zone: Option<Zone>,
    ) -> Option<impl Iterator<Item = NaiveDateTime> + '_> {
        let start = Tz::UTC.from_utc_datetime(&own);
        let rule = self.endless.clone().validate(start).ok()?;
        let turns = RRuleSet::new(start).rrule(rule).limit().into_iter();
        let turns = turns.map(|at| at.naive_utc()).filter(move |at| *at > own);
        let left = self.count.map_or(usize::MAX, |count| {
            usize::try_from(count.saturating_sub(1)).unwrap_or(usize::MAX)
        });
        let ends = move |at: &NaiveDateTime| match &self.until {
            None => false,
            Some(Until::Day(day)) => at.date() > *day,
            Some(Until::Wall(wall)) => at > wall,
            Some(Until::At(end)) => match zone {
                Some(zone) => zone
                    .to_utc(*at, WallPolicy::Rfc5545)
                    .is_none_or(|at| at > *end),
                None => *at > end.with_timezone(&Local).naive_local(),
            },
        };
        Some(turns.take_while(move |at| !ends(at)).take(left))
    }

    /// Its text so many turns later.
    fn after(&self, passed: u32) -> String {
        let Some(count) = self.count else {
            return self.text.to_owned();
        };
        let parts = self.text.split(';').map(|part| match named(part) {
            Some(("COUNT", _)) => format!("COUNT={}", count.saturating_sub(passed)),
            _ => part.to_owned(),
        });
        parts.collect::<Vec<_>>().join(";")
    }
}

/// A part of a rule that says where it ends, by its name.
fn named(part: &str) -> Option<(&'static str, &str)> {
    let (name, value) = part.split_once('=')?;
    let name = name.trim();
    let names = ["COUNT", "UNTIL"].into_iter();
    let mut names = names.filter(|it| it.eq_ignore_ascii_case(name));
    Some((names.next()?, value.trim()))
}

impl Until {
    fn of(end: &str) -> Option<Self> {
        if let Ok(day) = NaiveDate::parse_from_str(end, "%Y%m%d") {
            return Some(Self::Day(day));
        }
        if let Ok(at) = NaiveDateTime::parse_from_str(end, "%Y%m%dT%H%M%SZ") {
            return Some(Self::At(at.and_utc()));
        }
        let wall = NaiveDateTime::parse_from_str(end, "%Y%m%dT%H%M%S");
        wall.ok().map(Self::Wall)
    }
}

/// How far the turn of a task moved on, from the day and time of `was` to that of `now`. By
/// times where it has one, as [`next_turn`] does.
pub(crate) fn moved_by(was: &Task, now: &Task) -> Option<TimeDelta> {
    type At = Option<(NaiveDate, Option<NaiveTime>)>;
    let on_time = |was: At, now: At| {
        let ((was, from), (now, to)) = (was?, now?);
        Some(now.and_time(to?) - was.and_time(from?))
    };
    let on_days = |was: At, now: At| Some(now?.0 - was?.0);
    let (from, to) = ((planned(was), due(was)), (planned(now), due(now)));
    on_time(from.0, to.0)
        .or_else(|| on_time(from.1, to.1))
        .or_else(|| on_days(from.0, to.0))
        .or_else(|| on_days(from.1, to.1))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tasks::parse_task_entries;
    use crate::xml::ResponseEntry;

    /// A task of 3 August, 08:00 to 08:30, completed the same day at `done`.
    fn done(day: &str, done: &str) -> Task {
        let at = |text: &str| -> NaiveDateTime { text.parse().unwrap() };
        let body = format!(
            "BEGIN:VCALENDAR\r\nBEGIN:VTODO\r\nUID:pill\r\nSUMMARY:Pill\r\n{day}\r\n\
             END:VTODO\r\nEND:VCALENDAR\r\n"
        );
        let entry = ResponseEntry {
            href: "/t/pill.ics".into(),
            calendar_data: Some(body),
            ..ResponseEntry::default()
        };
        let [task] = &parse_task_entries(&[entry], "https://dav.example/t/")[..] else {
            panic!("one task");
        };
        let completed = Local.from_local_datetime(&at(&format!("2026-08-{done}")));
        Task {
            status: TaskStatus::Completed,
            completed_at: completed.earliest().map(|at| at.to_utc()),
            ..task.clone()
        }
    }

    fn timed(at: &str) -> Task {
        done("DTSTART:20260803T080000\r\nDURATION:PT30M", at)
    }

    /// Where `task` stands next, and the rule it goes by then.
    fn next(task: &Task, rule: &str) -> Option<(String, String)> {
        match next_turn(task, rule, None) {
            Next::Turn(task) => {
                assert_eq!((task.status, task.completed_at), (TaskStatus::Open, None));
                let day = task.scheduled_date.or(task.deadline_date).unwrap();
                let time = task.scheduled_time.or(task.deadline_time);
                let time = time.map_or("-".into(), |it| it.format("%H:%M").to_string());
                let Some(UnreadRepeat::Rule { rrule }) = task.unread_repeat else {
                    panic!("it goes on");
                };
                Some((format!("{} {time}", day.format("%d")), rrule))
            }
            Next::None => None,
            Next::Unknown => panic!("{rule} says nothing"),
        }
    }

    #[test]
    fn a_turn_within_the_day_is_followed_by_the_next() {
        let hours = "FREQ=HOURLY;INTERVAL=4";
        for (at, rule, expected) in [
            ("03T08:10:00", hours, "03 12:00"),
            // Ahead of its time, and on the next.
            ("03T07:00:00", hours, "03 12:00"),
            ("03T12:00:00", hours, "03 12:00"),
            // The last of those missed is still owed.
            ("04T09:00:00", hours, "04 08:00"),
            ("03T08:10:00", "FREQ=HOURLY;BYHOUR=8,20", "03 20:00"),
            ("03T20:10:00", "FREQ=HOURLY;BYHOUR=7", "04 07:00"),
            ("03T08:01:00", "FREQ=MINUTELY;INTERVAL=90", "03 09:30"),
        ] {
            let next = next(&timed(at), rule);
            assert_eq!(next, Some((expected.into(), rule.into())), "{at} {rule}");
        }
    }

    #[test]
    fn the_turns_left_are_counted_down_to_the_last() {
        let pill = timed("03T08:10:00");
        for (rule, expected) in [
            ("FREQ=HOURLY;COUNT=3", Some("FREQ=HOURLY;COUNT=2")),
            ("FREQ=HOURLY;COUNT=1", None),
            (
                "FREQ=HOURLY;UNTIL=20260803",
                Some("FREQ=HOURLY;UNTIL=20260803"),
            ),
            ("FREQ=HOURLY;INTERVAL=20;UNTIL=20260803", None),
            ("FREQ=HOURLY;UNTIL=20260803T083000", None),
            ("FREQ=HOURLY;UNTIL=20260801T000000Z", None),
        ] {
            let rule_left = next(&pill, rule).map(|(_, rule)| rule);
            assert_eq!(rule_left.as_deref(), expected, "{rule}");
        }
        let missed = next(&timed("03T11:10:00"), "COUNT=9;FREQ=HOURLY").unwrap();
        assert_eq!(missed, ("03 11:00".into(), "COUNT=6;FREQ=HOURLY".into()));
    }

    /// A deadline stays as far from its start, and an end as far as its day goes.
    #[test]
    fn what_belongs_to_a_turn_moves_along() {
        let moved = |day: &str, rule: &str| match next_turn(&done(day, "03T08:10:00"), rule, None) {
            Next::Turn(task) => *task,
            other => panic!("{other:?}"),
        };
        let time = |text: &str| text.parse::<NaiveTime>().ok();
        let day = |day| NaiveDate::from_ymd_opt(2026, 8, day);
        let pill = moved("DTSTART:20260803T080000\r\nDURATION:PT30M", "FREQ=HOURLY");
        assert_eq!(pill.scheduled_end_time, time("09:30:00"));
        let late = "FREQ=HOURLY;INTERVAL=15;BYMINUTE=45";
        let pill = moved("DTSTART:20260803T084500\r\nDURATION:PT30M", late);
        assert_eq!(pill.scheduled_time, time("23:45:00"));
        assert_eq!(pill.scheduled_end_time, None);
        let pill = moved(
            "DTSTART:20260803T080000\r\nDUE:20260803T100000",
            "FREQ=HOURLY;INTERVAL=15",
        );
        assert_eq!(
            (pill.deadline_date, pill.deadline_time),
            (day(4), time("01:00:00"))
        );
        let pill = moved(
            "DTSTART:20260803T080000\r\nDUE;VALUE=DATE:20260805",
            "FREQ=HOURLY;INTERVAL=36",
        );
        assert_eq!((pill.scheduled_date, pill.deadline_date), (day(4), day(6)));
        // Put on a day by its deadline, it is the deadline that has the time.
        let pill = moved(
            "DTSTART;VALUE=DATE:20260803\r\nDUE:20260803T080000",
            "FREQ=HOURLY;INTERVAL=4",
        );
        assert_eq!((pill.scheduled_date, pill.scheduled_time), (day(3), None));
        assert_eq!(
            (pill.deadline_date, pill.deadline_time),
            (day(3), time("12:00:00"))
        );
        // One without a time is due on another day.
        let pill = moved("DUE;VALUE=DATE:20260803", "FREQ=HOURLY;INTERVAL=4");
        assert_eq!((pill.deadline_date, pill.deadline_time), (day(4), None));
    }

    /// "At seven" is seven on the clock of the zone the server names.
    #[test]
    fn a_rule_goes_by_the_clock_of_its_zone() {
        let tokyo = Zone::named("Asia/Tokyo").unwrap();
        let start: NaiveDateTime = "2026-08-03T07:00:00".parse().unwrap();
        let here = local_of(start, Some(tokyo)).unwrap();
        let pill = Task {
            scheduled_date: Some(here.date()),
            scheduled_time: Some(here.time()),
            scheduled_end_time: None,
            ..timed("03T08:10:00")
        };
        let Next::Turn(next) = next_turn(&pill, "FREQ=HOURLY;BYHOUR=7,19", Some(tokyo)) else {
            panic!("a turn");
        };
        let next = next
            .scheduled_date
            .unwrap()
            .and_time(next.scheduled_time.unwrap());
        assert_eq!(next - here, TimeDelta::hours(12));
    }

    #[test]
    fn what_is_no_rule_has_no_next_turn() {
        let pill = timed("03T08:10:00");
        for rule in ["", "FREQ=FORTNIGHTLY", "FREQ=HOURLY;COUNT=some"] {
            assert_eq!(next_turn(&pill, rule, None), Next::Unknown, "{rule}");
        }
        let undated = Task {
            scheduled_date: None,
            ..pill
        };
        assert_eq!(next_turn(&undated, "FREQ=HOURLY", None), Next::Unknown);
    }
}
