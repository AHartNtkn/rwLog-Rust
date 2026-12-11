//! Checked conflict explanations for a labeled finite source decision trail.

use crate::{
    failure_session::{Evidence, Pins},
    source_failures::SourceFailures,
};

pub enum Coordinate {
    Input,
    Output,
}

pub enum Action {
    PinInput(u32),
    PinOutput(u32),
    ReleaseInput,
    ReleaseOutput,
    Other,
}

/// Labels identify caller decisions. Levels are the one-based positions
/// assigned by the checked traversal.
pub struct Event {
    pub label: u32,
    pub action: Action,
}

pub struct Support {
    pub level: usize,
    pub label: u32,
    pub atom: u32,
}

struct Active {
    input: Option<Support>,
    output: Option<Support>,
}

enum Replay {
    Complete(Active),
    Invalid(u32),
    WorkLimit,
}

struct Traversal {
    replay: Replay,
    examined: usize,
}

pub struct Explanation {
    pub slot: usize,
    pub grade: usize,
    pub premises: Pins,
    pub input: Option<Support>,
    pub output: Option<Support>,
    /// The conflict already applies at this prefix.
    pub latest: usize,
    /// Resume before the last relevant decision. Zero denotes the root.
    pub target: usize,
}

pub enum Refusal {
    UnknownLemma,
    GradeBeyondLemma,
    WorkLimit,
    InvalidTrail { level: usize, label: u32 },
    MissingPremise(Coordinate),
    DifferentPremise(Coordinate),
}

pub enum Outcome {
    Conflict(Explanation),
    Refused(Refusal),
}

pub struct Report {
    pub outcome: Outcome,
    pub examined: usize,
    pub charged: usize,
}

fn support(event: &Event, atom: u32, level: usize) -> Support {
    Support {
        level,
        label: event.label,
        atom,
    }
}

fn visit(mut active: Active, event: &Event, level: usize) -> Option<Active> {
    match event.action {
        Action::PinInput(atom) => {
            if active.input.is_some() {
                return None;
            }
            active.input = Some(support(event, atom, level));
        }
        Action::PinOutput(atom) => {
            if active.output.is_some() {
                return None;
            }
            active.output = Some(support(event, atom, level));
        }
        Action::ReleaseInput => {
            if active.input.is_none() {
                return None;
            }
            active.input = None;
        }
        Action::ReleaseOutput => {
            if active.output.is_none() {
                return None;
            }
            active.output = None;
        }
        Action::Other => {}
    }
    Some(active)
}

fn replay(trail: &[Event], fuel: usize) -> Traversal {
    let mut active = Active {
        input: None,
        output: None,
    };
    let mut examined = 0;
    while examined < trail.len() {
        if examined == fuel {
            return Traversal {
                replay: Replay::WorkLimit,
                examined,
            };
        }
        let event = &trail[examined];
        examined += 1;
        match visit(active, event, examined) {
            Some(next) => active = next,
            None => {
                return Traversal {
                    replay: Replay::Invalid(event.label),
                    examined,
                }
            }
        }
    }
    Traversal {
        replay: Replay::Complete(active),
        examined,
    }
}

enum Premise {
    Satisfied(Option<Support>),
    Missing,
    Different,
}

fn resolve(key: Option<u32>, active: Option<Support>) -> Premise {
    let Some(atom) = key else {
        return Premise::Satisfied(None);
    };
    let Some(decision) = active else {
        return Premise::Missing;
    };
    if decision.atom == atom {
        Premise::Satisfied(Some(decision))
    } else {
        Premise::Different
    }
}

fn level(support: &Option<Support>) -> usize {
    match support {
        Some(decision) => decision.level,
        None => 0,
    }
}

fn jump_level(input: &Option<Support>, output: &Option<Support>) -> (usize, usize) {
    let left = level(input);
    let right = level(output);
    let latest = if left < right { right } else { left };
    let target = if latest == 0 { 0 } else { latest - 1 };
    (latest, target)
}

fn explain(entry: &Evidence, active: Active, slot: usize, grade: usize) -> Outcome {
    let [required_input, required_output] = entry.mask;
    let input = match resolve(required_input, active.input) {
        Premise::Satisfied(support) => support,
        Premise::Missing => return Outcome::Refused(Refusal::MissingPremise(Coordinate::Input)),
        Premise::Different => {
            return Outcome::Refused(Refusal::DifferentPremise(Coordinate::Input));
        }
    };
    let output = match resolve(required_output, active.output) {
        Premise::Satisfied(support) => support,
        Premise::Missing => return Outcome::Refused(Refusal::MissingPremise(Coordinate::Output)),
        Premise::Different => {
            return Outcome::Refused(Refusal::DifferentPremise(Coordinate::Output));
        }
    };
    let (latest, target) = jump_level(&input, &output);
    Outcome::Conflict(Explanation {
        slot,
        grade,
        premises: entry.mask,
        input,
        output,
        latest,
        target,
    })
}

fn immediate(reason: Refusal, charged: usize) -> Report {
    Report {
        outcome: Outcome::Refused(reason),
        examined: 0,
        charged,
    }
}

/// A successful result identifies a checked exclusion in this source. Its
/// skip decision applies to branches retaining the reported premises at
/// the requested grade. The session remains available for ordinary search.
/// Checking pays one unit for the lookup and one per visited trail event.
pub fn analyze(
    source: &SourceFailures,
    slot: usize,
    grade: usize,
    trail: &[Event],
    fuel: usize,
) -> Report {
    if fuel == 0 {
        return immediate(Refusal::WorkLimit, 0);
    }
    let Some(entry) = source.clause_at(slot) else {
        return immediate(Refusal::UnknownLemma, 1);
    };
    if grade > entry.grade {
        return immediate(Refusal::GradeBeyondLemma, 1);
    }
    let traversal = replay(trail, fuel - 1);
    let outcome = match traversal.replay {
        Replay::Complete(active) => explain(entry, active, slot, grade),
        Replay::Invalid(label) => Outcome::Refused(Refusal::InvalidTrail {
            level: traversal.examined,
            label,
        }),
        Replay::WorkLimit => Outcome::Refused(Refusal::WorkLimit),
    };
    Report {
        outcome,
        examined: traversal.examined,
        charged: 1 + traversal.examined,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        eval::{Answers, Expr, Unfolding},
        failure_store::Edit,
        search::{Search, SearchStep},
        source_failures::Outcome as CaptureOutcome,
        span::Span,
        store::{Node, Store},
    };

    fn learn(mask: Pins, joinable: bool) -> SourceFailures {
        let mut arena = Store::new();
        let input = arena.alloc(Node::Sym(0));
        let joint = arena.alloc(Node::Sym(1));
        let output = arena.alloc(Node::Sym(2));
        let bad = arena.alloc(Node::Sym(3));
        let c = arena.alloc(Node::Nil);
        let query = Expr::Seq(
            Box::new(Expr::Span(Span {
                l: input,
                r: joint,
                c,
            })),
            Box::new(Expr::Span(Span {
                l: if joinable { joint } else { bad },
                r: output,
                c,
            })),
        );
        let source = Search::new(Unfolding::new(arena, Vec::new()), query);
        let CaptureOutcome::Ready(session) = SourceFailures::start(source, 5, 2, 2).outcome else {
            panic!("the exact join table fits");
        };
        let (updated, session) = session.learn_at(0, mask, 2, 40);
        assert!(matches!(updated.status, Edit::Appended(0)));
        session
    }

    fn event(label: u32, action: Action) -> Event {
        Event { label, action }
    }

    #[test]
    fn explains_one_premise_and_skips_unrelated_later_decisions() {
        let source = learn([Some(9), None], true);
        let trail = [
            event(10, Action::Other),
            event(55, Action::PinInput(9)),
            event(42, Action::Other),
            event(41, Action::PinOutput(2)),
            event(40, Action::Other),
            event(39, Action::ReleaseOutput),
        ];
        let report = analyze(&source, 0, 2, &trail, 7);
        let Outcome::Conflict(conflict) = report.outcome else {
            panic!("the premise is present in the live decisions");
        };
        assert_eq!((report.examined, report.charged), (6, 7));
        assert_eq!(
            (
                conflict.slot,
                conflict.grade,
                conflict.latest,
                conflict.target
            ),
            (0, 2, 2, 1)
        );
        assert!(matches!(
            conflict.input,
            Some(Support {
                level: 2,
                label: 55,
                atom: 9
            })
        ));
        assert!(conflict.output.is_none());
        assert_eq!(conflict.premises, [Some(9), None]);
        assert!(matches!(
            source.into_search().advance(),
            SearchStep::Complete {
                answers: Answers::Cons(_, _),
                ..
            }
        ));
    }

    #[test]
    fn removed_unchecked_and_malformed_premises_refuse() {
        let source = learn([Some(9), None], true);
        let removed = [
            event(1, Action::PinInput(9)),
            event(2, Action::ReleaseInput),
        ];
        assert!(matches!(
            analyze(&source, 0, 2, &removed, 4).outcome,
            Outcome::Refused(Refusal::MissingPremise(Coordinate::Input))
        ));
        let different = [event(3, Action::PinInput(8))];
        assert!(matches!(
            analyze(&source, 0, 2, &different, 4).outcome,
            Outcome::Refused(Refusal::DifferentPremise(Coordinate::Input))
        ));
        let invalid = [
            event(8, Action::PinInput(9)),
            event(15, Action::PinInput(9)),
        ];
        assert!(matches!(
            analyze(&source, 0, 2, &invalid, 4).outcome,
            Outcome::Refused(Refusal::InvalidTrail {
                level: 2,
                label: 15
            })
        ));
        assert!(matches!(
            analyze(&source, 0, 2, &removed, 2).outcome,
            Outcome::Refused(Refusal::WorkLimit)
        ));
        assert!(matches!(
            analyze(&source, 1, 2, &removed, 4).outcome,
            Outcome::Refused(Refusal::UnknownLemma)
        ));
        assert!(matches!(
            analyze(&source, 0, 3, &removed, 4).outcome,
            Outcome::Refused(Refusal::GradeBeyondLemma)
        ));
    }

    #[test]
    fn two_premises_track_rebinding_and_empty_premises_report_root() {
        let source = learn([Some(9), Some(2)], true);
        let trail = [
            event(11, Action::PinInput(9)),
            event(12, Action::PinOutput(2)),
            event(13, Action::ReleaseInput),
            event(14, Action::PinInput(9)),
            event(15, Action::Other),
        ];
        let Outcome::Conflict(checked) = analyze(&source, 0, 2, &trail, 6).outcome else {
            panic!("both premises were reinstated");
        };
        assert!(matches!(
            checked.input,
            Some(Support {
                level: 4,
                label: 14,
                ..
            })
        ));
        assert!(matches!(
            checked.output,
            Some(Support {
                level: 2,
                label: 12,
                ..
            })
        ));
        assert_eq!((checked.latest, checked.target), (4, 3));

        let empty = learn([None, None], false);
        let Outcome::Conflict(root) = analyze(&empty, 0, 2, &trail, 6).outcome else {
            panic!("the checked conflict is independent of decisions");
        };
        assert_eq!((root.latest, root.target), (0, 0));
        assert!(root.input.is_none() && root.output.is_none());
    }
}
