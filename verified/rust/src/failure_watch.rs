//! Exact occurrence wakeups for learned source exclusions.

use crate::{
    failure_session::{Evidence, Pins},
    producer_streams::MAX_SLOTS,
    source_failures::SourceFailures,
};

pub enum Coordinate {
    Input,
    Output,
}

struct Occurrences {
    input: Vec<usize>,
    output: Vec<usize>,
}

/// An index borrows one immutable source session and its admitted exclusions.
/// Changing a lemma or the underlying cursor requires releasing this borrow.
pub struct Watches<'source> {
    source: &'source SourceFailures,
    atoms: Vec<Occurrences>,
}

pub enum Build<'source> {
    Ready {
        watches: Watches<'source>,
        charged: usize,
    },
    CapacityLimit,
    WorkLimit,
}

pub enum Wake {
    /// This admitted exclusion has become applicable to the narrowed demand.
    Conflict {
        slot: usize,
        narrowed: Pins,
    },
    /// Every newly enabled candidate in this occurrence bucket was checked.
    Quiet(Pins),
    WorkLimit,
    OutsideIndex,
    AlreadyPinned,
}

pub struct Observation {
    pub wake: Wake,
    pub examined: usize,
    pub charged: usize,
}

fn empty_atoms(width: usize) -> Vec<Occurrences> {
    let mut atoms = Vec::new();
    while atoms.len() < width {
        atoms.push(Occurrences {
            input: Vec::new(),
            output: Vec::new(),
        });
    }
    atoms
}

fn add_occurrence(
    mut atoms: Vec<Occurrences>,
    coordinate: Coordinate,
    key: Option<u32>,
    slot: usize,
) -> Vec<Occurrences> {
    if let Some(atom) = key {
        let index = atom as usize;
        if index < atoms.len() {
            match coordinate {
                Coordinate::Input => atoms[index].input.push(slot),
                Coordinate::Output => atoms[index].output.push(slot),
            }
        }
    }
    atoms
}

fn index_entries(mut atoms: Vec<Occurrences>, evidence: &[Evidence]) -> Vec<Occurrences> {
    let mut slot = 0;
    while slot < evidence.len() {
        let [input, output] = evidence[slot].mask;
        atoms = add_occurrence(atoms, Coordinate::Input, input, slot);
        atoms = add_occurrence(atoms, Coordinate::Output, output, slot);
        slot += 1;
    }
    atoms
}

fn premise_holds(pinned: Option<u32>, premise: Option<u32>) -> bool {
    match premise {
        None => true,
        Some(expected) => match pinned {
            Some(actual) => actual == expected,
            None => false,
        },
    }
}

fn fits(entry: &Evidence, narrowed: Pins, grade: usize) -> bool {
    let [input, output] = narrowed;
    let [need_input, need_output] = entry.mask;
    grade <= entry.grade && premise_holds(input, need_input) && premise_holds(output, need_output)
}

fn check_slots(
    evidence: &[Evidence],
    occurrences: &[usize],
    narrowed: Pins,
    grade: usize,
    fuel: usize,
) -> (Wake, usize) {
    let mut examined = 0;
    while examined < occurrences.len() {
        if examined == fuel {
            return (Wake::WorkLimit, examined);
        }
        let slot = occurrences[examined];
        examined += 1;
        if fits(&evidence[slot], narrowed, grade) {
            return (Wake::Conflict { slot, narrowed }, examined);
        }
    }
    (Wake::Quiet(narrowed), examined)
}

fn immediate(wake: Wake, charged: usize) -> Observation {
    Observation {
        wake,
        examined: 0,
        charged,
    }
}

impl<'source> Watches<'source> {
    /// Reserve one unit per atom bucket and three per admitted lemma.
    /// Lemmas with out-of-domain pins retain all their in-domain occurrences.
    pub fn build(source: &'source SourceFailures, atoms: usize, fuel: usize) -> Build<'source> {
        if atoms > MAX_SLOTS {
            return Build::CapacityLimit;
        }
        let entries = source.watch_evidence();
        if fuel < atoms || (fuel - atoms) / 3 < entries.len() {
            return Build::WorkLimit;
        }
        let buckets = index_entries(empty_atoms(atoms), entries);
        Build::Ready {
            watches: Self {
                source,
                atoms: buckets,
            },
            charged: atoms + 3 * entries.len(),
        }
    }

    /// Bind one free coordinate while keeping the other pin and grade fixed.
    /// Only exclusions with this newly satisfied premise can become enabled.
    /// A probe pays one metadata unit and one unit per visited occurrence.
    pub fn narrow(
        &self,
        previous: Pins,
        grade: usize,
        coordinate: Coordinate,
        atom: u32,
        fuel: usize,
    ) -> Observation {
        if fuel == 0 {
            return immediate(Wake::WorkLimit, 0);
        }
        let index = atom as usize;
        if index >= self.atoms.len() {
            return immediate(Wake::OutsideIndex, 1);
        }
        let [input, output] = previous;
        let narrowed;
        let occurrences;
        match coordinate {
            Coordinate::Input => {
                if input.is_some() {
                    return immediate(Wake::AlreadyPinned, 1);
                }
                narrowed = [Some(atom), output];
                occurrences = &self.atoms[index].input;
            }
            Coordinate::Output => {
                if output.is_some() {
                    return immediate(Wake::AlreadyPinned, 1);
                }
                narrowed = [input, Some(atom)];
                occurrences = &self.atoms[index].output;
            }
        }
        let (wake, examined) = check_slots(
            self.source.watch_evidence(),
            occurrences,
            narrowed,
            grade,
            fuel - 1,
        );
        Observation {
            wake,
            examined,
            charged: 1 + examined,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        eval::{Answers, Expr, Unfolding},
        failure_store::Edit,
        search::{Search, SearchStep},
        source_failures::Outcome,
        span::Span,
        store::{Node, Store},
    };

    fn session() -> SourceFailures {
        let mut arena = Store::new();
        let l = arena.alloc(Node::Sym(0));
        let middle = arena.alloc(Node::Sym(1));
        let r = arena.alloc(Node::Sym(2));
        let c = arena.alloc(Node::Nil);
        let source = Expr::Seq(
            Box::new(Expr::Span(Span { l, r: middle, c })),
            Box::new(Expr::Span(Span { l: middle, r, c })),
        );
        let cursor = Search::new(Unfolding::new(arena, Vec::new()), source);
        match SourceFailures::start(cursor, 5, 2, 30).outcome {
            Outcome::Ready(session) => session,
            _ => panic!("the complete atomic join must fit"),
        }
    }

    fn learn(s: SourceFailures, at: usize, mask: Pins) -> SourceFailures {
        let (report, next) = s.learn_at(at, mask, 2, 40);
        assert!(matches!(
            report.status,
            Edit::Appended(_) | Edit::Replaced(_)
        ));
        next
    }

    #[test]
    fn narrowed_demand_visits_only_its_exact_premise_occurrences() {
        let mut source = session();
        for index in 0..20 {
            source = learn(source, index, [Some(100 + index as u32), None]);
        }
        // The first candidate needs another premise, even outside the
        // watch domain. Its output occurrence must still be indexed.
        source = learn(source, 20, [Some(90), Some(7)]);
        source = learn(source, 21, [None, Some(7)]);
        assert!(matches!(Watches::build(&source, 8, 73), Build::WorkLimit));
        let Build::Ready { watches, charged } = Watches::build(&source, 8, 74) else {
            panic!("the exact setup allowance should fit");
        };
        assert_eq!(charged, 74);

        let previous = [None, None];
        let paused = watches.narrow(previous, 2, Coordinate::Output, 7, 2);
        assert!(matches!(paused.wake, Wake::WorkLimit));
        assert_eq!((paused.examined, paused.charged), (1, 2));

        let hit = watches.narrow(previous, 2, Coordinate::Output, 7, 3);
        assert!(matches!(
            hit.wake,
            Wake::Conflict {
                slot: 21,
                narrowed: [None, Some(7)],
            },
        ));
        assert_eq!((hit.examined, hit.charged), (2, 3));

        let early = watches.narrow([Some(90), None], 2, Coordinate::Output, 7, 2);
        assert!(matches!(early.wake, Wake::Conflict { slot: 20, .. }));
        assert_eq!(early.examined, 1);

        let quiet = watches.narrow(previous, 3, Coordinate::Output, 7, 3);
        assert!(matches!(quiet.wake, Wake::Quiet([None, Some(7)])));
        assert_eq!(quiet.examined, 2);

        let empty = watches.narrow(previous, 2, Coordinate::Input, 7, 1);
        assert!(matches!(empty.wake, Wake::Quiet([Some(7), None])));
        assert_eq!((empty.examined, empty.charged), (0, 1));
        assert!(matches!(
            watches.narrow(previous, 2, Coordinate::Input, 90, 5).wake,
            Wake::OutsideIndex
        ));
        assert!(matches!(
            watches
                .narrow([None, Some(2)], 2, Coordinate::Output, 7, 5)
                .wake,
            Wake::AlreadyPinned
        ));
    }

    #[test]
    fn rebuilding_after_replacement_uses_the_current_exclusions() {
        let source = learn(session(), 0, [None, Some(7)]);
        let Build::Ready { watches, .. } = Watches::build(&source, 9, 12) else {
            panic!("one certified exclusion fits");
        };
        assert!(matches!(
            watches
                .narrow([None, None], 2, Coordinate::Output, 7, 2)
                .wake,
            Wake::Conflict { slot: 0, .. }
        ));
        let source = learn(source, 0, [None, Some(8)]);
        let Build::Ready { watches, .. } = Watches::build(&source, 9, 12) else {
            panic!("a replacement keeps the same capacity");
        };
        assert!(matches!(
            watches
                .narrow([None, None], 2, Coordinate::Output, 7, 2)
                .wake,
            Wake::Quiet([None, Some(7)])
        ));
        assert!(matches!(
            watches
                .narrow([None, None], 2, Coordinate::Output, 8, 2)
                .wake,
            Wake::Conflict { slot: 0, .. }
        ));
        assert!(matches!(
            source.into_search().advance(),
            SearchStep::Complete {
                answers: Answers::Cons(_, _),
                ..
            }
        ));
    }
}
