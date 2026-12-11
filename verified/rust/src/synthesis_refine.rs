//! Check only added source examples for a sealed accepted batch witness.

use crate::{
    synthesis_batch::{self, Event, Example, Limits, Pending, Plan},
    synthesis_checkpoint::{self, Chunk, Released},
    synthesis_witness::Witness,
};

pub struct Snapshot {
    released: Released,
}

pub struct State {
    batch: synthesis_batch::State,
    earlier: Vec<Example>,
    last: Chunk,
    witness: Witness,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum BeginError {
    Capacity,
    InvalidRow,
    NotAccepted,
}

pub struct Refusal {
    pub snapshot: Snapshot,
    pub additional: Vec<Example>,
    pub error: BeginError,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Outcome {
    Accepted,
    Refuted(usize),
}

pub struct Completed {
    pub previous: Snapshot,
    pub additional: Vec<Example>,
    pub witness: Witness,
    pub outcome: Outcome,
}

pub enum Progress {
    Pending(State, Pending),
    InvalidContinuation(State),
    Complete(Completed),
}

const MAX_EXAMPLES: usize = isize::MAX as usize / 128;

/// Seal the evaluator, packed index and final drained chunk to the same
/// completed batch snapshot.
pub fn seal(
    checkpoints: synthesis_checkpoint::State,
) -> Result<Snapshot, synthesis_checkpoint::State> {
    match synthesis_checkpoint::finish(checkpoints) {
        Ok(released) => Ok(Snapshot { released }),
        Err(state) => Err(state),
    }
}

pub fn examples(snapshot: &Snapshot) -> &[Example] {
    &snapshot.released.plan.examples
}

pub fn chunk(snapshot: &Snapshot) -> &Chunk {
    &snapshot.released.last
}

pub fn release(snapshot: Snapshot) -> Released {
    snapshot.released
}

pub fn ticks(state: &State) -> u64 {
    synthesis_batch::ticks(&state.batch)
}

fn copy_witness(witness: &Witness) -> Witness {
    Witness {
        program: witness.program,
        root: witness.root,
        ordinal: witness.ordinal,
        next: witness.next,
        visited: witness.visited,
    }
}

/// Select an accepted row of the sealed chunk and check only the added
/// examples. The accepted program handle and original ordinal are reused.
pub fn begin(
    snapshot: Snapshot,
    row: usize,
    additional: Vec<Example>,
    capacity: usize,
) -> Result<State, Refusal> {
    let earlier = snapshot.released.plan.examples.len();
    if capacity > MAX_EXAMPLES || earlier > capacity || additional.len() > capacity - earlier {
        return Err(Refusal {
            snapshot,
            additional,
            error: BeginError::Capacity,
        });
    }
    let events = synthesis_checkpoint::events(&snapshot.released.last);
    if row >= events.len() {
        return Err(Refusal {
            snapshot,
            additional,
            error: BeginError::InvalidRow,
        });
    }
    let Event::Accepted(accepted) = &events[row] else {
        return Err(Refusal {
            snapshot,
            additional,
            error: BeginError::NotAccepted,
        });
    };
    let witness = copy_witness(accepted);
    let retained = snapshot.released;
    let earlier = retained.plan.examples;
    let suffix = Plan {
        examples: additional,
        ..retained.plan
    };
    let batch = synthesis_batch::start_selected(retained.session, suffix, copy_witness(&witness));
    Ok(State {
        batch,
        earlier,
        last: retained.last,
        witness,
    })
}

fn complete(state: State, outcome: Outcome) -> Completed {
    let (session, suffix) = synthesis_batch::release(state.batch);
    let additional = suffix.examples;
    let plan = Plan {
        examples: state.earlier,
        ..suffix
    };
    Completed {
        previous: Snapshot {
            released: Released {
                last: state.last,
                session,
                plan,
            },
        },
        additional,
        witness: state.witness,
        outcome,
    }
}

/// One source phase. A pending point stays prepared, and a refusal reports
/// its position in the combined earlier and additional examples.
pub fn advance(mut state: State, limits: Limits) -> Progress {
    let (event, batch) = synthesis_batch::advance(state.batch, limits);
    state.batch = batch;
    match event {
        Event::Pending(reason) => Progress::Pending(state, reason),
        Event::Done => Progress::InvalidContinuation(state),
        Event::Accepted(_) => Progress::Complete(complete(state, Outcome::Accepted)),
        Event::Refuted(_, position) => {
            let absolute = state.earlier.len() + position;
            Progress::Complete(complete(state, Outcome::Refuted(absolute)))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        eval::{Expr, Unfolding},
        span::Span,
        store::{Node, Store, TermId},
        synthesis_checkpoint::Status,
        synthesis_index::{self, Atom, Node as Packed, ReadLimits},
        synthesis_point, synthesis_witness,
    };

    const SYNTAX: synthesis_witness::Symbols = synthesis_witness::Symbols {
        zero: 0,
        argument: 1,
        environment: 2,
        addition: 3,
        numeral_zero: 4,
        successor: 5,
    };
    const POINT: synthesis_point::Symbols = synthesis_point::Symbols {
        zero: SYNTAX.numeral_zero,
        successor: SYNTAX.successor,
        run: 6,
        example: 7,
        environment: 8,
    };
    const LIMITS: Limits = Limits {
        read: ReadLimits {
            depth: 8,
            visits: 16,
            tokens: 8,
        },
        syntax: 12,
        point: 24,
        depth: 1,
        scans: 8,
    };

    fn input(arena: &mut Store, program: TermId, argument: TermId) -> TermId {
        let environment = arena.alloc(Node::Sym(POINT.environment));
        let example = arena.alloc(Node::Sym(POINT.example));
        let example = arena.alloc(Node::App(example, argument));
        let example = arena.alloc(Node::App(example, environment));
        let run = arena.alloc(Node::Sym(POINT.run));
        let run = arena.alloc(Node::App(run, program));
        arena.alloc(Node::App(run, example))
    }

    fn initial() -> Snapshot {
        let grammar = [
            Packed::Atom(Atom::Zero),
            Packed::Atom(Atom::Argument),
            Packed::Sum(0, 1),
        ];
        let index = synthesis_index::compile(&grammar, 0, 8, 8).unwrap();
        let mut arena = Store::new();
        let zero = arena.alloc(Node::Sym(SYNTAX.zero));
        let arg = arena.alloc(Node::Sym(SYNTAX.argument));
        let z = arena.alloc(Node::Sym(SYNTAX.numeral_zero));
        let variable = arena.root();
        let c = arena.alloc(Node::Nil);
        let zero = Expr::Span(Span {
            l: input(&mut arena, zero, variable),
            r: z,
            c,
        });
        let arg = Expr::Span(Span {
            l: input(&mut arena, arg, variable),
            r: variable,
            c,
        });
        let source = Expr::Or(Box::new(zero), Box::new(arg));
        let session = Unfolding::new(arena, vec![source]);
        let started = synthesis_batch::start(
            session,
            Plan {
                index,
                root: 2,
                examples: vec![Example {
                    argument: 0,
                    environment: vec![],
                    expected: 0,
                }],
                evaluator: 0,
                syntax_symbols: SYNTAX,
                point_symbols: POINT,
            },
            2,
        );
        let synthesis_batch::Start::Ready(batch) = started else {
            panic!("batch refused initial evidence");
        };
        let Ok(mut checkpoints) = synthesis_checkpoint::start(batch, 2) else {
            panic!("checkpoint refused capacity");
        };
        for _ in 0..2 {
            for expected in [
                Status::Pending(Pending::WitnessSelected),
                Status::Pending(Pending::PointPrepared),
                Status::Pending(Pending::PointPassed),
                Status::Buffered,
            ] {
                let (status, state) = synthesis_checkpoint::advance(checkpoints, LIMITS);
                assert_eq!(status, expected);
                checkpoints = state;
            }
        }
        let Ok(snapshot) = seal(checkpoints) else {
            panic!("completed checkpoint was not sealed");
        };
        snapshot
    }

    fn suffix() -> Vec<Example> {
        vec![Example {
            argument: 2,
            environment: vec![],
            expected: 0,
        }]
    }

    fn step(state: State, limits: Limits, expected: Pending) -> State {
        let Progress::Pending(state, reason) = advance(state, limits) else {
            panic!("expected source phase to suspend");
        };
        assert_eq!(reason, expected);
        state
    }

    #[test]
    fn reuses_the_selected_handles_and_checks_only_the_added_coordinate() {
        let snapshot = initial();
        let [Event::Accepted(zero), Event::Accepted(identity)] =
            synthesis_checkpoint::events(chunk(&snapshot))
        else {
            panic!("expected both earlier witnesses");
        };
        let old_zero = zero.program;
        let old_identity = identity.program;
        let before = snapshot.released.session.ticks();
        let Err(refusal) = begin(snapshot, 1, suffix(), 1) else {
            panic!("total coordinate capacity should block refinement");
        };
        assert_eq!(refusal.error, BeginError::Capacity);
        assert_eq!(refusal.snapshot.released.session.ticks(), before);
        let Ok(state) = begin(refusal.snapshot, 1, refusal.additional, 2) else {
            panic!("refinement did not start");
        };
        assert_eq!(ticks(&state), before);
        let state = step(
            state,
            Limits {
                syntax: 0,
                ..LIMITS
            },
            Pending::PointPrepared,
        );
        assert_eq!(ticks(&state) - before, 13);
        let state = step(
            state,
            Limits {
                syntax: 0,
                point: 0,
                depth: 0,
                ..LIMITS
            },
            Pending::PointPending,
        );
        let Progress::Complete(refuted) = advance(
            state,
            Limits {
                syntax: 0,
                point: 0,
                ..LIMITS
            },
        ) else {
            panic!("saved point did not resume");
        };
        assert_eq!(refuted.outcome, Outcome::Refuted(1));
        let refuted_handle = refuted.witness.program;
        assert_eq!((refuted.witness.root, refuted.witness.ordinal), (2, 1));
        assert_eq!(examples(&refuted.previous)[0].argument, 0);
        assert_eq!(refuted.additional[0].argument, 2);

        let Ok(state) = begin(refuted.previous, 0, refuted.additional, 2) else {
            panic!("other old witness was unavailable");
        };
        let state = step(state, LIMITS, Pending::PointPrepared);
        let state = step(state, LIMITS, Pending::PointPassed);
        let Progress::Complete(accepted) = advance(state, LIMITS) else {
            panic!("constant zero should pass the suffix");
        };
        assert_eq!(accepted.outcome, Outcome::Accepted);
        let accepted_handle = accepted.witness.program;
        assert_eq!((accepted.witness.root, accepted.witness.ordinal), (2, 0));
        let mut arena = release(accepted.previous).session.into_arena();
        assert!(arena.same(accepted_handle, old_zero));
        assert!(arena.same(refuted_handle, old_identity));
        assert!(
            matches!(arena.inspect(old_zero), Some(Node::Sym(symbol)) if symbol == SYNTAX.zero)
        );
        assert!(
            matches!(arena.inspect(old_identity), Some(Node::Sym(symbol)) if symbol == SYNTAX.argument)
        );
    }

    #[test]
    fn rejects_a_nonexistent_row_and_accepts_an_empty_suffix_without_arena_work() {
        let snapshot = initial();
        let before = snapshot.released.session.ticks();
        let Err(refusal) = begin(snapshot, 2, vec![], 1) else {
            panic!("invalid row should fail");
        };
        assert_eq!(refusal.error, BeginError::InvalidRow);
        let Ok(state) = begin(refusal.snapshot, 0, refusal.additional, 1) else {
            panic!("empty suffix did not start");
        };
        let Progress::Complete(done) = advance(
            state,
            Limits {
                syntax: 0,
                point: 0,
                ..LIMITS
            },
        ) else {
            panic!("empty suffix did not complete");
        };
        assert_eq!(done.outcome, Outcome::Accepted);
        assert!(done.additional.is_empty());
        assert_eq!(done.previous.released.session.ticks(), before);
    }
}
