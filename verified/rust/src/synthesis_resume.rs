//! Resumable checking of one synthesis candidate's source observations.

use crate::{
    eval::Unfolding,
    store::TermId,
    synthesis_buckets::Bucket,
    synthesis_index::Node,
    synthesis_observation::{self, Outcome, Point, Verified},
    synthesis_point::{self, Request, Symbols},
};

#[derive(Clone, Copy)]
pub struct Candidate {
    pub evaluator: usize,
    pub program: TermId,
    pub root: usize,
    pub symbols: Symbols,
}

pub struct Observation {
    pub argument: u128,
    pub environment: Vec<u128>,
    pub result: u128,
}

#[derive(Clone, Copy)]
pub struct Limits {
    pub construction: usize,
    pub depth: usize,
    pub scans: usize,
}

pub struct State {
    session: Unfolding,
    provenance: Vec<Node>,
    candidate: Candidate,
    observations: Vec<Observation>,
    prepared: Vec<Point>,
    values: Vec<u128>,
    position: usize,
}

pub struct Completed {
    pub verified: Verified,
    pub provenance: Vec<Node>,
    pub session: Unfolding,
}

#[derive(Clone, Copy)]
#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Pending {
    NextPoint,
    ConstructionLimit,
    EvaluationLimit,
    EvaluationPending,
    InvalidProgram,
    InvalidRoot,
    ObservationLimit,
}

pub enum Step {
    Pending(State, Pending),
    Absent(State, usize),
    Complete(Completed),
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub struct Charges {
    pub construction: u64,
    pub evaluation: u64,
}

const MAX_POINTS: usize = isize::MAX as usize / 128;

pub fn start(
    session: Unfolding,
    provenance: Vec<Node>,
    candidate: Candidate,
    observations: Vec<Observation>,
) -> State {
    State {
        session,
        provenance,
        candidate,
        observations,
        prepared: Vec::new(),
        values: Vec::new(),
        position: 0,
    }
}

/// Recover the evaluator and packed syntax after a refusal or an abandoned continuation.
pub fn release(state: State) -> (Unfolding, Vec<Node>) {
    (state.session, state.provenance)
}

fn delta(before: u64, after: u64) -> u64 {
    if after >= before {
        after - before
    } else {
        0
    }
}

fn publish(state: State) -> Step {
    Step::Complete({
        let bucket = Bucket {
            start: 0,
            root: state.candidate.root,
        };
        let verified = Verified {
            bucket,
            values: state.values,
        };
        Completed {
            verified,
            provenance: state.provenance,
            session: state.session,
        }
    })
}

fn prepare_current(
    mut state: State,
    allowance: usize,
) -> (Result<(), synthesis_point::Error>, State) {
    if state.prepared.len() != 0 {
        return (Ok(()), state);
    }
    let observation = &state.observations[state.position];
    let request = Request {
        evaluator: state.candidate.evaluator,
        program: state.candidate.program,
        argument: observation.argument,
        result: observation.result,
    };
    let (result, next) = synthesis_point::prepare(
        state.session,
        request,
        &observation.environment,
        state.candidate.symbols,
        allowance,
    );
    state.session = next;
    match result {
        Ok(point) => {
            state.prepared.push(point);
            (Ok(()), state)
        }
        Err(error) => (Err(error), state),
    }
}

/// Advance at most one observation. A prepared query remains available on
/// suspension, so resuming that observation needs no construction work.
pub fn advance(state: State, limits: Limits) -> (Step, Charges) {
    let no_work = Charges {
        construction: 0,
        evaluation: 0,
    };
    if state.candidate.root >= state.provenance.len() {
        return (Step::Pending(state, Pending::InvalidRoot), no_work);
    }
    if state.observations.len() > MAX_POINTS {
        return (Step::Pending(state, Pending::ObservationLimit), no_work);
    }
    if state.position == state.observations.len() {
        return (publish(state), no_work);
    }
    let starting_ticks = state.session.ticks();
    let (ready, mut state) = prepare_current(state, limits.construction);
    let constructed_ticks = state.session.ticks();
    let construction = delta(starting_ticks, constructed_ticks);
    match ready {
        Err(synthesis_point::Error::CapacityLimit) => {
            return (
                Step::Pending(state, Pending::ConstructionLimit),
                Charges {
                    construction,
                    evaluation: 0,
                },
            );
        }
        Err(synthesis_point::Error::InvalidProgram) => {
            return (
                Step::Pending(state, Pending::InvalidProgram),
                Charges {
                    construction,
                    evaluation: 0,
                },
            );
        }
        Ok(()) => {}
    }
    let (observed, next) = synthesis_observation::verify(
        state.session,
        &state.provenance,
        state.candidate.root,
        &state.prepared,
        synthesis_observation::Limits {
            points: 1,
            depth: limits.depth,
            scans: limits.scans,
        },
    );
    let evaluation = delta(constructed_ticks, next.ticks());
    let charges = Charges {
        construction,
        evaluation,
    };
    state.session = next;
    match observed {
        Outcome::Verified(verified) => {
            state.values.push(verified.values[0]);
            state.prepared = Vec::new();
            state.position += 1;
            if state.position == state.observations.len() {
                (publish(state), charges)
            } else {
                (Step::Pending(state, Pending::NextPoint), charges)
            }
        }
        Outcome::Absent(_) => {
            let position = state.position;
            (Step::Absent(state, position), charges)
        }
        Outcome::Pending(_) => (Step::Pending(state, Pending::EvaluationPending), charges),
        Outcome::InvalidRoot => (Step::Pending(state, Pending::InvalidRoot), charges),
        Outcome::CapacityLimit => (Step::Pending(state, Pending::EvaluationLimit), charges),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        eval::Expr,
        span::Span,
        store::{Node as ArenaNode, Store},
        synthesis_index::Atom,
    };

    const SYMBOLS: Symbols = Symbols {
        zero: 0,
        successor: 1,
        run: 2,
        example: 3,
        environment: 4,
    };
    const LIMITS: Limits = Limits {
        construction: 32,
        depth: 1,
        scans: 8,
    };

    fn app(arena: &mut Store, head: TermId, tail: TermId) -> TermId {
        arena.alloc(ArenaNode::App(head, tail))
    }

    fn example(second: u128) -> State {
        let mut arena = Store::new();
        let program = arena.alloc(ArenaNode::Sym(5));
        let arg = arena.root();
        let env = arena.alloc(ArenaNode::VR(arg));
        let example_head = arena.alloc(ArenaNode::Sym(SYMBOLS.example));
        let example_arg = app(&mut arena, example_head, arg);
        let observation = app(&mut arena, example_arg, env);
        let run_head = arena.alloc(ArenaNode::Sym(SYMBOLS.run));
        let run_arg = app(&mut arena, run_head, program);
        let input = app(&mut arena, run_arg, observation);
        let constraints = arena.alloc(ArenaNode::Nil);
        let source = Expr::Span(Span {
            l: input,
            r: arg,
            c: constraints,
        });
        let session = Unfolding::new(arena, vec![source]);
        let inputs = vec![
            Observation {
                argument: 1,
                environment: vec![2, 3],
                result: 1,
            },
            Observation {
                argument: 2,
                environment: vec![2, 3],
                result: second,
            },
        ];
        start(
            session,
            vec![Node::Atom(Atom::Argument)],
            Candidate {
                evaluator: 0,
                program,
                root: 0,
                symbols: SYMBOLS,
            },
            inputs,
        )
    }

    #[test]
    fn resume_reuses_a_prepared_query_and_publishes_only_the_full_signature() {
        let (first, c1) = advance(example(2), LIMITS);
        let Step::Pending(state, Pending::NextPoint) = first else {
            panic!("first point did not advance");
        };
        assert_eq!(state.position, 1);
        assert_eq!(c1.construction, 20);
        assert!(c1.evaluation > 0);

        let (pending, c2) = advance(state, Limits { depth: 0, ..LIMITS });
        let Step::Pending(state, Pending::EvaluationPending) = pending else {
            panic!("expected suspension");
        };
        assert_eq!(state.position, 1);
        assert_eq!(state.prepared.len(), 1);
        assert_eq!(c2.construction, 22);

        let (finish, c3) = advance(
            state,
            Limits {
                construction: 0,
                ..LIMITS
            },
        );
        let Step::Complete(done) = finish else {
            panic!("prepared query was rebuilt");
        };
        assert_eq!(c3.construction, 0);
        assert!(c3.evaluation > 0);
        assert_eq!(done.verified.values, vec![1, 2]);
        assert_eq!(done.verified.bucket.root, 0);
        assert_eq!(done.provenance.len(), 1);
    }

    #[test]
    fn capacity_and_absence_keep_the_original_provenance_available() {
        let (limit, c0) = advance(
            example(0),
            Limits {
                construction: 19,
                ..LIMITS
            },
        );
        let Step::Pending(state, Pending::ConstructionLimit) = limit else {
            panic!("expected construction refusal");
        };
        assert_eq!(state.position, 0);
        assert!(state.prepared.is_empty());
        assert_eq!(
            c0,
            Charges {
                construction: 0,
                evaluation: 0
            }
        );

        let (first, _) = advance(state, LIMITS);
        let Step::Pending(state, Pending::NextPoint) = first else {
            panic!("first point did not advance");
        };
        let (refused, _) = advance(state, LIMITS);
        let Step::Absent(state, 1) = refused else {
            panic!("incorrect coordinate was accepted");
        };
        assert_eq!(state.position, 1);
        assert_eq!(state.values, vec![1]);
        let ticks = state.session.ticks();
        let (session, provenance) = release(state);
        assert_eq!(session.ticks(), ticks);
        assert_eq!(provenance.len(), 1);
    }
}
