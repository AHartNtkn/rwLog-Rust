//! Bounded, resumable source synthesis over packed grammar ordinals.

use crate::{
    eval::Unfolding,
    synthesis_index::{self, Index, ReadLimits},
    synthesis_observation::{self, Point, PointResult},
    synthesis_point,
    synthesis_witness::{self, Witness},
};

pub struct Example {
    pub argument: u128,
    pub environment: Vec<u128>,
    pub expected: u128,
}

pub struct Plan {
    pub index: Index,
    pub root: usize,
    pub examples: Vec<Example>,
    pub evaluator: usize,
    pub syntax_symbols: synthesis_witness::Symbols,
    pub point_symbols: synthesis_point::Symbols,
}

pub struct Limits {
    pub read: ReadLimits,
    pub syntax: usize,
    pub point: usize,
    pub depth: usize,
    pub scans: usize,
}

enum Phase {
    Read,
    Prepare(Witness, usize),
    Evaluate(Witness, usize, Point),
}

pub struct State {
    plan: Plan,
    session: Unfolding,
    ordinal: u128,
    end: u128,
    phase: Phase,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum StartError {
    Index(synthesis_index::Error),
    ExampleLimit,
}

pub enum Start {
    Ready(State),
    Refused(Unfolding, Plan, StartError),
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Pending {
    WitnessRead(synthesis_witness::Error),
    WitnessSelected,
    PointPrepared,
    PointConstruction(synthesis_point::Error),
    PointPending,
    PointPassed,
    EvaluationLimit,
    InvalidRange,
}

pub enum Event {
    Pending(Pending),
    /// This selected syntax satisfies every example.
    Accepted(Witness),
    /// This selected syntax was refuted at the listed example index.
    Refuted(Witness, usize),
    Done,
}

const MAX_EXAMPLES: usize = isize::MAX as usize / 128;
const MAX_DEPTH: usize = 128;
const MAX_SCANS: usize = 128;

/// Visit the prefix of length min(candidate_limit, packed count).
pub fn start(session: Unfolding, plan: Plan, candidate_limit: u128) -> Start {
    if plan.examples.len() > MAX_EXAMPLES {
        return Start::Refused(session, plan, StartError::ExampleLimit);
    }
    let count = match plan.index.count(plan.root) {
        Ok(count) => count,
        Err(error) => return Start::Refused(session, plan, StartError::Index(error)),
    };
    let end = if candidate_limit < count {
        candidate_limit
    } else {
        count
    };
    Start::Ready(State {
        plan,
        session,
        ordinal: 0,
        end,
        phase: Phase::Read,
    })
}

/// Check a suffix for an already accepted ordinal in its original arena.
pub(crate) fn start_selected(session: Unfolding, plan: Plan, witness: Witness) -> State {
    State {
        plan,
        session,
        ordinal: witness.ordinal,
        end: witness.next,
        phase: Phase::Prepare(witness, 0),
    }
}

pub fn cursor(state: &State) -> u128 {
    state.ordinal
}

pub fn end(state: &State) -> u128 {
    state.end
}

pub fn ticks(state: &State) -> u64 {
    state.session.ticks()
}

pub fn release(state: State) -> (Unfolding, Plan) {
    (state.session, state.plan)
}

/// Advance one materialization, one point construction, or one evaluator round.
/// A suspension retains the current ordinal and any prepared point.
pub fn advance(mut state: State, limits: Limits) -> (Event, State) {
    match state.phase {
        Phase::Read => {
            if state.ordinal == state.end {
                return (Event::Done, state);
            }
            let selection = synthesis_witness::Selection {
                root: state.plan.root,
                ordinal: state.ordinal,
                limits: limits.read,
            };
            let (read, session) = synthesis_witness::prepare(
                state.session,
                &state.plan.index,
                selection,
                state.plan.syntax_symbols,
                limits.syntax,
            );
            state.session = session;
            match read {
                Ok(synthesis_witness::Read::Witness(witness)) => {
                    state.phase = Phase::Prepare(witness, 0);
                    (Event::Pending(Pending::WitnessSelected), state)
                }
                Ok(synthesis_witness::Read::Done) => (Event::Pending(Pending::InvalidRange), state),
                Err(error) => (Event::Pending(Pending::WitnessRead(error)), state),
            }
        }
        Phase::Prepare(witness, position) => {
            if position == state.plan.examples.len() {
                state.ordinal = witness.next;
                state.phase = Phase::Read;
                return (Event::Accepted(witness), state);
            }
            let example = &state.plan.examples[position];
            let request = synthesis_point::Request {
                evaluator: state.plan.evaluator,
                program: witness.program,
                argument: example.argument,
                result: example.expected,
            };
            let (point, session) = synthesis_point::prepare(
                state.session,
                request,
                &example.environment,
                state.plan.point_symbols,
                limits.point,
            );
            state.session = session;
            match point {
                Ok(point) => {
                    state.phase = Phase::Evaluate(witness, position, point);
                    (Event::Pending(Pending::PointPrepared), state)
                }
                Err(error) => {
                    state.phase = Phase::Prepare(witness, position);
                    (Event::Pending(Pending::PointConstruction(error)), state)
                }
            }
        }
        Phase::Evaluate(witness, position, point) => {
            if limits.depth > MAX_DEPTH || limits.scans > MAX_SCANS {
                state.phase = Phase::Evaluate(witness, position, point);
                return (Event::Pending(Pending::EvaluationLimit), state);
            }
            let (verdict, session) = synthesis_observation::check_point(
                state.session,
                &point.query,
                limits.depth,
                limits.scans,
            );
            state.session = session;
            match verdict {
                PointResult::Found => {
                    state.phase = Phase::Prepare(witness, position + 1);
                    (Event::Pending(Pending::PointPassed), state)
                }
                PointResult::Absent => {
                    state.ordinal = witness.next;
                    state.phase = Phase::Read;
                    (Event::Refuted(witness, position), state)
                }
                PointResult::Pending => {
                    state.phase = Phase::Evaluate(witness, position, point);
                    (Event::Pending(Pending::PointPending), state)
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        eval::Expr,
        span::Span,
        store::{Node, Store, TermId},
        synthesis_index::{Atom, Node as Packed},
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

    fn new_state(limit: u128) -> State {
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
        let start = start(
            session,
            Plan {
                index,
                root: 2,
                examples: vec![
                    Example {
                        argument: 0,
                        environment: vec![],
                        expected: 0,
                    },
                    Example {
                        argument: 2,
                        environment: vec![],
                        expected: 0,
                    },
                ],
                evaluator: 0,
                syntax_symbols: SYNTAX,
                point_symbols: POINT,
            },
            limit,
        );
        let Start::Ready(state) = start else {
            panic!("two-candidate plan failed to start");
        };
        state
    }

    fn pending(state: State, limits: Limits, expected: Pending, at: u128) -> State {
        let (event, state) = advance(state, limits);
        assert!(matches!(event, Event::Pending(actual) if actual == expected));
        assert_eq!(cursor(&state), at);
        state
    }

    #[test]
    fn bounded_batch_pauses_and_resolves_each_selected_syntax_in_order() {
        let initial = new_state(9);
        assert_eq!(end(&initial), 2);
        let baseline = ticks(&initial);
        let state = pending(
            initial,
            Limits {
                syntax: 0,
                ..LIMITS
            },
            Pending::WitnessRead(synthesis_witness::Error::ConstructionLimit),
            0,
        );
        assert_eq!(ticks(&state), baseline);
        let state = pending(state, LIMITS, Pending::WitnessSelected, 0);
        let state = pending(
            state,
            Limits { point: 0, ..LIMITS },
            Pending::PointConstruction(synthesis_point::Error::CapacityLimit),
            0,
        );
        let state = pending(state, LIMITS, Pending::PointPrepared, 0);
        let before_round = ticks(&state);
        let state = pending(
            state,
            Limits {
                depth: 129,
                ..LIMITS
            },
            Pending::EvaluationLimit,
            0,
        );
        assert_eq!(ticks(&state), before_round);
        let state = pending(
            state,
            Limits { depth: 0, ..LIMITS },
            Pending::PointPending,
            0,
        );
        let state = pending(
            state,
            Limits { point: 0, ..LIMITS },
            Pending::PointPassed,
            0,
        );
        let state = pending(state, LIMITS, Pending::PointPrepared, 0);
        let state = pending(state, LIMITS, Pending::PointPassed, 0);
        let (first, state) = advance(state, LIMITS);
        let Event::Accepted(zero) = first else {
            panic!("constant zero should satisfy both examples");
        };
        assert_eq!((zero.root, zero.ordinal, zero.next), (2, 0, 1));
        assert_eq!(cursor(&state), 1);

        let state = pending(state, LIMITS, Pending::WitnessSelected, 1);
        let state = pending(state, LIMITS, Pending::PointPrepared, 1);
        let state = pending(state, LIMITS, Pending::PointPassed, 1);
        let state = pending(state, LIMITS, Pending::PointPrepared, 1);
        let (second, state) = advance(state, LIMITS);
        let Event::Refuted(identity, 1) = second else {
            panic!("identity should be refuted by the second example");
        };
        assert_eq!((identity.root, identity.ordinal, identity.next), (2, 1, 2));
        assert_eq!(cursor(&state), 2);
        let (done, state) = advance(state, LIMITS);
        assert!(matches!(done, Event::Done));
        let (session, _) = release(state);
        let mut arena = session.into_arena();
        assert!(
            matches!(arena.inspect(zero.program), Some(Node::Sym(symbol)) if symbol == SYNTAX.zero)
        );
        assert!(
            matches!(arena.inspect(identity.program), Some(Node::Sym(symbol)) if symbol == SYNTAX.argument)
        );
    }

    #[test]
    fn bounded_prefix_stops_before_first_excluded_ordinal() {
        let state = new_state(0);
        let before = ticks(&state);
        let (done, state) = advance(state, LIMITS);
        assert!(matches!(done, Event::Done));
        assert_eq!(cursor(&state), 0);
        assert_eq!(ticks(&state), before);

        let mut state = new_state(1);
        for phase in [
            Pending::WitnessSelected,
            Pending::PointPrepared,
            Pending::PointPassed,
            Pending::PointPrepared,
            Pending::PointPassed,
        ] {
            state = pending(state, LIMITS, phase, 0);
        }
        let (last, state) = advance(state, LIMITS);
        assert!(matches!(last, Event::Accepted(witness) if witness.ordinal == 0));
        assert_eq!(cursor(&state), 1);
        let (done, _) = advance(state, LIMITS);
        assert!(matches!(done, Event::Done));
    }
}
