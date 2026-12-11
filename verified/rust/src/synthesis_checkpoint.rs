//! Drain bounded synthesis decisions while retaining the live evaluator.

use crate::{
    eval::Unfolding,
    synthesis_batch::{self, Event, Limits, Pending, Plan},
};

pub struct State {
    core: synthesis_batch::State,
    first: u128,
    events: Vec<Event>,
    capacity: usize,
}

pub struct Chunk {
    first: u128,
    next: u128,
    events: Vec<Event>,
}

pub struct Released {
    pub last: Chunk,
    pub session: Unfolding,
    pub plan: Plan,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Status {
    Pending(Pending),
    Buffered,
    DrainRequired,
    Done,
}

const MAX_EVENTS: usize = isize::MAX as usize / 128;

/// Begin recording at the existing cursor, which may already have a live point.
pub fn start(
    batch: synthesis_batch::State,
    capacity: usize,
) -> Result<State, synthesis_batch::State> {
    if capacity == 0 || capacity > MAX_EVENTS {
        return Err(batch);
    }
    Ok(State {
        first: synthesis_batch::cursor(&batch),
        core: batch,
        events: Vec::new(),
        capacity,
    })
}

/// A chunk owns the emitted witness records for exactly this ordinal interval.
/// Its term handles remain usable in the shared evaluator's released arena.
pub fn interval(chunk: &Chunk) -> (u128, u128) {
    (chunk.first, chunk.next)
}

pub fn events(chunk: &Chunk) -> &[Event] {
    &chunk.events
}

pub fn ticks(state: &State) -> u64 {
    synthesis_batch::ticks(&state.core)
}

/// Process one core phase. A full buffer suspends before touching the core.
pub fn advance(mut state: State, limits: Limits) -> (Status, State) {
    if state.events.len() == state.capacity {
        return (Status::DrainRequired, state);
    }
    let (event, core) = synthesis_batch::advance(state.core, limits);
    state.core = core;
    match event {
        Event::Pending(reason) => (Status::Pending(reason), state),
        Event::Done => (Status::Done, state),
        Event::Accepted(_) | Event::Refuted(_, _) => {
            state.events.push(event);
            (Status::Buffered, state)
        }
    }
}

/// Move out the buffered records without copying them. The evaluator, cursor,
/// prepared point and packed index stay in the returned continuation.
pub fn drain(mut state: State) -> (Chunk, State) {
    let next = synthesis_batch::cursor(&state.core);
    let chunk = Chunk {
        first: state.first,
        next,
        events: state.events,
    };
    state.first = next;
    state.events = Vec::new();
    (chunk, state)
}

/// Release the exact source snapshot only at the end of the bounded prefix.
pub fn finish(state: State) -> Result<Released, State> {
    if synthesis_batch::cursor(&state.core) != synthesis_batch::end(&state.core) {
        return Err(state);
    }
    let (last, state) = drain(state);
    let (session, plan) = synthesis_batch::release(state.core);
    Ok(Released {
        last,
        session,
        plan,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        eval::Expr,
        span::Span,
        store::{Node, Store, TermId},
        synthesis_batch::Example,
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

    fn core(limit: u128) -> synthesis_batch::State {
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
        let initial = synthesis_batch::start(
            session,
            Plan {
                index,
                root: 2,
                examples: vec![Example {
                    argument: 2,
                    environment: vec![],
                    expected: 0,
                }],
                evaluator: 0,
                syntax_symbols: SYNTAX,
                point_symbols: POINT,
            },
            limit,
        );
        let synthesis_batch::Start::Ready(core) = initial else {
            panic!("batch initialization failed");
        };
        core
    }

    fn step(state: State, limits: Limits, expected: Status) -> State {
        let (status, state) = advance(state, limits);
        assert_eq!(status, expected);
        state
    }

    #[test]
    fn drains_exact_ordinal_windows_without_losing_a_prepared_query() {
        let Ok(state) = start(core(2), 1) else {
            panic!("journal capacity failed");
        };
        let state = step(state, LIMITS, Status::Pending(Pending::WitnessSelected));
        let state = step(state, LIMITS, Status::Pending(Pending::PointPrepared));
        let before = ticks(&state);
        let Err(state) = finish(state) else {
            panic!("unfinished core was released");
        };
        let (empty, state) = drain(state);
        assert_eq!(interval(&empty), (0, 0));
        assert!(events(&empty).is_empty());
        assert_eq!(ticks(&state), before);
        let state = step(
            state,
            Limits {
                syntax: 0,
                point: 0,
                depth: 0,
                ..LIMITS
            },
            Status::Pending(Pending::PointPending),
        );
        let state = step(
            state,
            Limits {
                syntax: 0,
                point: 0,
                ..LIMITS
            },
            Status::Pending(Pending::PointPassed),
        );
        let state = step(state, LIMITS, Status::Buffered);
        let before = ticks(&state);
        let state = step(state, LIMITS, Status::DrainRequired);
        assert_eq!(ticks(&state), before);
        let (first, state) = drain(state);
        assert_eq!(interval(&first), (0, 1));
        let [Event::Accepted(zero)] = events(&first) else {
            panic!("first chunk did not contain the accepted candidate");
        };

        let state = step(state, LIMITS, Status::Pending(Pending::WitnessSelected));
        let state = step(state, LIMITS, Status::Pending(Pending::PointPrepared));
        let state = step(state, LIMITS, Status::Buffered);
        let Ok(released) = finish(state) else {
            panic!("completed core was not released");
        };
        assert_eq!(interval(&released.last), (1, 2));
        let [Event::Refuted(identity, 0)] = events(&released.last) else {
            panic!("last chunk did not contain the refuted candidate");
        };
        assert_eq!(
            (zero.root, zero.ordinal, identity.root, identity.ordinal),
            (2, 0, 2, 1)
        );
        assert_eq!(released.plan.root, 2);
        assert_eq!(released.plan.examples[0].expected, 0);
        let mut arena = released.session.into_arena();
        assert!(
            matches!(arena.inspect(zero.program), Some(Node::Sym(symbol)) if symbol == SYNTAX.zero)
        );
        assert!(
            matches!(arena.inspect(identity.program), Some(Node::Sym(symbol)) if symbol == SYNTAX.argument)
        );
    }

    #[test]
    fn rejected_buffer_capacity_and_empty_prefix_leave_the_core_available() {
        let core = core(0);
        let before = synthesis_batch::ticks(&core);
        let Err(recovered) = start(core, 0) else {
            panic!("zero capacity should fail");
        };
        assert_eq!(synthesis_batch::ticks(&recovered), before);
        let Ok(state) = start(recovered, 2) else {
            panic!("recovered empty core failed to start");
        };
        let state = step(state, LIMITS, Status::Done);
        let Ok(released) = finish(state) else {
            panic!("empty bounded prefix should release");
        };
        assert_eq!(interval(&released.last), (0, 0));
        assert!(events(&released.last).is_empty());
        assert_eq!(released.session.ticks(), before);
    }
}
