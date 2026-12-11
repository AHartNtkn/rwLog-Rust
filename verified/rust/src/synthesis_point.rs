//! Build source point queries for the synthesis observation checker.

use crate::{
    eval::{Expr, Unfolding},
    span::Span,
    store::{Node, Store, TermId},
    synthesis_observation::Point,
};

#[derive(Clone, Copy)]
pub struct Symbols {
    pub zero: u32,
    pub successor: u32,
    pub run: u32,
    pub example: u32,
    pub environment: u32,
}

#[derive(Clone, Copy)]
pub struct Request {
    pub evaluator: usize,
    /// The caller's already encoded source syntax in this arena.
    pub program: TermId,
    pub argument: u128,
    pub result: u128,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Error {
    CapacityLimit,
    InvalidProgram,
}

// One inspection, the numeral and environment symbols, two binary term
// constructors, and the empty constraint list.
const FIXED_TICKS: usize = 11;
const MAX_TICKS: u64 = ((usize::MAX - 100) / 40) as u64;

fn room(arena: &Store, allowance: usize) -> bool {
    let spent = arena.ticks();
    if spent > MAX_TICKS {
        return false;
    }
    allowance as u64 <= MAX_TICKS - spent
}

fn take(fuel: &mut usize, needed: u128) -> bool {
    if needed > *fuel as u128 {
        return false;
    }
    *fuel -= needed as usize;
    true
}

fn reserve(mut fuel: usize, argument: u128, environment: &[u128], result: u128) -> bool {
    if !take(&mut fuel, FIXED_TICKS as u128)
        || !take(&mut fuel, argument)
        || !take(&mut fuel, result)
    {
        return false;
    }
    let mut i = 0;
    while i < environment.len() {
        if !take(&mut fuel, environment[i]) || !take(&mut fuel, 1) {
            return false;
        }
        i += 1;
    }
    true
}

fn numeral(arena: &mut Store, zero: TermId, successor: TermId, mut value: u128) -> TermId {
    let mut term = zero;
    while value != 0 {
        term = arena.alloc(Node::App(successor, term));
        value -= 1;
    }
    term
}

fn encode_environment(
    arena: &mut Store,
    start: TermId,
    zero: TermId,
    successor: TermId,
    values: &[u128],
) -> TermId {
    let mut term = start;
    let mut i = 0;
    while i < values.len() {
        let item = numeral(arena, zero, successor, values[i]);
        term = arena.alloc(Node::App(term, item));
        i += 1;
    }
    term
}

fn binary(arena: &mut Store, symbol: u32, first: TermId, second: TermId) -> TermId {
    let head = arena.alloc(Node::Sym(symbol));
    let partial = arena.alloc(Node::App(head, first));
    arena.alloc(Node::App(partial, second))
}

/// Construct the intersection of the existing relation call and one
/// unconstrained ground pair. Capacity is checked before touching the arena.
pub fn build(
    arena: &mut Store,
    request: Request,
    environment: &[u128],
    symbols: Symbols,
    allowance: usize,
) -> Result<Point, Error> {
    if !room(arena, allowance) || !reserve(allowance, request.argument, environment, request.result)
    {
        return Err(Error::CapacityLimit);
    }
    let Some(_) = arena.inspect(request.program) else {
        return Err(Error::InvalidProgram);
    };

    let zero = arena.alloc(Node::Sym(symbols.zero));
    let successor = arena.alloc(Node::Sym(symbols.successor));
    let environment_head = arena.alloc(Node::Sym(symbols.environment));
    let argument = numeral(arena, zero, successor, request.argument);
    let result = numeral(arena, zero, successor, request.result);
    let values = encode_environment(arena, environment_head, zero, successor, environment);
    let observation = binary(arena, symbols.example, argument, values);
    let input = binary(arena, symbols.run, request.program, observation);
    let constraints = arena.alloc(Node::Nil);
    let point = Span {
        l: input,
        r: result,
        c: constraints,
    };
    let query = Expr::And(
        Box::new(Expr::Call(request.evaluator)),
        Box::new(Expr::Span(point)),
    );
    Ok(Point {
        query,
        value: request.result,
    })
}

/// Prepare a point in the retained evaluator session.
pub fn prepare(
    session: Unfolding,
    request: Request,
    environment: &[u128],
    symbols: Symbols,
    allowance: usize,
) -> (Result<Point, Error>, Unfolding) {
    session.prepare_synthesis_point(request, environment, symbols, allowance)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        synthesis_index::{Atom, Node as PackedNode},
        synthesis_observation::{verify, Limits, Outcome},
    };

    const SYMBOLS: Symbols = Symbols {
        zero: 0,
        successor: 1,
        run: 2,
        example: 3,
        environment: 4,
    };
    const LIMITS: Limits = Limits {
        points: 4,
        depth: 1,
        scans: 4,
    };

    fn source() -> (Unfolding, TermId) {
        let mut arena = Store::new();
        let syntax = arena.alloc(Node::Sym(5));
        let argument = arena.root();
        let values = arena.alloc(Node::VR(argument));
        let observation = binary(&mut arena, SYMBOLS.example, argument, values);
        let input = binary(&mut arena, SYMBOLS.run, syntax, observation);
        let constraints = arena.alloc(Node::Nil);
        let source = Expr::Span(Span {
            l: input,
            r: argument,
            c: constraints,
        });
        (Unfolding::new(arena, vec![source]), syntax)
    }

    #[test]
    fn constructed_query_observes_the_same_source_snapshot() {
        let (session, program) = source();
        let request = Request {
            evaluator: 0,
            program,
            argument: 1,
            result: 1,
        };
        let before = session.ticks();
        let (positive, session) = prepare(session, request, &[2, 3], SYMBOLS, 20);
        let positive = positive.unwrap();
        assert_eq!(session.ticks(), before + 20);
        let (negative, session) = prepare(
            session,
            Request {
                result: 2,
                ..request
            },
            &[2, 3],
            SYMBOLS,
            21,
        );
        let points = [positive, negative.unwrap()];
        let packed = [PackedNode::Atom(Atom::Argument)];
        let (first, session) = verify(session, &packed, 0, &points[..1], LIMITS);
        assert!(matches!(first, Outcome::Verified(verified) if verified.values == vec![1]));
        let (all, _) = verify(session, &packed, 0, &points, LIMITS);
        assert!(matches!(all, Outcome::Absent(1)));
    }

    #[test]
    fn rejected_numeral_budget_does_not_allocate() {
        let (session, program) = source();
        let request = Request {
            evaluator: 0,
            program,
            argument: 1,
            result: 1,
        };
        let before = session.ticks();
        let (output, session) = prepare(session, request, &[u128::MAX], SYMBOLS, 20);
        assert!(matches!(output, Err(Error::CapacityLimit)));
        assert_eq!(session.ticks(), before);
        let (output, session) = prepare(session, request, &[2, 3], SYMBOLS, 19);
        assert!(matches!(output, Err(Error::CapacityLimit)));
        assert_eq!(session.ticks(), before);
        let (output, session) = prepare(session, request, &[2, 3], SYMBOLS, 20);
        assert!(output.is_ok());
        assert_eq!(session.ticks(), before + 20);
    }
}
