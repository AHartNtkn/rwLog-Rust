//! Materialize one checked packed syntax witness in the evaluator arena.

use crate::{
    eval::Unfolding,
    store::{Node, Store, TermId},
    synthesis_index::{self, Atom, Index, ReadLimits, Token},
};

#[derive(Clone, Copy)]
pub struct Symbols {
    pub zero: u32,
    pub argument: u32,
    pub environment: u32,
    pub addition: u32,
    pub numeral_zero: u32,
    pub successor: u32,
}

#[derive(Clone, Copy)]
pub struct Selection {
    pub root: usize,
    pub ordinal: u128,
    pub limits: ReadLimits,
}

pub struct Witness {
    pub program: TermId,
    /// The packed grammar from which the ordinal was selected.
    pub root: usize,
    pub ordinal: u128,
    pub next: u128,
    pub visited: usize,
}

pub enum Read {
    Done,
    Witness(Witness),
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Error {
    Read(synthesis_index::Error),
    ConstructionLimit,
}

const MAX_TICKS: u64 = ((usize::MAX - 100) / 40) as u64;

fn room(arena: &Store, allowance: usize) -> bool {
    let spent = arena.ticks();
    if spent > MAX_TICKS {
        return false;
    }
    allowance as u64 <= MAX_TICKS - spent
}

fn token_cost(token: &Token) -> u128 {
    match token {
        Token::Atom(Atom::Zero) | Token::Atom(Atom::Argument) => 1,
        Token::Atom(Atom::Environment(slot)) => 4 + *slot as u128,
        Token::Add => 3,
    }
}

fn reserve(mut fuel: usize, tokens: &[Token]) -> bool {
    let mut position = 0;
    while position < tokens.len() {
        let cost = token_cost(&tokens[position]);
        if cost > fuel as u128 {
            return false;
        }
        fuel -= cost as usize;
        position += 1;
    }
    true
}

fn numeral(arena: &mut Store, zero: TermId, successor: TermId, mut remaining: u128) -> TermId {
    let mut term = zero;
    while remaining != 0 {
        term = arena.alloc(Node::App(successor, term));
        remaining -= 1;
    }
    term
}

fn environment(arena: &mut Store, symbols: Symbols, slot: usize) -> TermId {
    let head = arena.alloc(Node::Sym(symbols.environment));
    let zero = arena.alloc(Node::Sym(symbols.numeral_zero));
    let successor = arena.alloc(Node::Sym(symbols.successor));
    let slot = numeral(arena, zero, successor, slot as u128);
    arena.alloc(Node::App(head, slot))
}

// Called only on a prefix emitted by Index::read. Its checked depth also
// bounds the recursive calls needed to consume the selected syntax tree.
fn emit(
    arena: &mut Store,
    tokens: &[Token],
    mut position: usize,
    symbols: Symbols,
) -> (TermId, usize) {
    let token = &tokens[position];
    position += 1;
    let program = match token {
        Token::Atom(Atom::Zero) => arena.alloc(Node::Sym(symbols.zero)),
        Token::Atom(Atom::Argument) => arena.alloc(Node::Sym(symbols.argument)),
        Token::Atom(Atom::Environment(slot)) => environment(arena, symbols, *slot),
        Token::Add => {
            let (left, after_left) = emit(arena, tokens, position, symbols);
            let (right, after_right) = emit(arena, tokens, after_left, symbols);
            position = after_right;
            let add = arena.alloc(Node::Sym(symbols.addition));
            let partial = arena.alloc(Node::App(add, left));
            arena.alloc(Node::App(partial, right))
        }
    };
    (program, position)
}

/// Select one ordinal and encode its syntax. A read or construction refusal
/// leaves the arena untouched. The packed index is borrowed throughout.
pub fn read(
    arena: &mut Store,
    index: &Index,
    selection: Selection,
    symbols: Symbols,
    allowance: usize,
) -> Result<Read, Error> {
    match index.read(selection.root, selection.ordinal, selection.limits) {
        Err(error) => Err(Error::Read(error)),
        Ok(synthesis_index::Read::Done) => Ok(Read::Done),
        Ok(synthesis_index::Read::Witness {
            prefix,
            next,
            visited,
        }) => {
            if !room(arena, allowance) || !reserve(allowance, &prefix) {
                return Err(Error::ConstructionLimit);
            }
            let (program, _) = emit(arena, &prefix, 0, symbols);
            Ok(Read::Witness(Witness {
                program,
                root: selection.root,
                ordinal: selection.ordinal,
                next,
                visited,
            }))
        }
    }
}

/// Materialize into the retained definition snapshot for source point checks.
pub fn prepare(
    session: Unfolding,
    index: &Index,
    selection: Selection,
    symbols: Symbols,
    allowance: usize,
) -> (Result<Read, Error>, Unfolding) {
    session.prepare_synthesis_witness(index, selection, symbols, allowance)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        eval::Expr,
        span::Span,
        synthesis_index::{compile, Node as Packed},
        synthesis_observation, synthesis_point,
    };

    const SYMBOLS: Symbols = Symbols {
        zero: 0,
        argument: 1,
        environment: 2,
        addition: 3,
        numeral_zero: 4,
        successor: 5,
    };
    const LIMITS: ReadLimits = ReadLimits {
        depth: 8,
        visits: 16,
        tokens: 16,
    };
    const POINT_SYMBOLS: synthesis_point::Symbols = synthesis_point::Symbols {
        zero: SYMBOLS.numeral_zero,
        successor: SYMBOLS.successor,
        run: 6,
        example: 7,
        environment: 8,
    };

    fn app(arena: &mut Store, lhs: TermId, rhs: TermId) -> TermId {
        arena.alloc(Node::App(lhs, rhs))
    }

    fn atom(arena: &mut Store, symbol: u32) -> TermId {
        arena.alloc(Node::Sym(symbol))
    }

    #[test]
    fn selected_program_handle_feeds_the_existing_source_point_builder() {
        let packed = [
            Packed::Atom(Atom::Zero),
            Packed::Atom(Atom::Argument),
            Packed::Sum(0, 1),
        ];
        let index = compile(&packed, 0, 8, 8).unwrap();
        let mut arena = Store::new();
        let argument_code = atom(&mut arena, SYMBOLS.argument);
        let argument = arena.root();
        let environment = atom(&mut arena, POINT_SYMBOLS.environment);
        let example = atom(&mut arena, POINT_SYMBOLS.example);
        let example = app(&mut arena, example, argument);
        let example = app(&mut arena, example, environment);
        let run = atom(&mut arena, POINT_SYMBOLS.run);
        let run = app(&mut arena, run, argument_code);
        let run = app(&mut arena, run, example);
        let constraints = arena.alloc(Node::Nil);
        let source = Expr::Span(Span {
            l: run,
            r: argument,
            c: constraints,
        });
        let session = Unfolding::new(arena, vec![source]);
        let selected = Selection {
            root: 2,
            ordinal: 1,
            limits: LIMITS,
        };
        let before = session.ticks();
        let (declined, session) = prepare(session, &index, selected, SYMBOLS, 0);
        assert!(matches!(declined, Err(Error::ConstructionLimit)));
        assert_eq!(session.ticks(), before);

        let (built, session) = prepare(session, &index, selected, SYMBOLS, 1);
        let Ok(Read::Witness(witness)) = built else {
            panic!("ordinal did not materialize");
        };
        assert_eq!(
            (witness.root, witness.ordinal, witness.next, witness.visited),
            (2, 1, 2, 2)
        );
        assert_eq!(session.ticks(), before + 1);
        let (point, session) = synthesis_point::prepare(
            session,
            synthesis_point::Request {
                evaluator: 0,
                program: witness.program,
                argument: 3,
                result: 3,
            },
            &[],
            POINT_SYMBOLS,
            17,
        );
        let (out, _) = synthesis_observation::verify(
            session,
            &packed,
            1,
            &[point.unwrap()],
            synthesis_observation::Limits {
                points: 1,
                depth: 1,
                scans: 4,
            },
        );
        assert!(
            matches!(out, synthesis_observation::Outcome::Verified(value)
            if value.bucket.root == 1 && value.values == [3])
        );
    }

    #[test]
    fn add_and_environment_use_the_checked_compiler_encoding() {
        let packed = [
            Packed::Atom(Atom::Environment(2)),
            Packed::Atom(Atom::Zero),
            Packed::Product(0, 1),
        ];
        let index = compile(&packed, 3, 8, 8).unwrap();
        let select = Selection {
            root: 2,
            ordinal: 0,
            limits: LIMITS,
        };
        let mut arena = Store::new();
        let before = arena.ticks();
        assert!(matches!(
            read(&mut arena, &index, select, SYMBOLS, 9),
            Err(Error::ConstructionLimit)
        ));
        assert_eq!(arena.ticks(), before);
        let mut limited = select;
        limited.limits.tokens = 2;
        assert!(matches!(
            read(&mut arena, &index, limited, SYMBOLS, 10),
            Err(Error::Read(synthesis_index::Error::TokenLimit))
        ));
        assert_eq!(arena.ticks(), before);
        let mut done = select;
        done.ordinal = 1;
        assert!(matches!(
            read(&mut arena, &index, done, SYMBOLS, 0),
            Ok(Read::Done)
        ));
        assert_eq!(arena.ticks(), before);
        let Ok(Read::Witness(witness)) = read(&mut arena, &index, select, SYMBOLS, 10) else {
            panic!("expected the one exact witness");
        };
        assert_eq!(arena.ticks(), before + 10);
        let Some(Node::App(partial, right)) = arena.inspect(witness.program) else {
            panic!("expected addition");
        };
        assert!(matches!(arena.inspect(right), Some(Node::Sym(symbol)) if symbol == SYMBOLS.zero));
        let Some(Node::App(add, left)) = arena.inspect(partial) else {
            panic!("expected first addition argument");
        };
        assert!(
            matches!(arena.inspect(add), Some(Node::Sym(symbol)) if symbol == SYMBOLS.addition)
        );
        let Some(Node::App(environment, numeral)) = arena.inspect(left) else {
            panic!("expected environment lookup");
        };
        assert!(
            matches!(arena.inspect(environment), Some(Node::Sym(symbol)) if symbol == SYMBOLS.environment)
        );
        let Some(Node::App(successor, first)) = arena.inspect(numeral) else {
            panic!("expected successor");
        };
        assert!(
            matches!(arena.inspect(successor), Some(Node::Sym(symbol)) if symbol == SYMBOLS.successor)
        );
        let Some(Node::App(successor, zero)) = arena.inspect(first) else {
            panic!("expected second successor");
        };
        assert!(
            matches!(arena.inspect(successor), Some(Node::Sym(symbol)) if symbol == SYMBOLS.successor)
        );
        assert!(
            matches!(arena.inspect(zero), Some(Node::Sym(symbol)) if symbol == SYMBOLS.numeral_zero)
        );
    }
}
