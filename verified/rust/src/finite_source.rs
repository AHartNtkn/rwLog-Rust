//! Compile guarded Boolean tuple queries to the checked finite solver.

use crate::{
    eval::Expr,
    finite_solver::{solve, validate, CircuitError, Gate},
    sort_decision::{declaration, Declaration},
    span::Span,
    store::{Node, Store, TermId},
};

#[derive(Clone, Copy)]
pub struct Symbols {
    pub tuple: u32,
    pub unit: u32,
    pub bit: u32,
    pub bit0: u32,
    pub bit1: u32,
    pub ne: u32,
}

#[derive(Clone, Copy)]
pub enum Declined {
    Unsupported,
    CapacityLimit,
}

pub enum Decision {
    Unsupported,
    CapacityLimit,
    Refuted,
    Witness(Vec<bool>),
}

pub(crate) fn binary_sort(sorts: &[Declaration], symbols: Symbols) -> bool {
    let Some(decl) = declaration(sorts, symbols.bit) else {
        return false;
    };
    if decl.default.is_some() || decl.cases.len() != 2 {
        return false;
    }
    let zero = &decl.cases[0];
    let one = &decl.cases[1];
    zero.constructor == symbols.bit0
        && zero.children.len() == 0
        && one.constructor == symbols.bit1
        && one.children.len() == 0
}

pub(crate) fn symbol(arena: &mut Store, term: TermId, expected: u32) -> bool {
    match arena.inspect(term) {
        Some(Node::Sym(found)) => found == expected,
        _ => false,
    }
}

// Each recursive call consumes one binary digit. Reject numbers beyond the
// machine word before doubling the recursive result.
pub(crate) fn variable(arena: &mut Store, term: TermId, remaining: usize) -> Option<usize> {
    if remaining == 0 {
        return None;
    }
    match arena.inspect(term) {
        Some(Node::V0) => Some(0),
        Some(Node::VL(parent)) => {
            let Some(value) = variable(arena, parent, remaining - 1) else {
                return None;
            };
            if value <= usize::MAX / 2 {
                Some(2 * value)
            } else {
                None
            }
        }
        Some(Node::VR(parent)) => {
            let Some(value) = variable(arena, parent, remaining - 1) else {
                return None;
            };
            if value <= usize::MAX / 2 {
                Some(2 * value + 1)
            } else {
                None
            }
        }
        _ => None,
    }
}

pub(crate) fn tuple(
    arena: &mut Store,
    mut term: TermId,
    root: u32,
    mut inputs: usize,
    fuel: usize,
) -> bool {
    while inputs != 0 {
        let Some(Node::App(prefix, last)) = arena.inspect(term) else {
            return false;
        };
        let last_index = inputs - 1;
        match variable(arena, last, fuel) {
            Some(index) if index == last_index => {
                term = prefix;
                inputs = last_index;
            }
            _ => return false,
        }
    }
    symbol(arena, term, root)
}

pub(crate) fn guards(
    arena: &mut Store,
    mut list: TermId,
    sort: u32,
    mut next: usize,
    inputs: usize,
    fuel: usize,
) -> Option<TermId> {
    while next < inputs {
        let Some(Node::App(guard, rest)) = arena.inspect(list) else {
            return None;
        };
        let Some(Node::App(head, term)) = arena.inspect(guard) else {
            return None;
        };
        if !symbol(arena, head, sort) {
            return None;
        }
        match variable(arena, term, fuel) {
            Some(index) if index == next => {
                list = rest;
                next += 1;
            }
            _ => return None,
        }
    }
    Some(list)
}

pub(crate) fn span_tests(
    arena: &mut Store,
    span: Span,
    symbols: Symbols,
    inputs: usize,
    fuel: usize,
) -> Option<TermId> {
    if !tuple(arena, span.l, symbols.tuple, inputs, fuel) || !symbol(arena, span.r, symbols.unit) {
        return None;
    }
    guards(arena, span.c, symbols.bit, 0, inputs, fuel)
}

fn operand(arena: &mut Store, term: TermId, symbols: Symbols, inputs: usize) -> Option<Gate> {
    match arena.inspect(term) {
        Some(Node::Sym(found)) => {
            if found == symbols.bit0 {
                Some(Gate::Const(false))
            } else if found == symbols.bit1 {
                Some(Gate::Const(true))
            } else {
                None
            }
        }
        _ => match variable(arena, term, 7) {
            Some(index) if index < inputs => Some(Gate::Input(index)),
            _ => None,
        },
    }
}

pub(crate) fn push(gates: &mut Vec<Gate>, capacity: usize, gate: Gate) -> Result<usize, Declined> {
    let index = gates.len();
    if index >= capacity {
        return Err(Declined::CapacityLimit);
    }
    gates.push(gate);
    Ok(index)
}

fn disequality(
    arena: &mut Store,
    term: TermId,
    symbols: Symbols,
    inputs: usize,
    gates: &mut Vec<Gate>,
    capacity: usize,
) -> Result<usize, Declined> {
    let Some(Node::App(head, right)) = arena.inspect(term) else {
        return Err(Declined::Unsupported);
    };
    let Some(Node::App(op, left)) = arena.inspect(head) else {
        return Err(Declined::Unsupported);
    };
    if !symbol(arena, op, symbols.ne) {
        return Err(Declined::Unsupported);
    }
    let Some(left) = operand(arena, left, symbols, inputs) else {
        return Err(Declined::Unsupported);
    };
    let Some(right) = operand(arena, right, symbols, inputs) else {
        return Err(Declined::Unsupported);
    };
    let left = push(gates, capacity, left)?;
    let right = push(gates, capacity, right)?;
    push(gates, capacity, Gate::Xor(left, right))
}

pub(crate) fn tests(
    arena: &mut Store,
    list: TermId,
    symbols: Symbols,
    inputs: usize,
    gates: &mut Vec<Gate>,
    capacity: usize,
) -> Result<usize, Declined> {
    match arena.inspect(list) {
        Some(Node::Nil) => push(gates, capacity, Gate::Const(true)),
        Some(Node::App(term, rest)) => {
            let head = disequality(arena, term, symbols, inputs, gates, capacity)?;
            let tail = tests(arena, rest, symbols, inputs, gates, capacity)?;
            push(gates, capacity, Gate::Conj(head, tail))
        }
        _ => Err(Declined::Unsupported),
    }
}

fn compile_span(
    arena: &mut Store,
    span: Span,
    symbols: Symbols,
    inputs: usize,
    gates: &mut Vec<Gate>,
    capacity: usize,
) -> Result<usize, Declined> {
    let Some(tests_list) = span_tests(arena, span, symbols, inputs, 7) else {
        return Err(Declined::Unsupported);
    };
    tests(arena, tests_list, symbols, inputs, gates, capacity)
}

fn compile_expr(
    arena: &mut Store,
    query: &Expr,
    symbols: Symbols,
    inputs: usize,
    gates: &mut Vec<Gate>,
    capacity: usize,
) -> Result<usize, Declined> {
    match query {
        Expr::Zero => push(gates, capacity, Gate::Const(false)),
        Expr::Span(span) => compile_span(arena, *span, symbols, inputs, gates, capacity),
        Expr::And(left, right) => {
            let a = compile_expr(arena, left, symbols, inputs, gates, capacity)?;
            let b = compile_expr(arena, right, symbols, inputs, gates, capacity)?;
            push(gates, capacity, Gate::Conj(a, b))
        }
        Expr::Or(left, right) => {
            let a = compile_expr(arena, left, symbols, inputs, gates, capacity)?;
            let b = compile_expr(arena, right, symbols, inputs, gates, capacity)?;
            let na = push(gates, capacity, Gate::Neg(a))?;
            let nb = push(gates, capacity, Gate::Neg(b))?;
            let conjunction = push(gates, capacity, Gate::Conj(na, nb))?;
            push(gates, capacity, Gate::Neg(conjunction))
        }
        _ => Err(Declined::Unsupported),
    }
}

/// Decide existence for the guarded Boolean tuple fragment. Width and gate
/// limits are recoverable, and `Refuted` reports a solved empty query. A
/// witness is a single satisfying assignment in tuple coordinate order.
pub fn try_decide(
    arena: &mut Store,
    sorts: &[Declaration],
    query: &Expr,
    symbols: Symbols,
    inputs: usize,
    gate_capacity: usize,
) -> Decision {
    if inputs > 63 {
        return Decision::CapacityLimit;
    }
    if !binary_sort(sorts, symbols) {
        return Decision::Unsupported;
    }
    let mut gates = Vec::new();
    let output = match compile_expr(arena, query, symbols, inputs, &mut gates, gate_capacity) {
        Ok(output) => output,
        Err(Declined::Unsupported) => return Decision::Unsupported,
        Err(Declined::CapacityLimit) => return Decision::CapacityLimit,
    };
    let circuit = match validate(inputs, &gates, output) {
        Ok(circuit) => circuit,
        Err(CircuitError::WidthLimit) => return Decision::CapacityLimit,
        Err(_) => return Decision::Unsupported,
    };
    match solve(circuit).0 {
        Some(bits) => Decision::Witness(bits),
        None => Decision::Refuted,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sort_decision::Case;

    const SYMBOLS: Symbols = Symbols {
        tuple: 0,
        unit: 1,
        bit: 2,
        bit0: 3,
        bit1: 4,
        ne: 5,
    };

    fn exact_sort() -> Declaration {
        Declaration {
            name: SYMBOLS.bit,
            cases: vec![
                Case {
                    constructor: SYMBOLS.bit0,
                    children: vec![],
                },
                Case {
                    constructor: SYMBOLS.bit1,
                    children: vec![],
                },
            ],
            default: None,
        }
    }

    fn binary(arena: &mut Store, op: u32, left: TermId, right: TermId) -> TermId {
        let symbol = arena.alloc(Node::Sym(op));
        let head = arena.alloc(Node::App(symbol, left));
        arena.alloc(Node::App(head, right))
    }

    fn guarded_span(arena: &mut Store, tests: &[TermId]) -> Expr {
        let x = arena.root();
        let y = arena.alloc(Node::VR(x));
        let left = binary(arena, SYMBOLS.tuple, x, y);
        let right = arena.alloc(Node::Sym(SYMBOLS.unit));
        let sort = arena.alloc(Node::Sym(SYMBOLS.bit));
        let gx = arena.alloc(Node::App(sort, x));
        let gy = arena.alloc(Node::App(sort, y));
        let mut list = arena.alloc(Node::Nil);
        for test in tests.iter().rev() {
            list = arena.alloc(Node::App(*test, list));
        }
        list = arena.alloc(Node::App(gy, list));
        list = arena.alloc(Node::App(gx, list));
        Expr::Span(Span {
            l: left,
            r: right,
            c: list,
        })
    }

    #[test]
    fn computes_sat_and_unsat_parity_with_index_pins() {
        let mut arena = Store::new();
        let sorts = [exact_sort()];
        let x = arena.root();
        let y = arena.alloc(Node::VR(x));
        let one = arena.alloc(Node::Sym(SYMBOLS.bit1));
        let parity = binary(&mut arena, SYMBOLS.ne, x, y);
        let pin_x_false = binary(&mut arena, SYMBOLS.ne, x, one);
        let pin_y_false = binary(&mut arena, SYMBOLS.ne, y, one);
        let sat = Expr::And(
            Box::new(guarded_span(&mut arena, &[parity])),
            Box::new(guarded_span(&mut arena, &[pin_x_false])),
        );
        let unsat = Expr::And(
            Box::new(guarded_span(&mut arena, &[parity])),
            Box::new(guarded_span(&mut arena, &[pin_x_false, pin_y_false])),
        );
        let Decision::Witness(bits) = try_decide(&mut arena, &sorts, &sat, SYMBOLS, 2, 20) else {
            panic!("expected a satisfying assignment");
        };
        assert_eq!(bits, [false, true]);
        assert!(matches!(
            try_decide(&mut arena, &sorts, &unsat, SYMBOLS, 2, 20),
            Decision::Refuted
        ));
        assert!(matches!(
            try_decide(&mut arena, &sorts, &unsat, SYMBOLS, 2, 5),
            Decision::CapacityLimit
        ));
        assert!(matches!(
            try_decide(&mut arena, &sorts, &sat, SYMBOLS, 64, 20),
            Decision::CapacityLimit
        ));
    }

    #[test]
    fn declines_outside_witness_and_wrong_first_declaration() {
        let mut arena = Store::new();
        let outside = arena.alloc(Node::Sym(99));
        let unit = arena.alloc(Node::Sym(SYMBOLS.unit));
        let nil = arena.alloc(Node::Nil);
        let branch = Expr::Span(Span {
            l: outside,
            r: unit,
            c: nil,
        });
        let query = Expr::Or(Box::new(Expr::Zero), Box::new(branch));
        assert!(matches!(
            try_decide(&mut arena, &[exact_sort()], &query, SYMBOLS, 2, 20),
            Decision::Unsupported
        ));
        let mut wrong = exact_sort();
        wrong.cases.reverse();
        assert!(matches!(
            try_decide(
                &mut arena,
                &[wrong, exact_sort()],
                &Expr::Zero,
                SYMBOLS,
                2,
                20
            ),
            Decision::Unsupported
        ));
    }
}
