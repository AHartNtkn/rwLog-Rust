//! Decide coupled disequalities over a certified source Boolean product.

use crate::{
    boolean_union_plan,
    eval::Expr,
    finite_factors::BoolDomain,
    finite_product_plan::{Product, Report},
    finite_solver::{solve, validate, CircuitError, Gate, MAX_INPUTS},
    finite_source::{push, symbol, tests, tuple, Decision, Declined, Symbols},
    span::Span,
    store::Store,
};

/// Count the gate records built and partial circuit evaluations performed
/// by this attempt. Arena accesses retain the store's existing tick counter.
pub struct Work {
    pub gate_rows: usize,
    pub visits: u64,
}

pub(crate) const NO_WORK: Work = Work {
    gate_rows: 0,
    visits: 0,
};

fn slot_gate(
    domain: BoolDomain,
    index: usize,
    gates: &mut Vec<Gate>,
    capacity: usize,
) -> Result<usize, Declined> {
    match domain {
        BoolDomain::Both => push(gates, capacity, Gate::Const(true)),
        BoolDomain::Empty => push(gates, capacity, Gate::Const(false)),
        BoolDomain::OnlyTrue => push(gates, capacity, Gate::Input(index)),
        BoolDomain::OnlyFalse => {
            let input = push(gates, capacity, Gate::Input(index))?;
            push(gates, capacity, Gate::Neg(input))
        }
    }
}

fn product_gates(
    factors: &[BoolDomain],
    gates: &mut Vec<Gate>,
    capacity: usize,
) -> Result<usize, Declined> {
    let mut output = push(gates, capacity, Gate::Const(true))?;
    let mut index = factors.len();
    loop {
        if index == 0 {
            break Ok(output);
        }
        index -= 1;
        let coordinate = match slot_gate(factors[index], index, gates, capacity) {
            Ok(coordinate) => coordinate,
            Err(error) => break Err(error),
        };
        match push(gates, capacity, Gate::Conj(coordinate, output)) {
            Ok(next) => output = next,
            Err(error) => break Err(error),
        }
    }
}

fn compile_tests(
    arena: &mut Store,
    span: Span,
    symbols: Symbols,
    inputs: usize,
    gates: &mut Vec<Gate>,
    capacity: usize,
) -> Result<usize, Declined> {
    if !tuple(arena, span.l, symbols.tuple, inputs, 7) || !symbol(arena, span.r, symbols.unit) {
        return Err(Declined::Unsupported);
    }
    tests(arena, span.c, symbols, inputs, gates, capacity)
}

fn compile_gates(
    arena: &mut Store,
    product: Product,
    span: Span,
    symbols: Symbols,
    inputs: usize,
    gates: &mut Vec<Gate>,
    capacity: usize,
) -> Result<usize, Declined> {
    let guard = product_gates(product.factors(), gates, capacity)?;
    let residual = compile_tests(arena, span, symbols, inputs, gates, capacity)?;
    push(gates, capacity, Gate::Conj(guard, residual))
}

/// Decide a meet of a full source-domain expression and a tuple-shaped
/// disequality span. Unsupported shapes and exhausted resources are distinct.
pub fn try_decide(
    arena: &mut Store,
    query: &Expr,
    symbols: Symbols,
    inputs: usize,
    gate_capacity: usize,
) -> (Decision, Work) {
    if inputs > MAX_INPUTS {
        return (Decision::CapacityLimit, NO_WORK);
    }
    let Expr::And(domain, tests) = query else {
        return (Decision::Unsupported, NO_WORK);
    };
    let Expr::Span(span) = &**tests else {
        return (Decision::Unsupported, NO_WORK);
    };
    let product = match boolean_union_plan::try_product(arena, domain, symbols, inputs, inputs) {
        Report::Complete(product) => product,
        Report::Unsupported => return (Decision::Unsupported, NO_WORK),
        Report::CapacityLimit => return (Decision::CapacityLimit, NO_WORK),
    };
    let mut gates = Vec::new();
    let result = compile_gates(
        arena,
        product,
        *span,
        symbols,
        inputs,
        &mut gates,
        gate_capacity,
    );
    let mut work = Work {
        gate_rows: gates.len(),
        visits: 0,
    };
    let output = match result {
        Ok(output) => output,
        Err(Declined::CapacityLimit) => return (Decision::CapacityLimit, work),
        Err(Declined::Unsupported) => return (Decision::Unsupported, work),
    };
    let circuit = match validate(inputs, &gates, output) {
        Ok(circuit) => circuit,
        Err(CircuitError::WidthLimit) => return (Decision::CapacityLimit, work),
        Err(_) => return (Decision::Unsupported, work),
    };
    let (witness, visits) = solve(circuit);
    work.visits = visits;
    match witness {
        Some(bits) => (Decision::Witness(bits), work),
        None => (Decision::Refuted, work),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        eval::{Answers, Unfolding},
        search::{BooleanConfig, Search, SearchInit, SearchStep},
        store::{Node, TermId},
    };

    const SYMBOLS: Symbols = Symbols {
        tuple: 0,
        unit: 1,
        bit: 2,
        bit0: 3,
        bit1: 4,
        ne: 5,
    };

    fn span(arena: &mut Store, a: TermId, b: TermId, tag: TermId, constraints: TermId) -> Expr {
        let tuple = arena.alloc(Node::Sym(SYMBOLS.tuple));
        let first = arena.alloc(Node::App(tuple, a));
        let left = arena.alloc(Node::App(first, b));
        Expr::Span(Span {
            l: left,
            r: tag,
            c: constraints,
        })
    }

    fn disequality(arena: &mut Store, a: TermId, b: TermId, rest: TermId) -> TermId {
        let ne = arena.alloc(Node::Sym(SYMBOLS.ne));
        let head = arena.alloc(Node::App(ne, a));
        let constraint = arena.alloc(Node::App(head, b));
        arena.alloc(Node::App(constraint, rest))
    }

    fn query(arena: &mut Store, conflicting: bool) -> Expr {
        let x = arena.root();
        let y = arena.alloc(Node::VR(x));
        let bit0 = arena.alloc(Node::Sym(SYMBOLS.bit0));
        let bit1 = arena.alloc(Node::Sym(SYMBOLS.bit1));
        let tag = arena.alloc(Node::Sym(SYMBOLS.unit));
        let nil = arena.alloc(Node::Nil);
        let wildcard = span(arena, x, y, tag, nil);
        let x_choice = Expr::Or(
            Box::new(span(arena, bit0, y, tag, nil)),
            Box::new(span(arena, bit1, y, tag, nil)),
        );
        let y_choice = Expr::Or(
            Box::new(span(arena, x, bit0, tag, nil)),
            Box::new(span(arena, x, bit1, tag, nil)),
        );
        let domain = Expr::And(
            Box::new(x_choice),
            Box::new(Expr::And(Box::new(y_choice), Box::new(wildcard))),
        );
        let mut tests = nil;
        if conflicting {
            tests = disequality(arena, y, bit1, tests);
        }
        tests = disequality(arena, x, bit1, tests);
        tests = disequality(arena, x, y, tests);
        Expr::And(Box::new(domain), Box::new(span(arena, x, y, tag, tests)))
    }

    #[test]
    fn legal_parity_has_a_witness_or_refutation_with_explicit_work() {
        let mut arena = Store::new();
        let sat = query(&mut arena, false);
        let (Decision::Witness(bits), sat_work) = try_decide(&mut arena, &sat, SYMBOLS, 2, 32)
        else {
            panic!("the legal domain and pin admit a parity witness");
        };
        assert_eq!(bits, [false, true]);
        assert_eq!(sat_work.gate_rows, 15);
        assert!(sat_work.visits > 0);
        let unsat = query(&mut arena, true);
        let (result, unsat_work) = try_decide(&mut arena, &unsat, SYMBOLS, 2, 32);
        assert!(matches!(result, Decision::Refuted));
        assert_eq!(unsat_work.gate_rows, 19);
        assert!(unsat_work.visits > 0);
        let (result, limited) = try_decide(&mut arena, &unsat, SYMBOLS, 2, 7);
        assert!(matches!(result, Decision::CapacityLimit));
        assert_eq!((limited.gate_rows, limited.visits), (7, 0));
        let outside = arena.alloc(Node::Sym(48));
        let nil = arena.alloc(Node::Nil);
        let foreign = Expr::Span(Span {
            l: outside,
            r: outside,
            c: nil,
        });
        let enlarged = Expr::Or(Box::new(unsat), Box::new(foreign));
        let (result, declined) = try_decide(&mut arena, &enlarged, SYMBOLS, 2, 32);
        assert!(matches!(result, Decision::Unsupported));
        assert_eq!((declined.gate_rows, declined.visits), (0, 0));
    }

    #[test]
    fn public_union_search_only_shortcuts_the_refutation() {
        let config = BooleanConfig {
            symbols: SYMBOLS,
            inputs: 2,
            gate_capacity: 32,
        };
        let mut arena = Store::new();
        let unsat = query(&mut arena, true);
        let SearchInit::Ready(state) = Search::new_checked(Unfolding::new(arena, vec![]), unsat)
        else {
            panic!("the empty-sort source has valid syntax");
        };
        let (event, work) = state.advance_boolean_union(config);
        assert!(matches!(
            event,
            SearchStep::Complete {
                depth: 0,
                answers: Answers::Nil,
                ..
            }
        ));
        assert!(work.visits > 0);
        let mut arena = Store::new();
        let sat = query(&mut arena, false);
        let SearchInit::Ready(state) = Search::new_checked(Unfolding::new(arena, vec![]), sat)
        else {
            panic!("the satisfiable query has valid syntax");
        };
        let (event, work) = state.advance_boolean_union(config);
        assert!(matches!(
            event,
            SearchStep::Complete {
                depth: 0,
                answers: Answers::Cons(_, _),
                ..
            }
        ));
        assert!(work.visits > 0);
    }

    #[test]
    fn optimized_search_dispatch_refutes_legal_coupled_source() {
        use crate::optimization_plan::{try_empty, Config};

        let mut arena = Store::new();
        let unsat = query(&mut arena, true);
        let mut boolean = BooleanConfig {
            symbols: SYMBOLS,
            inputs: 2,
            gate_capacity: 7,
        };
        let config = Config {
            root_fuel: 0,
            pair_capacity: 0,
            boolean: Some(boolean),
            word: None,
        };
        assert!(!try_empty(&mut arena, &[], &unsat, &[], config));
        boolean.gate_capacity = 32;
        let config = Config {
            boolean: Some(boolean),
            ..config
        };
        assert!(try_empty(&mut arena, &[], &unsat, &[], config));
        let SearchInit::Ready(state) = Search::new_checked(Unfolding::new(arena, vec![]), unsat)
        else {
            panic!("the legal coupled query has valid syntax");
        };
        assert!(matches!(
            state.advance_optimized(&[], config),
            SearchStep::Complete {
                depth: 0,
                answers: Answers::Nil,
                ..
            }
        ));
    }
}
