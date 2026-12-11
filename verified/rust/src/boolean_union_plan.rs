//! Compile legal source unions of Boolean tuple endpoints into product slots.

use crate::{
    eval::Expr,
    finite_factors::BoolDomain,
    finite_product_plan::{Product, Report, VARIABLE_FUEL},
    finite_source::{symbol, tuple, variable, Symbols},
    span::Span,
    store::{Node, Store, TermId},
};

fn coordinate_atom(
    arena: &mut Store,
    term: TermId,
    position: usize,
    index: usize,
    literal: u32,
) -> bool {
    if position == index {
        return symbol(arena, term, literal);
    }
    match variable(arena, term, VARIABLE_FUEL) {
        Some(variable_index) => variable_index == position,
        None => false,
    }
}

fn tuple_literal(
    arena: &mut Store,
    mut term: TermId,
    root: u32,
    mut remaining: usize,
    index: usize,
    literal: u32,
) -> bool {
    while remaining != 0 {
        let Some(Node::App(prefix, last)) = arena.inspect(term) else {
            return false;
        };
        let position = remaining - 1;
        if !coordinate_atom(arena, last, position, index, literal) {
            return false;
        }
        term = prefix;
        remaining = position;
    }
    symbol(arena, term, root)
}

fn tail_is_unit(arena: &mut Store, span: Span, unit: u32) -> bool {
    if !symbol(arena, span.r, unit) {
        return false;
    }
    matches!(arena.inspect(span.c), Some(Node::Nil))
}

fn literal_span(
    arena: &mut Store,
    query: &Expr,
    symbols: Symbols,
    inputs: usize,
    index: usize,
    bit: bool,
) -> bool {
    let Expr::Span(span) = query else {
        return false;
    };
    let literal = if bit { symbols.bit1 } else { symbols.bit0 };
    tuple_literal(arena, span.l, symbols.tuple, inputs, index, literal)
        && tail_is_unit(arena, *span, symbols.unit)
}

fn opposing_literals(
    arena: &mut Store,
    zero: &Expr,
    one: &Expr,
    symbols: Symbols,
    inputs: usize,
    index: usize,
) -> bool {
    literal_span(arena, zero, symbols, inputs, index, false)
        && literal_span(arena, one, symbols, inputs, index, true)
}

fn read_slot(
    arena: &mut Store,
    query: &Expr,
    symbols: Symbols,
    inputs: usize,
    index: usize,
) -> Option<BoolDomain> {
    match query {
        Expr::Or(zero, one) => {
            if opposing_literals(arena, zero, one, symbols, inputs, index) {
                Some(BoolDomain::Both)
            } else {
                None
            }
        }
        Expr::And(zero, one) => {
            if opposing_literals(arena, zero, one, symbols, inputs, index) {
                Some(BoolDomain::Empty)
            } else {
                None
            }
        }
        Expr::Span(_) => {
            if literal_span(arena, query, symbols, inputs, index, false) {
                Some(BoolDomain::OnlyFalse)
            } else if literal_span(arena, query, symbols, inputs, index, true) {
                Some(BoolDomain::OnlyTrue)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn wildcard(arena: &mut Store, query: &Expr, symbols: Symbols, inputs: usize) -> bool {
    let Expr::Span(span) = query else {
        return false;
    };
    tuple(arena, span.l, symbols.tuple, inputs, VARIABLE_FUEL)
        && tail_is_unit(arena, *span, symbols.unit)
}

/// Recognize the ordered meet of canonical coordinate unions or pins. Each
/// successful coordinate appends exactly one domain descriptor. The final
/// wildcard endpoint closes the shape check without any sort lookups.
pub fn try_product(
    arena: &mut Store,
    mut query: &Expr,
    symbols: Symbols,
    inputs: usize,
    coordinate_capacity: usize,
) -> Report {
    if inputs > coordinate_capacity {
        return Report::CapacityLimit;
    }
    let mut factors = Vec::new();
    while factors.len() < inputs {
        let Expr::And(condition, rest) = query else {
            return Report::Unsupported;
        };
        let Some(factor) = read_slot(arena, condition, symbols, inputs, factors.len()) else {
            return Report::Unsupported;
        };
        factors.push(factor);
        query = rest;
    }
    if wildcard(arena, query, symbols, inputs) {
        Report::Complete(Product::from_factors(factors))
    } else {
        Report::Unsupported
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        answer::{start_product, Family, ProductConfig, Start},
        eval::{Answers, Unfolding},
        finite_factors::{is_empty, singleton},
        optimization_plan::Config,
        search::SearchStep,
    };

    const SYMBOLS: Symbols = Symbols {
        tuple: 0,
        unit: 1,
        bit: 2,
        bit0: 3,
        bit1: 4,
        ne: 5,
    };

    fn variable_id(arena: &mut Store, index: usize) -> TermId {
        if index == 0 {
            return arena.root();
        }
        let parent = variable_id(arena, index / 2);
        if index % 2 == 0 {
            arena.alloc(Node::VL(parent))
        } else {
            arena.alloc(Node::VR(parent))
        }
    }

    fn source_span(arena: &mut Store, width: usize, pinned: Option<(usize, bool)>) -> Expr {
        let mut left = arena.alloc(Node::Sym(SYMBOLS.tuple));
        for index in 0..width {
            let term = match pinned {
                Some((i, bit)) if i == index => {
                    let id = if bit { SYMBOLS.bit1 } else { SYMBOLS.bit0 };
                    arena.alloc(Node::Sym(id))
                }
                _ => variable_id(arena, index),
            };
            left = arena.alloc(Node::App(left, term));
        }
        let right = arena.alloc(Node::Sym(SYMBOLS.unit));
        let constraints = arena.alloc(Node::Nil);
        Expr::Span(Span {
            l: left,
            r: right,
            c: constraints,
        })
    }

    fn source_query(arena: &mut Store, factors: &[BoolDomain]) -> Expr {
        let width = factors.len();
        let mut tail = source_span(arena, width, None);
        for (index, factor) in factors.iter().enumerate().rev() {
            let zero = source_span(arena, width, Some((index, false)));
            let one = source_span(arena, width, Some((index, true)));
            let condition = match factor {
                BoolDomain::Both => Expr::Or(Box::new(zero), Box::new(one)),
                BoolDomain::OnlyFalse => zero,
                BoolDomain::OnlyTrue => one,
                BoolDomain::Empty => Expr::And(Box::new(zero), Box::new(one)),
            };
            tail = Expr::And(Box::new(condition), Box::new(tail));
        }
        tail
    }

    #[test]
    fn compiles_a_forty_eight_coordinate_product_without_a_sort_table() {
        let mut arena = Store::new();
        let query = source_query(&mut arena, &[BoolDomain::Both; 48]);
        let Report::Complete(mut product) = try_product(&mut arena, &query, SYMBOLS, 48, 48) else {
            panic!("the legal union query should have a complete product");
        };
        assert_eq!(product.factors().len(), 48);
        assert!(!is_empty(product.factors()));
        assert_eq!(singleton(product.factors()), None);
        let bits: Vec<_> = (0..48).map(|i| i % 2 == 0).collect();
        for (i, &bit) in bits.iter().enumerate() {
            assert!(product.restrict_at(i, bit));
        }
        assert_eq!(singleton(product.factors()), Some(bits));
    }

    #[test]
    fn distinguishes_capacity_conflict_and_outside_source_shapes() {
        let mut arena = Store::new();
        let query = source_query(&mut arena, &[BoolDomain::Empty, BoolDomain::OnlyFalse]);
        let Report::Complete(product) = try_product(&mut arena, &query, SYMBOLS, 2, 2) else {
            panic!("the opposing endpoints are a certified empty factor");
        };
        assert!(is_empty(product.factors()));
        assert!(matches!(
            try_product(&mut arena, &query, SYMBOLS, 2, 1),
            Report::CapacityLimit
        ));
        let outside = arena.alloc(Node::Sym(7));
        let nil = arena.alloc(Node::Nil);
        let foreign = Expr::Span(Span {
            l: outside,
            r: outside,
            c: nil,
        });
        let enlarged = Expr::Or(Box::new(query), Box::new(foreign));
        assert!(matches!(
            try_product(&mut arena, &enlarged, SYMBOLS, 2, 2),
            Report::Unsupported
        ));
    }

    #[test]
    fn public_entry_reports_all_forty_eight_coordinates_without_enumerating_tuples() {
        let mut arena = Store::new();
        let mut factors = [BoolDomain::Both; 48];
        factors[31] = BoolDomain::OnlyTrue;
        let query = source_query(&mut arena, &factors);
        let config = ProductConfig { symbols: SYMBOLS, inputs: 48, coordinate_capacity: 48 };
        let Start::Complete(complete) = start_product(Unfolding::new(arena, vec![]), query, config)
        else {
            panic!("valid legal union should publish a complete compact product");
        };
        let Family::BooleanProduct(product) = complete.family() else {
            panic!("expected a Boolean product");
        };
        assert_eq!(product.factors().len(), 48);
        assert_eq!(complete.is_empty(0), Ok(false));
        assert_eq!(complete.accepts_tuple(&[true; 48]), Some(true));
        assert_eq!(complete.accepts_tuple(&[false; 48]), Some(false));
        assert_eq!(complete.accepts_tuple(&[true; 47]), Some(false));

        let mut arena = Store::new();
        let query = source_query(&mut arena, &[BoolDomain::Both; 48]);
        assert!(matches!(
            start_product(
                Unfolding::new(arena, vec![]),
                query,
                ProductConfig { coordinate_capacity: 47, ..config },
            ),
            Start::Pending(_)
        ));
        assert!(matches!(
            start_product(Unfolding::new(Store::new(), vec![]), Expr::Call(0), config),
            Start::Invalid(_)
        ));
    }

    #[test]
    fn resumes_the_original_query_after_a_product_capacity_refusal() {
        let mut arena = Store::new();
        let query = source_query(&mut arena, &[BoolDomain::Both; 2]);
        let config = ProductConfig { symbols: SYMBOLS, inputs: 2, coordinate_capacity: 1 };
        let Start::Pending(cursor) = start_product(Unfolding::new(arena, vec![]), query, config)
        else {
            panic!("the limited product attempt should preserve the original query");
        };
        let plan = Config { root_fuel: 0, pair_capacity: 0, boolean: None, word: None };
        let SearchStep::Complete { depth: 0, mut answers, .. } = cursor.advance_optimized(&[], plan)
        else {
            panic!("the fallback should complete the finite query in its first round");
        };
        let mut count = 0;
        while let Answers::Cons(_, rest) = answers {
            count += 1;
            answers = *rest;
        }
        assert_eq!(count, 4);
    }
}
