//! Compile independent guarded Boolean coordinates into one factor per slot.

use crate::{
    finite_factors::{restrict_factor, unrestricted, BoolDomain},
    finite_source::{binary_sort, span_tests, symbol, variable, Symbols},
    sort_decision::Declaration,
    span::Span,
    store::{Node, Store, TermId},
};

// Allow 64 binary digits and the terminal V0. The variable reader also
// rejects indices that exceed the current machine's word width.
pub(crate) const VARIABLE_FUEL: usize = 65;

pub struct Product {
    factors: Vec<BoolDomain>,
}

impl Product {
    pub(crate) fn from_factors(factors: Vec<BoolDomain>) -> Self {
        Self { factors }
    }

    /// The complete product, in the source tuple's coordinate order.
    pub fn factors(&self) -> &[BoolDomain] {
        &self.factors
    }

    /// Restrict one coordinate in place. Out-of-range indices are rejected
    /// without changing any factor. Conflicts leave an empty factor.
    pub fn restrict_at(&mut self, index: usize, value: bool) -> bool {
        if index >= self.factors.len() {
            return false;
        }
        let factor = &mut self.factors[index];
        *factor = restrict_factor(*factor, Some(value));
        true
    }
}

pub enum Report {
    Complete(Product),
    Unsupported,
    CapacityLimit,
}

fn read_pin(arena: &mut Store, term: TermId, symbols: Symbols) -> Option<(usize, bool)> {
    let Some(Node::App(head, literal)) = arena.inspect(term) else {
        return None;
    };
    let Some(Node::App(operator, variable_term)) = arena.inspect(head) else {
        return None;
    };
    if !symbol(arena, operator, symbols.ne) {
        return None;
    }
    let Some(index) = variable(arena, variable_term, VARIABLE_FUEL) else {
        return None;
    };
    match arena.inspect(literal) {
        Some(Node::Sym(found)) if found == symbols.bit0 => Some((index, true)),
        Some(Node::Sym(found)) if found == symbols.bit1 => Some((index, false)),
        _ => None,
    }
}

fn apply_pins(
    arena: &mut Store,
    mut list: TermId,
    symbols: Symbols,
    product: &mut Product,
) -> bool {
    loop {
        match arena.inspect(list) {
            Some(Node::Nil) => return true,
            Some(Node::App(term, rest)) => {
                let Some((index, value)) = read_pin(arena, term, symbols) else {
                    return false;
                };
                if !product.restrict_at(index, value) {
                    return false;
                }
                list = rest;
            }
            _ => return false,
        }
    }
}

/// Recognize a guarded tuple span under its source sort table. A completed
/// report covers every satisfying tuple, including unrestricted coordinates.
pub fn try_product(
    arena: &mut Store,
    sorts: &[Declaration],
    span: Span,
    symbols: Symbols,
    inputs: usize,
    coordinate_capacity: usize,
) -> Report {
    if inputs > coordinate_capacity {
        return Report::CapacityLimit;
    }
    if !binary_sort(sorts, symbols) {
        return Report::Unsupported;
    }
    let Some(tests) = span_tests(arena, span, symbols, inputs, VARIABLE_FUEL) else {
        return Report::Unsupported;
    };
    let mut product = Product {
        factors: unrestricted(inputs),
    };
    if apply_pins(arena, tests, symbols, &mut product) {
        Report::Complete(product)
    } else {
        Report::Unsupported
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        finite_factors::{is_empty, singleton},
        sort_decision::Case,
    };

    const SYMBOLS: Symbols = Symbols {
        tuple: 0,
        unit: 1,
        bit: 2,
        bit0: 3,
        bit1: 4,
        ne: 5,
    };

    fn sorts() -> [Declaration; 1] {
        [Declaration {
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
        }]
    }

    fn variable_id(arena: &mut Store, index: usize) -> TermId {
        if index == 0 {
            return arena.root();
        }
        let previous = variable_id(arena, index / 2);
        if index % 2 == 0 {
            arena.alloc(Node::VL(previous))
        } else {
            arena.alloc(Node::VR(previous))
        }
    }

    fn guarded(arena: &mut Store, width: usize, pins: &[(usize, bool)], coupled: bool) -> Span {
        let mut left = arena.alloc(Node::Sym(SYMBOLS.tuple));
        let right = arena.alloc(Node::Sym(SYMBOLS.unit));
        let sort = arena.alloc(Node::Sym(SYMBOLS.bit));
        let ne = arena.alloc(Node::Sym(SYMBOLS.ne));
        let vars: Vec<_> = (0..width).map(|index| variable_id(arena, index)).collect();
        for var in &vars {
            left = arena.alloc(Node::App(left, *var));
        }
        let mut list = arena.alloc(Node::Nil);
        if coupled {
            let head = arena.alloc(Node::App(ne, vars[0]));
            let test = arena.alloc(Node::App(head, vars[1]));
            list = arena.alloc(Node::App(test, list));
        }
        for &(index, bit) in pins.iter().rev() {
            let opposite = if bit { SYMBOLS.bit0 } else { SYMBOLS.bit1 };
            let opposite = arena.alloc(Node::Sym(opposite));
            let head = arena.alloc(Node::App(ne, vars[index]));
            let test = arena.alloc(Node::App(head, opposite));
            list = arena.alloc(Node::App(test, list));
        }
        for var in vars.iter().rev() {
            let guard = arena.alloc(Node::App(sort, *var));
            list = arena.alloc(Node::App(guard, list));
        }
        Span {
            l: left,
            r: right,
            c: list,
        }
    }

    #[test]
    fn compiles_and_restricts_an_eighty_coordinate_product_in_place() {
        let mut arena = Store::new();
        let span = guarded(&mut arena, 80, &[], false);
        assert!(matches!(
            try_product(&mut arena, &sorts(), span, SYMBOLS, 80, 79),
            Report::CapacityLimit
        ));
        let Report::Complete(mut product) =
            try_product(&mut arena, &sorts(), span, SYMBOLS, 80, 80)
        else {
            panic!("the unrestricted tuple has a compact product");
        };
        assert_eq!(product.factors().len(), 80);
        assert!(!is_empty(product.factors()));
        assert!(singleton(product.factors()).is_none());
        let slots = product.factors().as_ptr();
        let values: Vec<_> = (0..80).map(|index| index % 2 == 0).collect();
        for (index, &bit) in values.iter().enumerate() {
            assert!(product.restrict_at(index, bit));
        }
        assert!(!product.restrict_at(80, false));
        assert_eq!(product.factors().as_ptr(), slots);
        assert_eq!(singleton(product.factors()), Some(values));
    }

    #[test]
    fn compiles_source_pins_and_conflicts_and_declines_coupled_constraints() {
        let mut arena = Store::new();
        let fixed = guarded(&mut arena, 2, &[(1, true), (0, false)], false);
        let Report::Complete(product) = try_product(&mut arena, &sorts(), fixed, SYMBOLS, 2, 2)
        else {
            panic!("both coordinates are locally pinned");
        };
        assert_eq!(singleton(product.factors()), Some(vec![false, true]));
        let conflict = guarded(&mut arena, 2, &[(0, true), (0, false)], false);
        let Report::Complete(product) = try_product(&mut arena, &sorts(), conflict, SYMBOLS, 2, 2)
        else {
            panic!("a contradictory pin batch is a valid empty product");
        };
        assert!(is_empty(product.factors()));
        let coupled = guarded(&mut arena, 2, &[], true);
        assert!(matches!(
            try_product(&mut arena, &sorts(), coupled, SYMBOLS, 2, 2),
            Report::Unsupported
        ));
    }
}
