//! Checked compact summaries for canonical constant-increment recurrences.

use crate::{
    eval::Expr,
    span::Span,
    store::{Node, Store, TermId},
};

/// Source codes for the numeral terminator and unary successor.
#[derive(Clone, Copy)]
pub struct Symbols {
    pub zero: u32,
    pub successor: u32,
}

/// The exact relation from zero to multiples of one machine-sized stride.
#[derive(Clone, Copy)]
pub struct Summary {
    symbols: Symbols,
    stride: usize,
}

pub enum Compilation {
    Complete(Summary),
    Unsupported,
    CapacityLimit,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Membership {
    Decided(bool),
    CapacityLimit,
}

pub enum Materialization {
    Pair(TermId, TermId),
    Outside,
    CapacityLimit,
}

enum Tower {
    End(usize, TermId),
    Unsupported,
    CapacityLimit,
}

fn is_symbol(arena: &mut Store, term: TermId, code: u32) -> bool {
    matches!(arena.inspect(term), Some(Node::Sym(symbol)) if symbol == code)
}

fn is_variable(arena: &mut Store, term: TermId) -> bool {
    matches!(
        arena.inspect(term),
        Some(Node::V0 | Node::VL(_) | Node::VR(_))
    )
}

fn empty_constraints(arena: &mut Store, term: TermId) -> bool {
    matches!(arena.inspect(term), Some(Node::Nil))
}

/// Walk at most `limit` unary layers and inspect the terminal boundary.
/// At most two arena ticks are used per layer or attempted layer.
fn scan_tower(arena: &mut Store, mut term: TermId, successor: u32, limit: usize) -> Tower {
    let mut depth = 0;
    loop {
        match arena.inspect(term) {
            Some(Node::App(head, argument)) => {
                if !is_symbol(arena, head, successor) {
                    return Tower::Unsupported;
                }
                if depth == limit {
                    return Tower::CapacityLimit;
                }
                depth += 1;
                term = argument;
            }
            Some(_) => return Tower::End(depth, term),
            None => return Tower::Unsupported,
        }
    }
}

fn reads_seed(arena: &mut Store, value: Span, zero: u32) -> bool {
    is_symbol(arena, value.l, zero)
        && is_symbol(arena, value.r, zero)
        && empty_constraints(arena, value.c)
}

fn read_increment(arena: &mut Store, step: Span, symbols: Symbols, limit: usize) -> Compilation {
    if !is_variable(arena, step.l) || !empty_constraints(arena, step.c) {
        return Compilation::Unsupported;
    }
    match scan_tower(arena, step.r, symbols.successor, limit) {
        Tower::End(stride, tail) => {
            if arena.same(step.l, tail) {
                Compilation::Complete(Summary { symbols, stride })
            } else {
                Compilation::Unsupported
            }
        }
        Tower::Unsupported => Compilation::Unsupported,
        Tower::CapacityLimit => Compilation::CapacityLimit,
    }
}

/// Recognize an unconstrained seed followed by a right-linear self-call.
/// The stride limit bounds source constructor conversion.
pub fn try_summary(
    arena: &mut Store,
    definitions: &[Expr],
    query: &Expr,
    symbols: Symbols,
    stride_limit: usize,
) -> Compilation {
    let Expr::Call(name) = query else {
        return Compilation::Unsupported;
    };
    if *name >= definitions.len() {
        return Compilation::Unsupported;
    }
    let Expr::Or(seed, recurrence) = &definitions[*name] else {
        return Compilation::Unsupported;
    };
    let Expr::Span(seed) = &**seed else {
        return Compilation::Unsupported;
    };
    let Expr::Seq(call, edge) = &**recurrence else {
        return Compilation::Unsupported;
    };
    let Expr::Call(recur) = &**call else {
        return Compilation::Unsupported;
    };
    let Expr::Span(step) = &**edge else {
        return Compilation::Unsupported;
    };
    if *name != *recur || !reads_seed(arena, *seed, symbols.zero) {
        return Compilation::Unsupported;
    }
    read_increment(arena, *step, symbols, stride_limit)
}

impl Summary {
    /// Check known numeric endpoints using a single remainder at most.
    pub fn contains(&self, left: usize, right: usize) -> bool {
        left == 0
            && if self.stride == 0 {
                right == 0
            } else {
                right % self.stride == 0
            }
    }

    /// Materialize one chosen family member, after checking the numeral
    /// conversion limit. The compact summary itself allocates no numerals.
    pub fn materialize(
        &self,
        arena: &mut Store,
        right: usize,
        conversion_limit: usize,
    ) -> Materialization {
        if !self.contains(0, right) {
            return Materialization::Outside;
        }
        if right > conversion_limit {
            return Materialization::CapacityLimit;
        }
        let zero = arena.alloc(Node::Sym(self.symbols.zero));
        let successor = arena.alloc(Node::Sym(self.symbols.successor));
        let mut depth = 0;
        let mut term = zero;
        while depth < right {
            term = arena.alloc(Node::App(successor, term));
            depth += 1;
        }
        Materialization::Pair(zero, term)
    }

    /// Decode a bounded arena numeral and check membership in the family.
    /// A refused conversion is separate from a semantic rejection.
    pub fn contains_ground(
        &self,
        arena: &mut Store,
        left: TermId,
        right: TermId,
        conversion_limit: usize,
    ) -> Membership {
        if !is_symbol(arena, left, self.symbols.zero) {
            return Membership::Decided(false);
        }
        match scan_tower(arena, right, self.symbols.successor, conversion_limit) {
            Tower::End(depth, tail) => {
                let correct_base = is_symbol(arena, tail, self.symbols.zero);
                Membership::Decided(correct_base && self.contains(0, depth))
            }
            Tower::Unsupported => Membership::Decided(false),
            Tower::CapacityLimit => Membership::CapacityLimit,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SYMBOLS: Symbols = Symbols {
        zero: 10,
        successor: 11,
    };

    fn tower(arena: &mut Store, tail: TermId, successor: u32, size: usize) -> TermId {
        let head = arena.alloc(Node::Sym(successor));
        let mut result = tail;
        for _ in 0..size {
            result = arena.alloc(Node::App(head, result));
        }
        result
    }

    fn definitions(arena: &mut Store, stride: usize, same: bool) -> [Expr; 1] {
        let zero = arena.alloc(Node::Sym(SYMBOLS.zero));
        let nil = arena.alloc(Node::Nil);
        let root = arena.root();
        let variable = arena.alloc(Node::VR(root));
        let target = tower(
            arena,
            if same { variable } else { root },
            SYMBOLS.successor,
            stride,
        );
        let seed = Expr::Span(Span {
            l: zero,
            r: zero,
            c: nil,
        });
        let edge = Expr::Span(Span {
            l: variable,
            r: target,
            c: nil,
        });
        [Expr::Or(
            Box::new(seed),
            Box::new(Expr::Seq(Box::new(Expr::Call(0)), Box::new(edge))),
        )]
    }

    #[test]
    fn compiles_the_stride_and_bounds_ground_conversion() {
        let mut arena = Store::new();
        let defs = definitions(&mut arena, 4, true);
        assert!(matches!(
            try_summary(&mut arena, &defs, &Expr::Call(0), SYMBOLS, 3),
            Compilation::CapacityLimit
        ));
        let Compilation::Complete(plan) =
            try_summary(&mut arena, &defs, &Expr::Call(0), SYMBOLS, 4)
        else {
            panic!("the named recurrence fits four constructors");
        };
        assert!(plan.contains(0, usize::MAX - 3));
        assert!(!plan.contains(0, usize::MAX));
        assert!(!plan.contains(1, 4));
        let zero = arena.alloc(Node::Sym(SYMBOLS.zero));
        let eight = tower(&mut arena, zero, SYMBOLS.successor, 8);
        let before = arena.ticks();
        assert_eq!(
            plan.contains_ground(&mut arena, zero, eight, 7),
            Membership::CapacityLimit
        );
        assert_eq!(arena.ticks() - before, 17);
        let before = arena.ticks();
        assert_eq!(
            plan.contains_ground(&mut arena, zero, eight, 8),
            Membership::Decided(true)
        );
        assert_eq!(arena.ticks() - before, 19);
        let before = arena.ticks();
        assert!(matches!(
            plan.materialize(&mut arena, 8, 7),
            Materialization::CapacityLimit
        ));
        assert!(matches!(
            plan.materialize(&mut arena, 7, 7),
            Materialization::Outside
        ));
        assert_eq!(arena.ticks(), before);
        let Materialization::Pair(first, last) = plan.materialize(&mut arena, 8, 8) else {
            panic!("eight constructors are within the conversion limit");
        };
        assert_eq!(arena.ticks() - before, 10);
        assert!(arena.same(first, zero) && arena.same(last, eight));
        let foreign = tower(&mut arena, zero, 44, 7);
        assert_eq!(
            plan.contains_ground(&mut arena, zero, foreign, 7),
            Membership::Decided(false)
        );
    }

    #[test]
    fn distinguishes_zero_stride_and_rejects_the_wrong_scope() {
        let mut arena = Store::new();
        let defs = definitions(&mut arena, 0, true);
        let Compilation::Complete(plan) =
            try_summary(&mut arena, &defs, &Expr::Call(0), SYMBOLS, 0)
        else {
            panic!("the identity step has stride zero");
        };
        assert!(plan.contains(0, 0));
        assert!(!plan.contains(0, 1));
        let foreign = definitions(&mut arena, 2, false);
        assert!(matches!(
            try_summary(&mut arena, &foreign, &Expr::Call(0), SYMBOLS, 2),
            Compilation::Unsupported
        ));
        assert!(matches!(
            try_summary(&mut arena, &defs, &Expr::Call(1), SYMBOLS, 0),
            Compilation::Unsupported
        ));
    }
}
