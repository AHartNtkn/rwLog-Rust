//! Generate candidate productivity flags for the checked empty-query path.

use crate::{eval::Expr, productivity::possible};

fn initial_flags(count: usize) -> Vec<bool> {
    let mut flags = Vec::new();
    let mut index = 0;
    while index < count {
        flags.push(false);
        index += 1;
    }
    flags
}

fn promote_pass(definitions: &[Expr], flags: &mut [bool]) -> bool {
    let mut changed = false;
    let mut index = 0;
    while index < definitions.len() {
        if !flags[index] && possible(flags, &definitions[index]) {
            flags[index] = true;
            changed = true;
        }
        index += 1;
    }
    changed
}

/// Generate an upper-assignment candidate for the given definition snapshot.
/// Each changing pass promotes at least one previously false flag. The scan
/// stops at the first unchanged pass or after as many passes as definitions.
pub fn infer(definitions: &[Expr]) -> Vec<bool> {
    let count = definitions.len();
    let mut flags = initial_flags(count);
    let mut remaining = count;
    while remaining != 0 {
        if !promote_pass(definitions, &mut flags) {
            break;
        }
        remaining -= 1;
    }
    flags
}

#[cfg(test)]
mod tests {
    use super::infer;
    use crate::{
        eval::Expr,
        productivity::certifies_empty,
        span::Span,
        store::{Node, Store},
    };

    fn seed() -> Expr {
        let mut arena = Store::new();
        let z = arena.alloc(Node::Sym(0));
        let nil = arena.alloc(Node::Nil);
        Expr::Span(Span { l: z, r: z, c: nil })
    }

    #[test]
    fn reverse_dependencies_receive_all_promotions() {
        let definitions = [Expr::Call(1), Expr::Call(2), Expr::Call(3), seed()];
        let flags = infer(&definitions);
        assert_eq!(flags, [true; 4]);
        assert!(!certifies_empty(&definitions, &flags, &Expr::Call(0)));
    }

    #[test]
    fn only_the_unseeded_cycle_remains_impossible() {
        let definitions = [
            Expr::Call(1),
            Expr::Call(0),
            Expr::Or(Box::new(Expr::Call(2)), Box::new(seed())),
            Expr::And(Box::new(Expr::Call(1)), Box::new(Expr::Call(2))),
        ];
        let flags = infer(&definitions);
        assert_eq!(flags, [false, false, true, false]);
        assert!(certifies_empty(&definitions, &flags, &Expr::Call(0)));
        assert!(certifies_empty(&definitions, &flags, &Expr::Call(3)));
        assert!(!certifies_empty(&definitions, &flags, &Expr::Call(2)));
    }

    #[test]
    fn empty_table_and_unresolved_names_stay_false() {
        assert!(infer(&[]).is_empty());
        let definitions = [Expr::Call(usize::MAX)];
        let flags = infer(&definitions);
        assert_eq!(flags, [false]);
        assert!(certifies_empty(&definitions, &flags, &Expr::Call(0)));
    }
}
