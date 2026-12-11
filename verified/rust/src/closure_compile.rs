//! Linearize binary recursive closure through a shared seed definition.

use crate::eval::Expr;

fn linear_body(index: usize, original: &Expr) -> Option<Expr> {
    let Expr::Or(seed, recursive) = original else {
        return None;
    };
    let (Expr::Call(seed), Expr::Seq(left, right)) = (&**seed, &**recursive) else {
        return None;
    };
    let (Expr::Call(left), Expr::Call(right)) = (&**left, &**right) else {
        return None;
    };
    if *left != index || *right != index || *seed == index {
        return None;
    }
    Some(Expr::Or(
        Box::new(Expr::Call(*seed)),
        Box::new(Expr::Seq(
            Box::new(Expr::Call(*seed)),
            Box::new(Expr::Call(index)),
        )),
    ))
}

/// Rewrite one dense definition before creating its unfolding cache.
/// The rewrite uses the existing seed call twice and introduces no names.
/// An unsupported body or index leaves the entire table unchanged.
pub fn linearize(definitions: &mut Vec<Expr>, index: usize) -> bool {
    if index >= definitions.len() {
        return false;
    }
    if let Some(body) = linear_body(index, &definitions[index]) {
        definitions[index] = body;
        true
    } else {
        false
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn binary(seed: usize, left: usize, right: usize) -> Expr {
        Expr::Or(
            Box::new(Expr::Call(seed)),
            Box::new(Expr::Seq(
                Box::new(Expr::Call(left)),
                Box::new(Expr::Call(right)),
            )),
        )
    }

    #[test]
    fn rewrites_one_body_and_keeps_a_mutually_recursive_seed_shared() {
        let mut definitions = vec![binary(1, 0, 0), Expr::Call(0)];
        assert!(linearize(&mut definitions, 0));
        assert!(matches!(definitions[1], Expr::Call(0)));
        let Expr::Or(seed, recursive) = &definitions[0] else {
            panic!("expected the seed and its linear recursive alternative");
        };
        let Expr::Seq(left, right) = &**recursive else {
            panic!("expected a linear recursive extension");
        };
        assert!(matches!(
            (&**seed, &**left, &**right),
            (Expr::Call(1), Expr::Call(1), Expr::Call(0))
        ));
        assert!(!linearize(&mut definitions, 0));
    }

    #[test]
    fn declines_a_branch_with_only_one_self_call() {
        let mut definitions = vec![binary(1, 0, 1), Expr::Zero];
        assert!(!linearize(&mut definitions, 0));
        assert!(!linearize(&mut definitions, 2));
        assert!(matches!(definitions[1], Expr::Zero));
    }
}
