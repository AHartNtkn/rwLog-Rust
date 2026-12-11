//! Check certificates that a definition or query cannot derive a span.

use crate::eval::Expr;

pub(crate) fn possible(flags: &[bool], query: &Expr) -> bool {
    match query {
        Expr::Zero => false,
        Expr::Span(_) => true,
        Expr::Or(left, right) => possible(flags, left) || possible(flags, right),
        Expr::Seq(left, right) | Expr::And(left, right) => {
            possible(flags, left) && possible(flags, right)
        }
        Expr::Conv(inner) => possible(flags, inner),
        Expr::Call(index) => *index < flags.len() && flags[*index],
    }
}

fn check_suffix(definitions: &[Expr], flags: &[bool], index: usize) -> bool {
    if index >= definitions.len() {
        true
    } else if index >= flags.len() || (!flags[index] && possible(flags, &definitions[index])) {
        false
    } else {
        check_suffix(definitions, flags, index + 1)
    }
}

/// Check a Boolean upper bound on productive definitions.
/// A true result certifies that the entire query is empty.
pub fn certifies_empty(definitions: &[Expr], flags: &[bool], query: &Expr) -> bool {
    !possible(flags, query)
        && flags.len() == definitions.len()
        && check_suffix(definitions, flags, 0)
}
