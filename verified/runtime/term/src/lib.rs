//! Indexed term views and finite-term unification over an immutable arena.

pub mod evidence;
pub mod ground;
pub mod guard_head;
pub mod locals;
mod unify;
mod view;

pub use unify::{take_solved_bindings, unify, Equation, Status, Unification};
pub use view::{
    checked_join_head, checks_interned, hop, read, resolve, unary_local, Bindings, Error, Head,
    Hop, JoinHead, Node, TermId, View,
};
