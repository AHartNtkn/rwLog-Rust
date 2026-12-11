//! Indexed term views and finite-term unification over an immutable arena.

mod unify;
mod view;

pub use unify::{unify, Equation, Status, Unification};
pub use view::{read, resolve, Bindings, Error, Head, Node, TermId, View};
