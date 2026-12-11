//! Indexed term views and finite-term unification over an immutable arena.

mod unify;
mod view;

pub use unify::{unify, Equation, Status, Unification};
pub use view::{
    checks_interned, hop, read, resolve, Bindings, Error, Head, Hop, Node, TermId, View,
};
