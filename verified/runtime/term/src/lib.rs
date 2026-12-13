//! Indexed term views and finite-term unification over a shared arena.

pub mod arena;
pub mod direct;
mod view;

pub use view::{
    checked_join_head, checks_interned, hop, read, resolve, unary_local, Bindings, Error, Head,
    Hop, JoinHead, Node, TermId, View,
};
