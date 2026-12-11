//! Checked sort automata and cardinality certificates shared with the Rust refinements.

pub mod guard;

#[path = "../../../rust/src/sort_automata.rs"]
pub mod sort_automata;
#[path = "../../../rust/src/sort_decision.rs"]
pub mod sort_decision;
#[path = "../../../rust/src/sort_mutual_automata.rs"]
pub mod sort_mutual_automata;
#[path = "../../../rust/src/sort_regular_automata.rs"]
pub mod sort_regular_automata;
#[path = "../../../rust/src/sort_wellformed.rs"]
pub mod sort_wellformed;
#[path = "../../../rust/src/tree_automata.rs"]
pub mod tree_automata;
#[path = "../../../rust/src/tree_cardinality.rs"]
pub mod tree_cardinality;
#[path = "../../../rust/src/tree_cardinality_synth.rs"]
pub mod tree_cardinality_synth;
