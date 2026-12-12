//! Shared scoped graph and term storage for the rwLog runtime.

pub mod activation;
mod adapter;
mod arena;
mod constructors;
mod cut_scope;
pub mod demand;
mod driver;
mod interning;
mod lowering;
mod native_storage;
mod open_calls;
mod plan;
mod sort_lowering;
mod source;
pub mod source_structure;

pub use arena::{Arena, SymbolId};
pub use demand::GroundKey;
pub use open_calls::{CompletionLayers, CompletionProbe, LayerProgress};
pub use plan::{Instruction, Plan};
pub use rwlog_sorts::sort_input::{SortCase, SortDef, SortDefault};
pub use source::{
    Expr, SourceProgram, SourceSortCase, SourceSortDef, SourceSortDefault, SourceTerm, Span,
};
