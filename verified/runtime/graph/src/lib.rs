//! Typed source definitions and structural admission.

pub mod lowering;
mod source;
pub mod source_structure;

pub type SymbolId = usize;

pub use rwlog_sorts::sort_input::{SortCase, SortDef, SortDefault};
pub use source::{
    Expr, SourceProgram, SourceSortCase, SourceSortDef, SourceSortDefault, SourceTerm, Span,
};
