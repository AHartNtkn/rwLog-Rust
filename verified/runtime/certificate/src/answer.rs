//! The public span payload materialized by the extracted gate.

use rwlog_term::TermId;

/// Columns are ordered by external coordinate. Local variables are dense,
/// and one local substitution realizes all columns and residual constraints.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SpanReadout {
    pub width: usize,
    /// Local variables used by the columns occupy this initial slot range.
    pub visible_width: usize,
    pub columns: Vec<(usize, TermId)>,
    pub constraints: Vec<TermId>,
}
