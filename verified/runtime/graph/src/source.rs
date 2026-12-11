//! Surface syntax corresponding to the constructors in RwLog.Trusted.Syntax.

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SourceTerm {
    Var(usize),
    Sym(String),
    App(Box<SourceTerm>, Box<SourceTerm>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Span {
    pub l: SourceTerm,
    pub r: SourceTerm,
    pub c: Vec<SourceTerm>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expr {
    Zero,
    Span(Span),
    Or(Box<Expr>, Box<Expr>),
    And(Box<Expr>, Box<Expr>),
    Seq(Box<Expr>, Box<Expr>),
    Conv(Box<Expr>),
    Call(String),
}

pub type SourceSortCase = (String, Vec<Option<String>>);
pub type SourceSortDefault = (Vec<(String, usize)>, Option<String>);

/// Constructor cases and exclusions use source order and spelling.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SourceSortDef {
    pub cases: Vec<SourceSortCase>,
    pub rest: Option<SourceSortDefault>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SourceProgram {
    pub defs: Vec<(String, Expr)>,
    pub sorts: Vec<(String, SourceSortDef)>,
}
