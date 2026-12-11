//! Ordered source declarations for the checked sort automaton.

pub struct Case {
    pub constructor: u32,
    pub children: Vec<Option<u32>>,
}

pub struct DefaultCase {
    pub excluded: Vec<(u32, usize)>,
    pub child_sort: Option<u32>,
}

pub struct Declaration {
    pub name: u32,
    pub cases: Vec<Case>,
    pub default: Option<DefaultCase>,
}
