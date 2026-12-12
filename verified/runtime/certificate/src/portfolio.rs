//! Reservation for the graph policy and the protected reference policy.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lane {
    Graph,
    Reference,
}

#[derive(Default)]
pub struct Reservation {
    reference_next: bool,
}

impl Reservation {
    pub fn graph_first() -> Self {
        Self {
            reference_next: false,
        }
    }

    /// Select the next service slot. An unavailable graph leaves all slots
    /// available to the protected reference.
    pub fn take(&mut self, graph_live: bool) -> Lane {
        if self.reference_next || !graph_live {
            self.reference_next = false;
            Lane::Reference
        } else {
            self.reference_next = true;
            Lane::Graph
        }
    }
}
