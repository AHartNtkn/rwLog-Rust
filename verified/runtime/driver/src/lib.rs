//! Scheduling across disjoint extraction units. Each port is instantiated
//! with the corresponding extracted Rust entry points in the driver theorem.

pub trait Protected {
    type Report;
    fn root(&self) -> usize;
    fn advance(&mut self, work: usize, available: bool) -> Self::Report;
    fn slots(report: &Self::Report) -> usize;
}

pub trait Relational<G> {
    fn new(root: usize) -> Self;
    fn available(&self) -> bool;
    fn advance(&mut self, source: &G, slots: usize) -> (usize, usize);
}

pub struct Cursor<G, R> {
    pub gate: G,
    graph: R,
}

impl<G: Protected, R: Relational<G>> Cursor<G, R> {
    pub fn start(gate: G) -> Self {
        let graph = R::new(gate.root());
        Self { gate, graph }
    }

    pub fn advance(&mut self, work: usize) -> (G::Report, usize, usize) {
        let report = self.gate.advance(work, self.graph.available());
        let (probes, reuses) = self.graph.advance(&self.gate, G::slots(&report));
        (report, probes, reuses)
    }
}
