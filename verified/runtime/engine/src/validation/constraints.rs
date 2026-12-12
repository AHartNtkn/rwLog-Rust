//! Constraint evaluation for the graph engine's tests.

use super::{PreparedSorts, ValidationMap};
use rwlog_graph::{Arena, SymbolId};
pub(super) use rwlog_sorts::filter::GuardStep as ConstraintStep;
use rwlog_sorts::{
    grouping::GroupingError,
    guard::{self, GroundCheck, GuardHeadObservation as Head, GuardPhase, GuardWork, HeadStep},
};
use rwlog_term::guard_head::{self, GuardScan, GuardShape};
use rwlog_term::{ground, Node, TermId};
use std::collections::HashMap;

impl<M: ValidationMap<u32>> PreparedSorts<M> {
    pub(crate) fn start_constraint(&self, term: TermId) -> ConstraintJob {
        ConstraintJob {
            phase: GuardPhase::Head(GuardScan::Root(term)),
            frames: Vec::new(),
        }
    }

    pub(super) fn atom_state(&self, symbol: SymbolId) -> usize {
        if symbol > u32::MAX as usize {
            return 0;
        }
        match self.roots.lookup(&(symbol as u32)) {
            Some(state) => state,
            None => 0,
        }
    }

    pub(crate) fn sort_column(&self, symbol: SymbolId) -> Option<usize> {
        if symbol > u32::MAX as usize {
            return None;
        }
        self.names.lookup(&(symbol as u32))
    }

    pub(crate) fn membership_table(&self) -> (&[Vec<bool>], usize) {
        (&self.members, self.width)
    }

    fn apply_state(&self, left: usize, right: usize) -> usize {
        guard::ground_application(&self.applications, self.width, left, right)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ConstraintError {
    Malformed,
    Capacity,
}

impl From<GroupingError> for ConstraintError {
    fn from(error: GroupingError) -> Self {
        match error {
            GroupingError::Invalid => Self::Malformed,
            GroupingError::Capacity => Self::Capacity,
        }
    }
}

pub(crate) trait GroundStorage: ValidationMap<TermId> {
    fn pop_frame(frames: &mut Vec<ground::GroundFrame>) -> Option<ground::GroundFrame>;
    fn reserve_frames(frames: &mut Vec<ground::GroundFrame>, additional: usize) -> bool;
}

impl GroundStorage for HashMap<TermId, usize> {
    fn pop_frame(frames: &mut Vec<ground::GroundFrame>) -> Option<ground::GroundFrame> {
        frames.pop()
    }

    fn reserve_frames(frames: &mut Vec<ground::GroundFrame>, additional: usize) -> bool {
        frames.try_reserve(additional).is_ok()
    }
}

/// Evaluated ground states belong to the immutable arena prefix and the
/// query's prepared sort table. All suspended row checks share this index.
pub(crate) struct GroundStates<G = HashMap<TermId, usize>>(Option<G>);

impl<G: GroundStorage> Default for GroundStates<G> {
    fn default() -> Self {
        Self(Some(G::empty()))
    }
}

struct GroundMemo<G>(G);

impl<G: GroundStorage> ground::Storage for GroundMemo<G> {
    fn find(&self, term: TermId) -> Option<usize> {
        self.0.lookup(&term)
    }

    fn record(&mut self, term: TermId, state: usize) -> bool {
        if !self.0.reserve_entry() {
            return false;
        }
        self.0.write(term, state);
        true
    }

    fn pop(frames: &mut Vec<ground::GroundFrame>) -> Option<ground::GroundFrame> {
        G::pop_frame(frames)
    }

    fn reserve_branch(frames: &mut Vec<ground::GroundFrame>) -> bool {
        G::reserve_frames(frames, 3)
    }
}

struct SortMachine<'a, M> {
    sorts: &'a PreparedSorts<M>,
    symbol_count: usize,
}

impl<M: ValidationMap<u32>> ground::Transitions for SortMachine<'_, M> {
    fn atom(&self, symbol: usize) -> Option<usize> {
        if symbol < self.symbol_count {
            Some(self.sorts.atom_state(symbol))
        } else {
            None
        }
    }

    fn apply(&self, left: usize, right: usize) -> usize {
        self.sorts.apply_state(left, right)
    }
}

/// A charged bottom-up observation of one instantiated constraint.
pub(crate) struct ConstraintJob {
    phase: GuardPhase<GuardScan>,
    frames: Vec<ground::GroundFrame>,
}

impl ConstraintJob {
    /// Each credit advances a root inspection, a DAG frame, or the final
    /// checked observation. An unresolved variable leaves a residual constraint.
    pub(crate) fn advance(
        &mut self,
        sorts: &PreparedSorts,
        arena: &Arena,
        states: &mut GroundStates,
        work: &mut usize,
    ) -> Result<ConstraintStep, ConstraintError> {
        self.advance_on(sorts, arena.nodes(), arena.symbol_count(), states, work)
    }

    pub(crate) fn advance_on<M: ValidationMap<u32>, G: GroundStorage>(
        &mut self,
        sorts: &PreparedSorts<M>,
        nodes: &[Node],
        symbol_count: usize,
        states: &mut GroundStates<G>,
        work: &mut usize,
    ) -> Result<ConstraintStep, ConstraintError> {
        // The observer owns the live cache and frames for this call.
        // Return both after an answer, a pause, or a constraint error.
        let Some(memo) = std::mem::replace(&mut states.0, None) else {
            return Err(ConstraintError::Malformed);
        };
        let mut observer = ConstraintObserver {
            sorts,
            nodes,
            symbol_count,
            states: GroundMemo(memo),
            frames: std::mem::replace(&mut self.frames, Vec::new()),
        };
        let result = loop {
            if let GuardPhase::Ready(value) = self.phase {
                break Ok(value);
            }
            if *work == 0 {
                break Ok(ConstraintStep::Pending);
            }
            *work -= 1;
            if let Err(error) = guard::step(&mut self.phase, &mut observer) {
                break Err(error);
            }
        };
        states.0 = Some(observer.states.0);
        self.frames = observer.frames;
        result
    }
}

struct ConstraintObserver<'a, M, G> {
    sorts: &'a PreparedSorts<M>,
    nodes: &'a [Node],
    symbol_count: usize,
    states: GroundMemo<G>,
    frames: Vec<ground::GroundFrame>,
}

impl<M: ValidationMap<u32>, G: GroundStorage> GuardWork<GuardScan, ConstraintError>
    for ConstraintObserver<'_, M, G>
{
    fn inspect(&self, scan: GuardScan) -> Result<HeadStep<GuardScan>, ConstraintError> {
        inspect_head(self.sorts, self.nodes, self.symbol_count, scan)
    }

    fn seed(&mut self, check: GroundCheck) -> Result<(), ConstraintError> {
        match check {
            GroundCheck::Sort { argument, .. } => {
                if !G::reserve_frames(&mut self.frames, 1) {
                    return Err(ConstraintError::Capacity);
                }
                self.frames.push(ground::GroundFrame::Visit(argument));
            }
            GroundCheck::Different { left, right } => {
                if !G::reserve_frames(&mut self.frames, 2) {
                    return Err(ConstraintError::Capacity);
                }
                self.frames.push(ground::GroundFrame::Visit(right));
                self.frames.push(ground::GroundFrame::Visit(left));
            }
        }
        Ok(())
    }

    fn ground(&mut self, check: GroundCheck) -> Result<Option<ConstraintStep>, ConstraintError> {
        let machine = SortMachine {
            sorts: self.sorts,
            symbol_count: self.symbol_count,
        };
        match ground::step(self.nodes, &machine, &mut self.states, &mut self.frames) {
            ground::GroundProgress::Pending => Ok(None),
            ground::GroundProgress::Open => Ok(Some(ConstraintStep::Residual)),
            ground::GroundProgress::Done => {
                let holds = match check {
                    GroundCheck::Sort { column, argument } => {
                        let state = ground::Storage::find(&self.states, argument)
                            .ok_or(ConstraintError::Malformed)?;
                        guard::ground_sort(&self.sorts.members[column], state)
                    }
                    GroundCheck::Different { left, right } => guard::ground_different(left, right),
                };
                Ok(Some(ConstraintStep::Holds(holds)))
            }
            ground::GroundProgress::Invalid => Err(ConstraintError::Malformed),
            ground::GroundProgress::Capacity => Err(ConstraintError::Capacity),
        }
    }
}

fn inspect_head<M: ValidationMap<u32>>(
    sorts: &PreparedSorts<M>,
    nodes: &[Node],
    symbol_count: usize,
    scan: GuardScan,
) -> Result<HeadStep<GuardScan>, ConstraintError> {
    match guard_head::step(nodes, symbol_count, scan) {
        GuardShape::Pending(next) => Ok(HeadStep::Pending(next)),
        GuardShape::Open => Ok(HeadStep::Observed(Head::Open)),
        GuardShape::Atom(_) => Ok(HeadStep::Observed(Head::Atom)),
        GuardShape::Unary(symbol, argument) => {
            Ok(HeadStep::Observed(unary_head(sorts, symbol, argument)))
        }
        GuardShape::Binary(symbol, left, right) => {
            let different = match sorts.disequality {
                Some(expected) => expected == symbol,
                None => false,
            };
            Ok(HeadStep::Observed(Head::Binary(different, left, right)))
        }
        GuardShape::OverApplied => Ok(HeadStep::Observed(Head::OverApplied)),
        GuardShape::Invalid => Err(ConstraintError::Malformed),
    }
}

fn unary_head<M: ValidationMap<u32>>(
    sorts: &PreparedSorts<M>,
    symbol: SymbolId,
    argument: TermId,
) -> Head {
    let column = sorts.sort_column(symbol);
    if let Some(index) = column {
        if sorts.empty[index] {
            return Head::EmptyUnary(argument);
        }
    }
    Head::Unary(column, argument)
}
