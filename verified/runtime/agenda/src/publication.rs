//! Cursor through a row's structural publication key.

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
pub enum KeyCell {
    Width(usize),
    Column(usize, usize),
    Constraint(usize),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PublishPhase {
    Width,
    Column(usize),
    Constraint(usize),
    Finish,
}

pub enum KeyStep {
    Cell(KeyCell, PublishPhase),
    Skip(PublishPhase),
    Finish,
}

pub fn next_cell(
    width: usize,
    columns: &[(usize, usize)],
    constraints: &[usize],
    phase: PublishPhase,
) -> KeyStep {
    match phase {
        PublishPhase::Width => KeyStep::Cell(KeyCell::Width(width), PublishPhase::Column(0)),
        PublishPhase::Column(index) => {
            if index < columns.len() {
                let (slot, term) = columns[index];
                KeyStep::Cell(KeyCell::Column(slot, term), PublishPhase::Column(index + 1))
            } else {
                KeyStep::Skip(PublishPhase::Constraint(0))
            }
        }
        PublishPhase::Constraint(index) => {
            if index < constraints.len() {
                KeyStep::Cell(
                    KeyCell::Constraint(constraints[index]),
                    PublishPhase::Constraint(index + 1),
                )
            } else {
                KeyStep::Skip(PublishPhase::Finish)
            }
        }
        PublishPhase::Finish => KeyStep::Finish,
    }
}
