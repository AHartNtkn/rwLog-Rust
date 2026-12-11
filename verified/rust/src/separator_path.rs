//! Checked finite path projection with immutable suffix rows.

use crate::{
    finite_closure::{adjacency, empty_membership, fits_capacity, valid_facts, Fact},
    producer_streams::MAX_SLOTS,
};

/// Binary factor with a restriction at its input variable.
pub struct Stage {
    rows: Vec<Vec<usize>>,
    allow: Vec<bool>,
}

pub enum StageCheck {
    Ready(Stage),
    Invalid,
    CapacityLimit,
}

impl Stage {
    /// Compile adjacency after checking all endpoints, including unused edges.
    pub fn check(
        vertices: usize,
        edges: &[Fact],
        allow: Vec<bool>,
        fact_capacity: usize,
    ) -> StageCheck {
        if vertices > MAX_SLOTS || fact_capacity > MAX_SLOTS || edges.len() > fact_capacity {
            return StageCheck::CapacityLimit;
        }
        if allow.len() != vertices || !valid_facts(edges, vertices) {
            return StageCheck::Invalid;
        }
        StageCheck::Ready(Self {
            rows: adjacency(vertices, edges),
            allow,
        })
    }
}

type Mask = Vec<bool>;
type Layer = Vec<Mask>;

/// Stage zero is the restricted identity. Each subsequent stage adds one
/// factor to the front of its previous suffix, in reverse input order.
pub struct Path {
    stages: Vec<Stage>,
    finish: Mask,
    completed: Vec<Layer>,
    building: Layer,
}

pub enum Start {
    Ready(Path),
    Invalid,
    CapacityLimit,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Tick {
    Row {
        suffix: usize,
        separator: usize,
        initialized_cells: usize,
        merged_rows: usize,
        rejected: bool,
    },
    Published(usize),
    Complete,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Lookup {
    Invalid,
    Pending,
    Known(bool),
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Projection {
    Invalid,
    Pending,
    Complete(Vec<Fact>),
}

fn same_carrier(stages: &[Stage], vertices: usize) -> bool {
    let mut position = 0;
    while position < stages.len() {
        if stages[position].allow.len() != vertices {
            return false;
        }
        position += 1;
    }
    true
}

fn merge(out: &mut [bool], row: &[bool]) {
    let mut position = 0;
    while position < out.len() {
        out[position] |= row[position];
        position += 1;
    }
}

fn merge_targets(out: &mut [bool], earlier: &[Mask], neighbors: &[usize]) {
    let mut choice = 0;
    while choice < neighbors.len() {
        merge(out, &earlier[neighbors[choice]]);
        choice += 1;
    }
}

fn terminal(width: usize, separator: usize, accept: bool) -> Mask {
    let mut mask = empty_membership(width);
    mask[separator] = accept;
    mask
}

fn extend(stage: &Stage, earlier: &[Mask], separator: usize) -> (Mask, usize, bool) {
    let mut mask = empty_membership(stage.allow.len());
    if !stage.allow[separator] {
        return (mask, 0, true);
    }
    let neighbors = &stage.rows[separator];
    merge_targets(&mut mask, earlier, neighbors);
    (mask, neighbors.len(), false)
}

fn build_row(
    stages: &[Stage],
    finish: &[bool],
    completed: &[Layer],
    suffix: usize,
    separator: usize,
) -> (Mask, usize, bool) {
    if suffix == 0 {
        let accept = finish[separator];
        return (terminal(finish.len(), separator, accept), 0, !accept);
    }
    extend(
        &stages[stages.len() - suffix],
        &completed[suffix - 1],
        separator,
    )
}

fn projected(source: usize, mask: &[bool]) -> Vec<Fact> {
    let mut out = Vec::new();
    let mut target = 0;
    while target < mask.len() {
        if mask[target] {
            out.push((source, target));
        }
        target += 1;
    }
    out
}

impl Path {
    /// Bound retained Boolean cells independently of the input indexes.
    pub fn start(stages: Vec<Stage>, finish: Mask, cell_capacity: usize) -> Start {
        let vertices = finish.len();
        if cell_capacity > MAX_SLOTS || vertices > MAX_SLOTS || stages.len() >= MAX_SLOTS {
            return Start::CapacityLimit;
        }
        if !fits_capacity(vertices, cell_capacity) {
            return Start::CapacityLimit;
        }
        let slots = vertices * vertices;
        if slots != 0 && stages.len() + 1 > cell_capacity / slots {
            return Start::CapacityLimit;
        }
        if !same_carrier(&stages, vertices) {
            return Start::Invalid;
        }
        Start::Ready(Self {
            stages,
            finish,
            completed: Vec::new(),
            building: Vec::new(),
        })
    }

    /// At most one row is computed. A publication tick exposes the whole
    /// completed layer without redoing the row work. Each merged row charges
    /// one cell operation per initialized cell, including false entries.
    pub fn tick(self) -> (Tick, Self) {
        let Self {
            stages,
            finish,
            mut completed,
            mut building,
        } = self;
        let suffix = completed.len();
        let separator = building.len();
        let width = finish.len();
        if suffix > stages.len() {
            return (
                Tick::Complete,
                Self {
                    stages,
                    finish,
                    completed,
                    building,
                },
            );
        }
        if separator == width {
            completed.push(building);
            return (
                Tick::Published(suffix),
                Self {
                    stages,
                    finish,
                    completed,
                    building: Vec::new(),
                },
            );
        }
        let (row, merged_rows, rejected) =
            build_row(&stages, &finish, &completed, suffix, separator);
        building.push(row);
        (
            Tick::Row {
                suffix,
                separator,
                initialized_cells: width,
                merged_rows,
                rejected,
            },
            Self {
                stages,
                finish,
                completed,
                building,
            },
        )
    }

    /// Observe a completed suffix under one exact separator assignment.
    pub fn lookup(&self, suffix: usize, separator: usize, endpoint: usize) -> Lookup {
        if suffix > self.stages.len()
            || separator >= self.finish.len()
            || endpoint >= self.finish.len()
        {
            return Lookup::Invalid;
        }
        if suffix >= self.completed.len() {
            return Lookup::Pending;
        }
        Lookup::Known(self.completed[suffix][separator][endpoint])
    }

    /// Eliminate all private coordinates and report the accepted endpoint
    /// pairs for this concrete start. An unfinished root stays pending.
    pub fn project(&self, source: usize) -> Projection {
        let root = self.stages.len();
        if source >= self.finish.len() {
            return Projection::Invalid;
        }
        if root >= self.completed.len() {
            return Projection::Pending;
        }
        Projection::Complete(projected(source, &self.completed[root][source]))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn stage(vertices: usize, edges: &[Fact], allow: Vec<bool>) -> Stage {
        let StageCheck::Ready(stage) = Stage::check(vertices, edges, allow, edges.len()) else {
            panic!("valid factor");
        };
        stage
    }

    #[test]
    fn distinct_separators_keep_their_own_suffix_under_reuse_and_projection() {
        let starts = stage(5, &[(0, 1), (0, 2), (1, 2)], vec![true; 5]);
        let middle = stage(5, &[(1, 3), (2, 4), (2, 3)], vec![true; 5]);
        let finish = vec![true, true, true, false, true];
        let Start::Ready(mut path) = Path::start(vec![starts, middle], finish, 75) else {
            panic!("three five-by-five layers fit exactly");
        };
        assert_eq!(path.lookup(1, 1, 4), Lookup::Pending);
        assert_eq!(path.project(0), Projection::Pending);
        assert_eq!(path.lookup(0, 5, 4), Lookup::Invalid);

        for index in 0..18 {
            let (event, next) = path.tick();
            path = next;
            let layer = index / 6;
            let row = index % 6;
            if row == 5 {
                assert_eq!(event, Tick::Published(layer));
                if layer >= 1 {
                    for _ in 0..2 {
                        assert_eq!(path.lookup(1, 1, 4), Lookup::Known(false));
                        assert_eq!(path.lookup(1, 2, 4), Lookup::Known(true));
                    }
                }
            } else {
                let Tick::Row {
                    suffix,
                    separator,
                    initialized_cells,
                    merged_rows,
                    ..
                } = event
                else {
                    panic!("one row per tick");
                };
                assert_eq!((suffix, separator, initialized_cells), (layer, row, 5));
                if layer == 1 && row == 2 {
                    assert_eq!(merged_rows, 2);
                }
            }
        }
        assert_eq!(path.project(0), Projection::Complete(vec![(0, 4)]));
        assert_eq!(path.project(1), Projection::Complete(vec![(1, 4)]));
        assert_eq!(path.project(2), Projection::Complete(vec![]));
        let (final_tick, path) = path.tick();
        assert_eq!(final_tick, Tick::Complete);
        assert_eq!(path.lookup(1, 2, 4), Lookup::Known(true));
    }

    #[test]
    fn rejecting_a_middle_variable_caches_an_empty_row() {
        let a = stage(3, &[(0, 1)], vec![true; 3]);
        let b = stage(3, &[(1, 2)], vec![true, false, true]);
        let Start::Ready(mut path) = Path::start(vec![a, b], vec![true; 3], 27) else {
            panic!("compatible plan");
        };
        for offset in 0..12 {
            let (event, next) = path.tick();
            if offset == 5 {
                assert_eq!(
                    event,
                    Tick::Row {
                        suffix: 1,
                        separator: 1,
                        initialized_cells: 3,
                        merged_rows: 0,
                        rejected: true,
                    }
                );
            }
            path = next;
        }
        assert_eq!(path.lookup(1, 1, 2), Lookup::Known(false));
        assert_eq!(path.project(0), Projection::Complete(vec![]));
    }

    #[test]
    fn checks_shape_capacity_and_the_empty_carrier() {
        assert!(matches!(
            Stage::check(2, &[(0, 2)], vec![true; 2], 1),
            StageCheck::Invalid
        ));
        assert!(matches!(
            Stage::check(2, &[(0, 1)], vec![true; 2], 0),
            StageCheck::CapacityLimit
        ));
        let stage = stage(2, &[], vec![true; 2]);
        assert!(matches!(
            Path::start(vec![stage], vec![true; 3], 18),
            Start::Invalid
        ));
        assert!(matches!(
            Path::start(vec![], vec![true; 3], 8),
            Start::CapacityLimit
        ));
        let Start::Ready(path) = Path::start(vec![], vec![], 0) else {
            panic!("empty carrier uses no Boolean cells");
        };
        let (published, path) = path.tick();
        assert_eq!(published, Tick::Published(0));
        assert_eq!(path.project(0), Projection::Invalid);
        assert_eq!(path.tick().0, Tick::Complete);
    }
}
