//! Lazy finite-state preimages for deterministic binary word transducers.

use crate::word_automata::{self, CapacityError, Dfa, ProductState, VisitIndex};

pub struct Edge {
    pub next: usize,
    pub output: Vec<bool>,
}

pub struct Row {
    pub zero: Edge,
    pub one: Edge,
    pub finish: Option<Vec<bool>>,
}

/// A checked preimage machine. Only its current pair is needed during
/// membership, even when the Cartesian carrier is very large.
pub struct Preimage<'a> {
    rows: &'a [Row],
    start: usize,
    output: Dfa<'a>,
}

pub enum Compilation<'a> {
    Complete(Preimage<'a>),
    InvalidTransducer,
    InvalidOutput,
    RowLimit,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Decision {
    Decided { accepted: bool, spent: usize },
    WorkLimit,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Emptiness {
    Decided {
        empty: bool,
        reached: usize,
        emitted: usize,
    },
    Capacity(CapacityError),
    WorkLimit,
}

enum Visit {
    Accepting(usize),
    Expanded(usize),
    Capacity(CapacityError),
    WorkLimit,
}

enum Walk {
    End {
        source: usize,
        target: usize,
        remaining: usize,
    },
    WorkLimit,
}

fn valid_edges(rows: &[Row]) -> bool {
    let mut cursor = 0;
    while cursor < rows.len() {
        let row = &rows[cursor];
        if row.zero.next >= rows.len() || row.one.next >= rows.len() {
            return false;
        }
        cursor += 1;
    }
    true
}

/// Check the ordered tables once. The row limit counts input rows and
/// output DFA rows together, without forming their product.
pub fn compile<'a>(
    start: usize,
    rows: &'a [Row],
    output_start: usize,
    output_rows: &'a [word_automata::Row],
    row_limit: usize,
) -> Compilation<'a> {
    if rows.len() > row_limit {
        return Compilation::RowLimit;
    }
    if output_rows.len() > row_limit - rows.len() {
        return Compilation::RowLimit;
    }
    if start >= rows.len() || !valid_edges(rows) {
        return Compilation::InvalidTransducer;
    }
    let Ok(output) = word_automata::validate(output_start, output_rows) else {
        return Compilation::InvalidOutput;
    };
    Compilation::Complete(Preimage {
        rows,
        start,
        output,
    })
}

fn advance_output(dfa: Dfa<'_>, mut state: usize, output: &[bool]) -> usize {
    let mut cursor = 0;
    while cursor < output.len() {
        state = word_automata::step(dfa, state, output[cursor]);
        cursor += 1;
    }
    state
}

fn consume_output(
    dfa: Dfa<'_>,
    state: usize,
    output: &[bool],
    remaining: usize,
) -> Option<(usize, usize)> {
    if output.len() > remaining {
        None
    } else {
        Some((advance_output(dfa, state, output), remaining - output.len()))
    }
}

fn follow_edge(
    output: Dfa<'_>,
    edge: &Edge,
    target: usize,
    remaining: usize,
) -> Option<(usize, usize, usize)> {
    let Some((next, fuel)) = consume_output(output, target, &edge.output, remaining) else {
        return None;
    };
    Some((edge.next, next, fuel))
}

fn follow(
    output: Dfa<'_>,
    row: &Row,
    input: bool,
    target: usize,
    remaining: usize,
) -> Option<(usize, usize, usize)> {
    if input {
        follow_edge(output, &row.one, target, remaining)
    } else {
        follow_edge(output, &row.zero, target, remaining)
    }
}

fn walk(
    rows: &[Row],
    output: Dfa<'_>,
    mut source: usize,
    mut target: usize,
    word: &[bool],
    mut remaining: usize,
) -> Walk {
    let mut cursor = 0;
    while cursor < word.len() {
        if remaining == 0 {
            return Walk::WorkLimit;
        }
        remaining -= 1;
        let Some((source_next, target_next, fuel)) =
            follow(output, &rows[source], word[cursor], target, remaining)
        else {
            return Walk::WorkLimit;
        };
        source = source_next;
        target = target_next;
        remaining = fuel;
        cursor += 1;
    }
    Walk::End {
        source,
        target,
        remaining,
    }
}

impl Preimage<'_> {
    /// Each input bit, emitted output bit, and terminal check consumes
    /// one unit. A refused scan provides no language decision.
    pub fn accepts_word(&self, word: &[bool], work_limit: usize) -> Decision {
        let Walk::End {
            source,
            target,
            mut remaining,
        } = walk(
            self.rows,
            self.output,
            self.start,
            word_automata::start_state(self.output),
            word,
            work_limit,
        )
        else {
            return Decision::WorkLimit;
        };
        if remaining == 0 {
            return Decision::WorkLimit;
        }
        remaining -= 1;
        let accepted = match &self.rows[source].finish {
            None => false,
            Some(suffix) => {
                let Some((end, fuel)) = consume_output(self.output, target, suffix, remaining)
                else {
                    return Decision::WorkLimit;
                };
                remaining = fuel;
                word_automata::accepting_state(self.output, end)
            }
        };
        Decision::Decided {
            accepted,
            spent: work_limit - remaining,
        }
    }
}

fn terminal(output: Dfa<'_>, row: &Row, target: usize, remaining: usize) -> Option<(bool, usize)> {
    let Some(suffix) = &row.finish else {
        return Some((false, remaining));
    };
    let Some((state, fuel)) = consume_output(output, target, suffix, remaining) else {
        return None;
    };
    Some((word_automata::accepting_state(output, state), fuel))
}

fn visit(
    rows: &[Row],
    output: Dfa<'_>,
    pair: ProductState,
    index: &mut VisitIndex,
    queue: &mut Vec<ProductState>,
    pair_limit: usize,
    remaining: usize,
) -> Visit {
    let row = &rows[pair.0];
    let Some((accepting, remaining)) = terminal(output, row, pair.1, remaining) else {
        return Visit::WorkLimit;
    };
    if accepting {
        return Visit::Accepting(remaining);
    }
    let Some((source_zero, target_zero, remaining)) =
        follow_edge(output, &row.zero, pair.1, remaining)
    else {
        return Visit::WorkLimit;
    };
    let Some((source_one, target_one, remaining)) =
        follow_edge(output, &row.one, pair.1, remaining)
    else {
        return Visit::WorkLimit;
    };
    if let Err(error) = word_automata::enqueue(index, queue, (source_zero, target_zero), pair_limit)
    {
        return Visit::Capacity(error);
    }
    if let Err(error) = word_automata::enqueue(index, queue, (source_one, target_one), pair_limit) {
        return Visit::Capacity(error);
    }
    Visit::Expanded(remaining)
}

fn explore(
    rows: &[Row],
    output: Dfa<'_>,
    mut index: VisitIndex,
    mut queue: Vec<ProductState>,
    pair_limit: usize,
    work_limit: usize,
) -> Emptiness {
    let mut cursor = 0;
    let mut remaining = work_limit;
    while cursor < queue.len() {
        let pair = queue[cursor];
        match visit(
            rows, output, pair, &mut index, &mut queue, pair_limit, remaining,
        ) {
            Visit::Accepting(fuel) => {
                return Emptiness::Decided {
                    empty: false,
                    reached: queue.len(),
                    emitted: work_limit - fuel,
                };
            }
            Visit::Expanded(fuel) => remaining = fuel,
            Visit::Capacity(error) => return Emptiness::Capacity(error),
            Visit::WorkLimit => return Emptiness::WorkLimit,
        }
        cursor += 1;
    }
    Emptiness::Decided {
        empty: true,
        reached: queue.len(),
        emitted: work_limit - remaining,
    }
}

impl Preimage<'_> {
    /// Decide emptiness over all finite words by visiting only reached
    /// pairs. The two limits bound distinct reached pairs and decoded
    /// output bits separately. The same tables remain available after
    /// either refusal.
    pub fn is_empty(&self, pair_limit: usize, work_limit: usize) -> Emptiness {
        let mut index = VisitIndex {
            nodes: Vec::new(),
            left_width: word_automata::bit_width(self.rows.len() - 1),
            right_width: word_automata::bit_width(word_automata::state_count(self.output) - 1),
        };
        index.nodes.push(word_automata::new_node());
        let mut queue = Vec::new();
        let start = (self.start, word_automata::start_state(self.output));
        if let Err(error) = word_automata::enqueue(&mut index, &mut queue, start, pair_limit) {
            return Emptiness::Capacity(error);
        }
        explore(self.rows, self.output, index, queue, pair_limit, work_limit)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn two_edges(next: usize, finish: Option<Vec<bool>>) -> Row {
        Row {
            zero: Edge {
                next,
                output: vec![true],
            },
            one: Edge {
                next,
                output: vec![false, false],
            },
            finish,
        }
    }

    fn odd_parity() -> [word_automata::Row; 2] {
        [
            word_automata::Row {
                zero: 0,
                one: 1,
                accepting: false,
            },
            word_automata::Row {
                zero: 1,
                one: 0,
                accepting: true,
            },
        ]
    }

    #[test]
    fn a_cyclic_transducer_refutes_every_input_length() {
        let rows = [
            Row {
                zero: Edge {
                    next: 1,
                    output: vec![true, true],
                },
                one: Edge {
                    next: 0,
                    output: vec![false],
                },
                finish: Some(vec![]),
            },
            Row {
                zero: Edge {
                    next: 0,
                    output: vec![false, false, true, true],
                },
                one: Edge {
                    next: 1,
                    output: vec![],
                },
                finish: Some(vec![true, true]),
            },
        ];
        let parity = odd_parity();
        let Compilation::Complete(product) = compile(0, &rows, 0, &parity, 4) else {
            panic!("the transducer and parity DFA are valid");
        };
        assert_eq!(
            product.is_empty(1, 9),
            Emptiness::Capacity(CapacityError::PairLimit)
        );
        assert_eq!(product.is_empty(2, 8), Emptiness::WorkLimit);
        assert_eq!(
            product.is_empty(2, 9),
            Emptiness::Decided {
                empty: true,
                reached: 2,
                emitted: 9
            }
        );
        assert_eq!(
            product.accepts_word(&[false; 1000], 5000),
            Decision::Decided {
                accepted: false,
                spent: 4001
            }
        );
    }

    #[test]
    fn finds_a_reached_nonempty_witness_and_charges_zero_emissions() {
        let rows = [two_edges(0, Some(vec![true]))];
        let output = odd_parity();
        let Compilation::Complete(product) = compile(0, &rows, 0, &output, 3) else {
            panic!("the transducer and parity DFA are valid");
        };
        assert_eq!(product.is_empty(1, 0), Emptiness::WorkLimit);
        assert_eq!(
            product.is_empty(1, 1),
            Emptiness::Decided {
                empty: false,
                reached: 1,
                emitted: 1
            }
        );
        let zeros = [Row {
            zero: Edge {
                next: 0,
                output: vec![],
            },
            one: Edge {
                next: 0,
                output: vec![],
            },
            finish: Some(vec![]),
        }];
        let Compilation::Complete(product) = compile(0, &zeros, 0, &output, 3) else {
            panic!("empty emissions are valid");
        };
        assert_eq!(
            product.is_empty(1, 0),
            Emptiness::Decided {
                empty: true,
                reached: 1,
                emitted: 0
            }
        );
    }

    #[test]
    fn follows_a_single_reachable_pair_for_long_words() {
        let rows = [two_edges(0, Some(vec![true]))];
        let output = odd_parity();
        let Compilation::Complete(preimage) = compile(0, &rows, 0, &output, 3) else {
            panic!("the two checked tables occupy three rows");
        };
        let word = vec![false; 2000];
        assert_eq!(
            preimage.accepts_word(&word, 4002),
            Decision::Decided {
                accepted: true,
                spent: 4002
            }
        );
        assert_eq!(preimage.accepts_word(&word, 4001), Decision::WorkLimit);
        let mut word = word;
        word.push(false);
        assert_eq!(
            preimage.accepts_word(&word, 4004),
            Decision::Decided {
                accepted: false,
                spent: 4004
            }
        );
        assert_eq!(
            preimage.accepts_word(&[true; 2000], 6009),
            Decision::Decided {
                accepted: true,
                spent: 6002
            }
        );
    }

    #[test]
    fn separates_invalid_tables_and_terminal_refusal_from_resource_limits() {
        let rows = [two_edges(0, None)];
        let output = odd_parity();
        assert!(matches!(
            compile(0, &rows, 0, &output, 2),
            Compilation::RowLimit
        ));
        assert!(matches!(
            compile(0, &rows, 2, &output, 3),
            Compilation::InvalidOutput
        ));
        assert!(matches!(
            compile(0, &[two_edges(1, None)], 0, &output, 3),
            Compilation::InvalidTransducer
        ));
        let Compilation::Complete(preimage) = compile(0, &rows, 0, &output, 3) else {
            panic!("a refused terminal does not make the table malformed");
        };
        assert_eq!(
            preimage.accepts_word(&[], 1),
            Decision::Decided {
                accepted: false,
                spent: 1
            }
        );
        assert_eq!(preimage.accepts_word(&[], 0), Decision::WorkLimit);
    }

    #[test]
    fn switches_source_rows_and_checks_a_nonempty_terminal_suffix() {
        let rows = [
            Row {
                zero: Edge {
                    next: 0,
                    output: vec![],
                },
                one: Edge {
                    next: 1,
                    output: vec![true],
                },
                finish: None,
            },
            two_edges(1, Some(vec![true, true])),
        ];
        let output = odd_parity();
        let Compilation::Complete(preimage) = compile(0, &rows, 0, &output, 4) else {
            panic!("the two finite automata should validate");
        };
        assert_eq!(
            preimage.accepts_word(&[false; 40], 100),
            Decision::Decided {
                accepted: false,
                spent: 41
            }
        );
        assert_eq!(
            preimage.accepts_word(&[false, true], 9),
            Decision::Decided {
                accepted: true,
                spent: 6
            }
        );
        assert_eq!(
            preimage.accepts_word(&[false, true, false], 8),
            Decision::Decided {
                accepted: false,
                spent: 8
            }
        );
    }
}
