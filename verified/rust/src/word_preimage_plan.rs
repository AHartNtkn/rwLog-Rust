//! Check the source syntax of ordered word transducers and their filters.

use crate::{
    eval::Expr,
    span::Span,
    store::{Node, Store, TermId},
    word_automata::CapacityError,
    word_grammar::{self, DfaCompilation},
    word_plan::{empty_constraints, reads_prefix_span, reads_symbol, var_zero, WordSymbols},
    word_transducer::{self, Compilation, Emptiness, Row},
};

/// The transducer rows are hints. Both emitted words and terminal suffixes
/// are checked against the source before trusting them.
#[derive(Clone, Copy)]
pub struct Config<'a> {
    pub symbols: WordSymbols,
    pub transducer_rows: &'a [Row],
    pub output_states: &'a [usize],
    pub row_limit: usize,
    pub pair_limit: usize,
    pub emitted_limit: usize,
}

/// The source definition IDs in the order of the hinted dense transducer rows.
#[derive(Clone, Copy)]
pub struct MultiConfig<'a> {
    pub transform_states: &'a [usize],
    pub config: Config<'a>,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Decision {
    DecidedEmpty(bool),
    Unsupported,
    RowLimit,
    Capacity(CapacityError),
    WorkLimit,
}

fn matches_wrap(
    arena: &mut Store,
    mut term: TermId,
    tail: TermId,
    bits: &[bool],
    symbols: WordSymbols,
) -> bool {
    let mut cursor = 0;
    while cursor < bits.len() {
        let Some(Node::App(head, arg)) = arena.inspect(term) else {
            return false;
        };
        let symbol = if bits[cursor] {
            symbols.one
        } else {
            symbols.zero
        };
        if !reads_symbol(arena, head, symbol) {
            return false;
        }
        term = arg;
        cursor += 1;
    }
    arena.same(term, tail)
}

fn matches_emit(arena: &mut Store, span: Span, bits: &[bool], symbols: WordSymbols) -> bool {
    var_zero(arena, span.l)
        && empty_constraints(arena, span.c)
        && matches_wrap(arena, span.r, span.l, bits, symbols)
}

fn matches_terminal(
    arena: &mut Store,
    clause: &Expr,
    suffix: &Option<Vec<bool>>,
    symbols: WordSymbols,
) -> bool {
    match suffix {
        None => matches!(clause, Expr::Zero),
        Some(bits) => {
            let Expr::Span(span) = clause else {
                return false;
            };
            reads_symbol(arena, span.l, symbols.nil)
                && empty_constraints(arena, span.c)
                && matches_wrap(arena, span.r, span.l, bits, symbols)
        }
    }
}

fn matches_edge(
    arena: &mut Store,
    clause: &Expr,
    symbol: u32,
    output: &[bool],
    start: usize,
    symbols: WordSymbols,
) -> bool {
    let Expr::Seq(unpack, tail) = clause else {
        return false;
    };
    let Expr::Conv(prefix) = &**unpack else {
        return false;
    };
    let Expr::Span(prefix) = &**prefix else {
        return false;
    };
    let Expr::Seq(recur, emit) = &**tail else {
        return false;
    };
    let Expr::Call(name) = &**recur else {
        return false;
    };
    let Expr::Span(emit) = &**emit else {
        return false;
    };
    *name == start
        && reads_prefix_span(arena, *prefix, symbol)
        && matches_emit(arena, *emit, output, symbols)
}

fn matches_body_at(
    arena: &mut Store,
    body: &Expr,
    zero_target: usize,
    one_target: usize,
    row: &Row,
    symbols: WordSymbols,
) -> bool {
    let Expr::Or(terminal, edges) = body else {
        return false;
    };
    let Expr::Or(zero, one) = &**edges else {
        return false;
    };
    matches_terminal(arena, terminal, &row.finish, symbols)
        && matches_edge(arena, zero, symbols.zero, &row.zero.output, zero_target, symbols)
        && matches_edge(arena, one, symbols.one, &row.one.output, one_target, symbols)
}

fn run(
    arena: &mut Store,
    definitions: &[Expr],
    transform: usize,
    filter: usize,
    config: Config<'_>,
) -> Decision {
    if config.row_limit == 0 {
        return Decision::RowLimit;
    }
    if config.transducer_rows.len() != 1 || transform >= definitions.len() {
        return Decision::Unsupported;
    }
    if !matches_body_at(
        arena,
        &definitions[transform],
        transform,
        transform,
        &config.transducer_rows[0],
        config.symbols,
    ) {
        return Decision::Unsupported;
    }

    finish_preimage(arena, definitions, 0, filter, config, config.row_limit - 1)
}

fn finish_preimage(
    arena: &mut Store,
    definitions: &[Expr],
    transform_start: usize,
    filter: usize,
    config: Config<'_>,
    output_limit: usize,
) -> Decision {
    let (start, output) = match word_grammar::try_dfa(
        arena,
        definitions,
        filter,
        config.output_states,
        config.symbols,
        output_limit,
    ) {
        DfaCompilation::Exact { start, rows } => (start, rows),
        DfaCompilation::Unsupported => return Decision::Unsupported,
        DfaCompilation::StateLimit => return Decision::RowLimit,
    };
    let product = match word_transducer::compile(
        transform_start,
        config.transducer_rows,
        start,
        &output,
        config.row_limit,
    ) {
        Compilation::Complete(product) => product,
        Compilation::RowLimit => return Decision::RowLimit,
        Compilation::InvalidTransducer | Compilation::InvalidOutput => {
            return Decision::Unsupported
        }
    };
    match product.is_empty(config.pair_limit, config.emitted_limit) {
        Emptiness::Decided { empty, .. } => Decision::DecidedEmpty(empty),
        Emptiness::Capacity(error) => Decision::Capacity(error),
        Emptiness::WorkLimit => Decision::WorkLimit,
    }
}

/// Try `call transform ; converse (call filter)`. Source shape or
/// capacity refusals leave the original query available for search.
pub fn try_empty(
    arena: &mut Store,
    definitions: &[Expr],
    query: &Expr,
    config: Config<'_>,
) -> Decision {
    let Expr::Seq(transform, inverse) = query else {
        return Decision::Unsupported;
    };
    let Expr::Call(transform) = &**transform else {
        return Decision::Unsupported;
    };
    let Expr::Conv(filter) = &**inverse else {
        return Decision::Unsupported;
    };
    let Expr::Call(filter) = &**filter else {
        return Decision::Unsupported;
    };
    run(arena, definitions, *transform, *filter, config)
}

fn matches_rows(
    arena: &mut Store,
    definitions: &[Expr],
    states: &[usize],
    rows: &[Row],
    symbols: WordSymbols,
) -> bool {
    let mut index = 0;
    while index < rows.len() {
        let id = states[index];
        let row = &rows[index];
        if row.zero.next >= states.len() || row.one.next >= states.len() {
            return false;
        }
        if !matches_body_at(
            arena,
            &definitions[id],
            states[row.zero.next],
            states[row.one.next],
            row,
            symbols,
        ) {
            return false;
        }
        index += 1;
    }
    true
}

fn run_multi(
    arena: &mut Store,
    definitions: &[Expr],
    transform: usize,
    filter: usize,
    multi: MultiConfig<'_>,
) -> Decision {
    let states = multi.transform_states;
    let config = multi.config;
    let count = states.len();
    if count >= config.row_limit {
        return Decision::RowLimit;
    }
    if count != config.transducer_rows.len()
        || !word_grammar::valid_states(states, definitions.len())
    {
        return Decision::Unsupported;
    }
    let start = word_grammar::position(states, transform);
    if start == count || !matches_rows(arena, definitions, states, config.transducer_rows, config.symbols)
    {
        return Decision::Unsupported;
    }
    finish_preimage(arena, definitions, start, filter, config, config.row_limit - count)
}

/// Try the canonical preimage query with ordered source definition IDs.
/// The transform and output grammar share the row limit. Every selected
/// transform row is checked, including each edge target and terminal suffix.
pub fn try_empty_multi(
    arena: &mut Store,
    definitions: &[Expr],
    query: &Expr,
    config: MultiConfig<'_>,
) -> Decision {
    let Expr::Seq(transform, inverse) = query else {
        return Decision::Unsupported;
    };
    let Expr::Call(transform) = &**transform else {
        return Decision::Unsupported;
    };
    let Expr::Conv(filter) = &**inverse else {
        return Decision::Unsupported;
    };
    let Expr::Call(filter) = &**filter else {
        return Decision::Unsupported;
    };
    run_multi(arena, definitions, *transform, *filter, config)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::word_transducer::Edge;

    const SYMBOLS: WordSymbols = WordSymbols {
        nil: 10,
        zero: 11,
        one: 12,
    };

    fn wrap(arena: &mut Store, mut tail: TermId, bits: &[bool]) -> TermId {
        for bit in bits.iter().rev() {
            let symbol = if *bit { SYMBOLS.one } else { SYMBOLS.zero };
            let head = arena.alloc(Node::Sym(symbol));
            tail = arena.alloc(Node::App(head, tail));
        }
        tail
    }

    fn emit(arena: &mut Store, left: TermId, bits: &[bool]) -> Expr {
        let right = wrap(arena, left, bits);
        let nil = arena.alloc(Node::Nil);
        Expr::Span(Span {
            l: left,
            r: right,
            c: nil,
        })
    }

    fn transform_edge_at(arena: &mut Store, bit: bool, output: &[bool], target: usize) -> Expr {
        let var = arena.root();
        let unpack = Expr::Conv(Box::new(emit(arena, var, &[bit])));
        let tail = Expr::Seq(Box::new(Expr::Call(target)), Box::new(emit(arena, var, output)));
        Expr::Seq(Box::new(unpack), Box::new(tail))
    }

    fn output_edge(arena: &mut Store, bit: bool, next: usize) -> Expr {
        let var = arena.root();
        Expr::Seq(
            Box::new(Expr::Call(next)),
            Box::new(emit(arena, var, &[bit])),
        )
    }

    fn definition(arena: &mut Store, seed: Expr, even: usize, odd: usize) -> Expr {
        let zero = output_edge(arena, false, even);
        let one = output_edge(arena, true, odd);
        Expr::Or(
            Box::new(seed),
            Box::new(Expr::Or(Box::new(zero), Box::new(one))),
        )
    }

    fn fixture(zero_output: &[bool]) -> (Store, [Expr; 3], Expr) {
        let mut arena = Store::new();
        let literal_nil = arena.alloc(Node::Sym(SYMBOLS.nil));
        let seed = emit(&mut arena, literal_nil, &[]);
        let zero = transform_edge_at(&mut arena, false, zero_output, 0);
        let one = transform_edge_at(&mut arena, true, &[false], 0);
        let transform = Expr::Or(
            Box::new(emit(&mut arena, literal_nil, &[])),
            Box::new(Expr::Or(Box::new(zero), Box::new(one))),
        );
        let even = definition(&mut arena, Expr::Zero, 1, 2);
        let odd = definition(&mut arena, seed, 2, 1);
        let query = Expr::Seq(
            Box::new(Expr::Call(0)),
            Box::new(Expr::Conv(Box::new(Expr::Call(1)))),
        );
        (arena, [transform, even, odd], query)
    }

    fn hints(zero: Vec<bool>) -> [Row; 1] {
        [Row {
            zero: Edge {
                next: 0,
                output: zero,
            },
            one: Edge {
                next: 0,
                output: vec![false],
            },
            finish: Some(vec![]),
        }]
    }

    #[test]
    fn checks_cyclic_source_and_rejects_all_lengths_without_unfolding() {
        let (mut arena, defs, query) = fixture(&[true, true]);
        let transducer = hints(vec![true, true]);
        let config = Config {
            symbols: SYMBOLS,
            transducer_rows: &transducer,
            output_states: &[2, 1],
            row_limit: 3,
            pair_limit: 1,
            emitted_limit: 3,
        };
        assert_eq!(
            try_empty(&mut arena, &defs, &query, config),
            Decision::DecidedEmpty(true)
        );
        assert_eq!(
            try_empty(
                &mut arena,
                &defs,
                &query,
                Config {
                    emitted_limit: 2,
                    ..config
                }
            ),
            Decision::WorkLimit
        );
        let wrong = hints(vec![true]);
        assert_eq!(
            try_empty(
                &mut arena,
                &defs,
                &query,
                Config {
                    transducer_rows: &wrong,
                    ..config
                }
            ),
            Decision::Unsupported
        );
        assert_eq!(
            try_empty(
                &mut arena,
                &defs,
                &query,
                Config {
                    row_limit: 2,
                    ..config
                }
            ),
            Decision::RowLimit
        );
    }

    #[test]
    fn search_closes_only_checked_empty_preimages() {
        use crate::eval::{Answers, Unfolding};
        use crate::search::{Search, SearchStep};

        let transducer = hints(vec![true, true]);
        let config = Config {
            symbols: SYMBOLS,
            transducer_rows: &transducer,
            output_states: &[2, 1],
            row_limit: 3,
            pair_limit: 1,
            emitted_limit: 3,
        };
        let (arena, defs, query) = fixture(&[true, true]);
        let search = Search::new(Unfolding::new(arena, Vec::from(defs)), query);
        assert!(matches!(
            search.advance_preimage(config),
            SearchStep::Complete {
                depth: 0,
                answers: Answers::Nil,
                ..
            }
        ));

        let (arena, defs, query) = fixture(&[true, true]);
        let search = Search::new(Unfolding::new(arena, Vec::from(defs)), query);
        let SearchStep::Emitted { depth: 0, next, .. } = search.advance_preimage(Config {
            emitted_limit: 2,
            ..config
        }) else {
            panic!("a work refusal must emit the initial pinned round");
        };
        assert!(matches!(
            next.advance_preimage(config),
            SearchStep::Emitted { depth: 1, .. }
        ));

        let witness_hint = hints(vec![true]);
        let (arena, defs, query) = fixture(&[true]);
        let search = Search::new(Unfolding::new(arena, Vec::from(defs)), query);
        assert!(matches!(
            search.advance_preimage(Config {
                transducer_rows: &witness_hint,
                pair_limit: 2,
                ..config
            }),
            SearchStep::Emitted { depth: 0, .. }
        ));
    }

    #[test]
    fn reserved_preimage_retains_its_required_rounds() {
        use crate::eval::{Answers, Unfolding};
        use crate::required_schedule::{
            Init, Policy, PreviewMode, ScheduledPreimage, ScheduledSearch, Slot,
        };

        for mode in [PreviewMode::Run, PreviewMode::Paused] {
            let (arena, defs, query) = fixture(&[true, true]);
            let config = ScheduledPreimage {
                symbols: SYMBOLS,
                transducer_rows: Vec::from(hints(vec![true, true])),
                output_states: vec![2, 1],
                row_limit: 3,
                pair_limit: 1,
                emitted_limit: 2,
            };
            let init = ScheduledSearch::start(
                Unfolding::new(arena, Vec::from(defs)),
                query,
                Policy::Preimage(config),
                mode,
            );
            let Init::Ready(search) = init else {
                panic!("the preimage fixture must pass checked startup");
            };
            let Slot::Emitted { depth: 0, next, .. } = search.tick() else {
                panic!("the capped preimage must use the required round");
            };
            let Slot::Speculated(next) = next.tick() else {
                panic!("preview owns the second slot");
            };
            assert!(matches!(next.tick(), Slot::Emitted { depth: 1, .. }));
        }

        let (arena, defs, query) = fixture(&[true, true]);
        let config = ScheduledPreimage {
            symbols: SYMBOLS,
            transducer_rows: Vec::from(hints(vec![true, true])),
            output_states: vec![2, 1],
            row_limit: 3,
            pair_limit: 1,
            emitted_limit: 3,
        };
        let init = ScheduledSearch::start(
            Unfolding::new(arena, Vec::from(defs)),
            query,
            Policy::Preimage(config),
            PreviewMode::Run,
        );
        let Init::Ready(search) = init else {
            panic!("the preimage fixture must pass checked startup");
        };
        assert!(matches!(
            search.tick(),
            Slot::Complete { depth: 0, answers: Answers::Nil, .. }
        ));
    }

    #[test]
    fn checks_cross_state_targets_and_terminal_output() {
        let (mut arena, [_, even, odd], query) = fixture(&[]);
        let initial_zero = transform_edge_at(&mut arena, false, &[], 3);
        let initial_one = transform_edge_at(&mut arena, true, &[], 0);
        let terminal_zero = transform_edge_at(&mut arena, false, &[], 3);
        let terminal_one = transform_edge_at(&mut arena, true, &[], 3);
        let literal_nil = arena.alloc(Node::Sym(SYMBOLS.nil));
        let suffix = emit(&mut arena, literal_nil, &[true]);
        let initial = Expr::Or(
            Box::new(Expr::Zero),
            Box::new(Expr::Or(Box::new(initial_zero), Box::new(initial_one))),
        );
        let terminal = Expr::Or(
            Box::new(suffix),
            Box::new(Expr::Or(Box::new(terminal_zero), Box::new(terminal_one))),
        );
        let mut definitions = [initial, even, odd, terminal];
        let edge = |next| Edge { next, output: vec![] };
        let mut rows = [
            Row {
                zero: edge(0),
                one: edge(0),
                finish: Some(vec![true]),
            },
            Row {
                zero: edge(0),
                one: edge(1),
                finish: None,
            },
        ];
        fn config(rows: &[Row]) -> MultiConfig<'_> {
            MultiConfig {
                transform_states: &[3, 0],
                config: Config {
                    symbols: SYMBOLS,
                    transducer_rows: rows,
                    output_states: &[2, 1],
                    row_limit: 4,
                    pair_limit: 2,
                    emitted_limit: 5,
                },
            }
        }
        assert_eq!(
            try_empty_multi(&mut arena, &definitions, &query, config(&rows)),
            Decision::DecidedEmpty(false)
        );
        let mut refused = config(&rows);
        refused.config.pair_limit = 1;
        assert_eq!(
            try_empty_multi(&mut arena, &definitions, &query, refused),
            Decision::Capacity(CapacityError::PairLimit)
        );
        let mut refused = config(&rows);
        refused.config.row_limit = 3;
        assert_eq!(
            try_empty_multi(&mut arena, &definitions, &query, refused),
            Decision::RowLimit
        );
        rows[1].zero.next = 1;
        assert_eq!(
            try_empty_multi(&mut arena, &definitions, &query, config(&rows)),
            Decision::Unsupported
        );
        rows[1].zero.next = 0;
        rows[0].finish = Some(vec![false]);
        assert_eq!(
            try_empty_multi(&mut arena, &definitions, &query, config(&rows)),
            Decision::Unsupported
        );

        let Expr::Or(terminal, _) = &mut definitions[3] else {
            unreachable!("the fixture's terminal is the first alternative");
        };
        **terminal = emit(&mut arena, literal_nil, &[false]);
        let mut even_output = config(&rows);
        even_output.config.emitted_limit = 7;
        assert_eq!(
            try_empty_multi(&mut arena, &definitions, &query, even_output),
            Decision::DecidedEmpty(true)
        );

        use crate::{
            competing_search::{CompetingSearch, Init, Side, Turn},
            eval::{copy_expr, Answers, Unfolding},
            optimization_plan::{Config as Fallback, InitialPlan, InitialPreimage},
            required_schedule::{Policy, ScheduledConfig},
            search::{Search, SearchStep},
        };
        let plans = vec![
            InitialPlan::Alias { capacity: 4, fuel: 4 },
            InitialPlan::Preimage(InitialPreimage {
                transform_states: vec![3, 0],
                symbols: SYMBOLS,
                transducer_rows: Vec::from(rows),
                output_states: vec![2, 1],
                row_limit: 4,
                pair_limit: 2,
                emitted_limit: 7,
            }),
        ];
        let source = Unfolding::new(arena, Vec::from(definitions));
        let fallback = Fallback { root_fuel: 0, pair_capacity: 0, boolean: None, word: None };
        let search = Search::new(source.fork_source(), copy_expr(&query));
        let (event, attempts) = search.advance_with_plans(&[], fallback, &plans);
        assert!(matches!(event, SearchStep::Complete { depth: 0, answers: Answers::Nil, .. }));
        assert_eq!(attempts, 2);
        let registry = Policy::Registry {
            fallback: ScheduledConfig {
                sorts: vec![],
                root_fuel: 0,
                pair_capacity: 0,
                boolean: None,
                word: None,
            },
            plans,
        };
        let Init::Ready(state) = CompetingSearch::start(source, query, Policy::Planned(0), registry)
        else {
            panic!("the multi-state preimage source must pass validation");
        };
        let Turn::Emitted {
            side: Side::Required,
            depth: 0,
            next,
            ..
        } = state.tick(Side::Alternative).turn else {
            panic!("the required round stays open without the checked preimage plan");
        };
        let Turn::Complete {
            side: Side::Alternative,
            depth: 0,
            answers: Answers::Nil,
            remaining,
            ..
        } = next.tick(Side::Required).turn else {
            panic!("the registry closes the exact empty preimage in its reserved slot");
        };
        assert!(matches!(
            remaining.tick(Side::Alternative).turn,
            Turn::Emitted { side: Side::Required, depth: 1, .. }
        ));
    }

    #[test]
    fn a_reached_odd_word_refutes_emptiness() {
        let (mut arena, defs, query) = fixture(&[true]);
        let transducer = hints(vec![true]);
        let config = Config {
            symbols: SYMBOLS,
            transducer_rows: &transducer,
            output_states: &[2, 1],
            row_limit: 3,
            pair_limit: 2,
            emitted_limit: 2,
        };
        assert_eq!(
            try_empty(&mut arena, &defs, &query, config),
            Decision::DecidedEmpty(false)
        );
        assert_eq!(
            try_empty(
                &mut arena,
                &defs,
                &query,
                Config {
                    pair_limit: 1,
                    ..config
                }
            ),
            Decision::Capacity(CapacityError::PairLimit)
        );
    }
}
