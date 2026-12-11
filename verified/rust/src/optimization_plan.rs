//! Select checked initial query plans for one resumable search.

use crate::{
    boolean_union_solver,
    eval::Expr,
    finite_source::{self, Decision as BooleanDecision},
    root_boundary,
    search::BooleanConfig,
    sort_decision::Declaration,
    store::Store,
    word_grammar::{self, Decision as GrammarDecision},
    word_plan::{self, Decision as WordDecision, WordSymbols},
};

/// Finite binary grammar hints for the initial word-language check.
#[derive(Clone, Copy)]
pub enum WordConfig<'a> {
    TwoState(WordSymbols),
    Grammar {
        symbols: WordSymbols,
        states: &'a [usize],
        state_capacity: usize,
    },
}

/// Resource allowances and optional specialized input encodings.
#[derive(Clone, Copy)]
pub struct Config<'a> {
    pub root_fuel: usize,
    pub pair_capacity: usize,
    pub boolean: Option<BooleanConfig>,
    pub word: Option<WordConfig<'a>>,
}

/// Owned hints for one checked deterministic preimage attempt.
pub struct InitialPreimage {
    pub transform_states: Vec<usize>,
    pub symbols: WordSymbols,
    pub transducer_rows: Vec<crate::word_transducer::Row>,
    pub output_states: Vec<usize>,
    pub row_limit: usize,
    pub pair_limit: usize,
    pub emitted_limit: usize,
}

/// Optional exact refutation checks, in the caller's chosen order.
pub enum InitialPlan {
    Alias {
        capacity: usize,
        fuel: usize,
    },
    /// Check reachable union/call dependencies within separate slot and work limits.
    Seedless {
        capacity: usize,
        fuel: usize,
    },
    FailureReplay {
        fuel: usize,
        entry_capacity: usize,
    },
    Preimage(InitialPreimage),
    SingleGuard {
        ne: u32,
        key_limit: usize,
        disequality_limit: usize,
    },
}

fn word_empty(
    arena: &mut Store,
    definitions: &[Expr],
    query: &Expr,
    word: Option<WordConfig<'_>>,
    pair_capacity: usize,
) -> bool {
    match word {
        None => false,
        Some(WordConfig::TwoState(symbols)) => {
            match word_plan::try_empty(arena, definitions, query, symbols, pair_capacity) {
                WordDecision::DecidedEmpty(empty) => empty,
                WordDecision::Unsupported | WordDecision::CapacityLimit => false,
            }
        }
        Some(WordConfig::Grammar {
            symbols,
            states,
            state_capacity,
        }) => {
            match word_grammar::try_empty(
                arena,
                definitions,
                query,
                states,
                symbols,
                state_capacity,
                pair_capacity,
            ) {
                GrammarDecision::DecidedEmpty(empty) => empty,
                GrammarDecision::Unsupported
                | GrammarDecision::StateLimit
                | GrammarDecision::ProductLimit => false,
            }
        }
    }
}

fn boolean_empty(
    arena: &mut Store,
    sorts: &[Declaration],
    query: &Expr,
    config: BooleanConfig,
) -> bool {
    let (decision, _) = boolean_union_solver::try_decide(
        arena,
        query,
        config.symbols,
        config.inputs,
        config.gate_capacity,
    );
    if let BooleanDecision::Refuted = decision {
        return true;
    }
    let decision = finite_source::try_decide(
        arena,
        sorts,
        query,
        config.symbols,
        config.inputs,
        config.gate_capacity,
    );
    match decision {
        BooleanDecision::Refuted => true,
        BooleanDecision::Unsupported
        | BooleanDecision::CapacityLimit
        | BooleanDecision::Witness(_) => false,
    }
}

pub(crate) fn try_empty(
    arena: &mut Store,
    definitions: &[Expr],
    query: &Expr,
    sorts: &[Declaration],
    config: Config<'_>,
) -> bool {
    if root_boundary::refutes(arena, query, config.root_fuel) {
        return true;
    }
    if let Some(boolean) = config.boolean {
        if boolean_empty(arena, sorts, query, boolean) {
            return true;
        }
    }
    word_empty(arena, definitions, query, config.word, config.pair_capacity)
}
