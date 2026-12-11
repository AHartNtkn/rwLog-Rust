//! Protected service for a checked search and its private preview.

use crate::{
    eval::{Answers, Expr, Unfolding},
    optimization_plan::{Config, InitialPlan, WordConfig},
    portfolio,
    search::{BooleanConfig, Search, SearchInit, SearchStep},
    sort_decision::Declaration,
    word_plan::WordSymbols,
    word_preimage_plan,
    word_transducer::Row,
};

/// Owned grammar hints for protected execution of the optimized policy.
pub enum ScheduledWord {
    TwoState(WordSymbols),
    Grammar {
        symbols: WordSymbols,
        states: Vec<usize>,
        state_capacity: usize,
    },
}

/// Source settings retained unchanged while the cursor is suspended.
pub struct ScheduledConfig {
    pub sorts: Vec<Declaration>,
    pub root_fuel: usize,
    pub pair_capacity: usize,
    pub boolean: Option<BooleanConfig>,
    pub word: Option<ScheduledWord>,
}

impl ScheduledConfig {
    fn advance(&self, state: Search, plans: Option<&[InitialPlan]>) -> SearchStep {
        let word = match &self.word {
            None => None,
            Some(ScheduledWord::TwoState(symbols)) => Some(WordConfig::TwoState(*symbols)),
            Some(ScheduledWord::Grammar { symbols, states, state_capacity }) => {
                Some(WordConfig::Grammar {
                    symbols: *symbols,
                    states,
                    state_capacity: *state_capacity,
                })
            }
        };
        let config = Config {
            root_fuel: self.root_fuel,
            pair_capacity: self.pair_capacity,
            boolean: self.boolean,
            word,
        };
        match plans {
            None => state.advance_alias(&self.sorts, config),
            Some(plans) => state.advance_with_plans(&self.sorts, config, plans).0,
        }
    }
}

/// Owned source hints and independent caps for a checked initial preimage check.
pub struct ScheduledPreimage {
    pub symbols: WordSymbols,
    pub transducer_rows: Vec<Row>,
    pub output_states: Vec<usize>,
    pub row_limit: usize,
    pub pair_limit: usize,
    pub emitted_limit: usize,
}

impl ScheduledPreimage {
    fn advance(&self, state: Search) -> SearchStep {
        let config = word_preimage_plan::Config {
            symbols: self.symbols,
            transducer_rows: &self.transducer_rows,
            output_states: &self.output_states,
            row_limit: self.row_limit,
            pair_limit: self.pair_limit,
            emitted_limit: self.emitted_limit,
        };
        state.advance_preimage(config)
    }
}

/// The same verified policy is used for every required round.
pub enum Policy {
    Planned(usize),
    Word(WordSymbols, usize),
    Optimized(ScheduledConfig),
    Preimage(ScheduledPreimage),
    /// Run these checked refutations at the first round before the fallback.
    Registry {
        fallback: ScheduledConfig,
        plans: Vec<InitialPlan>,
    },
}

impl Policy {
    pub(crate) fn advance(&self, state: Search) -> SearchStep {
        match self {
            Self::Planned(capacity) => state.advance_planned(*capacity),
            Self::Word(symbols, capacity) => state.advance_word(*symbols, *capacity),
            Self::Optimized(config) => config.advance(state, None),
            Self::Preimage(config) => config.advance(state),
            Self::Registry { fallback, plans } => fallback.advance(state, Some(plans)),
        }
    }
}

#[derive(Clone, Copy)]
pub enum PreviewMode {
    Run,
    Paused,
}

/// The definition IDs referenced by call occurrences, in reverse preview visit order.
pub enum Calls {
    Empty,
    Entry(usize, Box<Calls>),
}

/// Exact syntax inventory of the query once the preview is ready.
pub struct Inventory {
    pub calls: Calls,
    pub contains_sequence: bool,
    pub contains_conjunction: bool,
}

enum Agenda {
    Empty,
    Entry(Expr, Box<Agenda>),
}

struct Preview {
    pending: Agenda,
    inventory: Inventory,
    mode: PreviewMode,
}

fn preview_tick(preview: Preview) -> Preview {
    let Preview {
        pending,
        mut inventory,
        mode,
    } = preview;
    let pending = match mode {
        PreviewMode::Paused => pending,
        PreviewMode::Run => match pending {
            Agenda::Empty => Agenda::Empty,
            Agenda::Entry(node, rest) => match node {
                Expr::Zero | Expr::Span(_) => *rest,
                Expr::Call(index) => {
                    inventory.calls = Calls::Entry(index, Box::new(inventory.calls));
                    *rest
                }
                Expr::Conv(body) => Agenda::Entry(*body, rest),
                Expr::Or(left, right) => {
                    Agenda::Entry(*left, Box::new(Agenda::Entry(*right, rest)))
                }
                Expr::Seq(left, right) => {
                    inventory.contains_sequence = true;
                    Agenda::Entry(*left, Box::new(Agenda::Entry(*right, rest)))
                }
                Expr::And(left, right) => {
                    inventory.contains_conjunction = true;
                    Agenda::Entry(*left, Box::new(Agenda::Entry(*right, rest)))
                }
            },
        },
    };
    Preview {
        pending,
        inventory,
        mode,
    }
}

/// A query whose required search and read-only preview have separate state.
pub struct ScheduledSearch {
    required: Search,
    policy: Policy,
    preview: Preview,
    slot: usize,
}

pub enum Init {
    Ready(ScheduledSearch),
    Invalid(Unfolding),
}

pub enum Slot {
    Speculated(ScheduledSearch),
    Emitted {
        depth: usize,
        answers: Answers,
        next: ScheduledSearch,
    },
    Complete {
        depth: usize,
        answers: Answers,
        unfolding: Unfolding,
    },
    DepthLimit {
        depth: usize,
        answers: Answers,
        unfolding: Unfolding,
    },
    /// The slot counter is exhausted. The required search can still be recovered.
    SlotLimit(ScheduledSearch),
}

impl ScheduledSearch {
    /// Structural validation uses the existing checked search constructor.
    /// Copying the query syntax is part of setup, outside the scheduled ticks.
    pub fn start(
        unfolding: Unfolding,
        query: Expr,
        policy: Policy,
        preview_mode: PreviewMode,
    ) -> Init {
        let preview_query = crate::eval::copy_expr(&query);
        match Search::new_checked(unfolding, query) {
            SearchInit::Invalid(snapshot) => Init::Invalid(snapshot),
            SearchInit::Ready(required) => Init::Ready(Self {
                required,
                policy,
                preview: Preview {
                    pending: Agenda::Entry(preview_query, Box::new(Agenda::Empty)),
                    inventory: Inventory {
                        calls: Calls::Empty,
                        contains_sequence: false,
                        contains_conjunction: false,
                    },
                    mode: preview_mode,
                },
                slot: 0,
            }),
        }
    }

    /// One slot advances at most one preview constructor or one required round.
    /// Preview inventory is observational and never used in the required step.
    pub fn tick(self) -> Slot {
        if self.slot == usize::MAX {
            return Slot::SlotLimit(self);
        }
        let Self {
            required,
            policy,
            preview,
            slot,
        } = self;
        let (owner, _) = portfolio::select(slot);
        let next_slot = slot + 1;
        if owner == 0 {
            let event = policy.advance(required);
            match event {
                SearchStep::Emitted {
                    depth,
                    answers,
                    next,
                } => Slot::Emitted {
                    depth,
                    answers,
                    next: Self {
                        required: next,
                        policy,
                        preview,
                        slot: next_slot,
                    },
                },
                SearchStep::Complete {
                    depth,
                    answers,
                    unfolding,
                } => Slot::Complete {
                    depth,
                    answers,
                    unfolding,
                },
                SearchStep::DepthLimit {
                    depth,
                    answers,
                    unfolding,
                } => Slot::DepthLimit {
                    depth,
                    answers,
                    unfolding,
                },
            }
        } else {
            Slot::Speculated(Self {
                required,
                policy,
                preview: preview_tick(preview),
                slot: next_slot,
            })
        }
    }

    pub fn inventory(&self) -> Option<&Inventory> {
        match &self.preview.pending {
            Agenda::Empty => Some(&self.preview.inventory),
            Agenda::Entry(_, _) => None,
        }
    }

    pub fn into_search(self) -> Search {
        self.required
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        span::Span,
        store::{Node, Store},
    };

    fn seed(arena: &mut Store) -> Expr {
        let point = arena.alloc(Node::Sym(3));
        let nil = arena.alloc(Node::Nil);
        Expr::Span(Span {
            l: point,
            r: point,
            c: nil,
        })
    }

    #[test]
    fn live_registry_uses_seedless_closure_and_keeps_unsupported_fallback() {
        fn registry(capacity: usize, fuel: usize) -> Policy {
            Policy::Registry {
                fallback: ScheduledConfig {
                    sorts: vec![],
                    root_fuel: 0,
                    pair_capacity: 0,
                    boolean: None,
                    word: None,
                },
                plans: vec![InitialPlan::Seedless { capacity, fuel }],
            }
        }

        let defs = vec![
            Expr::Or(Box::new(Expr::Call(1)), Box::new(Expr::Call(2))),
            Expr::Or(Box::new(Expr::Call(0)), Box::new(Expr::Zero)),
            Expr::Zero,
        ];
        let Init::Ready(scheduled) = ScheduledSearch::start(
            Unfolding::new(Store::new(), defs),
            Expr::Call(0),
            registry(3, 7),
            PreviewMode::Paused,
        ) else {
            panic!("the branching source is structurally valid");
        };
        assert!(matches!(
            scheduled.tick(),
            Slot::Complete { depth: 0, answers: Answers::Nil, .. }
        ));

        let mut arena = Store::new();
        let query = seed(&mut arena);
        let Init::Ready(scheduled) = ScheduledSearch::start(
            Unfolding::new(arena, vec![]),
            query,
            registry(0, 0),
            PreviewMode::Paused,
        ) else {
            panic!("the ground seed can use the regular search");
        };
        let Slot::Complete { depth: 0, answers: Answers::Cons(_, tail), .. } = scheduled.tick() else {
            panic!("the refusal must retain the live fallback and its ground answer");
        };
        assert!(matches!(*tail, Answers::Nil));
    }

    #[test]
    fn checked_start_rejects_missing_definition() {
        let session = Unfolding::new(Store::new(), vec![]);
        let init =
            ScheduledSearch::start(session, Expr::Call(0), Policy::Planned(0), PreviewMode::Run);
        assert!(matches!(init, Init::Invalid(_)));
    }

    #[test]
    fn optimized_first_slot_completes_a_demanded_alias_cycle() {
        let session = Unfolding::new(
            Store::new(),
            vec![
                Expr::Call(1),
                Expr::Or(Box::new(Expr::Call(1)), Box::new(Expr::Zero)),
            ],
        );
        let Init::Ready(search) = ScheduledSearch::start(
            session,
            Expr::Call(0),
            Policy::Optimized(ScheduledConfig {
                sorts: vec![],
                root_fuel: 2,
                pair_capacity: 2,
                boolean: None,
                word: None,
            }),
            PreviewMode::Run,
        ) else {
            panic!("the alias cycle is structurally valid");
        };
        assert!(matches!(
            search.tick(),
            Slot::Complete { depth: 0, answers: Answers::Nil, .. }
        ));
    }

    #[test]
    fn optimized_search_preserves_productive_aliases_after_declines() {
        for (root_fuel, pair_capacity) in [(2, 2), (1, 2), (2, 1)] {
            let mut arena = Store::new();
            let body = seed(&mut arena);
            let session = Unfolding::new(arena, vec![Expr::Call(1), body]);
            let Init::Ready(mut search) = ScheduledSearch::start(
                session,
                Expr::Call(0),
                Policy::Optimized(ScheduledConfig {
                    sorts: vec![],
                    root_fuel,
                    pair_capacity,
                    boolean: None,
                    word: None,
                }),
                PreviewMode::Run,
            ) else {
                panic!("the productive alias is structurally valid");
            };
            let mut emissions = 0;
            loop {
                match search.tick() {
                    Slot::Speculated(next) => search = next,
                    Slot::Emitted { depth, next, .. } => {
                        assert_eq!(depth, emissions);
                        emissions += 1;
                        assert!(emissions <= 2);
                        search = next;
                    }
                    Slot::Complete { depth: 2, answers: Answers::Cons(..), .. } => break,
                    _ => panic!("the pinned continuation must return the native seed"),
                }
            }
        }
    }

    #[test]
    fn paused_preview_preserves_nested_required_completion() {
        let mut arena = Store::new();
        let body = seed(&mut arena);
        let session = Unfolding::new(arena, vec![Expr::Call(1), body]);
        let Init::Ready(mut state) = ScheduledSearch::start(
            session,
            Expr::Call(0),
            Policy::Planned(0),
            PreviewMode::Paused,
        ) else {
            panic!("valid query");
        };

        let mut speculated = 0;
        let mut required = 0;
        loop {
            assert!(state.inventory().is_none());
            match state.tick() {
                Slot::Speculated(next) => {
                    assert!(required > speculated);
                    speculated += 1;
                    state = next;
                }
                Slot::Emitted { depth, next, .. } => {
                    assert_eq!(depth, required);
                    assert_eq!(speculated, required);
                    required += 1;
                    state = next;
                }
                Slot::Complete { depth, answers, .. } => {
                    assert_eq!(depth, required);
                    assert_eq!(depth, speculated);
                    assert!(speculated > 0);
                    assert!(matches!(answers, Answers::Cons(..)));
                    break;
                }
                _ => panic!("the nested query must complete"),
            }
        }
    }

    #[test]
    fn preview_records_each_call_and_product() {
        let query = Expr::And(
            Box::new(Expr::Call(1)),
            Box::new(Expr::Seq(Box::new(Expr::Zero), Box::new(Expr::Call(0)))),
        );
        let mut preview = Preview {
            pending: Agenda::Entry(query, Box::new(Agenda::Empty)),
            inventory: Inventory {
                calls: Calls::Empty,
                contains_sequence: false,
                contains_conjunction: false,
            },
            mode: PreviewMode::Run,
        };
        for _ in 0..4 {
            preview = preview_tick(preview);
        }
        assert!(matches!(preview.pending, Agenda::Entry(..)));
        let preview = preview_tick(preview);
        assert!(matches!(preview.pending, Agenda::Empty));
        assert!(preview.inventory.contains_sequence && preview.inventory.contains_conjunction);
        let Calls::Entry(0, rest) = preview.inventory.calls else {
            panic!("expected second call");
        };
        let Calls::Entry(1, end) = *rest else {
            panic!("expected first call");
        };
        assert!(matches!(*end, Calls::Empty));
    }

    #[test]
    fn slot_limit_preserves_search_and_word_policy_can_complete() {
        let Init::Ready(mut state) = ScheduledSearch::start(
            Unfolding::new(Store::new(), vec![]),
            Expr::Zero,
            Policy::Word(
                WordSymbols {
                    nil: 0,
                    zero: 1,
                    one: 2,
                },
                1,
            ),
            PreviewMode::Run,
        ) else {
            panic!("valid query");
        };
        state.slot = usize::MAX;
        let Slot::SlotLimit(next) = state.tick() else {
            panic!("slot limit is distinct from a completed query");
        };
        assert_eq!(next.slot, usize::MAX);
        assert!(matches!(
            next.into_search().advance_word(
                WordSymbols {
                    nil: 0,
                    zero: 1,
                    one: 2
                },
                1
            ),
            SearchStep::Complete {
                depth: 0,
                answers: Answers::Nil,
                ..
            }
        ));
    }
}
