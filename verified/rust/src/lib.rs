//! A runnable span evaluator translated to Lean by Charon and Aeneas.

pub mod eval;
pub mod epoch_complete;
pub mod finite_closure;
pub mod finite_factors;
pub mod finite_plan;
pub mod finite_solver;
pub mod grade_buckets;
pub mod grade_frontier;
pub mod graded;
pub mod graded_memo;
pub mod portfolio;
pub mod producer_streams;
pub mod productivity;
pub mod productivity_infer;
pub mod required_schedule;
pub mod search;
pub mod source_validation;
pub mod sort_decision;
pub mod span;
pub mod store;
pub mod term;
pub mod term_view;
pub mod unary_context;
pub mod uniform_match;
pub mod word_automata;
pub mod word_plan;
