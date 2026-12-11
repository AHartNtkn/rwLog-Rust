# Verified Rust evaluator

The Rust library in `rust/` evaluates symbolic spans with sort and disequality
constraints. `eval::Unfolding` owns a program snapshot and arena. Each call to
`evaluate` takes a query and a depth and returns exact spans, a completion flag,
and the updated snapshot. Later calls reuse previously evaluated definitions at
the same depth, including subproblems shared by different depth requests.
`evaluate_graded` returns spans with their source proof weights at the requested
budget. `evaluate_certified` can finish an empty query early when the supplied
Boolean flags pass the productivity check.

`search::Search` owns a query together with its snapshot. `new_checked` checks
the source structure and returns the original snapshot on rejection. It infers
the least Boolean productivity assignment on success and starts at depth zero.
`advance` returns answers with a continuation, an exact final report, or a
partial report at the depth limit. The final report also counts as an emission.
The counting example starts with `new_checked` and runs through a
caller-specified depth.
`advance_word` first tries an exact emptiness check for a recognized
two-state word-language intersection, then uses `advance_planned` when
the word check cannot finish the query.
`advance_planned` first tries exact finite right-linear closure within the
given pair capacity, then uses `advance_pinned` for the general search.
`advance_optimized` combines bounded root filtering, guarded Boolean
refutation, word grammar checks, finite triangle joins, and finite closure.
The caller supplies resource caps and the optional source encodings in
`optimization_plan::Config`. Later rounds use the same pinned continuation.
`advance_pinned` services the pinned reference's normalization round when
unfolding is still open. `inspect` reads emitted terms from the returned
continuation. `graded_memo::GradedUnfolding` holds a fixed query and caches
completed source budgets and budgeted calls.
For incremental exact weights, `grade_buckets::GradedBuckets::advance`
adds one next bucket at a time. `read_through` returns completed answers in
ascending grade order without reevaluating any weight.

`required_schedule::ScheduledSearch` gives required rounds protected slots.
Between rounds it can visit one node of a private syntax preview. Its events
distinguish preview work, emitted answers, completion, and the depth and slot
limits. `into_search` recovers the required continuation from a slot limit.
`Policy::Optimized` runs the same combined optimizer in the required slots.
`required_schedule_trace::observe` runs a bounded sequence of slots and
returns the ordered search reports and stop reason.

`Search::advance_root` can finish at a checked constructor or arity
contradiction before trying word and finite-closure plans.
`Search::advance_triangle` uses an indexed finite join for a recognized
ground query and otherwise continues with planned search.

`word_grammar::try_report` can represent an entire binary word intersection
with one row table and two start states. Membership and emptiness operate on
that representation. `recurrence_plan::try_summary` recognizes a canonical
unary recurrence, supporting arithmetic membership and separately capped
materialization of a chosen member.

`answer::start_configured` validates the source once and tries the enabled
Boolean product, recurrence, and word plans. A completed report represents the entire source relation.
An unsupported query retains its cursor for `advance_optimized`. The Lean
proof `RwLogVerified.AnswerEntry.start_configured_spec` covers all startup outcomes.
`finite_product_plan::try_product` verifies compact Boolean products and
indexed restrictions for the two-element named-sort encoding. The
well-formed source interface uses relation unions for finite choices.
`answer::start_product` recognizes a meet of legal coordinate unions and
pins. It returns one factor per coordinate with direct membership and
emptiness observations. Lean verifies the whole source relation and the
retained search cursor after a refusal. The optimized search's Boolean phase
also checks coupled disequalities over this legal finite domain and verifies
witness membership, refutation, and the checked solver's work bounds.

`snapshot_join::SnapshotJoin` joins two selected producer prefixes across
publication and reclamation. `revision_closure::{prepare,repair}` gives exact
finite unary closure across revisions, with separate counts for comparisons,
boundary lookup, and rederivation. `failure_replay::probe` checks reuse of
failure explanations against finite join snapshots and source budgets.
`try_weaken` charges replay before re-evaluating with the remaining fuel.
`failure_capture::capture` checks a source join and builds the finite snapshot
from its actual Rust arena under explicit read and entry limits.
`Search::advance_failure_replay` uses the bounded check before optimized
search. `failure_session` retains checked evidence for compatible requests
on the same captured source.

`word_transducer` checks deterministic binary word transducer tables and
regular output restrictions. It uses lazy membership and sparse preimage
emptiness with separate pair and emitted-bit limits. Lean connects these
observations to canonical source bodies under the checked encoding.
`word_preimage_plan::try_empty` checks the actual source composition and
recognizes the one-state transform with a selected ordered output grammar.
The multi-state entry checks each source body and cross-state transition
in the ordered transform table.
`Search::advance_preimage` connects a checked empty result to search completion
and preserves the pinned step on nonempty and declined observations. The
protected scheduler runs that same step through an owned `Policy::Preimage`.

The native `sort_shapes` kernel checks ordinary inclusion and cardinality
for the supported sort declarations. `sort_except::try_except` also checks
inclusion outside a finite list of checked ground exceptions.
`context_match::match_periodic`
returns a scoped compressed residual. `parallel_closure::Coordinator`
accounts for delayed delivery in finite unary closure under explicit worker
events, including a bound on events and adjacency scans.
`scheduled_snapshot` operates one bounded join action in spare scheduler slots
while preserving the protected trace and the captured input prefixes.
`converse_schedule` presents independent opposite views of that retained
canonical schedule.

`parallel_source` starts the event-driven closure path from the supported
finite ground recursive queries and renders the exact source report when
delivery and expansion are complete. `demand_alias` recognizes exact empty
alias demands by their zero exits or cyclic components. The protected
optimized policy tries the alias check before its usual first round. `single_guard`
recognizes an exact empty or singleton diagonal under the supported sort
and atom disequality checks.

`word_pair_source` verifies the source compilation of linked and independent
regular word pairs. `Search::advance_word_pair` uses a checked empty
result, while direct regular restriction and projection retain the
shared-variable identity and separate capacity refusals. `canonical_map` checks canonical source rows, looks up
arbitrary ground keys, and renders right-biased unions. The Lean map
boundary checks the interpretation of the symbol ranks.

`subterm_avoidance::accepts` checks forbidden roots and proper subtrees
of ground arena terms under explicit depth and work bounds. The
`synthesis_index` reader checks packed provenance counts and reads
selected syntax witnesses by ordinal, preserving the source grammar
and behavior-bucket order.

`Search::advance_with_plans` tries the initial refutation plans in the
caller's supplied order. The registry preserves optimized search when the
plans decline. `parallel_source::service` selects and performs enabled
cooperative worker events with separate work counts. `revision_source`
updates checked unary source closure artifacts over a shared atomic carrier.
`synthesis_buckets` groups and refines exact packed syntax provenance by
observed behavior.

`word_pair::compose` and `converse` operate directly on already checked
symbolic word-pair reports. `tree_automata` verifies ground membership and
emptiness over an open signature. `prefix_join` runs indexed joins one
bounded seek at a time, and `equivalence_partition` supports checked
finite class membership and projection. `closure_compile::linearize`
rewrites a supported recursion before building its unfolding cache.
`synthesis_step` combines behavior vectors and retains packed provenance.

`competing_search` serves two policies on the same validated source.
Each policy keeps its own cursor and has reserved service under caller
advice. The policies can include the checked initial-plan registry.
`answer::start_configured_with_word_pair` can publish a typed, owned
linked or independent word-pair report after the shared validation.
`synthesis_observation` verifies a behavior signature by evaluating the
supplied point queries in one retained source snapshot.

`CompetingSearch::start_linearized` runs a checked compiled alternative
with an independent original cursor. The nonlinear closure and indexed
triangle entries can complete supported ground source queries and preserve
pinned service when their checks decline. `word_pair::intersect` carries
linked equality through the resulting report. `synthesis_point` builds
verified source observations for a pre-encoded candidate.

The native map codec supports checked intersection, update, and deletion.
The seedless demand observer can close branching zero and call groups
with exact charged work. Synthesis candidates retain their checked
observations and can append new coordinates without reevaluating old ones.

`answer::start_query` shares one source check across the selected finite
ground and symbolic report plans. An unsupported plan leaves the next
plan or the ordinary optimized cursor available. `separator_path`
retains suffix answers by concrete separator for repeated projections.
The canonical set reader checks ordered ground keys directly. The leading
converse startup shares a canonical cursor under opposite answer views.
The synthesis witness bridge materializes an ordinal from a checked
provenance grammar for source point evaluation.

`Family::intersect_regular` combines unary and paired word reports, with
explicit capacity and alphabet outcomes. `word_pair_union` retains the
equality link on each clause. `synthesis_batch` checks a bounded ordinal
prefix and can resume the selected candidate at a pending source point.
The default-aware sort certificate checks the ordered source declarations,
and `CompetingSearch::start_factored` serves the checked factored copy
alongside the original pinned source.

`answer::start_query_with_word_pair_union` checks ordered source clauses
and emits an owned regular report with membership and emptiness queries.
`separator_source::session` reuses its closed cache across opposite-facing
projections. The nonuniform `context_index` provides checked prefix splits
and direct rank navigation. The output drain and synthesis checkpoints
retain resumable state and preserve the delivered records and source handles.

`sort_wellformed::start` verifies supplied certificates for ordered recursive
sorts, including defaults and the empty, singleton, or infinite intersection
condition. `productive_source` retains and services checked finite source
call-and-union graphs. `canonical_set::edit` checks insertion and deletion
of canonical source set keys. `failure_store` retains bounded reusable
exclusions over one immutable capture.

`macro_tree::decide` evaluates a checked ranked input DAG against a regular
output restriction. Each row stores a finite summary for all machine states
and parameter valuations. `MacroTree.decide_preimage_spec` verifies the result
under faithful encodings, and `MacroTree.decide_source_spec` relates it to an
explicitly certified source graph. `sort_regular_automata::discover` computes
the exact reachable states of a checked ordered sort table.

`answer::start_query_with_productive` selects a checked finite union-and-call
query or returns its original search cursor. `source_failures` binds reusable
grade exclusions to one actual source query. `context_compare` resumes indexed
context comparisons with a separate frontier budget. A carried-parameter
separator session reuses one finite cache across ground parameters, and
`canonical_map::join` renders paired values at shared source map keys.

`SearchMigration` checks duplicate operands in a running union and retains the
pending packet and next source depth. `failure_watch` verifies scoped indexed
conflict propagation on a narrowed demand. `failure_conflict` checks the latest
active premises of an admitted exclusion in a finite labeled decision trail.
`canonical_codec` routes typed
operations in one checked source snapshot. `context_source` recognizes finite
unary source expression graphs directly, and `tree_cardinality_synth`
generates and checks cardinality evidence for a validated transition table.

`tree_pair` retains exact linked and independent ranked-tree alternatives in
bounded union and intersection gates. `ranked_context` navigates one compressed
live path and shares checked ground siblings. The native sort synthesis entries
verify results against the actual declarations and retain the source cursor.
`failure_service` resumes an ordered captured join while skipping rows covered
by a checked exclusion at the requested grade.

Run the recursive counting example and tests from the repository root.

```sh
cd verified/rust
cargo run --locked --example count -- 3
cargo test --locked --all-targets
```

Charon translates the same Rust library that Cargo runs. Aeneas extracts its
Lean model into `lean/RwlogCore/`. The proofs `RwLogVerified.unfolding_evaluate_spec` and
`RwLogVerified.unfolding_evaluate_observation` connect the extracted Rust
evaluator to `RwLog.Naive.round` and the ground semantics. They preserve both
the exact spans and the completion flag as the arena and memo grow.
`RwLogVerified.checkedWordSearch_spec` checks finite prefixes starting
with `new_checked` and `advance_word`.
`RwLogVerified.checkedWordSearch_final_spec` proves that a completed report,
its emission prefix, and the pinned evaluator's full answer set agree.
`RwLogVerified.checkedWordSearch_covers_derivation` transfers ground
derivations, and `RwLogVerified.checkedWordSearch_preserves_reference_completion`
transfers finite completion from the pinned epoch-1 evaluator. The proofs
assume that the inputs represent a program and query, that the word symbols use
the verified encoding, and that the arena counters and indices have room for
the requested rounds. The structural validator combines with independent sort
evidence to establish source well-formedness. The executable boundary uses the
pinned Charon and Aeneas translation and the Rust compiler and runtime. Arena
ticks count modeled operations separately from host allocation and stack use.
`RwLogVerified.checkedOptimizedSearch_spec` checks the combined dispatch from
validated startup. `checkedOptimizedSearch_covers_derivation` and
`checkedOptimizedSearch_preserves_reference_completion` cover source
derivations and exact final reports through this entry point.
`RwLogVerified.GradeBuckets.advance_spec` and `read_through_spec` connect the
exact-weight interface to source derivations.

With Elan installed, run the Lean build and axiom audit.

```sh
cd verified/lean
lake build --wfail
```

The extraction script takes the pinned Charon and Aeneas versions on `PATH`.
With Nix flakes available, use these commands from the repository root.

```sh
source verified/versions.env
flake="github:AeneasVerif/aeneas/$AENEAS_COMMIT"
nix shell "$flake#aeneas" "$flake#charon" -c verified/extract.sh --check
```

Omit `--check` to regenerate the Lean files after editing the Rust library.
