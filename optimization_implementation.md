# Optimization implementation

The [specification](optimization_specification.md) defines the acceptance
criteria. The current audit covers the Lean reference and extracted certificate checks.
The public Rust evaluator still needs an end-to-end proof.

## ACASE01 burn-down

- [x] Use unmodified pinned Charon and Aeneas, with reproducible generated
  files and an audit restricted to standard Lean axioms.
- [x] Replace completion cuts with a protected reference policy.
- [x] Check the raw source tape against typed input in public startup and
  prove its query and declaration correspondence.
- [x] Discard graph-engine rows and completion notices that lack a
  certificate. Continue servicing the protected policy after the graph is
  discarded.
- [x] Remove the runtime proof-tape production and checking from protected
  matching.
- [ ] Directly extract and verify the protected reference engine over the
  checked integer tape, including scope conversion, matching and exact rounds.
- [ ] Directly extract the public query gatekeeper and prove the checked
  source, service and publication contracts at `start` and `advance`.
- [ ] Accept optimized answers and early completion through checked
  derivation and exactness certificates in that gatekeeper.
- [ ] Close end-to-end soundness, completeness, symbolic coverage, honest
  completion and preservation of reference termination.

M05 follows ACASE01. The row-only public family remains
`Vec<Arc<Answer>>` during this work.

## Executable verification boundary

Stock Charon and Aeneas extract three small units. The core unit verifies
term, span, refutation and most-generality certificate checkers for use by
unverified optimizing backends. The protected lane computes fusions using
the ordinary matcher while its directly extracted replacement is in
progress. The stock selector's reservation theorem proves that every two
selections allocate at least one protected slot.

The second unit checks admissibility of the ordered sort representation via
`rwlog_sorts::sort_wellformed::check_prepared`. Public startup calls that
checker for nonempty sort lists. Source-to-encoding fidelity and installed
membership-table fidelity remain open.

The third unit checks typed source against the raw tape. It uses one thin
UTF-8 view, `String::as_bytes`, defined over the stock Lean String model.
The checked spelling theorem identifies the exact source string at a
claimed ID. The raw-term bridge proves equality of the checked term
records. `SourceCertificate.check_source_sound` identifies the query and
each original declaration on an accepted tape, with exact call resolution.
Dense scope conversion and sort installation remain separate obligations.

`lean/RwLog/Trusted/` defines the source denotation.
`lean/RwLog/Optimized/Epoch{Reference,Trace,Laws,Symbolic}.lean` contains
the pinned reference and its fixed-interpretation bridge.
`lean/AxiomAudit.lean` checks the reference theorems.

## Live runtime inventory

The following Rust directories contain native code on the public query
path. Graph computation supplies speculative work. The current public
wrapper accepts rows and completion only from the protected policy, whose
direct verification remains open.

Paths in the second column are relative to each crate's `src/` directory.
The list covers the runtime module surface, including mixed files that also
contain extracted declarations.

| Crate under `verified/runtime/` | Files with native code on the query path |
| --- | --- |
| `engine` | `lib.rs`, `engine.rs`, `reference.rs`, `validation.rs`, `join_index.rs`, `row_constraints.rs`, `source_tape.rs` |
| `graph` | `activation.rs`, `adapter.rs`, `arena.rs`, `constructors.rs`, `demand.rs`, `driver.rs`, `interning.rs`, `lowering.rs`, `native_storage.rs`, `plan.rs`, `sort_lowering.rs`, `source.rs`, `source_structure.rs` |
| `term` | `ground.rs`, `guard_head.rs`, `locals.rs`, `unify.rs`, `view.rs`. The node datatype in `view.rs` is shared with the extracted checker. |
| `answers` | `lib.rs`, `assemble.rs`, `columns.rs`, `readback.rs`, `slots.rs`, `solve.rs` |
| `agenda` | `lib.rs`, `advance.rs`, `candidates.rs`, `completion.rs`, `component_request.rs`, `delivery.rs`, `producer.rs`, `publication.rs`, `queue.rs`, `reduction.rs`, `registry.rs` |
| `sorts` | `filter.rs`, `grouping.rs`, `guard.rs`, `projection.rs`, `reduction.rs`, `sort_input.rs`, `tree_cardinality_synth.rs`. The admissibility checker extracts the reachable checks from `sort_automata.rs`, `sort_decision.rs`, `sort_mutual_automata.rs`, `sort_regular_automata.rs`, `sort_wellformed.rs`, `tree_automata.rs` and `tree_cardinality.rs`. |

The native trait implementations include the following runtime operations.

| Location | Trait implementations |
| --- | --- |
| `engine/engine.rs` | `TableReaders`, `TableRows` and `TableEntry` for `Table`. `ReaderFrontiers`, `ComponentGraph`, `RegisteredRead`, `ArrivalSink`, `PairSink` and `RelaySink` for `Engine`. `EngineStorage` for `StdStorage` and `EngineQueue` for `VecDeque`. |
| `engine/validation.rs` and `engine/row_constraints.rs` | `DefinitionNames` for `SourceNames`, `InputObserver` for `SourceIndex`, `ValidationMap` and `GroundStorage` for `HashMap`, `ConstructorSet` for `BTreeSet`, `ground::Storage` for `GroundMemo`, `ground::Transitions` for `SortMachine`, `UnaryGuard` for `GuardDecoder` and `GuardPoll` for `GuardCheck`. |
| `graph/adapter.rs`, `graph/arena.rs`, `graph/constructors.rs`, `graph/native_storage.rs` and `graph/plan.rs` | `DefinitionLookup`, `TermSink` and `PlanAdapter` for `Adapter`. `NodeIndex` and `SymbolIndex` for `Index`, `SymbolSink` for `Arena`, `ConstructorIndex` for `ConstructorMap`, `Borrow<str>` for `SharedName` and `Storage` for `Compiler`. |
| `answers/lib.rs` and `answers/slots.rs` | `Reserve` for `CheckedReserve`, `ConstraintIndex` for `HashSet`, `AlphaIndex` for `HashMap`, `ReadStore` for `ArenaReadStore`, `RowSink` for `OutputRow`, `OrderedLocals` and `LocalCollector` for `TemplateSlots`, `DraftSolver` for `Arena` and `AllocateSlot` for `CheckedSlots`. |
| `agenda/component_request.rs`, `agenda/producer.rs`, `agenda/publication.rs`, `agenda/queue.rs` and `agenda/registry.rs` | `WaitingRoots` and `Fifo` for `VecDeque`, `ActivateWork` and `DeliveryWork` for `Work`, and `EdgeIndex` and `DemandMap` for `HashMap`. |
| `sorts/filter.rs`, `sorts/grouping.rs` and `term/unify.rs` | `GuardBuffer` for `VecGuards`, `GroupIndex` for `HashMap` and `OccursMemo` for `NativeMemo`. |

Native error conversions, defaults, equality, hashing and handle sharing also
run outside extraction. The current Lean theorems use the stock semantics for
checked slices, scalar operations, enum cases and read-only vectors.

The public gate currently declines all graph-producer results because the
producer supplies no admissible root certificate. The protected policy
continues, with the same checked source tape and constraint reducer.
Graph-only completion workloads remain pending at their existing test
budgets until the gate can accept a checked early-completion certificate.
