# Optimization implementation

The [specification](optimization_specification.md) defines the acceptance
criteria. ACASE01 remains open for general well-formed source queries.

## ACASE01 burn-down

- [x] Use stock pinned Charon and Aeneas with reproducible extraction.
- [x] Extract the actual gate's startup and service transitions and the
  protected cursor over the checked integer tape. Protected matching runs
  directly without runtime proof tapes. Graph rows and completion notices
  are discarded.
- [ ] Prove full round normalization and readback, including sparse-slot
  renaming, guard transport and correspondence to pinned round products.
- [ ] Connect accepted source structure and sort encoding to the fixed
  source interpretation. Account for all public startup and readout code.
- [ ] Prove the whole public trace, including finite coverage, honest
  completion and preservation of reference termination.
- [ ] Check graph answer and completion claims inside the extracted gate.
  Keep protected service independent of the native optimizer's progress.

After ACASE01, generalize the current row family to the M05 exact-family
interface and connect backends through it.

## Executable verification boundary

The stock extraction shares source and term types between the gate, the
protected evaluator and the claim checkers in `RwlogCertificate`.
`RwlogSortCertificate` extracts sort admissibility separately. The sole
external function model is a UTF-8 view of the stock Lean `String`, used to
check typed source names. The extracted reference transitions use indexed
terms and instructions and never call that function.

`SourceCertificate.check_source_sound` proves exact query and declaration
correspondence. The gate's `start_source` and `advance_publication` proofs
tie the accepted tape to the initialized cursor, and the public prefix
to actual protected step results. `DirectReference` checks initialization, the ordered product
cursor and its emission and exhaustion transitions. The direct unifier
proves exact matching and a finite run under arena and stack bounds.
These are parts of the public correctness argument.

`lean/RwLog/Trusted/` defines the source denotation.
`lean/RwLog/Optimized/Epoch{Reference,Trace,Laws,Symbolic}.lean` contains the
pinned reference and its fixed-interpretation bridge. The Lean verification
build audits the exposed theorems.

## Live runtime inventory

The native boundary includes source diagnostics and tape preparation,
sort preparation, and materialization of the gate's emitted IDs as public
rows. The graph still performs synchronous speculative work in `advance`.
Its outputs can retire that lane but cannot update the gate's prefix or
completion status.

Paths in the second column are relative to each crate's `src/` directory.
The list covers the runtime module surface, including mixed files that also
contain extracted declarations.

| Crate under `verified/runtime/` | Files with native code on the query path |
| --- | --- |
| `engine` | `lib.rs`, `engine.rs`, `validation.rs`, `join_index.rs`, `row_constraints.rs`, `source_tape.rs` |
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

The protected cursor publishes raw constrained rows, including repeated
derivations. Existing query tests still exercise native constraint
reduction, deduplication and early completion. Those tests remain in place
while the corresponding checked behavior is restored.
