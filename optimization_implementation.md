# Optimization implementation

The [specification](optimization_specification.md) defines the acceptance
criteria. The current audit covers the Lean reference and extracted certificate checks.
The public Rust evaluator still needs an end-to-end proof.

## Executable verification boundary

Three non-overlapping Rust checking units use stock extraction. The certificate
crate checks arena suffixes, shared substitutions and witnesses for row
subsumption, intersection and composition. It reads slices and allocates
nothing. Lean's `RwLogVerified.Images.check_images_spec` interprets every
accepted image as a symbolic substitution under the arena interpretation.
The three `RwLogVerified.Rows` theorems check inclusion in the general span,
intersection, or composition specified by each accepted witness. Publication
and completion in `Query::advance` check the arena's appended node records.
`RwLogVerified.Arena.check_arena_suffix_spec` proves the exact check, and
`Arena.records_extend` and `Arena.arenaAt` establish finite term decoding
from the checked records given immutable arena extension. Each successful
reference intersection or composition checks its row against both premises
before retaining it. The shared solver supplies substitution images, guard
links and an existential composition witness. `GuardCoverage` checks that
every unreduced result guard is the image of a premise guard and that both
premise guard stores are preserved. `CheckedFusion.intersection_exact` and
`CheckedFusion.composition_exact` prove equality when the most-generality
checker accepts evidence on the original endpoint equations. The
protected lane now generates and checks that evidence from the shared
solver's actual binding ancestry and retained row images. Its successful
fusions denote the same relation as the corresponding pinned operation
under every interpretation. Row reduction, whole reference rounds, and
the root publication proof remain open.

The same native matcher records contradiction candidates for the protected
lane. A failed fusion prunes only when the stock checker accepts a rigid
clash or a proper occurs cycle on the original endpoint equations.
`SpanRefutation.span_equations_spec` identifies those scoped equations.
`SpanRefutation.clash_prunes` and `SpanRefutation.occurs_prunes` connect
accepted contradictions to the pinned span operation under the arena
interpretation and the stated symbol-identity conditions.

The existing `rwlog_sorts::sort_wellformed::check_prepared` has its own unit.
`SortWellFormedNative.check_prepared_spec` proves the finite-intersection
condition for accepted declarations, given the source decoding and injective
symbol interpretation. Public startup uses this exact Rust checker for
nonempty sort lists. Fidelity of the source encoding and of the installed
membership table remain open at the public entry boundary.

The third unit checks typed source against a raw tape. It uses one thin
Rust primitive, `String::as_bytes`, defined in Lean as the UTF-8 bytes of the
stock String model. The spelling theorem identifies the exact source string
at a claimed ID. The raw-term bridge verifies the corresponding prefix of
term records. Public startup wiring, the source-to-tape denotation
proof, and sparse per-span variable renaming remain open.

Charon and Aeneas use their upstream pinned commits. Extraction replay
compares the generated types and functions byte for byte and checks that
the UTF-8 view is the source unit's only external. Lake audits the checked
declarations against Lean's standard axioms. The extraction uses no custom
axioms, generated-file rewrites, or models of standard-library internals.

The source denotation is in `lean/RwLog/Trusted/`. `Span.compose_isSome_iff`
and `Span.meet_isSome_iff` connect the pinned normalizer's pruning decisions to
ground matching with every guard admitted. The fixed-sort interpretation determines the
published denotation. The pinned epoch-1 reference
and its fixed-sort bridge are in `lean/RwLog/Optimized/Epoch{Reference,Trace,Laws,Symbolic}.lean`.
`lean/AxiomAudit.lean` audits the reference theorems.

## Live runtime inventory

The following Rust directories still run outside extraction on the public
path. These algorithms currently control what the public evaluator emits
and when it completes. The stock checker has yet to replace that trust.

Paths in the second column are relative to each crate's `src/` directory.
The list covers the runtime module surface, including mixed files that also
contain extracted declarations.

| Crate under `verified/runtime/` | Files with native code on the query path |
| --- | --- |
| `certificate` | `recorded_refutation.rs` converts the native candidate into a checker tape. Accepted claims come from the extracted checks. |
| `engine` | `lib.rs`, `engine.rs`, `reference.rs`, `validation.rs`, `join_index.rs`, `row_constraints.rs` |
| `graph` | `activation.rs`, `adapter.rs`, `arena.rs`, `constructors.rs`, `demand.rs`, `driver.rs`, `interning.rs`, `lowering.rs`, `native_storage.rs`, `plan.rs`, `sort_lowering.rs`, `source.rs`, `source_structure.rs` |
| `term` | `evidence.rs`, `ground.rs`, `guard_head.rs`, `locals.rs`, `unify.rs`, `view.rs`. The node datatype in `view.rs` is shared with the extracted checker. |
| `answers` | `lib.rs`, `assemble.rs`, `columns.rs`, `fusion.rs`, `fusion_generality.rs`, `readback.rs`, `slots.rs`, `solve.rs` |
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

The public query alternates graph and reference service. The reference
has its own epoch depth, normalization continuation, and constraint-checking
state. Both policies reuse the term arena and publish to one deduplicated
answer prefix. The protected reference replaces the completion-layer graph
builder and its specialized scheduling. Ordinary table and component closure
remain available to the graph policy.

The remaining boundary must connect source and plan evidence, derivation
and exact-family certificates, and completion evidence to public observations.
Finite reference coverage and completion need an exact Rust-to-Lean round
bridge and a proof of service through the public query. A policy's
`Complete` currently reaches the public result through the native wrapper and
the arena check. General honest completion remains open.

## Acceptance status

| Requirement | Status |
| --- | --- |
| M01 and ACASE01 | Lean reference bridge in place. General public Rust soundness, point completeness, symbolic coverage, honest completion, and termination preservation are open. |
| M02–M04, M06, M10–M12 | Single runnable Rust source entry with shared graph, term arena and table engine. Protected reference service and shared publication run through the public query. Their semantic and service proofs remain open. |
| M05 | The Rust public family currently holds rows. The common exact-family interface is open. |
| M20 | Three stock checker extractions and the reference and checker axiom audits build with Lake. Whole-query certificate correctness remains open. |
| Remaining modules, fragments and acceptance cases | No end-to-end implementation claim. |
