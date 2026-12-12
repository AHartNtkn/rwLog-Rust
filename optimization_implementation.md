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

`rwlog::start` checks the typed source and the ordered sort declarations.
`Query::advance` runs the extracted gate with the protected lane enabled.
The native graph engine currently runs in its own tests. Compiling or
stepping it is outside the required public path until it can supply
certificates and run without delaying protected progress.

| Crate under `verified/runtime/` | Unextracted code reachable from public startup or service |
| --- | --- |
| `engine` | `lib.rs` converts gate status and materializes rows. `source_tape.rs` interns spelling, proposes the integer tape, and releases the boxed source iteratively. `validation.rs` supplies source diagnostics, sort certificate construction, and the native admissibility handoff. |
| `graph` | `source.rs` defines the typed interface. `source_structure.rs` and the stack helpers in `lowering.rs` check source structure. `arena.rs`, `interning.rs`, `native_storage.rs` and `sort_lowering.rs` provide the sort-name interner and ordered declaration adapter. |
| `sorts` | `sort_input.rs` encodes declarations. `tree_cardinality_synth.rs` proposes cardinality witnesses. Native setup calls helpers in `sort_mutual_automata.rs`, `sort_regular_automata.rs`, `tree_automata.rs` and `tree_cardinality.rs` outside the extracted checker roots. |
| `answers` | `lib.rs` provides the plain public `Answer` and `AnswerFamily` data types. The native answer-job pipeline is inactive. |

The live native trait implementations are `DefinitionNames` for
`SourceNames`, `InputObserver` for `SourceIndex`, `ValidationMap` for
`HashMap` and `ConstructorSet` for `BTreeSet` in `engine/src/validation.rs`,
and `SymbolSink` for `Arena`, `SymbolIndex` for `Index` and `Borrow<str>`
for `SharedName` in the graph interner. Rust uses native allocation,
handle sharing, byte/string operations, indexing, and error conversion in
these adapters.

The protected cursor publishes raw constrained rows, including repeated
derivations. Existing query tests still exercise native constraint
reduction, deduplication and early completion. Those tests remain in place
while the corresponding checked behavior is restored.
