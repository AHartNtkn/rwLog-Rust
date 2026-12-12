# Optimization implementation

The [specification](optimization_specification.md) defines the acceptance
criteria. The extracted protected gate satisfies the reference contract for
accepted typed sources under the stated capacity bounds. The remaining native adapters and
optimized-result boundary are tracked below.

## ACASE01 burn-down

- [x] Use stock pinned Charon and Aeneas with reproducible extraction.
- [x] Extract the actual gate's startup and service transitions and the
  protected cursor over the checked integer tape. Protected matching runs
  directly without runtime proof tapes. Graph rows and completion notices
  are discarded.
- [x] Compose native leaves, fusion, and Cartesian traversal into finite
  protected rounds under the native capacity bounds.
- [x] Relate checked source structure and sort encoding to the fixed
  source interpretation, using the sort validator's actual success cases.
- [x] Extract public span readout and remove the eager native answer copy.
- [ ] Account for the remaining native startup adapters.
- [x] Prove the extracted gate trace, including finite coverage, honest
  completion and preservation of pinned reference termination. The theorem
  covers arbitrary successful budgets on the live protected-only path.
- [ ] Check graph answer and completion claims inside the extracted gate.
  Keep protected service independent of the native optimizer's progress.

After ACASE01, generalize the current row family to the M05 exact-family
interface and connect backends through it.

## Executable verification boundary

The stock extraction shares source and term types between the gate, the
protected evaluator and the claim checkers in `RwlogCertificate`.
`RwlogSortCertificate` extracts numeric sort conversion and admissibility separately. The sole
external function model is a UTF-8 view of the stock Lean `String`, used to
check typed source names. The extracted reference transitions use indexed
terms and instructions and never call that function.

`SourceCertificate.check_source_sound` relates the typed query, relation
definitions and ordered sort declarations to the accepted tape. It covers
shadowed sort declarations. The gate's `start_source` proof ties the accepted
tape to the initialized cursor. `advance_publication` relates the public
prefix to actual protected step results. `advance_executes_native_run` lifts a
finite native prefix and its completion to the protected-only gate.
`DirectReference` proves finite readback through the actual guard cursor and
finite normalization, observation and restart of pinned rounds. The Cartesian
cursor preserves ordered coverage using the exact per-pair fusion result.
`finish_protected_prefix` proves the ordered sequence through a requested
depth or earlier pinned completion on actual extracted steps.
`checked_public_contract` relates successful extracted startup, source
structure and sort evidence to all successful protected-only service traces.
Its progress assumptions concern native arena, stack, depth and publication
capacity. `read_answer_decoded` verifies that the public accessor materializes
only the selected span with its exact columns and guards. Rust borrows
the gate’s cumulative answer family and forwards observations to it.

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
| `engine` | `lib.rs` converts gate status and forwards readout. `source_tape.rs` interns spelling, proposes the integer tape, and releases the boxed source iteratively. `validation.rs` supplies source diagnostics, sort certificate construction, and admissibility over the gate's numeric declarations. |
| `graph` | `source.rs` defines the typed interface. The structural checker and its stack operations are extracted through the live gate. |
| `sorts` | `tree_cardinality_synth.rs` proposes cardinality witnesses. Native setup calls helpers in `sort_mutual_automata.rs`, `sort_regular_automata.rs`, `tree_automata.rs` and `tree_cardinality.rs` outside the extracted checker roots. |

The live native trait implementations are `DefinitionNames` for
`SourceNames`, `ValidationMap` for `HashMap`, and `ConstructorSet` for
`BTreeSet` in `engine/src/validation.rs`.
Rust uses native allocation, handle sharing, byte/string operations,
indexing and error conversion in these adapters.

The protected cursor publishes raw constrained rows, including repeated
derivations. Native constraint reduction, deduplication and optimized early
completion are pending behind the checked boundary.
