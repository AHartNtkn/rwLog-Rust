# Optimization implementation

The [specification](optimization_specification.md) defines the completion
criteria.

## Rust source runtime

The `rwlog::start` path in `verified/runtime/engine` validates typed source,
interns source names, compiles a scoped graph, and opens the root demand.
`Query::advance` services the same agenda for primitive constraints, recursive
calls, disjunction, conjunction, and existential projection. Its rows share an
append-only term arena and carry residual constraints in the fixed source
interpretation. Tests exercise finite and nonlinear recursion, symbolic
composition, constraint propagation, and resumption through this entry.

| Runtime boundary | Current evidence |
| --- | --- |
| Source validation and constraints | Sort preparation and guard evaluation use the compiled plan's canonical symbol IDs. `RuntimeValidation.check_wellFormed_spec` uses the extracted sort-certificate checker. The live reducer projects hidden variables constrained only by unary sort guards. `HiddenSorts.step_spec` verifies its bounded state scan, and `SortProjection.project_exact` relates groups of jointly satisfiable guards to the projected row. Source string decoding, grouping, and validation adapters still need direct refinement. |
| Graph lowering | `GraphLowering.emit_span_spec` and `patch_call_spec` cover the extracted span layout and recursive fixup steps. `GraphTermLowering.compile_term_spec` proves scoped term lowering against the interning operations' contract. `RuntimeMetadata.source_metadata_spec` verifies the live ground-fact passes from a decoded plan. The interner and whole compiler driver must establish `Runtime.DecodedPlan.SourceAt` for the public entry. |
| Scoped rows and term operations | `Runtime.Term.unify_correct` verifies that the extracted Rust solver returns a most-general finite binding, refutes the equations, or pauses with the same solution set. The memoized occurs check uses the four exact scoped-set operations in `MemoLaws` as its library boundary for Rust’s `BTreeSet`. `RwLogAnswers.joined_readback_exact` and `joined_refutation_exact` apply that result to a decoded join job. The whole native job transition still has to establish the decoding and receipt invariants. |
| Demand tables and scheduling | Tables are keyed by instruction and normalized ground bindings. Conjunction planning sends inferred bindings to either operand. Hide and Call translate the key into the child's scope. `RuntimeQueue` and `RuntimeDelivery` verify live queue ticket, row publication, and reader updates under the standard collection contracts. `Runtime.ScopedEngineCorrect` relates scoped service and support to source coverage and honest completion. The full native engine must still establish these invariants and preserve reference termination. |

The production path and the pinned evaluator have different observation
orders. The remaining refinement work must connect the actual Rust table
and agenda transitions to the Lean support, service, and completion
contracts, including preservation of reference termination. General
constraint projection, mixed answer families, specialized solver dispatch,
and the other optimization requirements remain open.
