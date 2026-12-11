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
| Source validation and constraints | Sort preparation and the guard evaluator use the compiled plan's canonical symbol IDs. `RuntimeValidation.check_wellFormed_spec` uses the independently extracted sort-certificate checker. `Runtime.Guard.classify_refuted_spec` and `ground_sort_reads_spec` verify the native guard decisions given the decoded arena and checked sort table. The source string, interning, and validation adapters need direct refinement. |
| Graph lowering | `GraphLowering.emit_span_spec` and `patch_call_spec` cover the extracted span layout and recursive fixup steps. `GraphTermLowering.compile_term_spec` proves scoped term lowering against the interning operations' contract. `Runtime.DecodedPlan.SourceAt` states the invariant for the full source compiler and `root_stage_exact` relates decoded stages to source call-depth semantics. The interner and whole compiler driver must establish that invariant for the public entry. |
| Scoped rows and term operations | `Runtime.Term.unify_correct` verifies that the extracted Rust solver returns a most-general finite binding, refutes the equations, or pauses with the same solution set. `RwLogAnswers.joined_readback_exact` and `joined_refutation_exact` apply that result to a decoded join job. The whole native job transition still has to establish the decoding and receipt invariants. |
| Demand tables and scheduling | Tables are keyed by instruction and normalized ground bindings. Conjunction planning sends inferred bindings to either operand. Hide and Call translate the key into the child's scope and the scheduler uses extracted cursor, ticket, and completion checks. `Runtime.ScopedEngineCorrect` relates the scoped service and support obligations to source coverage, equivalence and honest completion. Rust metadata, registration, and job refinement must discharge these obligations for actual runs. Preservation of reference termination remains open. |

The production path and the pinned evaluator have different observation
orders. The remaining refinement work must connect the actual Rust table
and agenda transitions to the Lean support, service, and completion
contracts, including preservation of reference termination. General
constraint projection, mixed answer families, specialized solver dispatch,
and the other optimization requirements remain open.
