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
| Source validation and constraints | `SourceStructure.check_with_sorts_spec` combines the extracted structural scan with the sort-certificate checker. `PlanSortInput.lower_and_prepare_input_spec` connects the live sort lowering and input encoder to the same ordered source declarations under the bounded interner and index contracts. `PlanSortInput.check_prepared_wellFormed_spec` connects that input to the native checker. `PreparedProjection.check_membership_spec` proves that the accepted startup certificate justifies each first-declaration membership column and supplies a ground witness for every state that projection can use. The live reducer projects hidden variables constrained only by unary sort guards. `HiddenSorts.step_spec` verifies its state scan and `SortProjection.project_exact` gives exact projection for those groups. `Grouping.record_columns_spec` verifies the live grouping of hidden guards by slot. `Runtime.Term.unary_local_spec` verifies the live recognizer for a unary symbol applied to a local variable. `Projection.step_correct` verifies the live projection scan and witness dispatch together under the term classifier, membership-table, and cursor-layout contracts. It proves that a projected row preserves the guard denotation and that an exhausted hidden intersection refutes the row. The preceding ground-constraint pass still needs its combined refinement. |
| Graph lowering | `GraphNativeAdapter.compile_with_storage_decoded_spec` establishes `Runtime.DecodedPlan.SourceAt` for the live compiler wrapper under the library storage contracts, finite allocation bounds, and decoded sort list. It covers first-match definition lookup, dense scopes, provisional instructions, recursive fixups, and definition and query roots. `ArenaInterning` checks the native interner's map and vector updates under exact library-operation contracts. `RuntimeMetadata.source_metadata_spec` verifies the live ground-fact passes. `RuntimeConstructorIndex.actual_refutes` verifies the live classifier and pruning for incompatible constructor heads or arities under the arena decoding and constructor index contracts. |
| Scoped rows and term operations | `Runtime.Term.unify_correct` verifies that the extracted Rust solver returns a most-general finite binding, refutes the equations, or pauses with the same solution set. The memoized occurs check uses exact `BTreeSet` operations under `MemoLaws`. `JoinSelect.select_finishes` and `JoinSlots.prepare_finishes` bound the live selection and slot allocation phases. `RwLogAnswers.finite_native_join_match` proves finite matching service across append-only arena changes given machine capacity. `ReadbackFlow.root_sequence_returns` gives finite native service for readback of a finite sequence of roots with the shared memo store. The outer answer job must still connect the phases. |
| Demand tables and scheduling | Tables are keyed by instruction and normalized ground bindings. `RuntimeRegistry.demand_spec` verifies stable lookup, fresh allocation, and the ticket check under native storage contracts. `RuntimeActivation.activation_at_spec` verifies the routing decisions used on activation, including exact empty-demand checks and two-way join restrictions. `RuntimeDeliveryInvariant` relates extracted registration, publication, wake, and consume operations to reader coverage and remaining delivery work. `register_active_healthy`, `publish_leaf_healthy`, and `service_wake_healthy` verify the live reader and row mutations together with their exact FIFO appends. Registration and publication preserve the total unread-row count. `consume_payload_spec` checks the actual row and route readout. `checked_lifecycle_spec` verifies that global quiescence requires an empty agenda, zero outstanding counts, and matching ticket frontiers. The live scheduler also seals tables when their own row work and retained input cursors are settled. `RuntimeCompletion.can_close_exact` relates this local closure decision to exact table denotation under input and operator contracts. `empty_both_of_closed_operand` proves the stronger rule for an empty restricted conjunct, and `query_lifecycle_spec` verifies the public status check when the root is sealed and unrelated work remains. `completed_readers_spec` combines that check with the reader invariant to show every installed cursor has drained its retained prefix. `NativeReaderRun.retained_prefix_is_serviced` gives a finite service horizon for a retained prefix under the native reader trace contracts. `RuntimePublicationKey.next_cell_spec` verifies the structural key traversal and its per-row work. The table uses one shared edge map per row index. `RuntimePublicationKey.commit_indexed_spec` verifies that duplicate commits name a retained row with the same key, and fresh commits append exactly one row. `RuntimePublication` connects the native commit to source support and candidate coverage under the row decoder and keyed inference receipt contracts. `RuntimeJoinIndex.admit_spec` verifies indexed candidate admission and pair ownership relative to the recorded constructor keys. `RuntimeJoinCursor.step_after_append_spec` verifies that later arrivals preserve already captured cursor prefixes. `RuntimeQueue.offer_aligned` verifies that the live pop selects the exact head and advances the service frontier, and `schedule_aligned` preserves contiguous tickets on append. `RuntimeAdvance.service_of_pulse` connects the extracted production pump and credit counter to budget use, append-only emissions, and FIFO service under the native work-handler contracts. `Runtime.ScopedEngineCorrect` relates scoped service and support to source coverage and honest completion. The full native engine must still compose these invariants and preserve reference termination. |

A recursive completion walk runs in the same FIFO and checks one table per
credit. It follows only drained, idle producers and marks each table once
per walk. New row work on a marked table invalidates the walk.
`RuntimeComponent.service_component_spec` verifies the extracted visit,
including the dependency reads and exact stack transition.
`Visited.ledger` connects the stack to the stamped table slots, and
`watched_work_invalidates` checks invalidation of queued and visited slots.
`ScopedEngineCorrect.component_exact` proves exactness of a settled dependency
component under the source support, work-handler, and completed-boundary
contracts. The engine-to-contract refinement for the whole trace remains open.

The production path and the pinned evaluator have different observation
orders. The remaining refinement work must connect the actual Rust table
and agenda transitions to the Lean support, service, and completion
contracts, including preservation of reference termination. General
constraint projection, mixed answer families, specialized solver dispatch,
and the other optimization requirements remain open.
