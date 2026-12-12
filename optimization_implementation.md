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

### Live Rust extraction inventory

`RwlogEngine` extracts `rwlog::start` and `Query::advance` from the
production Rust roots along with `Query::status`, `answers`, `node`, and
`symbol`. The emitted model includes the concrete engine, agenda,
`HeadIndex`, `RowReduction`, and their runtime implementations. It calls
the graph compiler and arena in `RwlogNativeGraph`, answer jobs and readback
in `RwlogNativeAnswers`, and the concrete source, sort, and ground constraint
transitions in `RwlogValidationSource` and `RwlogValidation`. The entry-point
refinement to the reference and ACASE01 remain open.

Extraction preserves Aeneas output verbatim. The pinned tool qualifies generated
discriminant instances, preserves generic trait binders, and imports the
extracted definitions identified in `verified/lean-models/`. The Engine
bindings forward to the imported validation methods and pass the concrete
standard map and frame storage dictionaries.

| Rust source outside extraction on the live path | Standard-library boundary |
| --- | --- |
| `verified/runtime/graph/src/native_storage.rs` | `Index::new`, `with_capacity`, `len`, and the concrete `get` and `insert` implementations for node, constructor, and numeric keys. Also `Index<usize, usize>::get_or_insert`, the `String` map's `get` and `record_first`, and the shared-name map's `insert` and `get_spelling`. These operations expose `HashMap` allocation, lookup, and entry updates. |
| `verified/runtime/graph/src/native_storage.rs` | `SharedName::new`, `share`, and `spelling`, with its `Borrow<str>`, `Eq`, `PartialEq`, and `Hash` implementations over `Arc<str>`. The remaining primitives are `empty_text`, `text_view`, and the box move `unbox`. |
| Rust standard library | Vector and slice operations, hash maps and sets, ordered set iteration, heap operations, FIFO operations, reference-counted handles, strings, scalar arithmetic and comparisons, and their standard equality, ordering, hashing, borrowing, cloning, default, and control-flow implementations. Their bindings live in Aeneas's standard library and the runtime modules' `TypesExternal` and `FunsExternal` files. |

`RwlogEngine` includes the concrete Rust implementations of `DemandMap`,
`Fifo`, `WaitingRoots`, and `EngineQueue`. The graph and answer modules include
`NodeIndex`, `SymbolIndex`, `OccursMemo`, `AlphaIndex`, `ConstraintIndex`,
and `Reserve`, and the validation modules include the concrete
`ValidationMap`, `ConstructorSet`, and `GroundStorage` implementations.
The standard-library models abstract layout, capacity, and reference counts.
The axiom audit checks the actual public entries, pump, join index, and row
reducer. `StdStorage.allocationAllowed` is their explicit allocator assumption.

`rwlog_engine.start_source_error` verifies error propagation through the
public `start`. `start_new_spec` connects the checked source, compiled plan,
and prepared sorts to the concrete startup state. Startup opens one root table
with an activation ticket and, when the compiled plan requires it, a completion
build ticket. `NativeValidationEntry.validate_structure_spec` connects the
concrete source scanner to structural well-formedness within native encoding
and frontier capacity.
`NativeSourceStartup.admitted_start` connects a successful public `start`
to source well-formedness and the exact decoded graph on the returned
query. It uses the symbol interpretation from the final arena, the
actual sort checker, and the stated source and storage bounds.

`Query.advance_zero` verifies the empty emission range for zero credits.
`Query.advance_readout` identifies the root-row interval, and
`Query.advance_complete_root_closed` requires a closed root for a completed
report. `Query.advance_after_complete` proves that a completed query returns
an empty interval and retains its state under further advances.
The public readout proofs identify the answer slice with the retained rows,
node handles with their arena entries, symbol handles with their interned
spellings, and status with the returned advance report.
`NativeObservation.advance_root_denotation` relates the actual emitted
interval to root denotation assuming the publication steps preserve captured
rows and extend the arena and row buffer by prefix.
`NativeHeadIndex.insert_exact_spec` proves that the concrete index records
each arriving row in its corresponding constructor bucket. `capture_rigid`
proves that freezing the actual bucket slices retains exactly the compatible
row IDs, with each candidate present once.
`NativePublication.root_append_denotation` proves that the concrete root
publication adds exactly the offered row's denotation. The dispatch proof
connects that append to the actual key traversal and published row ID.
Publishing only to a different table preserves the root buffer. A rejected
publication preserves the retained rows, including at the ticket-capacity limit.
`NativePublication.next_cell_exact` connects each native key cursor step to
the structural key and its remaining work. Equal complete keys preserve
row denotation in the same arena. For a correctly indexed completed path,
`engine_duplicate_covers` identifies the exact retained row covering a
duplicate candidate.
The native key and commit proofs preserve previously indexed rows and
the exact edges seen by other in-flight cursors. A concrete copy pump
queues the captured source row. At an actual root seal, the finite
publication trace proves that a copy reached an equivalent retained row,
using the recorded trie, producer debt, and captured-arena invariants.
`PumpStep.frames` derives retained rows and the FIFO tail directly
from every returned native dispatch, including partial-error paths.
`NativeProducerServiceDebt.root_publish_aligned` proves that a concrete
root publication step during Copy or Drain preserves the correspondence
between producer debt and physical queued work through retirement and closure.
`root_copy_aligned` proves the same for the actual CopyCompletion step,
including an exhausted cursor. A Wake step preserves the same accounting
while it schedules unowned delivery work.
`NativePlanBridge.compile_frame`
verifies the compiler result preserves the source tape and arena prefixes
through completion and metadata preparation. `CompileFrame.sourceAt_of_patterns`
transports decoded source correspondence from the canonical compiler's core
output to the final plan. `NativeCompilerModel.admitted_frame`
establishes that correspondence for the actual Rust lowering under the
initial arena invariant and bounded source traversal and storage. It
also proves that the final arena preserves the sort pass's symbol handles
and has unique spellings. `admitted_frame_width` derives the actual
scope-width read for each represented source operand whose slots fit.
`NativePlanMetadata.of_compile_frame` verifies the emitted mandatory
metadata under the physical arena readout and indexing hypotheses. The
legacy graph extraction imports the canonical lowering types and completion
layer step, so both proofs use the same emitted definitions.
`NativeEquationPipeline.verified_equation_row` connects the actual
`AnswerJob` match and readback steps to the original equation's row
denotation. It uses the represented source draft and its column layout.
Readback can rebase across append-only arena extensions.
`NativeEquationJob.verified_source_equation` starts at the actual
`AnswerJob::start_equation` and carries template construction, allocation,
matching, and readback to one equation row. Its premises include the
represented operands, the measured operand widths, and the native trace.
`NativeJoinJob.prepared` verifies the native join selection and assembly
against both captured rows. `NativeRowReadback.Complete.denotation`
links bound readback to the draft using the principal matcher result,
with exact deduplication of output guards.
`NativeJoinSolve.verified_joined_row` follows the actual bound and
unbound join paths to a Ready row and proves that its denotation is the
conjunction of the two captured operands.
`NativeCompilerStorage` verifies the concrete compiler's dense slot writes,
first-definition lookup, metadata writes, and stable term and symbol handles
under the corresponding capacity and readback invariants.
`NativeDirectory.demand_active_directory` proves that the concrete demand
operation preserves a unique table per key. A fresh demand appends one
table and one activation ticket while preserving prior table addresses.
`engine_subscribe_at` preserves that directory through reader admission,
including when the reader cannot be admitted after allocation. The demand
observation reads the row denotation at the physical slot selected by the key.
The native Choice, Hide, and Call activation proofs identify their
actual child keys, destination inputs, and stored reader routes, including
when two subscriptions refer to the same producer.
`NativeBoth.activate_scoped_join` connects the actual restricted child
demands and join readers to scoped conjunction using the certified
mandatory summaries. `NativePruning.dispatch_pruned` connects the
actual Empty dispatch to a certified constructor refutation or mandatory
key clash and checks the activation debit.
`NativeDelivery.engine_consume_at` identifies the exact retained row and
installed consumer served by a native delivery ticket. It checks the cursor
update, delivery debit, and the actual forwarding, transport, or join call.
An unread reader appends exactly one continuation for itself. A drained
reader checks its dispatched destination for closure.
`Query.advance_trace` relates each returned credit to a concrete FIFO pump
step on the actual query state. An under-budget return records the physical
stop condition. `Query.advance_emitted_suffix` identifies the exact appended
rows. `Query.advance_offers` and `Query.advance_queued_after` track each
original ticket by its FIFO offset across the charged prefix. `Engine.service_dispatch` connects a serviced ticket to its
actual dispatch, including dispatch failures and retirement.
`Query.advance_runs_trace` realizes a finite sequence of these steps from
its starting snapshot with the corresponding budget.
`try_close_ordinary` ties a newly closed ordinary table to the actual
source tables and reader cursors. The physical reads establish either
drained inputs or a closed empty join side. The semantic closure proof
still needs exact delivery, source settlement, and recursive completion.
The actual recursive completion copy gate selects the retained table at the
recorded split and checks its demand key. `retained_table_covers` derives
coverage of that buffer from the layer proof and exactness of sealed source
tables. The extracted observer proofs connect the sealed, empty upper table
to the retained reader, capture its closed row prefix, and seal at drain.
`copy_completion_publishes` proves that a copy step reads the exact retained
row and leaves its publication ticket in the returned FIFO.
`NativeCompletionLayer.build_completion_watches` connects the actual builder
to the canonical layer step and the selected upper table.
`start_blank_zero_complete` proves that `start` on a blank source program
with a `Zero` query, followed by one `advance` credit, reports complete
with an empty public answer slice equal to the reference relation. The
proof assumes startup reservations succeed and covers validation, compilation,
activation, retirement, sealing, and public readout.
`NativeGroundKey.restriction_denotation` proves that the returned restriction
row denotes exactly the assignments allowed by the demand key when its handles
name the stipulated ground terms. `unit_starts_publication` links that row to
the actual unit instruction's publication call.
`NativeEquation.observed_equation_at_readback_end` connects the actual
final equation answer to the equation it solves under the binding and
readback invariants. Those invariants still need to be composed across the
whole equation job.
`NativeMemo.answer_trace_principal` proves the native matcher's successful
bindings are principal across bounded resumes from its initial state. It
discharges the live `BTreeSet` memo laws on the ordered, unique carrier.
`NativeReduction.step_check` and `step_project` relate the emitted row or
refutation to the original candidate. They use exact semantic receipts for
the concrete guard poll and projection step, which still need to be proved
in general. `NativeRigidGuard` proves the actual guard poll refutes bare
symbols and unary guards whose prepared sort column is certified empty.
`NativeSortPreparation.take_members_spec` verifies that the concrete startup
readout retains the certificate's membership columns and their exact empty
flags in order.
The validation extraction calls the shared extracted sort encoder and
`check_prepared` with its canonical certificate types. The Rust startup
charges its checking work before constructing the certificate.
`encoded_source_exact` connects the successful encoder result to the
ordered plan declarations.
`checked_members_of_success` verifies that a successful native preparation
retains the exact accepted certificate columns. `prepare_sorts_membership`
relates the actual startup result to source membership and ground witnesses
when the ordered plan declarations decode to the source sorts.
`NativeSourceStartup.admitted_start_columns` connects the native startup
sort columns and public symbol spellings to the same source interpretation.
`NativePreparedColumns.ColumnsAt.recognizes` uses the checked first
declaration at the column read by the live guard decoder.

| Runtime boundary | Current evidence |
| --- | --- |
| Source validation and constraints | `NativeCompilerModel.lowered_sorts` verifies the actual sort lowering in source declaration order. `NativeSortPreparation.encoded_source_exact` connects the ordered rows to the shared certificate checker. `PreparedProjection.check_membership_spec` proves that the accepted startup certificate justifies each first-declaration membership column and supplies a ground witness for every state that projection can use. The live reducer projects hidden variables constrained only by unary sort guards while retaining arbitrary guards that use only visible slots. `Projection.in_scope_pattern_spec` verifies the indexed visibility check against the decoded term. `Projection.step_mixed_exact` proves that this projection preserves the row and that a certified empty intersection refutes the full row. An unsupported guard using a hidden slot blocks removal but still permits refutation. `HiddenSorts.step_spec` verifies its state scan and `SortProjection.project_exact` gives exact projection for those groups. `Grouping.record_columns_spec` verifies the live grouping of hidden guards by slot. `Runtime.Term.unary_local_spec` verifies the live recognizer for a unary symbol applied to a local variable. `Projection.step_correct` verifies the live scan, retained terms, and witness selection under the term classifier, membership-table, and cursor-layout contracts. `Filter.step_span_spec` verifies the live in-place ground-constraint pass under the resumable observation contract. It proves that the retained prefix presents the same span and that a refuted row is empty. `Filter.step_row_spec` gives the same guarantee for the full symbolic row with arbitrary public columns. All row checks share the indexed ground-state cache under one prepared sort interpretation. `Ground.step_covered_roots` verifies the live traversal under its indexed storage and transition contracts. Each pending step preserves required roots, and a completed traversal supplies exact states for those roots. `Guard.cached_ground_sort_spec` and `cached_ground_different_spec` connect those states to the source guard decisions. `GuardHead.step_spec` checks the live bounded head scan against the decoded source constraint. It preserves the actual operand handles and bounds classification by three inspections. The host observer still needs to connect sort-name lookup and the successive checks to the filter contract. |
| Graph lowering and completion cuts | `GraphNativeAdapter.compile_with_storage_decoded_spec` establishes `Runtime.DecodedPlan.SourceAt` for the live source compiler under the storage and capacity contracts. It covers ordered definition lookup, dense scopes, fixups, source roots, and postorder structural operands. It also proves each patched call targets a valid tape address and instruction zero remains empty. `ArenaInterning` checks the native interner. `RuntimeMetadata.source_metadata_spec` verifies native ground facts, and `RuntimeConstructorIndex.actual_refutes` verifies pruning for incompatible constructor heads and arities. `GraphOpenCalls.build_postorder_spec` derives the graph labels needed by the extracted finite probe builder from the compiler’s postorder tape invariant. `link_spec` verifies the scoped call link. `RuntimeActivation.prepare_spec` verifies the live choice between ordinary installation and a local probe, using the stored demand key. `RuntimeOpenCalls.resolve_probe_spec` follows the selected probe to its actual two tape entries and verifies the native wait and exact activation outcomes. Recursive queries build finite unfold layers on the same FIFO while ordinary evaluation proceeds. The resumable builder handles unfolding across named calls. Each build credit advances one source instruction. The layer retains shared call-free instructions and uses the preceding layer at call edges. A sealed empty upper producer authorizes the corresponding finite producer. When that producer seals, the root retains its full prefix and drains its publication work before sealing. `GraphCompletionLayers.step_spec` verifies advancement of the extracted layer builder from the ordered source tape, prepared call ports, and preceding split records. It composes structural splitting, call transport, cached call-free reuse, and the final root split readout. Regressions cover nested constructor clashes at different unfold depths, pause and resume, and the exact surviving prefix. `described_layers_layout` constructs the mathematical layout of every layer from the ordered source tape. `compiled_layer_final` identifies the layer of the actual compiled root with its pinned reference round. `RuntimeOpenCalls.observe_layer_spec` connects the live root controller to this reference result. It watches the exact retained producer only after reading a sealed empty upper table. The extracted controller checks when to queue each layer-building step, capture a bounded prefix, publish its next member, and seal after outstanding row work drains. The compiler now certifies that every call offset fits the two-slot scope extension. `GraphCompletionPorts.prepare_ports_spec` verifies the native port handles, their alignment with the tape, and preservation of the term arena. Both producers emitted by a completed layer have call-free dependency paths with strictly decreasing tape addresses. `RuntimeLayerFinite.activation_within` shows that native activation preserves this rank when it installs restricted dependencies. `ProbesAt.no_finite_probe` rules out a second probe at a finite producer. At a final reference round, `reference_final_upper_empty` forces the physical upper buffer to be empty under the universal interpretation publication contract. `RuntimeLayerSupport` shows that guard filtering, visible projection, arena extension, and duplicate removal preserve that interpretation for surviving rows. The publication rules carry source support when running a selected instruction or replaying a retained producer under the same demand key. Whole-trace scheduler refinement remains open. |
| Scoped rows and term operations | `Runtime.Term.unify_correct` verifies that the extracted Rust solver returns a most-general finite binding, refutes the equations, or pauses with the same solution set. The memoized occurs check uses exact `BTreeSet` operations under `MemoLaws`. Primitive equations and domain guards feed their original scoped handles to the shared term kernel. `PrimitiveDraft.equation_scope_adequate` checks that assembly selects a width covering both equation roots. `domain_scope_adequate` checks the recorded width for a guard before its unbound readback. `ready_equation` and `ready_domain` connect the primitive drafts to the source operations under the variable-column coverage contract. `Runtime.Term.Locals.step_covers_slots` verifies the live memoized collection step and identifies the exact variable handles when it finishes. `PrimitiveDraft.drained_covers` and `Drained.ordered` connect the actual ordered emitter to the primitive coverage and ordering contracts under the heap and arena interpretation laws. `ArenaInterning.intern_scoped_spec` verifies the shared width index, and `GraphArenaStorage.width_covers_pattern` relates its stored width to every slot in the decoded pattern. `JoinSelect.select_finishes` and `JoinSlots.prepare_finishes` bound the live selection and slot allocation phases. `RwLogAnswers.finite_native_join_match` proves finite matching service across append-only arena changes given machine capacity. `ReadbackFlow.root_sequence_returns` gives finite native service for readback of a finite sequence of roots with the shared memo store. `RowReadback.service_row_exact` verifies the live output cursor and connects a finished row to the draft relation under the reifier, sink, and solved-binding contracts. `OutputWrite.sink_at` discharges the live sink's write and finish contracts under exact set and host field updates. `RuntimeReadStore.inspect_bound` verifies classification of the actual term-kernel hop. `save_preserves_memo` verifies the live memo write for both the original and resolved views under the path, reification, and indexed update contracts. `Receipt.preserves_origins` shows that the native readback cursor retains that path through binding hops and child visits. `local_slot_spec` checks the actual alpha dictionary allocation, and `finish_variable` connects its retained or fresh code to the checked interned variable. It maintains the constraint index during pauses and transfers the finished buffer once. The ready output gives the decoded term at every retained handle and the completed row width. `RuntimeRowArena.finished_readback` relates those handles to the common table row decoder. `RowReadback.service_row_scope` bounds the retained columns by the visible width even when later guard reads allocate private slots. `RuntimeRowArena.project_visible` checks that applying the projection buffer preserves the meaning of every retained handle at the smaller width. `Projection.step_mixed_exact` bounds the retained guards by that width and proves the projected relation equivalent to the input row. `Captured.decode_stable` preserves that decoding when other tickets append terms. `SolveFlow.ready_exact` checks the live handoff from slot allocation through matching and readback across pauses. `ready_join` connects the resulting observation to the original operands under the scoped merge and stage contracts. `JoinAssembly.join_progress` checks the actual ordered column and constraint writes. `ready_assembled_join` connects a finished assembly to matching and readback, with exact scope offsets and both operand guard lists. `RuntimeRowArena.join_inputs` discharges the join's scope and term-read contracts for two captured rows in the same arena. `ScopeAssembly.map_spec` verifies the shared cursor for call transport and existential projection. `map_progress` verifies its exact one-item budget until the captured row is exhausted. `ready_map` composes that cursor with matching and readback to preserve existential witnesses, retained guards, and equality at aliased call ports under the row-decoder and solver contracts. `RuntimeKeyRestriction.restriction_for_key` checks the row builder shared by unit activation and demand-restricted matching. `ready_restricted` verifies that matching with this row adds exactly the ground equalities in the target key. `covers_ground_redundant` verifies the live shortcut when a candidate already contains the exact ground handles. Other candidates use the shared restriction join. The engine still needs the combined row-decoder, storage, and work-handler refinement for the full trace. |
| Demand tables and scheduling | Tables are keyed by instruction and normalized ground bindings. `RuntimeRegistry.demand_active_spec` verifies stable lookup and fresh allocation together with the live FIFO insertion. `RuntimeStart.start_query_spec` identifies the initialized root table and its activation ticket. It also checks the optional completion build ticket and the state left by a capacity failure. `RuntimeSnapshot.register_preserves_observations` checks that table allocation appends a vacant producer and preserves all prior observations. `registered_root_readout` identifies the observed buffer even when the same instruction has restricted instances. `RuntimeActivation.activation_at_spec` verifies activation routing, including exact empty-demand checks and two-way join restrictions. `checked_install_spec` connects those routes to the live installer that starts primitive jobs and registers the declared readers. `RuntimeDeliveryInvariant` relates extracted registration, publication, wake, and consume operations to reader coverage and remaining delivery work. `register_active_healthy`, `publish_leaf_healthy`, and `service_wake_healthy` verify the live reader and row mutations together with their exact FIFO appends. Registration and publication preserve the total unread-row count. Catch-up registration and reader wake service check all required tickets before changing cursor state. Their native specs verify that failure preserves the readers, queue, and ticket, along with the delivery count during registration. `consume_payload_spec` checks the actual row and route readout. `RuntimeRelay.consume_relay_spec` verifies the extracted consume dispatch. It records the updated delivery count before submitting the retained row to its installed consumer, then resumes the reader or checks the target for closure. The scheduler reports the same cursor step that selected the payload. The callback contracts describe the host publication, kernel, join, and queue mutations. `checked_lifecycle_spec` verifies that global quiescence requires an empty agenda, zero outstanding counts, and matching ticket frontiers. The live scheduler also seals tables when their own row work and retained input cursors are settled. `RuntimeProducer.admit_preserves_owed` and `retire_leaves_queue` verify producer admission and retirement against queued tickets and the single in-service item. The admission writes the next ticket and selected table’s work count directly. It preserves contiguous tickets and invalidates an active completion walk if that walk has marked the table. `accounted_close_exact` uses that count to justify the queue-idle premise of local exactness under the reader and row-operator contracts. `RuntimeCompletion.can_close_exact` relates this local closure decision to exact table denotation under input and operator contracts. `empty_both_of_closed_operand` proves the stronger rule for an empty restricted conjunct, and `query_lifecycle_spec` verifies that every complete report requires a root seal. A sealed root can finish while unrelated work remains, and a quiet agenda with an open root reports an unscheduled obligation. `query_completion_exact` combines a settled root's exact observation contract with the native status check. `completed_readers_spec` combines that check with the reader invariant to show every installed cursor has drained its retained prefix. `NativeReaderRun.retained_prefix_is_serviced` gives a finite service horizon for a retained prefix under the native reader trace contracts. `RuntimePublicationKey.next_cell_spec` verifies the structural key traversal and its per-row work. The table uses one shared edge map per row index. `RuntimePublicationKey.commit_indexed_spec` verifies that duplicate commits name a retained row with the same key, and fresh commits append exactly one row. `RuntimePublication.native_key_denotation` proves that equal structural keys preserve native row meaning in the same arena. `map_publication` supplies the corresponding source inference from a captured input, the live transfer's denotation, and the required key. `activated_production` derives an inference receipt from the native activation and the candidate relation. `RuntimeSnapshot.owns_registered` identifies one physical table per decoded demand under the registry and canonical key contracts. `observe_published` shows that replacing the selected row buffer realizes the abstract publication update. `published_source_step` transfers its source inference receipt to the resulting physical snapshot. `observe_arena_stable` preserves those observations for captured rows as other tickets append terms. `publish_row_operation` checks source support, full candidate coverage, trie consistency, and reader wake accounting together at the live publication step. The native publication checks ticket capacity before touching a fresh row that needs a wake. `publish_leaf_service_spec` verifies that a failed publication leaves the leaf, rows, debt, queue, and ticket unchanged under the queue, row decoder, and inference receipt contracts. `RuntimeJoinIndex.admit_spec` verifies indexed candidate admission and pair ownership relative to the recorded constructor keys. `checked_head_fits_spec` verifies the live key read from the candidate column, and `frozen_contains_shared_value` shows why this check keeps every pair that can share a ground value. `RuntimeJoinCursor.step_after_append_spec` verifies that later arrivals preserve already captured cursor prefixes. `RuntimeQueue.offer_aligned` verifies that the live pop selects the exact head and advances the service frontier, and `schedule_aligned` preserves contiguous tickets on append. `RuntimeAdvance.service_of_pulse` connects the extracted production pump and credit counter to budget use, append-only emissions, and FIFO service under the native work-handler contracts. `RuntimeSnapshot.advance_root_report` relates the returned emission range to exactly the new retained rows. It proves that their denotation extends the previous report and that the combined report is source-sound from an initially supported snapshot and the checked publication steps of the execution. `Runtime.ScopedEngineCorrect` relates scoped service and support to source coverage and honest completion. The full native engine must still compose these invariants and preserve reference termination. |

A recursive completion walk runs in the same FIFO and checks one table per
credit. Pending closure requests share one agenda ticket. The active walk
resumes until it finishes, then the next waiting root receives service.
A recursive query test checks that competing requests keep one ticket and
both complete. The walk follows only drained, idle producers and marks each table once
per walk. New row work on a marked table invalidates the walk.
`RuntimeCompletion.component_dependencies_spec` checks the native readiness
decision using the two registered reader frontiers. It identifies both
open dependencies, verifies that each cursor is current, and requires an
open table to have zero row-producing work and no unresolved local probe.
`RuntimeComponent.service_component_spec` verifies the extracted visit,
including the dependency reads and exact stack transition.
`Visited.ledger` connects the stack to the stamped table slots, and
`watched_work_invalidates` checks invalidation of queued and visited slots.
`RuntimeComponent.sealed_component_spec` follows a successful native walk
from its fresh stamp to exhaustion of the stack. Under the host stability
contracts, every checked table still open at that point has current input
cursors and every one of its open inputs belongs to the checked set.
`payload_consumed_before_cursor` identifies the native delivery of each
row below a checked cursor, using only the trace up to that boundary.
`forwarded_payload_at_drain` connects the installed Forward route to its
retained answers once the receiving table has no owned work.
`relayed_scope_solver_handoff` follows a Hide or Transport delivery through
native assembly and solving. `scoped_payload_at_drain` carries a satisfying
assignment through the queued continuations to publication at the same
idle boundary. Transport coverage also requires the destination key.
`restriction_seeds_at_drain` follows that key's actual restriction row
through the queued join and solve. The surviving row preserves every
assignment satisfying both the original row and the installed key.
`RuntimeComponent.sealed_walk_dispatch` follows its final visit into the
same scheduler call that clears the request and invokes the physical seal.
`ComponentSeal.root_exact` follows the finite source derivation at its
actual plan addresses. It uses local operator progress within the checked
set and exact retained answers at previously sealed inputs.
`completed_report_matches_reference` combines that exact root relation
with the native completion status and the pinned evaluator's answer
semantics. The engine-to-contract refinement for the whole trace remains
open.

`RuntimeProducer.work_owner_spec` reads the owner from the actual shared
ticket type. `RuntimeProducer.dispatch_spec` checks the separately extracted producer
controller. The concrete engine now dispatches and retires directly at
its table cell. Explicit checks and post-retirement checks call the same
closure controller. `RuntimeAdvance.offer_accounts_running` transfers
the popped ticket's charge into the running item.
`Runs.native_admissions` retains that charge as successors are appended
and `service_accounts_retirement` clears it before the closure check.
Startup establishes both ticket contiguity and the per-table charge for
the first advance. Each charged credit records the exact ticket removed,
the state passed to the handler, and its native service result. Dispatch
and closure accounting compose the individual queue and counter writes.
The seal case reads its optional notice directly from the native seal.
The scheduler proof now handles every work variant through its native
dispatch and field contracts. Activation accounts for subscriptions
before retiring the activation charge. A completion watch holds that
charge until the demand resumes. A component visit carries its stamp and
any successor closure ticket. Root completion accounts for both a newly
installed watch and a queued retained-row publication.
Resuming a local activation admits its owned ticket before replacing the
probe input. Requests for component closure reserve space and share one
visit ticket. The scheduler derives the closure accounting for both
operations and uses the same seal receipt for component and root closure.
A failed dispatch keeps the queue and rows already written before the
failure is latched.

Public count and status reads use the root slot from that same registry.
`RuntimeSnapshot.advance_root_report` obtains the emission range from
those native reads and projects its semantic table observations from the
same directory. Startup proves that the unrestricted root lookup returns
the installed slot or no slot if initial admission fails. Each charged
step comes from an open query and records its offer and any failure latch.
The report carries `SavedSlots` between advances. Native startup leaves
every table open. Each credit preserves the exact row buffer of every
already sealed slot, including on a failed pulse. Appending terms preserves
the interpretation of those rows. Appending instructions preserves the
meaning of old demands by restricting each finite derivation to the
earlier tape. The checked completion cursor carries structural postorder
and bounded call targets through the native tape writes.

For a newly sealed slot, `TableSettlement` reads the installed operands
for ordinary closure, the accepted split and serviced publication prefix
for finite-layer closure, or the native walk for component closure.
Completeness of closed dependencies comes from the preceding boundary's
`SavedSlots`. The native offer, retirement, reader and component proofs
locate the specific callback that sealed the slot. The chain of writes
before that callback preserves each earlier sealed buffer at its original
registry index. The ordinary check reads the installed input indices and
uses the extracted reader progress check. For a complete report, the
public registry selects the root from those saved slots, giving agreement
with the pinned evaluator on well-formed queries under the host contracts.
The whole-engine refinement still needs concrete adapter readouts and
the local operator service proofs.

Completion layer construction preserves the native instruction prefix,
including a refusal after emitting an instruction. The advance proof
derives the decoded prefix from that native extension, the tape fields
preserved by other operations, and the interpretation of existing operands.
The public report carries the initial source encoding forward across that
prefix. For each retained row, it follows the physical dispatch back to
the old table or to the exact payload of the publication ticket at the
front of the FIFO. Publication tickets may carry forward an existing
payload or come from a native Unit activation, an answer job, a
constraint reduction, a forwarded retained row, or a completion copy.
The advance proof preserves soundness for queued publications through
suspension and resumption. Its semantic premises for new tickets refer to
that particular producer receipt and the row it queues.

`RuntimeSnapshot.empty_activation_seals` follows the sole activation
charge of an independent Empty table to its native seal. Under the
publication and snapshot contracts, `unit_complete_at_seal` follows the
guard-free ground restriction for Unit through the shared FIFO and proves
the idle, sealed table has exactly the demand's allowed assignments.
`unit_progress_at_component`, `equation_progress_at_component`, and
`domain_progress_at_component` use the exact activation and its installed
publication receipt. A checked empty activation refutes the corresponding
depth-zero witness.
`RelayHistory.retained_row_relayed` uses the checked input cursor to find
the native relay of each retained row, with its original installed route.
`forward_at_component` uses that relay for a Forward input. It follows the receiving table's
publication queue and transports row meanings across arena appends.
`choice_progress_at_component` combines the receipts of the two installed
readers, including when they share a source table.
`scoped_row_at_component` uses the same historical relay for Hide and
call transport. Given the exact ready solver callback, it follows the
continuation to an idle receiving table. `hide_progress_at_component` and
`call_progress_at_component` derive the scoped progress clauses from
the checked activation and registered source. Call coverage carries
the full caller key and both port equalities.

The native answer-job and snapshot proofs share one interpretation parameter.
The same results cover the program's actual sorts and the universal guard
interpretation used to bound unresolved calls. The proofs cover raw primitive
answers, joins, scope transfer, ground restrictions, solver readback, and the
meaning of retained table rows. `RuntimeLayerSupport.copy_publication` checks
the publication receipt for a copied row at its captured source index.

Under continued healthy FIFO service, a queued layer build reaches its
upper-table test in finitely many dispatches. The native closure notice
reads one route from the sealed producer's captured reader prefix and
advances to the next route. The same FIFO service proof gives each
captured reader a finite horizon for its closure check. A watch on an
already sealed table admits a direct closure-check ticket through the
same extracted admission path as other work. An open source leaves the
queue, probe, and ticket counter as they were. The root service proof
uses those native receipts at the first sealed
boundary after registration. The public status proof uses a complete
retained root observation from ordinary closure or publication of an
exact finite layer.
`reference_termination_reaches_copy` obtains the first final depth from
pinned termination. Under continued native service, the root seals or
starts Copy by that depth. The final acceptance uses the sealed upper
buffer at the registered keyed table and the controller's recorded count.

The Engine uses one keyed subscription for ordinary activation and probes.
`RuntimeRegistry.subscribe_spec` verifies the table and cursor returned by
the Rust call and carries the activation and catch-up queue receipts
through the selected table write. The scheduler uses the same receipt
to account for a fresh activation and any catch-up or closure notification,
including an activation admitted before a later append fails.
Earlier cursors keep their addresses
and routes even when two inputs subscribe to the same physical table.
The finite producer proof derives its installed reader layout from those
receipts. Local probes and root watches share the same native driver,
which reads the selected table's closed bit and uses the existing notice
admission kernel. Root and local probe checks use the same indexed
progress read for the closed bit and row count. The build and read
callbacks carry one native watch receipt through phase writes and
notification, identifying the selected demand and exact reader cursor.

`RuntimeRelay.seal_active_spec` checks the native zero-work guard and
queue append together. A newly sealed table with readers queues one
unowned notice for its current reader prefix. Repeating a seal adds no
notice. Outstanding row work or insufficient ticket space leaves the
closed bit and queue unchanged. When accounting agrees with the queue and
current dispatch, a successful seal rules out an owned ticket in either.
The queued notice and FIFO service give each reader already registered at
that seal a finite horizon for its closure check.
`registered_progress_spec` checks the two installed reader frontiers
that the ordinary seal reads. `registered_ready` identifies fully drained
closed inputs or the exact closed empty operand of an early conjunction
seal. `ClosureStep.ordinary_seal_event` recovers the native readiness
decision from the transition that sealed the table.

The extracted producer service checks closure after dispatch has queued
successors and retired the running charge. Its append theorem connects
these callback effects to the public credit pump. Under continued FIFO
service, the copy controller submits every member of its captured prefix
before entering the drain phase. Settling those publications supplies the
retained observation required by the status proof.
The copy proof reads the state after the ticket is offered and records
the controller's intermediate result before retirement and closure.
It identifies the exact final copy dispatch, including an empty prefix.
`RuntimeLayerSupport.copied_root_seals_exact` combines the copy,
publication, and root closure receipts. Under the host service contracts,
the physical seal observes exactly the source relation. The proof needs
FIFO service only before that seal, so unrelated tickets may remain queued.
`sealed_tables_saved` carries exactness from each seal across later
snapshots. The retained-table frame follows from the native publication
guard and the dispatch readouts. A closed target rejects the leaf commit
before writing its row, index leaf, counters, or agenda.
The copy proof derives the watched table's saved relation from the sealed
boundary and the controller's exact slot and arena readout. The native
closure receipts align that read with the dispatch boundary for both
owned retirement and unowned notification. Each copy dispatch looks up
its row by index in that sealed buffer. The shared publication admission
charges the root and appends a ticket carrying the exact row.
`TakeoverPrefix.native_component_declines` shows that the ordinary walk
declines an open root when copying owns its publication. A queued copy
accounts for producing work during Copy, and the final retirement checks
closure during Drain. `marked_copy_admission` checks that queuing a copy
invalidates an active walk that has already marked the root.

`GraphCompletionLayers.step_described_spec` carries the exact native tape
and layer depth across repeated build credits. A reference-final layer
has an empty physical upper buffer when its snapshot is supported under
universal guards. Closure checks select the next layer or start reading the
retained producer, and a sealed retained producer can start the root copy
even while ordinary evaluation continues. Finite producer sealing reduces
to local drainage after the installed child tables have sealed. Each
child's reader cursor eventually drains its fixed prefix and stays drained.
The proof identifies a time when every installed input cursor is drained
and its consume tickets have stopped. Local job drainage and the
closure check use the host service after that time.
`RuntimeLayerService.bounded_layers_reach_copy` composes the live layer
builder, the two watched seals, and the physical upper snapshot. Under
the continued-service and snapshot contracts, the root seals or starts
copying a retained layer at or before the pinned final unfold depth.
The build and observation proofs use the controller's input and output
within each dispatch. They track the registered reader through the
phase update and establish that the copy ticket is in the resulting FIFO.
An empty upper buffer that is complete under source sorts rules out the
marked branches. A marked branch with a source witness forces a positive
row count in that buffer. `RuntimeLayerSupport.retained_buffer_exact` then
compares the retained buffer to the original query on the watched key.
The proof reads each buffer from the snapshot at its own seal.
One layer record carries the split under every guard interpretation.
The chosen split and both physical reader registrations survive until
the retained copy starts. `accepted_copy_seals_exact` follows those exact
registrations through root publication and seal. Guard filtering preserves
surviving observations when the guard interpretation is enlarged.

The extracted publication handler preserves the row and its initial
ticket ID while advancing the trie cursor. At the leaf, a successful
commit retains the candidate or finds an existing row with the same key.
`accepted_copy_seals_exact` derives those steps from the publication
dispatch and its callback readouts. The proof uses the native retirement
and closure receipts, so the final report can leave unrelated work queued.

`RuntimeCompletion.check_table_spec` verifies the native closure check
from the first read of the table through the root observation, local
probe, and ordinary seal or component request. A ready ordinary table
reaches the native seal callback. `RuntimeLocalDrain.accounted_work_drains`
connects the FIFO to the producer's outstanding count when its inputs
have stopped submitting work and its queued jobs spawn only strictly
smaller work for that producer. Applying this result to the live host
requires a rank and successor proof for each remaining job.
`RuntimeLocalDrain.installed_target_drains_to_seal` identifies the native
callback at the first boundary with drained inputs and zero outstanding
row work. Activation, owned work retirement, final delivery, or the
captured seal notice supplies that callback. `finite_producer_seals`
uses this result by induction over the finite tape's decreasing operand
addresses under the native queue, reader, and accounting contracts. The
activation proof recovers the original ticket from table allocation,
including when a watch reuses a table whose activation already ran. Its
dependency ranks use the same producer instruction at activation and at
watch registration on the append-only tape. A resumed activation bypasses
probe selection. Hide and call transport retain valid ground handles
alongside their normalized scoped keys. The root service proof calls
this finite producer theorem for both the upper and retained tables.

The native ground-state traversal now proves a strict decrease in the
weight of its pending frames on each credit that leaves work. The weight
depends on term identifiers, so it survives later arena appends.
`Projection.pending_work_decreases` checks the priority order of the
projection cursors, and `Filter.pending_work_decreases` reduces filter
progress to either consuming a constraint or decreasing the active guard
job's rank. `Guard.step_work_decreases` checks the extracted phase
transition and uses the head scan or ground frame rank when a phase
resumes. The host must still supply the corresponding observation
receipts to the full delivery trace.

`RuntimeMatchService.MatchRun.joined_match_is_serviced` connects the
finite match of a compiled join draft to the successive FIFO offers of
that job, including arena appends between offers. A refutation rules out
the conjunction of the captured rows. A solved match hands the verified
binding vector to the readback ticket under the scheduler callback
contract.
`RuntimeJoinIndex.admit_delivery_spec` checks the live arrival dispatch.
It freezes the opposite prefix, updates the reader and pair counts, and
queues the exact cursor with both installed sources and the arrival
position. `ArrivalQueued.enqueued_pair` identifies that queued work for a
compatible pair at its crossing.
`RuntimeRelay.consume_relay_queue_spec` preserves the exact FIFO prefix
installed by that submission through the reader's continuation. A reader
with more payloads appends its next consume ticket. A caught-up reader
uses the shared closure controller and its queue frames. The advance
proof now obtains the complete consume trace from those native callbacks.
Forwarding starts ordinary publication. Hide and Transport use the
same owned admission as other answer kernels. Joining admits the frozen
pair cursor when its count is positive. A rejected callback preserves
the queue changes already made before it, and a rejected native seal
keeps the allocation frontier in place.
The answer kernel, constraint reduction, publication, and reader consume
share the same queue and producer-cell projections in the advance proof.
A suspended answer or reduction keeps its job ID and receives a fresh
agenda ticket. A finished answer starts key restriction, constraint reduction,
or publication through checked admission. A finished reduction pays its
global reduction charge before admitting a surviving row to publication.
The wake handler accounts for the exact consume and follow-up wake tickets
at the allocation frontier. Its capacity check rejects the wake before
any append. A close notice checks the selected consumer through the common
closure controller and only resumes the sealed prefix after a successful
check. The advance proof uses the same closure receipt for direct checks.
`RuntimeJoinService.service_pair_spec` checks the live pair dispatch.
It reads both retained operands from the captured source tables, decreases
the pair debt once, submits those operands to the matcher, and enqueues
the exact remaining cursor. `PairServiced.cursor_service_at` supplies
the cursor trace step under the host row and queue projections.
`RuntimePair.Readout.join_steps` carries those admissions into advance,
including when a later admission fails after the match was already queued.
`PairServiced.accounts_admissions` derives the exact ordered matcher and
cursor tickets and keeps the running join charged until retirement.
`RuntimeJoinService.JoinRun.admitted_pair_is_submitted` identifies the
FIFO offer for each admitted pair and the match ticket carrying both
retained operands. The proof follows the original opposite-prefix
cursor as the index grows.
`JoinRunBefore.admitted_pair_is_submitted_at_idle` follows that cursor
through the finite trace up to a destination with zero owned work.
Every admitted pair reaches the matcher before that boundary.
`JoinHistory.compatible_pair_is_submitted_at_idle` identifies the unique
reader arrival that makes both rows available and follows its native
enqueue to the matcher. The host frames relate reader and head reads to
the registered tables and preserve the enqueue through relay completion.
`join_seeds_at_drain` follows the queued kernel through assembly and
solving for an assignment satisfying both retained rows. The resulting
row starts reduction or publication before the destination is idle.
`joined_prefixes_at_drain` derives head compatibility for two retained
rows satisfying the same assignment, then follows the actual historical
matcher and its publication continuation. `both_progress_at_component`
uses the keyed reader registrations and drain check to give the conjunction
progress clause, including a pruned activation. `joined_empty_input`
covers a local early seal with an exact empty operand.
The retained operands feed the same native assembly job. Its FIFO
proof establishes the completed draft from the successive column and
constraint reads, and the register allocation proof delivers the full
empty vector to the queued matcher.
`RuntimeMatchService.solve_pending_decreases` checks that the native
solver either decreases work inside its current phase or moves from
allocation to matching to readback.
`RuntimeMatchService.service_job_spec` checks the live kernel dispatch.
It resumes a pending job with its original identifier and restriction flag.
On completion it retires the kernel and sends a surviving row to the key
restriction or reduction step selected by the runtime.
`Filter.check_row_spec` checks the live compacted guard vector and its
handoff. A completed filter retains the row's source meaning and chooses
whether to keep the width, shrink an empty guard buffer, or run projection.
`compacted_guards_exact` carries the original arena certificate into the
compacted row because the new guard vector is an ordered subsequence.
`project_visible_exact` transfers the resulting guard meaning through the
native write of the smaller row.
`reduction_step_spec` checks the shared Rust reducer's phase dispatch.
It ties the compacted buffer to the initial projection and carries the
projection cursor's exact output guards to the visible row operation.
The primitive term scan preserves its captured variable scope across
arena appends. Each pending step decreases the remaining frontier work
and the work for descriptors the scan has yet to visit.
`RuntimePrimitiveService.TemplateRun.primitive_draft_is_submitted` follows
the equation and domain scans through the FIFO, verifies ordered column
assembly, and identifies the queued handoff of the completed draft.
`primitive_solver_handoff` follows the same draft through the shared solver
on a finite execution up to zero destination-owned work. The solver output
has the exact equation or domain meaning before applying the destination
key. `primitive_payload_at_drain` carries a satisfying assignment through
the host's restriction or reduction handoff to the retained row.
`RuntimeReadStore.pending_row_decreases` checks the remaining readback
work against the native row and stack receipts. Each pending step writes
a column or constraint root, or uses up work on the current root under
its captured binding scope.

The production path and the pinned evaluator have different observation
orders. The remaining refinement work must connect the actual Rust table
and agenda transitions to the Lean support, service, and completion
contracts, including preservation of reference termination. General
constraint projection, mixed answer families, specialized solver dispatch,
and the other optimization requirements remain open.

`RuntimeSnapshot.advance_root_report` carries support for registered rows
and queued publications across each credit pump call. For a new
publication, it uses the exact work item identified at dispatch.
Activation reads the selected unit from the extracted preparation call
and constructs its ground restriction. A resumed instruction either
reuses the original address or comes from the local probe's compiled
call-free split. In the latter case, monotonicity in the call environment
transports its derivation to the original demand. The report proof
carries resume tickets from the native closure call that allocated them
to the exact queue offer that services them. This includes checks
inside consume, close-reader, and component work. The native decision
supplies the selected probe and the ticket's original allocation
frontier. The report derives the split behind that ticket from the
extracted initial cut builder, using the recorded probe index and the
original instruction prefix. A shared invariant carries Forward,
Transport, and Hide reader origins through each credit. Native
subscriptions establish those origins from the actual preparation and
registration results, including a registration that survives a later
callback failure. A probe preserves the installed reader routes even if
its close notice fails. Forwarding and scoped delivery use the retained
row selected by the actual reader. Before copying, Rust checks
the physical root and compares the source demand against the retained
instruction in the current completion cursor and the root's ground key.
The extracted check verifies that equality and address lookup in Lean.
The report obtains source support for the copied row from the same
compiler cursor and checked addresses. Lean establishes the cursor
invariant from Rust's extracted default and carries it through the
native layer step. A later watch or scheduling failure preserves the
description of the cursor already written by that step. The report carries
each queued kernel's origin through the native pump. Startup has no kernel
tickets. The exact activation admission identifies the initial equation or
sort instruction. A native pause retains that selection under the same
logical job ID and appends the exact successor. Transport, hiding, joins,
and failed key checks identify the native inputs of a newly admitted job,
including when a later callback fails. At a direct primitive publication
the report combines the carried selection, the solver's captured draft, and
the native key check to derive source support.
The report carries the installed left and right ports of a conjunction
through native registration and retirement. The frozen join cursor selects
one retained row from each port. Their captured meanings and source
derivations justify the exact joined draft and its destination key. A
rejected key check starts a separate join of the exact ready candidate
with the native ground restriction. Its source derivation is carried from
the earlier solver result, and its key evidence comes from the width-zero
restriction operand.
Transport and Hide use the same captured row and scope map during every
solver continuation. The proof derives each mapped result from the
decoded call or hide that installed the reader, including when activation
resumed at a compiled instruction. Hide inherits the shifted source key.
A call derives its source result before the destination key check, so
restriction can use that derivation even when the candidate needs a new
key match.
The reduction queue carries the exact candidate admitted after a native
key check or Unit installation. A pending step preserves the candidate
and advances its guard or projection cursor under the same reduction ID.
At publication, the native ready row has the original candidate's
denotation in the final arena. The report uses the source support carried
with that candidate.
Derivations retain their addresses as completion appends to the tape.
The report proof derives the stability of each registry slot's demand
from the offer, dispatch, retirement, closure, and failure-latch frames.
`RuntimeBirthDispatch.advance` connects each new slot to the exact native
activation ticket allocated with it. The dispatch proof covers
registrations that survive a later callback failure. Across healthy
credits, the report carries the ticket from registration to its FIFO
offer and proves that an idle table has serviced its first activation. For ordinary closure of a Unit or Empty table,
`RuntimePrimitiveSettlement.SlotsAt` follows the native preparation
decision and, for a Unit publication, its successors through the
retained row. The report derives operator coverage for those cases from
this history.

The report theorem still requires physical host projections, including
reader frames outside native registration and queue frames for handlers
that do not check closure. The local probe readout identifies its
original and retained addresses in the compiler's probe table. The
cursor proof uses the physical tape and cursor frames, the compiler's
original source and port descriptions, and the native capacity
bound. The report also takes provenance for installed inputs and resumes
present on entry. It reads the native job's captured draft and operand
handles and uses physical row ordering and key-policy readouts. The
reducer proof uses the native field readbacks and the guard-poll and
projection cursor contracts. Assembly readouts through preparation and
selection, concrete Engine projections, the rest of the ordinary and
component operator coverage, and preservation of reference termination
remain open.
