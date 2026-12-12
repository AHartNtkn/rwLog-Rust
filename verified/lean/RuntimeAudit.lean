import RwLogVerified
import RwlogEngine.Entry
import RwlogEngine.Pump
import RwlogNativeAnswers.JobStart
import RwlogNativeAnswers.JobStep
import RwlogNativeAnswers.Readback
import RwlogNativeAnswers.StorageLaw
import RwlogNativeGraph.Laws
import RwlogNativeGraph.StorageLaw
import RwlogValidation.Funs
import RwlogValidation.SortStorageLaw
import RwlogValidationSource.Funs

/-- info: 'RwLogVerified.NativeCompilerModel.lowered_sorts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeCompilerModel.lowered_sorts

/-- info: 'RwLogVerified.NativeCompilerModel.admitted_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeCompilerModel.admitted_frame

/-- info: 'RwLogVerified.NativeSourceStartup.admitted_start' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeSourceStartup.admitted_start

/-- info: 'rwlog_engine.start_success' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_engine.start_success

/-- info: 'RwLogVerified.NativeSortPreparation.encoded_source_exact' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeSortPreparation.encoded_source_exact

/-- info: 'RwLogVerified.NativeCompilerModel.sourceAt_of_admitted_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeCompilerModel.sourceAt_of_admitted_frame

/-- info: 'rwlog_engine.start' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_engine.start

/-- info: 'rwlog_engine.Query.advance' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_engine.Query.advance

/-- info: 'rwlog_engine.Query.answers_readout' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_engine.Query.answers_readout

/-- info: 'rwlog_engine.Query.node_readout' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_engine.Query.node_readout

/-- info: 'rwlog_engine.Query.symbol_readout' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_engine.Query.symbol_readout

/-- info: 'rwlog_engine.Query.status_after_advance' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_engine.Query.status_after_advance

/-- info: 'rwlog_engine.engine.Engine.new_spec' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_engine.engine.Engine.new_spec

/-- info: 'rwlog_engine.start_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_engine.start_new_spec

/-- info: 'rwlog_engine.Query.advance_after_complete' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_engine.Query.advance_after_complete

/-- info: 'RwLogVerified.NativeObservation.advance_root_denotation' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeObservation.advance_root_denotation

/-- info: 'RwLogVerified.NativePublication.root_append_denotation' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativePublication.root_append_denotation

/-- info: 'RwLogVerified.NativePublication.dispatch_root_append_denotation' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativePublication.dispatch_root_append_denotation

/-- info: 'RwLogVerified.NativePublication.next_cell_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativePublication.next_cell_exact

/-- info: 'RwLogVerified.NativePublicationIndex.edge_index_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativePublicationIndex.edge_index_exact

/-- info: 'RwLogVerified.NativePublicationIndex.engine_duplicate_covers' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativePublicationIndex.engine_duplicate_covers

/-- info: 'RwLogVerified.NativeBlankPlan.compiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeBlankPlan.compiled

/-- info: 'RwLogVerified.NativeBlankPlan.sourceAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeBlankPlan.sourceAt

/-- info: 'RwLogVerified.NativeCompilerStorage.intern_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeCompilerStorage.intern_name

/-- info: 'RwLogVerified.NativeCompilerStorage.intern_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeCompilerStorage.intern_node

/-- info: 'RwLogVerified.NativeDirectory.demand_active_directory' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeDirectory.demand_active_directory

/-- info: 'RwLogVerified.NativeDirectory.engine_subscribe_at' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeDirectory.engine_subscribe_at

/-- info: 'RwLogVerified.NativeDelivery.engine_consume_at' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeDelivery.engine_consume_at

/-- info: 'RwLogVerified.NativeDelivery.ConsumedAt.resumes' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeDelivery.ConsumedAt.resumes

/-- info: 'RwLogVerified.NativeDelivery.ConsumedAt.checks_target' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeDelivery.ConsumedAt.checks_target

/-- info: 'RwLogVerified.NativePublicationIndex.engine_advance_exact' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativePublicationIndex.engine_advance_exact

/-- info: 'RwLogVerified.NativePublicationIndex.engine_commit_indexed' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativePublicationIndex.engine_commit_indexed

/-- info: 'RwLogVerified.NativePublicationIndex.engine_advance_keeps' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativePublicationIndex.engine_advance_keeps

/-- info: 'rwlog_engine.PumpStep.copy_publication_queued' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_engine.PumpStep.copy_publication_queued

/-- info: 'rwlog_engine.PumpTrace.root_publication_at_seal' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_engine.PumpTrace.root_publication_at_seal

/-- info: 'RwLogVerified.NativeEquationPipeline.verified_equation_row' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeEquationPipeline.verified_equation_row

/-- info: 'RwLogVerified.NativeEquationJob.verified_source_equation' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeEquationJob.verified_source_equation

/-- info: 'RwLogVerified.NativeMatcherArena.trace_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeMatcherArena.trace_exact

/-- info: 'RwLogVerified.NativeSourceStartup.admitted_start_columns' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeSourceStartup.admitted_start_columns

/-- info: 'RwLogVerified.NativePreparedColumns.ColumnsAt.recognizes' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativePreparedColumns.ColumnsAt.recognizes

/-- info: 'RwLogVerified.NativeProducerServiceDebt.root_publish_aligned' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeProducerServiceDebt.root_publish_aligned

/-- info: 'RwLogVerified.NativeForward.DecodedRoutesAt.bindings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeForward.DecodedRoutesAt.bindings

/-- info: 'RwLogVerified.NativeForward.dispatch_decoded_subscriptions' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeForward.dispatch_decoded_subscriptions

/-- info: 'RwLogVerified.NativeForward.ForwardInstalled.readers' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeForward.ForwardInstalled.readers

/-- info: 'RwLogVerified.NativeBoth.activate_scoped_join' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeBoth.activate_scoped_join

/-- info: 'RwLogVerified.NativeProducerServiceDebt.root_copy_aligned' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeProducerServiceDebt.root_copy_aligned

/-- info: 'RwLogVerified.NativeCompilerModel.admitted_frame_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeCompilerModel.admitted_frame_width

/-- info: 'RwLogVerified.NativePlanMetadata.of_compile_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativePlanMetadata.of_compile_frame

/-- info: 'RwLogVerified.NativePruning.dispatch_pruned' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativePruning.dispatch_pruned

/-- info: 'RwLogVerified.NativeJoinJob.prepared' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeJoinJob.prepared

/-- info: 'RwLogVerified.NativeRowReadback.answer_job_readback' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeRowReadback.answer_job_readback

/-- info: 'RwLogVerified.NativeRowReadback.Complete.denotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeRowReadback.Complete.denotation

/-- info: 'RwLogVerified.NativeProducerServiceDebt.pump_wake_aligned' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeProducerServiceDebt.pump_wake_aligned

/-- info: 'rwlog_engine.PumpStep.frames' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_engine.PumpStep.frames

/-- info: 'rwlog_engine.Query.advance_emitted_suffix' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_engine.Query.advance_emitted_suffix

/-- info: 'rwlog_engine.Query.advance_denotation' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_engine.Query.advance_denotation

/-- info: 'rwlog_engine.Query.advance_offers' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_engine.Query.advance_offers

/-- info: 'rwlog_engine.Query.advance_queued_after' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_engine.Query.advance_queued_after

/-- info: 'RwLogVerified.NativeJoinSolve.verified_joined_row' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeJoinSolve.verified_joined_row

/-- info: 'RwLogVerified.NativeSortPreparation.take_members_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeSortPreparation.take_members_spec

/-- info: 'RwLogVerified.NativeSortPreparation.checked_members_of_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeSortPreparation.checked_members_of_success

/-- info: 'RwLogVerified.NativeSortPreparation.prepare_sorts_membership' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeSortPreparation.prepare_sorts_membership

/-- info: 'RwLogVerified.NativeGroundKey.restriction_denotation' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeGroundKey.restriction_denotation

/-- info: 'RwLogVerified.NativeGroundKey.unit_starts_publication' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeGroundKey.unit_starts_publication

/-- info: 'rwlog_engine.engine.Engine.dispatch_literal_empty_root' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_engine.engine.Engine.dispatch_literal_empty_root

/-- info: 'rwlog_engine.start_blank_zero_complete' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_engine.start_blank_zero_complete

/-- info: 'rwlog_engine.try_close_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_engine.try_close_ordinary

/-- info: 'rwlog_engine.InputRead.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_engine.InputRead.exact

/-- info: 'rwlog_engine.copy_completion_selected' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_engine.copy_completion_selected

/-- info: 'rwlog_engine.copy_completion_publishes' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_engine.copy_completion_publishes

/-- info: 'RwLogVerified.NativePublication.start_publication_queued' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativePublication.start_publication_queued

/-- info: 'rwlog_engine.retained_table_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_engine.retained_table_covers

/-- info: 'RwLogVerified.NativeCompletionLayer.build_completion_watches' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeCompletionLayer.build_completion_watches

/-- info: 'RwLogVerified.NativeEquation.observed_equation_at_readback_end' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeEquation.observed_equation_at_readback_end

/-- info: 'RwLogVerified.NativeMatcher.solved_bindings_principal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeMatcher.solved_bindings_principal

/-- info: 'RwLogVerified.NativeMemo.answer_trace_principal' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeMemo.answer_trace_principal

/-- info: 'RwLogVerified.NativeReduction.step_check' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeReduction.step_check

/-- info: 'RwLogVerified.NativeReduction.step_project' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeReduction.step_project

/-- info: 'RwLogVerified.NativeRigidGuard.poll_atom_from_idle' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeRigidGuard.poll_atom_from_idle

/-- info: 'RwLogVerified.NativeRigidGuard.poll_empty_unary' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeRigidGuard.poll_empty_unary

/-- info: 'RwLogVerified.NativePlanBridge.compile_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativePlanBridge.compile_frame

/-- info: 'RwLogVerified.NativePlanBridge.CompileFrame.sourceAt_of_patterns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativePlanBridge.CompileFrame.sourceAt_of_patterns

/-- info: 'rwlog_engine.engine.Engine.pump_returned' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_engine.engine.Engine.pump_returned
/-- info: 'rwlog_engine.engine.Engine.service_dispatch' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_engine.engine.Engine.service_dispatch
/-- info: 'rwlog_engine.engine.Engine.advance_loop_returned' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_engine.engine.Engine.advance_loop_returned
/-- info: 'rwlog_engine.Query.advance_trace' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_engine.Query.advance_trace

/-- info: 'rwlog_engine.Query.advance_runs_trace' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_engine.Query.advance_runs_trace
/-- info: 'rwlog_engine.dispatch_ticket_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_engine.dispatch_ticket_ready

/-- info: 'rwlog_engine.engine.Engine.pump' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_engine.engine.Engine.pump

/-- info: 'rwlog_engine.row_constraints.RowReduction.step' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_engine.row_constraints.RowReduction.step

/-- info: 'rwlog_engine.join_index.HeadIndex.insert' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_engine.join_index.HeadIndex.insert

/-- info: 'RwLogVerified.NativeHeadIndex.insert_exact_spec' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeHeadIndex.insert_exact_spec

/-- info: 'RwLogVerified.NativeHeadIndex.capture_rigid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeHeadIndex.capture_rigid

/-- info: 'RwLogVerified.NativeValidationEntry.validate_structure_rejects_duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeValidationEntry.validate_structure_rejects_duplicate

/-- info: 'RwLogVerified.NativeValidationEntry.validate_structure_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeValidationEntry.validate_structure_spec

/-- info: 'rwlog_native_answers.AnswerJob.step' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_native_answers.AnswerJob.step

/-- info: 'rwlog_native_answers.AnswerJob.start_equation_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_native_answers.AnswerJob.start_equation_fields

/-- info: 'rwlog_native_answers.AnswerJob.matcher_no_solution' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_native_answers.AnswerJob.matcher_no_solution

/-- info: 'rwlog_native_answers.Readback.swap_result' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_native_answers.Readback.swap_result

/-- info: 'rwlog_native_answers.Answer.ground_restriction' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_native_answers.Answer.ground_restriction

/-- info: 'rwlog_validation_source.validation.validate_structure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_validation_source.validation.validate_structure

/-- info: 'rwlog.validation.prepare_sorts_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog.validation.prepare_sorts_on

/-- info: 'rwlog.validation.prepare_sorts' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog.validation.prepare_sorts

/-- info: 'rwlog.validation.ConstraintJob.advance_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog.validation.ConstraintJob.advance_on

/-- info: 'rwlog.validation.ConstraintJob.advance' depends on axioms: [propext, Classical.choice, Quot.sound, StdStorage.allocationAllowed] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog.validation.ConstraintJob.advance

/-- info: 'rwlog.validation.SortStorageLaw.into_ascending_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog.validation.SortStorageLaw.into_ascending_sorted

/-- info: 'rwlog_native_graph.plan.Plan.compile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_native_graph.plan.Plan.compile

/-- info: 'rwlog_native_graph.plan.Plan.extend_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_native_graph.plan.Plan.extend_completion

/-- info: 'rwlog_native_graph.arena.Arena.intern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_native_graph.arena.Arena.intern

/-- info: 'rwlog_native_graph.arena.Arena.intern_symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rwlog_native_graph.arena.Arena.intern_symbol

/-- info: 'RwLogVerified.RuntimeCompletion.registered_progress_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeCompletion.registered_progress_spec

/-- info: 'RwLogVerified.RuntimeCompletion.ClosureStep.ordinary_seal_event' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeCompletion.ClosureStep.ordinary_seal_event

/-- info: 'RwLogVerified.RuntimeCompletion.check_table_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeCompletion.check_table_spec

/-- info: 'RwLogVerified.RuntimeCompletion.check_table_seals_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeCompletion.check_table_seals_ready

/-- info: 'RwLogVerified.RuntimeRelay.seal_active_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRelay.seal_active_spec

/-- info: 'RwLogVerified.RuntimeRelay.SealAt.accounted_idle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRelay.SealAt.accounted_idle

/-- info: 'RwLogVerified.RuntimeRelay.SealAt.queued_notice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRelay.SealAt.queued_notice

/-- info: 'RwLogVerified.RuntimeLocalDrain.NoticeRun.seal_checks_reader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLocalDrain.NoticeRun.seal_checks_reader

/-- info: 'RwLogVerified.RuntimeLayerSupport.complete_empty_upper_refutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLayerSupport.complete_empty_upper_refutes

/-- info: 'RwLogVerified.RuntimeLayerSupport.retained_buffer_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLayerSupport.retained_buffer_exact

/-- info: 'RwLogVerified.RuntimeLayerSupport.filtered_interp_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLayerSupport.filtered_interp_mono

/-- info: 'RwLogVerified.RuntimeLayerSupport.marked_upper_count_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLayerSupport.marked_upper_count_positive

/-- info: 'RwLogVerified.RuntimeLayerService.recorded_step_all_interpretations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLayerService.recorded_step_all_interpretations

/-- info: 'RwLogVerified.RuntimeRootDrain.copy_drains_to_seal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRootDrain.copy_drains_to_seal

/-- info: 'RwLogVerified.RuntimeRootDrain.TakeoverPrefix.native_component_declines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRootDrain.TakeoverPrefix.native_component_declines

/-- info: 'RwLogVerified.RuntimeRootDrain.marked_copy_admission' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRootDrain.marked_copy_admission

/-- info: 'RwLogVerified.RuntimeLayerSupport.copied_root_seals_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLayerSupport.copied_root_seals_exact

/-- info: 'RwLogVerified.RuntimeLayerSupport.accepted_copy_seals_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLayerSupport.accepted_copy_seals_exact

/-- info: 'RwLogVerified.RuntimeCopyPublication.CopyReadout.queued_when_serviced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeCopyPublication.CopyReadout.queued_when_serviced

/-- info: 'RwLogVerified.RuntimeProducer.start_publication_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeProducer.start_publication_spec

/-- info: 'RwLogVerified.RuntimeProducer.start_kernel_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeProducer.start_kernel_spec

/-- info: 'RwLogVerified.RuntimeRegistry.retained_row_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRegistry.retained_row_spec

/-- info: 'RwLogVerified.RuntimePublication.service_publication_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimePublication.service_publication_spec

/-- info: 'RwLogVerified.RuntimePublication.PublicationReadout.serviced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimePublication.PublicationReadout.serviced

/-- info: 'RwLogVerified.RuntimePublication.PublicationAgendaReadout.dispatch_agenda' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimePublication.PublicationAgendaReadout.dispatch_agenda

/-- info: 'RwLogVerified.RuntimeProducer.start_reduction_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeProducer.start_reduction_spec

/-- info: 'RwLogVerified.RuntimeReduction.Readout.service_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeReduction.Readout.service_spec

/-- info: 'RwLogVerified.RuntimeReduction.Readout.reduce_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeReduction.Readout.reduce_steps

/-- info: 'RwLogVerified.RuntimeProducer.notify_closed_source_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeProducer.notify_closed_source_spec

/-- info: 'RwLogVerified.RuntimeProducer.subscribe_probe_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeProducer.subscribe_probe_spec

/-- info: 'RwLogVerified.RuntimeRootCompletion.Realizes.progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRootCompletion.Realizes.progress

/-- info: 'RwLogVerified.RuntimeLayerService.WatchNoticeRun.WatchAt.installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLayerService.WatchNoticeRun.WatchAt.installed

/-- info: 'RwLogVerified.RuntimeLayerService.WatchNoticeRun.first_seal_checks_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLayerService.WatchNoticeRun.first_seal_checks_root

/-- info: 'RwLogVerified.RuntimeControllerFrame.controller_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeControllerFrame.controller_frame

/-- info: 'RwLogVerified.RuntimeControllerFrame.reads_frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeControllerFrame.reads_frontier

/-- info: 'RwLogVerified.RuntimeLayerService.reference_termination_reaches_copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLayerService.reference_termination_reaches_copy

/-- info: 'RwLogVerified.RuntimeLayerService.bounded_layers_reach_copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLayerService.bounded_layers_reach_copy

/-- info: 'RwLogVerified.RuntimeLocalDrain.accounted_work_drains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLocalDrain.accounted_work_drains

/-- info: 'RwLogVerified.RuntimeLocalDrain.last_owned_dispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLocalDrain.last_owned_dispatch

/-- info: 'RwLogVerified.Runtime.Guard.step_work_decreases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Guard.step_work_decreases

/-- info: 'RwLogVerified.RuntimeMatchService.MatchRun.joined_match_is_serviced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeMatchService.MatchRun.joined_match_is_serviced

/-- info: 'RwLogVerified.RuntimeMatchService.solved_read_ticket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeMatchService.solved_read_ticket

/-- info: 'RwLogVerified.RuntimeMatchService.submitted_pair_assembles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeMatchService.submitted_pair_assembles

/-- info: 'RwLogVerified.RuntimeMatchService.AllocationRun.match_is_queued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeMatchService.AllocationRun.match_is_queued

/-- info: 'RwLogVerified.RuntimeMatchService.solve_pending_decreases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeMatchService.solve_pending_decreases

/-- info: 'RwLogVerified.RuntimeMatchService.service_job_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeMatchService.service_job_spec

/-- info: 'RwLogVerified.RuntimeKernel.Readout.kernel_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeKernel.Readout.kernel_steps

/-- info: 'RwLogVerified.RuntimeKernel.Readout.Continues.after_pause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeKernel.Readout.Continues.after_pause

/-- info: 'RwLogVerified.RuntimeKernel.SolverReadout.pending_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeKernel.SolverReadout.pending_exact

/-- info: 'RwLogVerified.RuntimePrimitiveService.TemplateRun.primitive_draft_is_submitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimePrimitiveService.TemplateRun.primitive_draft_is_submitted

/-- info: 'RwLogVerified.RuntimePrimitiveService.TemplateRun.primitive_solver_handoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimePrimitiveService.TemplateRun.primitive_solver_handoff

/-- info: 'RwLogVerified.RuntimePrimitiveService.primitive_payload_at_drain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimePrimitiveService.primitive_payload_at_drain

/-- info: 'RwLogVerified.RuntimeReadStore.pending_row_decreases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeReadStore.pending_row_decreases

/-- info: 'RwLogVerified.Runtime.Term.resolve_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Term.resolve_spec

/-- info: 'RwLogVerified.Runtime.Term.checked_join_head_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Term.checked_join_head_spec

/-- info: 'RwLogVerified.RuntimeJoinIndex.checked_head_fits_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeJoinIndex.checked_head_fits_spec

/-- info: 'RwLogVerified.RuntimeJoinIndex.decode_head_injective' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeJoinIndex.decode_head_injective

/-- info: 'RwLogVerified.RuntimeJoinIndex.frozen_contains_shared_value' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeJoinIndex.frozen_contains_shared_value

/-- info: 'RwLogVerified.Runtime.Term.unary_local_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Term.unary_local_spec

/-- info: 'RwLogVerified.Runtime.Term.resume_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Term.resume_spec

/-- info: 'RwLogVerified.Runtime.Term.Model.insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Term.Model.insert

/-- info: 'RwLogVerified.Runtime.Term.unify_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Term.unify_correct

/-- info: 'RwLogAnswers.MergeTrace.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.MergeTrace.exact

/-- info: 'RwLogAnswers.join_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.join_exact

/-- info: 'RwLogAnswers.RowReadback.next_root_progress_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.RowReadback.next_root_progress_spec

/-- info: 'RwLogAnswers.RowReadback.service_row_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.RowReadback.service_row_spec

/-- info: 'RwLogAnswers.RowReadback.service_row_prefix_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.RowReadback.service_row_prefix_spec

/-- info: 'RwLogAnswers.RowReadback.service_row_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.RowReadback.service_row_scope

/-- info: 'RwLogAnswers.RowReadback.service_row_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.RowReadback.service_row_exact

/-- info: 'RwLogAnswers.job_readback_exact_interp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.job_readback_exact_interp

/-- info: 'RwLogAnswers.join_job_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.join_job_exact

/-- info: 'RwLogAnswers.joined_readback_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.joined_readback_exact

/-- info: 'RwLogAnswers.joined_refutation_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.joined_refutation_exact

/-- info: 'RwLogVerified.GraphLowering.SpanAt.source_encoded' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GraphLowering.SpanAt.source_encoded

/-- info: 'RwLogVerified.GraphLowering.emit_span_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GraphLowering.emit_span_spec

/-- info: 'RwLogVerified.GraphTermLowering.compile_term_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GraphTermLowering.compile_term_spec

/-- info: 'RwLogVerified.Runtime.Term.CanonicalArena.same_term_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Term.CanonicalArena.same_term_id

/-- info: 'RwLogVerified.ArenaInterning.intern_node_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ArenaInterning.intern_node_spec

/-- info: 'RwLogVerified.ArenaInterning.intern_name_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ArenaInterning.intern_name_spec

/-- info: 'RwLogVerified.RuntimeAgenda.dispatch_ticket_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeAgenda.dispatch_ticket_spec

/-- info: 'RwLogVerified.RuntimeAgenda.classify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeAgenda.classify_spec

/-- info: 'RwLogVerified.RuntimeAgenda.checked_lifecycle_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeAgenda.checked_lifecycle_spec

/-- info: 'RwLogVerified.RuntimeDemand.narrow_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeDemand.narrow_spec

/-- info: 'RwLogVerified.RuntimeDemand.narrow_decoded_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeDemand.narrow_decoded_spec

/-- info: 'RwLogVerified.Runtime.Guard.classify_refuted_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Guard.classify_refuted_spec

/-- info: 'RwLogVerified.Runtime.Guard.ground_sort_reads_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Guard.ground_sort_reads_spec

/-- info: 'RwLogVerified.Runtime.Sorts.SortWellFormedNative.check_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Sorts.SortWellFormedNative.check_spec

/-- info: 'RwLogVerified.Runtime.Sorts.SortWellFormedNative.check_prepared_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Sorts.SortWellFormedNative.check_prepared_spec

/-- info: 'RwLogVerified.Runtime.Sorts.PreparedProjection.check_membership_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Sorts.PreparedProjection.check_membership_spec

/-- info: 'RwLogVerified.Runtime.Sorts.CardinalityGenerate.synthesize_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Sorts.CardinalityGenerate.synthesize_spec

/-- info: 'RwLogVerified.RuntimeValidation.check_wellFormed_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeValidation.check_wellFormed_spec

/-- info: 'RwLogVerified.RuntimeMetadata.source_metadata_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeMetadata.source_metadata_spec

/-- info: 'RwLogVerified.RuntimeConstructors.empty_from_heads_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeConstructors.empty_from_heads_spec

/-- info: 'RwLogVerified.RuntimeConstructors.refutes_empty_demand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeConstructors.refutes_empty_demand

/-- info: 'RwLogVerified.RuntimeConstructorIndex.actual_refutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeConstructorIndex.actual_refutes

/-- info: 'RwLogVerified.RuntimeDelivery.commit_publication_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeDelivery.commit_publication_spec

/-- info: 'RwLogVerified.RuntimeDelivery.consume_reader_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeDelivery.consume_reader_spec

/-- info: 'RwLogVerified.RuntimeDelivery.consume_payload_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeDelivery.consume_payload_spec

/-- info: 'RwLogVerified.RuntimeQueue.offer_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeQueue.offer_spec

/-- info: 'RwLogVerified.RuntimeQueue.schedule_aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeQueue.schedule_aligned

/-- info: 'RwLogVerified.RuntimeQueue.offer_aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeQueue.offer_aligned

/-- info: 'RwLogVerified.RuntimeAdvance.offer_from_aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeAdvance.offer_from_aligned

/-- info: 'RwLogVerified.RuntimeAdvance.offer_accounts_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeAdvance.offer_accounts_running

/-- info: 'RwLogVerified.RuntimeAdvance.Runs.native_admissions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeAdvance.Runs.native_admissions

/-- info: 'RwLogVerified.RuntimeAdvance.service_accounts_retirement' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeAdvance.service_accounts_retirement

/-- info: 'RwLogVerified.RuntimeAdvance.pump_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeAdvance.pump_spec

/-- info: 'RwLogVerified.RuntimeAdvance.pulse_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeAdvance.pulse_spec

/-- info: 'RwLogVerified.RuntimeAdvance.service_of_pulse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeAdvance.service_of_pulse

/-- info: 'RwLogVerified.RuntimeAdvance.OfferReadout.installs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeAdvance.OfferReadout.installs

/-- info: 'RwLogVerified.RuntimeAdvance.PumpReadout.laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeAdvance.PumpReadout.laws

/-- info: 'RwLogVerified.RuntimeQuery.query_status_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeQuery.query_status_spec

/-- info: 'RwLogVerified.RuntimeQuery.Readout.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeQuery.Readout.count

/-- info: 'RwLogVerified.RuntimeQuery.Readout.observe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeQuery.Readout.observe

/-- info: 'RwLogVerified.RuntimeQuery.Readout.complete_seals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeQuery.Readout.complete_seals

/-- info: 'RwLogVerified.RuntimeResumeActivation.Readout.resume_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeResumeActivation.Readout.resume_steps

/-- info: 'RwLogVerified.RuntimeComponentRequest.Readout.component_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeComponentRequest.Readout.component_frame

/-- info: 'RwLogVerified.RuntimeRootDispatch.Readout.seal_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRootDispatch.Readout.seal_frame

/-- info: 'RwLogVerified.RuntimeRootDispatch.Readout.build_tape_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRootDispatch.Readout.build_tape_prefix

/-- info: 'RwLogVerified.RuntimeRootDispatch.Readout.copy_tape_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRootDispatch.Readout.copy_tape_prefix

/-- info: 'RwLogVerified.RuntimeRootDispatch.Readout.observe_tape_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRootDispatch.Readout.observe_tape_prefix

/-- info: 'RwLogVerified.RuntimeAdvance.TapeWrites.step_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeAdvance.TapeWrites.step_prefix

/-- info: 'RwLogVerified.RuntimeActivationDispatch.RegistryPort.ofNative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeActivationDispatch.RegistryPort.ofNative

/-- info: 'RwLogVerified.RuntimeActivationDispatch.Readout.activation_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeActivationDispatch.Readout.activation_steps

/-- info: 'RwLogVerified.RuntimeActivationDispatch.Readout.activation_kernel_tickets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeActivationDispatch.Readout.activation_kernel_tickets

/-- info: 'RwLogVerified.RuntimeSubscription.Readout.subscribe_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSubscription.Readout.subscribe_steps

/-- info: 'RwLogVerified.RuntimeSubscription.Readout.probe_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSubscription.Readout.probe_steps

/-- info: 'RwLogVerified.RuntimeRootDispatch.Readout.build_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRootDispatch.Readout.build_steps

/-- info: 'RwLogVerified.RuntimeRootDispatch.Readout.copy_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRootDispatch.Readout.copy_steps

/-- info: 'RwLogVerified.RuntimeRootDispatch.Readout.observe_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRootDispatch.Readout.observe_steps

/-- info: 'RwLogVerified.RuntimeComponentDispatch.Readout.service_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeComponentDispatch.Readout.service_spec

/-- info: 'RwLogVerified.RuntimeComponentDispatch.Readout.closure_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeComponentDispatch.Readout.closure_steps

/-- info: 'RwLogVerified.RuntimeRelay.closure_preserves_accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRelay.closure_preserves_accounting

/-- info: 'RwLogVerified.RuntimeRelay.closure_agenda_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRelay.closure_agenda_steps

/-- info: 'RwLogVerified.RuntimeCloseReaders.Readout.dispatch_agenda' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeCloseReaders.Readout.dispatch_agenda

/-- info: 'RwLogVerified.RuntimeWake.Readout.dispatch_agenda' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeWake.Readout.dispatch_agenda

/-- info: 'RwLogVerified.RuntimePair.Readout.join_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimePair.Readout.join_steps

/-- info: 'RwLogVerified.RuntimeComponent.input_ready_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeComponent.input_ready_spec

/-- info: 'RwLogVerified.RuntimeCompletion.component_dependencies_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeCompletion.component_dependencies_spec

/-- info: 'RwLogVerified.RuntimeComponent.begin_component_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeComponent.begin_component_spec

/-- info: 'RwLogVerified.RuntimeComponent.service_component_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeComponent.service_component_spec

/-- info: 'RwLogVerified.RuntimeComponent.Visited.ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeComponent.Visited.ledger

/-- info: 'RwLogVerified.RuntimeComponent.watched_work_invalidates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeComponent.watched_work_invalidates

/-- info: 'RwLogVerified.RuntimeComponent.quiet_read_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeComponent.quiet_read_spec

/-- info: 'RwLogVerified.RuntimeComponent.registered_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeComponent.registered_ready

/-- info: 'RwLogVerified.RuntimeComponent.sealed_component_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeComponent.sealed_component_spec

/-- info: 'RwLogVerified.RuntimeCompletion.advance_component_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeCompletion.advance_component_spec

/-- info: 'RwLogVerified.RuntimeComponent.sealed_walk_dispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeComponent.sealed_walk_dispatch

/-- info: 'RwLogVerified.RuntimeComponent.ComponentSeal.completed_report_matches_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeComponent.ComponentSeal.completed_report_matches_reference

/-- info: 'RwLogVerified.RuntimeComponent.ComponentSeal.root_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeComponent.ComponentSeal.root_exact

/-- info: 'RwLog.Runtime.ScopedEngineCorrect.component_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Runtime.ScopedEngineCorrect.component_exact

/-- info: 'RwLogVerified.RuntimeCompletion.input_progress_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeCompletion.input_progress_spec

/-- info: 'RwLogVerified.RuntimeCompletion.can_close_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeCompletion.can_close_exact

/-- info: 'RwLogVerified.RuntimeCompletion.query_lifecycle_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeCompletion.query_lifecycle_spec

/-- info: 'RwLogVerified.RuntimeCompletion.query_completion_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeCompletion.query_completion_exact

/-- info: 'RwLog.Runtime.ScopedEngineCorrect.empty_both_of_closed_operand' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Runtime.ScopedEngineCorrect.empty_both_of_closed_operand

/-- info: 'RwLogVerified.RuntimeAdvance.advance_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeAdvance.advance_spec

/-- info: 'RwLogVerified.RuntimeAdvance.advance_visits_queued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeAdvance.advance_visits_queued

/-- info: 'RwLogVerified.RuntimeJoinCursor.step_after_append_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeJoinCursor.step_after_append_spec

/-- info: 'RwLogVerified.RuntimeJoinIndex.admit_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeJoinIndex.admit_spec

/-- info: 'RwLogVerified.RuntimeJoinIndex.admit_delivery_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeJoinIndex.admit_delivery_spec

/-- info: 'RwLogVerified.RuntimeJoinIndex.arrive_agenda_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeJoinIndex.arrive_agenda_spec

/-- info: 'RwLogVerified.RuntimeJoinIndex.ArrivalQueued.enqueued_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeJoinIndex.ArrivalQueued.enqueued_pair

/-- info: 'RwLogVerified.RuntimePublicationKey.next_cell_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimePublicationKey.next_cell_spec

/-- info: 'RwLogVerified.RuntimePublicationKey.commit_key_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimePublicationKey.commit_key_spec

/-- info: 'RwLogVerified.RuntimePublicationKey.descend_ordered_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimePublicationKey.descend_ordered_spec

/-- info: 'RwLogVerified.RuntimePublicationKey.descend_indexed_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimePublicationKey.descend_indexed_spec

/-- info: 'RwLogVerified.RuntimePublicationKey.commit_indexed_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimePublicationKey.commit_indexed_spec

/-- info: 'RwLogVerified.RuntimePublication.commit_publication_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimePublication.commit_publication_step

/-- info: 'RwLogVerified.RuntimePublication.commit_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimePublication.commit_covers

/-- info: 'RwLogVerified.Runtime.HiddenSorts.step_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.HiddenSorts.step_spec

/-- info: 'RwLogVerified.Runtime.HiddenSorts.finished_exact' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.HiddenSorts.finished_exact

/-- info: 'RwLogVerified.Runtime.Sorts.Projection.begin_running' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Sorts.Projection.begin_running

/-- info: 'RwLogVerified.Runtime.Sorts.Projection.step_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Sorts.Projection.step_correct

/-- info: 'RwLogVerified.Runtime.Sorts.Projection.empty_refutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Sorts.Projection.empty_refutes

/-- info: 'RwLogVerified.Runtime.Sorts.Grouping.record_indexed_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Sorts.Grouping.record_indexed_spec

/-- info: 'RwLogVerified.Runtime.Sorts.Grouping.record_columns_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Sorts.Grouping.record_columns_spec

/-- info: 'RwLogAnswers.SortProjection.project_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.SortProjection.project_exact

/-- info: 'RwLogAnswers.OccursBudget.bounded_occurs_pulse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.OccursBudget.bounded_occurs_pulse

/-- info: 'RwLogVerified.GraphProgramDriver.compile_program_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GraphProgramDriver.compile_program_spec

/-- info: 'RwLogVerified.GraphNativeAdapter.compile_with_storage_decoded_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GraphNativeAdapter.compile_with_storage_decoded_spec

/-- info: 'RwLogVerified.GraphOpenCalls.split_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GraphOpenCalls.split_spec

/-- info: 'RwLogVerified.GraphOpenCalls.build_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GraphOpenCalls.build_spec

/-- info: 'RwLogVerified.GraphOpenCalls.build_postorder_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GraphOpenCalls.build_postorder_spec

/-- info: 'RwLogVerified.GraphOpenCalls.ProbesAt.no_finite_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GraphOpenCalls.ProbesAt.no_finite_probe

/-- info: 'RwLogVerified.GraphOpenCalls.link_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GraphOpenCalls.link_spec

/-- info: 'RwLogVerified.GraphCompletionLayers.finish_layer_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GraphCompletionLayers.finish_layer_spec

/-- info: 'RwLogVerified.GraphCompletionLayers.lift_split_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GraphCompletionLayers.lift_split_spec

/-- info: 'RwLogVerified.GraphCompletionLayers.step_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GraphCompletionLayers.step_spec

/-- info: 'RwLogVerified.GraphCompletionLayers.step_described_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GraphCompletionLayers.step_described_spec

/-- info: 'RwLogVerified.GraphCompletionLayers.step_tape_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GraphCompletionLayers.step_tape_prefix

/-- info: 'RwLogVerified.GraphProgramDriver.decodePlan_extend_readout' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GraphProgramDriver.decodePlan_extend_readout

/-- info: 'RwLogVerified.GraphCompletionLayers.described_layers_layout' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GraphCompletionLayers.described_layers_layout

/-- info: 'RwLogVerified.GraphCompletionLayers.compiled_layer_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GraphCompletionLayers.compiled_layer_final

/-- info: 'RwLogVerified.GraphCompletionPorts.prepare_ports_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GraphCompletionPorts.prepare_ports_spec

/-- info: 'RwLogVerified.GraphCompletionPorts.PreparedPrefix.call_ports_at_of_storage' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GraphCompletionPorts.PreparedPrefix.call_ports_at_of_storage

/-- info: 'RwLogVerified.GraphCompletionLayers.RecordedLayer.ready_producers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GraphCompletionLayers.RecordedLayer.ready_producers

/-- info: 'RwLogVerified.RuntimeLayerFinite.activation_within' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLayerFinite.activation_within

/-- info: 'RwLogVerified.RuntimeLayerFinite.ActivationQueue.services_known_demand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLayerFinite.ActivationQueue.services_known_demand

/-- info: 'RwLogVerified.RuntimeLayerFinite.checked_install_within_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLayerFinite.checked_install_within_prefix

/-- info: 'RwLogVerified.RuntimeLayerFinite.finite_prefix_probe_absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLayerFinite.finite_prefix_probe_absent

/-- info: 'RwLogVerified.RuntimeLayerFinite.registration_of_subscribed_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLayerFinite.registration_of_subscribed_at

/-- info: 'RwLogVerified.RuntimeLayerFinite.installed_readers_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLayerFinite.installed_readers_within

/-- info: 'RwLogVerified.RuntimeLayerFinite.finite_producer_seals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLayerFinite.finite_producer_seals

/-- info: 'RwLogVerified.RuntimeLayerFinite.installed_inputs_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLayerFinite.installed_inputs_stop

/-- info: 'RwLogVerified.RuntimeJoinService.service_pair_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeJoinService.service_pair_spec

/-- info: 'RwLogVerified.RuntimeJoinService.PairServiced.cursor_service_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeJoinService.PairServiced.cursor_service_at

/-- info: 'RwLogVerified.RuntimeJoinService.PairServiced.accounts_admissions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeJoinService.PairServiced.accounts_admissions

/-- info: 'RwLogVerified.RuntimeJoinService.joined_prefixes_at_drain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeJoinService.joined_prefixes_at_drain

/-- info: 'RwLogVerified.RuntimeJoinService.both_progress_at_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeJoinService.both_progress_at_component

/-- info: 'RwLogVerified.RuntimeJoinService.joined_empty_input' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeJoinService.joined_empty_input

/-- info: 'RwLogVerified.RuntimeJoinService.JoinRun.admitted_pair_is_submitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeJoinService.JoinRun.admitted_pair_is_submitted

/-- info: 'RwLogVerified.RuntimeJoinService.JoinRunBefore.admitted_pair_is_submitted_at_idle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeJoinService.JoinRunBefore.admitted_pair_is_submitted_at_idle

/-- info: 'RwLogVerified.RuntimeJoinService.ArrivalAdmitted.of_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeJoinService.ArrivalAdmitted.of_native

/-- info: 'RwLogVerified.RuntimeJoinService.JoinHistory.cursors_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeJoinService.JoinHistory.cursors_agree

/-- info: 'RwLogVerified.RuntimeJoinService.JoinHistory.admitted_pair_before_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeJoinService.JoinHistory.admitted_pair_before_boundary

/-- info: 'RwLogVerified.RuntimeJoinService.JoinHistory.compatible_pair_is_submitted_at_idle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeJoinService.JoinHistory.compatible_pair_is_submitted_at_idle

/-- info: 'RwLogVerified.RuntimeLayerFinite.reference_final_upper_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLayerFinite.reference_final_upper_empty

/-- info: 'RwLogVerified.RuntimeRelay.close_notice_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRelay.close_notice_spec

/-- info: 'RwLogVerified.RuntimeLayerService.BuildRun.pending_layer_reaches_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLayerService.BuildRun.pending_layer_reaches_test

/-- info: 'RwLogVerified.RuntimeLocalDrain.installed_target_drains_to_seal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLocalDrain.installed_target_drains_to_seal

/-- info: 'RwLogVerified.RuntimeLocalDrain.NoticeRun.checks_retained_reader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLocalDrain.NoticeRun.checks_retained_reader

/-- info: 'RwLogVerified.RuntimeLayerService.upper_seal_advances_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLayerService.upper_seal_advances_root

/-- info: 'RwLogVerified.RuntimeLayerService.retained_seal_starts_copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLayerService.retained_seal_starts_copy

/-- info: 'RwLogVerified.RuntimeLayerService.CopyRun.submits_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLayerService.CopyRun.submits_prefix

/-- info: 'RwLogVerified.RuntimeLayerSupport.projected_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLayerSupport.projected_top

/-- info: 'RwLogVerified.RuntimeLayerSupport.reduced_candidate_publication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLayerSupport.reduced_candidate_publication

/-- info: 'RwLogVerified.RuntimeLayerSupport.layer_backing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLayerSupport.layer_backing

/-- info: 'RwLogVerified.RuntimeLayerSupport.copy_publication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLayerSupport.copy_publication

/-- info: 'RwLogVerified.RuntimeLayerSupport.copy_observed_at_drain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLayerSupport.copy_observed_at_drain

/-- info: 'RwLogVerified.RuntimeLayerSupport.copied_layer_saved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLayerSupport.copied_layer_saved

/-- info: 'RwLogVerified.RuntimeLayerFinite.final_upper_buffer_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLayerFinite.final_upper_buffer_empty

/-- info: 'RwLogVerified.RuntimeDeliveryInvariant.NativeReaderRun.sealed_prefix_drains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeDeliveryInvariant.NativeReaderRun.sealed_prefix_drains

/-- info: 'RwLogVerified.RuntimeProducer.work_owner_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeProducer.work_owner_spec

/-- info: 'RwLogVerified.RuntimeProducer.dispatch_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeProducer.dispatch_spec

/-- info: 'RwLogVerified.RuntimeProducer.service_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeProducer.service_spec

/-- info: 'RwLogVerified.RuntimeOpenCalls.resolve_probe_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeOpenCalls.resolve_probe_spec

/-- info: 'RwLogVerified.RuntimeOpenCalls.observe_layer_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeOpenCalls.observe_layer_spec

/-- info: 'RwLogVerified.RuntimeRootCompletion.build_root_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRootCompletion.build_root_spec

/-- info: 'RwLogVerified.RuntimeRootCompletion.copy_root_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRootCompletion.copy_root_spec

/-- info: 'RwLogVerified.RuntimeRootCompletion.owns_publication_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRootCompletion.owns_publication_spec

/-- info: 'RwLogVerified.NativeValidationEntry.check_with_sorts_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NativeValidationEntry.check_with_sorts_spec

/-- info: 'RwLogVerified.RuntimeDeliveryInvariant.drained_reader' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeDeliveryInvariant.drained_reader

/-- info: 'RwLogVerified.RuntimeDeliveryInvariant.completed_readers_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeDeliveryInvariant.completed_readers_spec

/-- info: 'RwLogVerified.RuntimeDeliveryInvariant.register_active_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeDeliveryInvariant.register_active_spec

/-- info: 'RwLogVerified.RuntimeDeliveryInvariant.register_active_healthy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeDeliveryInvariant.register_active_healthy

/-- info: 'RwLogVerified.RuntimeDeliveryInvariant.publish_leaf_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeDeliveryInvariant.publish_leaf_closed

/-- info: 'RwLogVerified.RuntimeDeliveryInvariant.publish_leaf_service_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeDeliveryInvariant.publish_leaf_service_spec

/-- info: 'RwLogVerified.RuntimeDeliveryInvariant.publish_leaf_healthy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeDeliveryInvariant.publish_leaf_healthy

/-- info: 'RwLogVerified.RuntimeDeliveryInvariant.service_wake_healthy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeDeliveryInvariant.service_wake_healthy

/-- info: 'RwLogVerified.RuntimeDeliveryInvariant.NativeReaderRun.retained_payload_is_serviced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeDeliveryInvariant.NativeReaderRun.retained_payload_is_serviced

/-- info: 'RwLogVerified.RuntimeDeliveryInvariant.payload_consumed_before_cursor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeDeliveryInvariant.payload_consumed_before_cursor

/-- info: 'RwLogVerified.RuntimePublication.forwarded_payload_at_drain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimePublication.forwarded_payload_at_drain

/-- info: 'RwLogVerified.RuntimePublication.scope_assembly_at_drain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimePublication.scope_assembly_at_drain

/-- info: 'RwLogVerified.RuntimePublication.relayed_scope_solver_handoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimePublication.relayed_scope_solver_handoff

/-- info: 'RwLogVerified.RuntimePublication.scoped_payload_at_drain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimePublication.scoped_payload_at_drain

/-- info: 'RwLogVerified.RuntimePublication.ScopedPublicationRun.restriction_seeds_at_drain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimePublication.ScopedPublicationRun.restriction_seeds_at_drain

/-- info: 'RwLogVerified.RuntimePublication.ScopedPublicationRun.captured_join_seeds_at_drain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimePublication.ScopedPublicationRun.captured_join_seeds_at_drain

/-- info: 'RwLogVerified.RuntimePublication.ScopedPublicationRun.join_seeds_at_drain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimePublication.ScopedPublicationRun.join_seeds_at_drain

/-- info: 'RwLogVerified.RuntimeDeliveryInvariant.NativeReaderRun.retained_prefix_is_serviced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeDeliveryInvariant.NativeReaderRun.retained_prefix_is_serviced

/-- info: 'RwLogVerified.RuntimeRoutes.pair_from_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRoutes.pair_from_spec

/-- info: 'RwLogVerified.RuntimeActivation.install_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeActivation.install_spec

/-- info: 'RwLogVerified.RuntimeActivation.prepare_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeActivation.prepare_spec

/-- info: 'RwLogVerified.RuntimeActivation.activation_at_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeActivation.activation_at_spec

/-- info: 'RwLogVerified.RuntimeRegistry.source_progress_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRegistry.source_progress_spec

/-- info: 'RwLogVerified.RuntimeRegistry.subscribe_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRegistry.subscribe_spec

/-- info: 'RwLogVerified.RuntimeRegistry.demand_active_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRegistry.demand_active_spec

/-- info: 'RwLogVerified.RuntimeRegistry.new_table_queues_activation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRegistry.new_table_queues_activation

/-- info: 'RwLogVerified.RuntimeStart.start_query_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeStart.start_query_spec

/-- info: 'RwLogVerified.RuntimeStart.StartAt.root_selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeStart.StartAt.root_selection

/-- info: 'RwLogVerified.RuntimeStart.StartAt.agenda' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeStart.StartAt.agenda

/-- info: 'RwLogVerified.RuntimeStart.StartAt.capacity_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeStart.StartAt.capacity_empty

/-- info: 'RwLogVerified.RuntimeRegistry.demand_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRegistry.demand_spec

/-- info: 'RwLogVerified.RuntimeRoutes.pair_progress_of_service' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRoutes.pair_progress_of_service

/-- info: 'RwLogAnswers.finite_native_join_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.finite_native_join_match

/-- info: 'RwLogAnswers.JoinSelect.select_finishes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.JoinSelect.select_finishes

/-- info: 'RwLogAnswers.JoinSlots.prepare_finishes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.JoinSlots.prepare_finishes

/-- info: 'RwLogAnswers.ReadbackFlow.service_receipt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.ReadbackFlow.service_receipt

/-- info: 'RwLogAnswers.ReadbackFlow.root_sequence_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.ReadbackFlow.root_sequence_returns

/-- info: 'RwLogVerified.RuntimeRelay.relay_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRelay.relay_spec

/-- info: 'RwLogVerified.RuntimeRelay.SealAt.queue_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRelay.SealAt.queue_prefix

/-- info: 'RwLogVerified.RuntimeRelay.closure_queue_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRelay.closure_queue_prefix

/-- info: 'RwLogVerified.RuntimeRelay.continuation_retains_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRelay.continuation_retains_work

/-- info: 'RwLogVerified.RuntimeRelay.consume_relay_queue_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRelay.consume_relay_queue_spec

/-- info: 'RwLogVerified.RuntimeConsume.Readout.consume_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeConsume.Readout.consume_steps

/-- info: 'RwLogVerified.RuntimeRelay.consume_relay_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRelay.consume_relay_spec

/-- info: 'RwLogVerified.Runtime.Sorts.Filter.step_span_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Sorts.Filter.step_span_spec

/-- info: 'RwLogVerified.Runtime.Term.Ground.step_covered_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Term.Ground.step_covered_roots

/-- info: 'RwLogVerified.Runtime.Sorts.Filter.pending_work_decreases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Sorts.Filter.pending_work_decreases

/-- info: 'RwLogVerified.Runtime.Sorts.Projection.pending_work_decreases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Sorts.Projection.pending_work_decreases

/-- info: 'RwLogVerified.Runtime.Guard.cached_ground_sort_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Guard.cached_ground_sort_spec

/-- info: 'RwLogVerified.Runtime.Guard.cached_ground_different_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Guard.cached_ground_different_spec

/-- info: 'RwLogVerified.Runtime.Term.GuardHead.step_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Term.GuardHead.step_spec

/-- info: 'RwLogVerified.Runtime.Sorts.Projection.step_mixed_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Sorts.Projection.step_mixed_exact

/-- info: 'RwLogVerified.RuntimeProducer.admit_preserves_owed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeProducer.admit_preserves_owed

/-- info: 'RwLogVerified.RuntimeProducer.retire_leaves_queue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeProducer.retire_leaves_queue

/-- info: 'RwLogVerified.RuntimeProducer.accounted_close_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeProducer.accounted_close_exact

/-- info: 'RwLogVerified.ArenaInterning.intern_scoped_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ArenaInterning.intern_scoped_spec

/-- info: 'RwLogVerified.GraphArenaStorage.width_covers_pattern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GraphArenaStorage.width_covers_pattern

/-- info: 'RwLogVerified.Runtime.Sorts.Projection.in_scope_pattern_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Sorts.Projection.in_scope_pattern_spec

/-- info: 'RwLogAnswers.SolveFlow.ready_exact_interp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.SolveFlow.ready_exact_interp

/-- info: 'RwLogAnswers.SolveFlow.ready_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.SolveFlow.ready_join

/-- info: 'RwLogAnswers.JoinAssembly.join_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.JoinAssembly.join_progress

/-- info: 'RwLogAnswers.JoinAssembly.ready_assembled_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.JoinAssembly.ready_assembled_join

/-- info: 'RwLogAnswers.PrimitiveDraft.ready_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.PrimitiveDraft.ready_equation

/-- info: 'RwLogAnswers.PrimitiveDraft.equation_scope_adequate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.PrimitiveDraft.equation_scope_adequate

/-- info: 'RwLogAnswers.PrimitiveDraft.domain_draft_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.PrimitiveDraft.domain_draft_exact

/-- info: 'RwLogVerified.Runtime.Term.Locals.step_covers_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Term.Locals.step_covers_slots

/-- info: 'RwLogAnswers.PrimitiveDraft.drained_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.PrimitiveDraft.drained_covers

/-- info: 'RwLogAnswers.PrimitiveDraft.Drained.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.PrimitiveDraft.Drained.ordered

/-- info: 'RwLogAnswers.ScopeAssembly.map_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.ScopeAssembly.map_spec

/-- info: 'RwLogAnswers.ScopeAssembly.ready_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.ScopeAssembly.ready_map

/-- info: 'RwLogVerified.RuntimeKeyRestriction.restriction_for_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeKeyRestriction.restriction_for_key

/-- info: 'RwLogVerified.RuntimeKeyRestriction.ready_restricted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeKeyRestriction.ready_restricted

/-- info: 'RwLogVerified.Runtime.Sorts.Filter.step_row_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Sorts.Filter.step_row_spec

/-- info: 'RwLogVerified.Runtime.Sorts.Filter.check_row_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Sorts.Filter.check_row_spec

/-- info: 'RwLogVerified.Runtime.Sorts.Projection.reduction_step_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Sorts.Projection.reduction_step_spec

/-- info: 'RwLogVerified.RuntimePublication.native_key_denotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimePublication.native_key_denotation

/-- info: 'RwLogVerified.RuntimePublicationKey.advance_key_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimePublicationKey.advance_key_spec

/-- info: 'RwLogVerified.RuntimePublicationKey.KeyAdvanceAt.no_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimePublicationKey.KeyAdvanceAt.no_error

/-- info: 'RwLogVerified.RuntimePublication.NativePublicationRun.candidate_is_retained' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimePublication.NativePublicationRun.candidate_is_retained

/-- info: 'RwLogVerified.RuntimePublication.publication_retained_at_drain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimePublication.publication_retained_at_drain

/-- info: 'RwLogVerified.RuntimePublication.map_publication' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimePublication.map_publication

/-- info: 'RwLogVerified.RuntimePublication.activated_production' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimePublication.activated_production

/-- info: 'RwLogVerified.RuntimePublication.publish_row_operation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimePublication.publish_row_operation

/-- info: 'RwLogVerified.RuntimeSnapshot.owns_registered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSnapshot.owns_registered

/-- info: 'RwLogVerified.RuntimeSnapshot.register_preserves_observations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSnapshot.register_preserves_observations

/-- info: 'RwLogVerified.RuntimeSnapshot.registered_root_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSnapshot.registered_root_readout

/-- info: 'RwLogVerified.RuntimeSnapshot.observe_published' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSnapshot.observe_published

/-- info: 'RwLogVerified.RuntimeSnapshot.published_source_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSnapshot.published_source_step

/-- info: 'RwLogVerified.RuntimeSnapshot.observe_arena_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSnapshot.observe_arena_stable

/-- info: 'RwLogVerified.RuntimeSnapshot.empty_activation_seals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSnapshot.empty_activation_seals

/-- info: 'RwLogVerified.RuntimeSnapshot.unit_complete_at_seal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSnapshot.unit_complete_at_seal

/-- info: 'RwLogVerified.RuntimeSnapshot.RelayHistory.retained_row_relayed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSnapshot.RelayHistory.retained_row_relayed

/-- info: 'RwLogVerified.RuntimeSnapshot.forward_at_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSnapshot.forward_at_component

/-- info: 'RwLogVerified.RuntimeSnapshot.scoped_row_at_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSnapshot.scoped_row_at_component

/-- info: 'RwLogVerified.RuntimeSnapshot.hide_progress_at_component' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSnapshot.hide_progress_at_component

/-- info: 'RwLogVerified.RuntimeSnapshot.call_progress_at_component' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSnapshot.call_progress_at_component

/-- info: 'RwLogVerified.RuntimeSnapshot.scoped_rows_cover_production' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSnapshot.scoped_rows_cover_production

/-- info: 'RwLogVerified.RuntimeSnapshot.choice_progress_at_component' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSnapshot.choice_progress_at_component

/-- info: 'RwLogVerified.RuntimeSnapshot.unit_progress_at_component' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSnapshot.unit_progress_at_component

/-- info: 'RwLogVerified.RuntimeSnapshot.equation_progress_at_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSnapshot.equation_progress_at_component

/-- info: 'RwLogVerified.RuntimeSnapshot.domain_progress_at_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSnapshot.domain_progress_at_component

/-- info: 'RwLogVerified.RuntimeSnapshot.RetainedRun.frozen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSnapshot.RetainedRun.frozen

/-- info: 'RwLogVerified.RuntimeSnapshot.sealed_tables_saved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSnapshot.sealed_tables_saved

/-- info: 'RwLogVerified.RuntimeSnapshot.RetainedRun.retained_through' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSnapshot.RetainedRun.retained_through

/-- info: 'RwLogVerified.RuntimeSnapshot.SealedRun.saved_at_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSnapshot.SealedRun.saved_at_read

/-- info: 'RwLogVerified.RuntimeKeyRestriction.restriction_arena' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeKeyRestriction.restriction_arena

/-- info: 'RwLogVerified.RuntimeKernel.Readout.PublicationOrigin.ready_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeKernel.Readout.PublicationOrigin.ready_meaning

/-- info: 'RwLogVerified.RuntimeReductionMeaning.Readout.ready_some_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeReductionMeaning.Readout.ready_some_exact

/-- info: 'RwLogVerified.RuntimeActivation.PrepareReadout.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeActivation.PrepareReadout.selected

/-- info: 'RwLogVerified.RuntimeOpenCalls.ResumeAt.backing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeOpenCalls.ResumeAt.backing

/-- info: 'RwLogVerified.RuntimeSnapshot.PublicationWrites.preservesDemand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSnapshot.PublicationWrites.preservesDemand

/-- info: 'RwLogVerified.RuntimeSnapshot.RetainedRowRoute.choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSnapshot.RetainedRowRoute.choice

/-- info: 'RwLogVerified.GraphCompletionLayers.RetainedLayerAt.backing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GraphCompletionLayers.RetainedLayerAt.backing

/-- info: 'RwLogVerified.RuntimeSubscription.Readout.subscribe_readers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSubscription.Readout.subscribe_readers

/-- info: 'RwLogVerified.RuntimeSubscription.Readout.probe_forward_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSubscription.Readout.probe_forward_slots

/-- info: 'RwLogVerified.RuntimeForwardRegistry.ActivationWrites.dispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeForwardRegistry.ActivationWrites.dispatch

/-- info: 'RwLogVerified.RuntimeForwardRegistry.PumpWrites.preserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeForwardRegistry.PumpWrites.preserve

/-- info: 'RwLogVerified.RuntimeResumeActivation.Readout.closure_resume_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeResumeActivation.Readout.closure_resume_origin

/-- info: 'RwLogVerified.RuntimeResumeTrace.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeResumeTrace.step

/-- info: 'RwLogVerified.RuntimeResumeTrace.offered_resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeResumeTrace.offered_resume

/-- info: 'RwLogVerified.RuntimeRootDispatch.Readout.observe_no_resumes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRootDispatch.Readout.observe_no_resumes

/-- info: 'RwLogVerified.RuntimeRootDispatch.Readout.seal_no_resumes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRootDispatch.Readout.seal_no_resumes

/-- info: 'RwLogVerified.RuntimeRootDispatch.Readout.build_no_resumes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRootDispatch.Readout.build_no_resumes

/-- info: 'RwLogVerified.RuntimeRootDispatch.Readout.copy_no_resumes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRootDispatch.Readout.copy_no_resumes

/-- info: 'RwLogVerified.GraphCompletionLayers.accepts_copy_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GraphCompletionLayers.accepts_copy_spec

/-- info: 'RwLogVerified.GraphCompletionLayers.LiveLayerAt.retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GraphCompletionLayers.LiveLayerAt.retained

/-- info: 'RwLogVerified.GraphCompletionStart.default_described_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GraphCompletionStart.default_described_spec

/-- info: 'RwLogVerified.RuntimeLayerCursor.Step.preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLayerCursor.Step.preserves

/-- info: 'RwLogVerified.RuntimeLayerCursor.BuildWrites.trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLayerCursor.BuildWrites.trace

/-- info: 'RwLogVerified.RuntimeLayerCursor.PumpWrites.trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLayerCursor.PumpWrites.trace

/-- info: 'RwLogVerified.RuntimeProbeCompiler.resume_of_compiler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeProbeCompiler.resume_of_compiler

/-- info: 'RwLogVerified.RuntimeSnapshot.PublicationSources.supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSnapshot.PublicationSources.supported

/-- info: 'RwLogVerified.RuntimeActivationHistory.At.of_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeActivationHistory.At.of_start

/-- info: 'RwLogVerified.RuntimeActivationHistory.At.serviced_of_idle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeActivationHistory.At.serviced_of_idle

/-- info: 'RwLogVerified.RuntimeBirthDispatch.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeBirthDispatch.advance

/-- info: 'RwLogVerified.RuntimePrimitiveSettlement.SlotsAt.of_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimePrimitiveSettlement.SlotsAt.of_start

/-- info: 'RwLogVerified.RuntimePrimitiveSettlement.SlotsAt.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimePrimitiveSettlement.SlotsAt.advance

/-- info: 'RwLogVerified.RuntimePrimitiveSettlement.IndependentProgress.operator_at_idle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimePrimitiveSettlement.IndependentProgress.operator_at_idle

/-- info: 'RwLogVerified.RuntimeSnapshot.advance_root_report' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSnapshot.advance_root_report

/-- info: 'RwLogVerified.RuntimeAdvance.PumpReadout.successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeAdvance.PumpReadout.successful

/-- info: 'RwLogVerified.RuntimeSealDispatch.of_service' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSealDispatch.of_service

/-- info: 'RwLogVerified.RuntimeComponentPrefix.of_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeComponentPrefix.of_native

/-- info: 'RwLogVerified.RuntimeNestedSeal.service_located' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeNestedSeal.service_located

/-- info: 'RwLogVerified.RuntimeSealPrefix.first_seal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSealPrefix.first_seal

/-- info: 'RwLogVerified.RuntimeOrdinarySeal.NativeInputs.registered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeOrdinarySeal.NativeInputs.registered

/-- info: 'RwLogVerified.RuntimeLayerCursor.TapeAt.of_static_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLayerCursor.TapeAt.of_static_cut

/-- info: 'RwLogVerified.RuntimeLayerCursor.Described.through_tape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLayerCursor.Described.through_tape

/-- info: 'RwLogVerified.RuntimeLayerSupport.CopySealReceipt.saved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeLayerSupport.CopySealReceipt.saved

/-- info: 'RwLogVerified.RuntimeOrdinarySeal.LocalProduction.saved_at_ready' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeOrdinarySeal.LocalProduction.saved_at_ready

/-- info: 'RwLogVerified.RuntimeComponentSettlement.AtReleasedSeal.saved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeComponentSettlement.AtReleasedSeal.saved

/-- info: 'RwLogVerified.RuntimeSnapshot.TableSettlement.saved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSnapshot.TableSettlement.saved

/-- info: 'RwLogVerified.RuntimeSealedBuffers.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSealedBuffers.step

/-- info: 'RwLogVerified.RuntimeStart.native_no_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeStart.native_no_closed

/-- info: 'RwLogVerified.RuntimeSnapshot.SavedSlots.of_native_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSnapshot.SavedSlots.of_native_start

/-- info: 'RwLog.Runtime.DecodedPlan.DerivesWithin.restrict' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Runtime.DecodedPlan.DerivesWithin.restrict

/-- info: 'RwLogVerified.RuntimeKernelTrace.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeKernelTrace.step

/-- info: 'RwLogVerified.RuntimeReductionTrace.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeReductionTrace.step

/-- info: 'RwLogVerified.RuntimeSnapshot.PublicationSources.reduction_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSnapshot.PublicationSources.reduction_step

/-- info: 'RwLogVerified.RuntimeSnapshot.PublicationSources.kernel_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSnapshot.PublicationSources.kernel_step

/-- info: 'RwLogVerified.RuntimeSnapshot.PublicationSources.kernel_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSnapshot.PublicationSources.kernel_ready

/-- info: 'RwLogVerified.RuntimePairRegistry.PumpWrites.preserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimePairRegistry.PumpWrites.preserve

/-- info: 'RwLogVerified.RuntimeForwardRegistry.PumpWrites.preserve_routes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeForwardRegistry.PumpWrites.preserve_routes

/-- info: 'RwLogVerified.RuntimeScopedRegistry.InstalledAt.consume_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeScopedRegistry.InstalledAt.consume_kernel

/-- info: 'RwLogVerified.RuntimePublicationTrace.step_publications' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimePublicationTrace.step_publications

/-- info: 'RwLogVerified.RuntimeActivationDispatch.Readout.activation_publications' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeActivationDispatch.Readout.activation_publications

/-- info: 'RwLogVerified.RuntimeKernel.Readout.kernel_publications' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeKernel.Readout.kernel_publications

/-- info: 'RwLogVerified.RuntimeReduction.Readout.reduce_publications' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeReduction.Readout.reduce_publications

/-- info: 'RwLogVerified.RuntimeConsume.Readout.consume_publications' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeConsume.Readout.consume_publications

/-- info: 'RwLogVerified.RuntimeRootDispatch.Readout.copy_publications' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRootDispatch.Readout.copy_publications

/-- info: 'RwLogVerified.RuntimePublication.PublicationAgendaReadout.dispatch_with_publications' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimePublication.PublicationAgendaReadout.dispatch_with_publications

/-- info: 'RwLogVerified.RuntimePublication.PublicationAgendaReadout.dispatch_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimePublication.PublicationAgendaReadout.dispatch_rows

/-- info: 'RwLogVerified.RuntimeSnapshot.PublicationWrites.row_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeSnapshot.PublicationWrites.row_source

/-- info: 'RwLogVerified.RuntimeRowArena.join_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRowArena.join_inputs

/-- info: 'RwLogVerified.RuntimeRowArena.Captured.decode_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRowArena.Captured.decode_stable

/-- info: 'RwLogVerified.RuntimeRowArena.finished_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRowArena.finished_readback

/-- info: 'RwLogVerified.RuntimeRowArena.visible_columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRowArena.visible_columns

/-- info: 'RwLogVerified.RuntimeRowArena.project_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRowArena.project_visible

/-- info: 'RwLogVerified.RuntimeRowArena.compacted_guards_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRowArena.compacted_guards_exact

/-- info: 'RwLogVerified.RuntimeRowArena.project_visible_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeRowArena.project_visible_exact

/-- info: 'RwLogAnswers.OutputWrite.write_constraint_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.OutputWrite.write_constraint_spec

/-- info: 'RwLogAnswers.OutputWrite.sink_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.OutputWrite.sink_at

/-- info: 'RwLogVerified.RuntimeKeyRestriction.covers_ground_redundant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeKeyRestriction.covers_ground_redundant

/-- info: 'RwLogVerified.RuntimeReadStore.inspect_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeReadStore.inspect_bound

/-- info: 'RwLogAnswers.PrimitiveDraft.domain_scope_adequate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.PrimitiveDraft.domain_scope_adequate

/-- info: 'RwLogAnswers.PrimitiveDraft.ready_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.PrimitiveDraft.ready_domain

/-- info: 'RwLogVerified.RuntimeReadStore.inspect_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeReadStore.inspect_unbound

/-- info: 'RwLogAnswers.ScopeAssembly.map_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.ScopeAssembly.map_progress

/-- info: 'RwLogAnswers.ReadbackFlow.Receipt.preserves_origins' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.ReadbackFlow.Receipt.preserves_origins

/-- info: 'RwLogAnswers.local_slot_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.local_slot_spec

/-- info: 'RwLogAnswers.finish_variable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.finish_variable
