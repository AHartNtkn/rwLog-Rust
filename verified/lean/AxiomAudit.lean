import RwLogVerified
import RwLog.Naive.Correct
import RwLogAnswers.Model
import RwLogAnswers.MergeTrace

/-- info: 'RwLogVerified.round_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.round_spec

/-- info: 'RwLog.Naive.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Naive.sound

/-- info: 'RwLog.Naive.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Naive.complete

/-- info: 'RwLog.Naive.honest_exhaustion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Naive.honest_exhaustion

/-- info: 'RwLogVerified.memoized_round_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.memoized_round_spec

/-- info: 'RwLogVerified.unfolding_evaluate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.unfolding_evaluate_spec

/-- info: 'RwLogVerified.UnaryContext.same_denote_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.UnaryContext.same_denote_spec

/-- info: 'RwLogVerified.UnaryContext.compose_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.UnaryContext.compose_spec

/-- info: 'RwLogVerified.UnaryContext.prefixResidual_denote_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.UnaryContext.prefixResidual_denote_spec

/-- info: 'RwLogVerified.unfolding_evaluate_observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.unfolding_evaluate_observation

/-- info: 'RwLogVerified.memoized_round_covers_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.memoized_round_covers_reference

/-- info: 'RwLogVerified.certifies_empty_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.certifies_empty_sound

/-- info: 'RwLogVerified.unfolding_evaluate_certified_observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.unfolding_evaluate_certified_observation

/-- info: 'RwLogVerified.unfolding_evaluate_graded_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.unfolding_evaluate_graded_spec

/-- info: 'RwLogVerified.TermView.read_force_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.TermView.read_force_spec

/-- info: 'RwLogVerified.FiniteFactors.singleton_of_fixed_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.FiniteFactors.singleton_of_fixed_spec

/-- info: 'RwLogVerified.UniformMatch.match_uniform_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.UniformMatch.match_uniform_spec

/-- info: 'RwLogVerified.infer_productivity_least_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.infer_productivity_least_spec

/-- info: 'RwLogVerified.search_advance_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.search_advance_spec

/-- info: 'RwLogVerified.startSearch_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.startSearch_spec

/-- info: 'RwLogVerified.allSearchPairs_eq_naive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.allSearchPairs_eq_naive

/-- info: 'RwLogVerified.startSearch_covers_derivable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.startSearch_covers_derivable

/-- info: 'RwLogVerified.startSearch_preserves_naive_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.startSearch_preserves_naive_completion

/-- info: 'RwLogVerified.allSearchPairs_eq_epoch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.allSearchPairs_eq_epoch

/-- info: 'RwLogVerified.epoch_round_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.epoch_round_spec

/-- info: 'RwLogVerified.startPinnedSearch_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.startPinnedSearch_spec

/-- info: 'RwLogVerified.pinned_covers_reference_derivation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.pinned_covers_reference_derivation

/--
info: 'RwLogVerified.startPinnedSearch_preserves_reference_completion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms RwLogVerified.startPinnedSearch_preserves_reference_completion

/-- info: 'RwLogVerified.allPinnedPairs_eq_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.allPinnedPairs_eq_reference

/-- info: 'RwLogVerified.graded_unfolding_evaluate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.graded_unfolding_evaluate_spec

/-- info: 'RwLogVerified.FiniteClosure.saturate_call_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.FiniteClosure.saturate_call_spec

/-- info: 'RwLogVerified.FinitePlan.ground_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.FinitePlan.ground_spec

/-- info: 'RwLogVerified.FinitePlan.make_answers_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.FinitePlan.make_answers_spec

/-- info: 'RwLogVerified.FinitePlan.try_close_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.FinitePlan.try_close_spec

/-- info: 'RwLogVerified.startPlannedSearch_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.startPlannedSearch_spec

/--
info: 'RwLogVerified.startPlannedSearch_preserves_reference_completion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms RwLogVerified.startPlannedSearch_preserves_reference_completion

/-- info: 'RwLogVerified.portfolio_reserved_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.portfolio_reserved_spec

/-- info: 'RwLogVerified.WordAutomata.accepts_word_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.WordAutomata.accepts_word_spec

/-- info: 'RwLogVerified.WordAutomataRows.native_source_empty_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.WordAutomataRows.native_source_empty_spec

/-- info: 'RwLogVerified.SortDecision.contains_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.SortDecision.contains_spec

/-- info: 'RwLogVerified.SortDecision.holds_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.SortDecision.holds_spec

/-- info: 'RwLogVerified.SortDecision.contains_ground_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.SortDecision.contains_ground_spec

/-- info: 'RwLogVerified.SortDecision.holds_ground_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.SortDecision.holds_ground_spec

/-- info: 'RwLogVerified.WordPlan.try_empty_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.WordPlan.try_empty_spec

/-- info: 'RwLogVerified.FiniteSolver.solve_encoded_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.FiniteSolver.solve_encoded_spec

/-- info: 'RwLogVerified.FiniteSolver.solve_decision_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.FiniteSolver.solve_decision_spec

/-- info: 'RwLogVerified.GradeFrontier.release_exact_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.GradeFrontier.release_exact_spec

/-- info: 'RwLogVerified.SourceValidation.check_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.SourceValidation.check_spec

/-- info: 'RwLogVerified.SourceValidation.check_wellFormed_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.SourceValidation.check_wellFormed_spec

/-- info: 'RwLogVerified.checkedWordSearch_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.checkedWordSearch_spec

/-- info: 'RwLogVerified.checkedWordSearch_covers_derivation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.checkedWordSearch_covers_derivation

/-- info: 'RwLogVerified.checkedWordSearch_covers_reference_emission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.checkedWordSearch_covers_reference_emission

/--
info: 'RwLogVerified.checkedWordSearch_preserves_reference_completion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms RwLogVerified.checkedWordSearch_preserves_reference_completion

/-- info: 'RwLogVerified.GradeFrontier.frontier_advance_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.GradeFrontier.frontier_advance_spec

/-- info: 'RwLogVerified.search_new_checked_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.search_new_checked_spec

/-- info: 'RwLogVerified.checkedWordSearch_wellFormed_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.checkedWordSearch_wellFormed_spec

/-- info: 'RwLogVerified.GradeBuckets.lower_graph_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.GradeBuckets.lower_graph_spec

/-- info: 'RwLogVerified.GradeBuckets.join_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.GradeBuckets.join_spec

/-- info: 'RwLogVerified.GradeBuckets.calculate_bucket_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.GradeBuckets.calculate_bucket_spec

/-- info: 'RwLogVerified.GradeBuckets.extend_to_one_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.GradeBuckets.extend_to_one_spec

/-- info: 'RwLogVerified.GradeBuckets.extend_to_existing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.GradeBuckets.extend_to_existing

/-- info: 'RwLogVerified.ProducerStreams.store_read_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.ProducerStreams.store_read_spec

/-- info: 'RwLogVerified.ProducerStreams.reclaim_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.ProducerStreams.reclaim_history

/-- info: 'RwLogVerified.ProducerStreams.BatchAt.reference_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.ProducerStreams.BatchAt.reference_history

/-- info: 'RwLogVerified.WordAutomataSource.classify_source_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.WordAutomataSource.classify_source_spec

/--
info: 'RwLogVerified.WordAutomataSource.classify_invalid_handle_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms RwLogVerified.WordAutomataSource.classify_invalid_handle_spec

/-- info: 'RwLogVerified.ProducerStreams.store_new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.ProducerStreams.store_new_spec

/-- info: 'RwLogVerified.ProducerStreams.store_subscribe_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.ProducerStreams.store_subscribe_spec

/-- info: 'RwLogVerified.ProducerStreams.store_publish_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.ProducerStreams.store_publish_spec

/-- info: 'RwLogVerified.GradeBuckets.advance_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.GradeBuckets.advance_spec

/-- info: 'RwLogVerified.GradeBuckets.read_through_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.GradeBuckets.read_through_spec

/-- info: 'RwLogVerified.allCheckedPairs_eq_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.allCheckedPairs_eq_reference

/-- info: 'RwLogVerified.checkedWordSearch_final_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.checkedWordSearch_final_spec

/-- info: 'RwLogVerified.RequiredSchedule.checked_start_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.RequiredSchedule.checked_start_spec

/-- info: 'RwLogVerified.RequiredSchedule.preview_does_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.RequiredSchedule.preview_does_one

/-- info: 'RwLogVerified.RequiredSchedule.ready_inventory_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.RequiredSchedule.ready_inventory_spec

/-- info: 'RwLogVerified.RequiredSchedule.tick_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.RequiredSchedule.tick_spec

/-- info: 'RwLogVerified.FiniteClosure.triangle_outcome_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.FiniteClosure.triangle_outcome_spec

/-- info: 'RwLogVerified.FiniteClosure.triangle_source_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.FiniteClosure.triangle_source_spec

/-- info: 'RwLogVerified.WordGrammarNative.try_empty_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.WordGrammarNative.try_empty_spec

/-- info: 'RwLogVerified.WordGrammarNative.compile_refines_lean_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.WordGrammarNative.compile_refines_lean_rows

/-- info: 'RwLogVerified.FiniteSource.try_decide_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.FiniteSource.try_decide_spec

/-- info: 'RwLogVerified.FinitePlan.try_triangle_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.FinitePlan.try_triangle_spec

/-- info: 'RwLogVerified.search_advance_triangle_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.search_advance_triangle_spec

/-- info: 'RwLogVerified.RootBoundary.refutes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.RootBoundary.refutes_spec

/-- info: 'RwLogVerified.search_advance_root_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.search_advance_root_spec

/-- info: 'RwLogVerified.RevisionReuse.check_reuse_source_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.RevisionReuse.check_reuse_source_spec

/-- info: 'RwLogVerified.RequiredScheduleTrace.observe_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.RequiredScheduleTrace.observe_spec

/--
info: 'RwLogVerified.RequiredScheduleTrace.observe_preserves_pinned_completion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms RwLogVerified.RequiredScheduleTrace.observe_preserves_pinned_completion

/-- info: 'RwLogVerified.RequiredScheduleTrace.observe_reports_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.RequiredScheduleTrace.observe_reports_eq

/-- info: 'RwLogVerified.search_advance_boolean_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.search_advance_boolean_spec

/--
info: 'RwLogVerified.checkedBooleanSearch_preserves_reference_completion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms RwLogVerified.checkedBooleanSearch_preserves_reference_completion

/--
info: 'RwLogVerified.OptimizationPlan.search_advance_optimized_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms RwLogVerified.OptimizationPlan.search_advance_optimized_spec

/-- info: 'RwLogVerified.checkedOptimizedSearch_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.checkedOptimizedSearch_spec

/-- info: 'RwLogVerified.checkedOptimizedSearch_covers_derivation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.checkedOptimizedSearch_covers_derivation

/--
info: 'RwLogVerified.checkedOptimizedSearch_preserves_reference_completion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms RwLogVerified.checkedOptimizedSearch_preserves_reference_completion

/-- info: 'RwLogVerified.RequiredSchedule.scheduledConfig_advance_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.RequiredSchedule.scheduledConfig_advance_eq

/-- info: 'RwLogVerified.WordGrammarNative.try_report_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.WordGrammarNative.try_report_spec

/-- info: 'RwLogVerified.AnswerEntry.start_plans_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.AnswerEntry.start_plans_spec

/-- info: 'RwLogVerified.AnswerEntry.StartAt.complete_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.AnswerEntry.StartAt.complete_exact

/--
info: 'RwLogVerified.AnswerEntry.StartAt.pending_preserves_reference_completion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms RwLogVerified.AnswerEntry.StartAt.pending_preserves_reference_completion

/-- info: 'RwLogVerified.AnswerEntry.accepts_word_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.AnswerEntry.accepts_word_spec

/-- info: 'RwLogVerified.RecurrencePlan.try_summary_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.RecurrencePlan.try_summary_spec

/-- info: 'RwLogVerified.RecurrencePlan.materialize_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.RecurrencePlan.materialize_spec

/-- info: 'RwLogVerified.FiniteProductPlan.try_product_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.FiniteProductPlan.try_product_spec

/-- info: 'RwLogVerified.FiniteProductPlan.restrict_at_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.FiniteProductPlan.restrict_at_spec

/-- info: 'RwLogVerified.ContextGrammar.lower_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.ContextGrammar.lower_spec

/-- info: 'RwLogVerified.ContextGrammar.same_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.ContextGrammar.same_spec

/-- info: 'RwLogVerified.ContextGrammar.prefix_residual_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.ContextGrammar.prefix_residual_spec

/-- info: 'RwLogVerified.RevisionClosure.prepare_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.RevisionClosure.prepare_spec

/-- info: 'RwLogVerified.RevisionClosure.repair_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.RevisionClosure.repair_spec

/-- info: 'RwLogVerified.RevisionClosure.repair_recomputes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.RevisionClosure.repair_recomputes

/-- info: 'RwLogVerified.SnapshotJoin.snapshot_entry_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.SnapshotJoin.snapshot_entry_spec

/-- info: 'RwLogVerified.SnapshotJoin.tick_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.SnapshotJoin.tick_spec

/-- info: 'RwLogVerified.SnapshotJoin.publish_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.SnapshotJoin.publish_preserves

/-- info: 'RwLogVerified.SnapshotJoin.reclaim_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.SnapshotJoin.reclaim_preserves

/-- info: 'RwLogVerified.SnapshotJoin.observe_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.SnapshotJoin.observe_complete

/-- info: 'RwLogVerified.SnapshotJoin.expected_refines_snapshot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.SnapshotJoin.expected_refines_snapshot

/-- info: 'RwLogVerified.FailureReplay.replay_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.FailureReplay.replay_spec

/-- info: 'RwLogVerified.FailureReplay.probe_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.FailureReplay.probe_spec

/-- info: 'RwLogVerified.FailureReplay.probe_source_empty_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.FailureReplay.probe_source_empty_spec

/-- info: 'RwLogVerified.WordTransducerNative.compile_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.WordTransducerNative.compile_spec

/-- info: 'RwLogVerified.WordTransducerNative.accepts_source_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.WordTransducerNative.accepts_source_spec

/-- info: 'RwLogVerified.WordTransducerNative.is_empty_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.WordTransducerNative.is_empty_spec

/-- info: 'RwLogVerified.WordTransducerNative.is_empty_preimage_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.WordTransducerNative.is_empty_preimage_spec

/-- info: 'RwLogVerified.WordTransducerNative.is_empty_source_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.WordTransducerNative.is_empty_source_spec

/-- info: 'RwLogVerified.BooleanUnionPlan.try_product_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.BooleanUnionPlan.try_product_spec

/-- info: 'RwLogVerified.AnswerEntry.start_product_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.AnswerEntry.start_product_spec

/-- info: 'RwLogVerified.AnswerEntry.accepts_tuple_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.AnswerEntry.accepts_tuple_spec

/-- info: 'RwLogVerified.AnswerEntry.is_empty_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.AnswerEntry.is_empty_spec

/-- info: 'RwLogVerified.AnswerEntry.start_configured_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := normalized) in #print axioms RwLogVerified.AnswerEntry.start_configured_spec

/-- info: 'RwLogVerified.BooleanUnionSolver.try_decide_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := normalized) in #print axioms RwLogVerified.BooleanUnionSolver.try_decide_spec

/-- info: 'RwLogVerified.search_advance_boolean_union_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := normalized) in #print axioms RwLogVerified.search_advance_boolean_union_spec

/-- info: 'RwLogVerified.OptimizationPlan.try_empty_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := normalized) in #print axioms RwLogVerified.OptimizationPlan.try_empty_spec

/-- info: 'RwLogVerified.ContextMatch.match_periodic_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := normalized) in #print axioms RwLogVerified.ContextMatch.match_periodic_spec

/-- info: 'RwLogVerified.FailureReplaySource.compile_sourceBridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := normalized) in #print axioms RwLogVerified.FailureReplaySource.compile_sourceBridge

/-- info: 'RwLogVerified.FailureReplaySource.compile_grade_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := normalized) in #print axioms RwLogVerified.FailureReplaySource.compile_grade_complete

/-- info: 'RwLogVerified.FailureReplayEval.reevaluate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := normalized) in #print axioms RwLogVerified.FailureReplayEval.reevaluate_spec

/-- info: 'RwLogVerified.FailureReplayEval.try_weaken_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := normalized) in #print axioms RwLogVerified.FailureReplayEval.try_weaken_spec

/-- info: 'RwLogVerified.FailureReplayEval.witness_coordinate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := normalized) in #print axioms RwLogVerified.FailureReplayEval.witness_coordinate_spec

/-- info: 'RwLogVerified.ParallelClosure.start_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := normalized) in #print axioms RwLogVerified.ParallelClosure.start_spec

/-- info: 'RwLogVerified.ParallelClosure.apply_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := normalized) in #print axioms RwLogVerified.ParallelClosure.apply_spec

/--
info: 'RwLogVerified.ParallelClosure.delayed_delivery_blocks_completion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := normalized) in #print axioms RwLogVerified.ParallelClosure.delayed_delivery_blocks_completion

/--
info: 'RwLogVerified.ParallelClosure.Interleaving.completed_known_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := normalized) in #print axioms RwLogVerified.ParallelClosure.Interleaving.completed_known_eq

/-- info: 'RwLogVerified.ParallelClosure.Interleaving.event_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := normalized) in #print axioms RwLogVerified.ParallelClosure.Interleaving.event_bound

/-- info: 'RwLogVerified.ParallelClosure.Interleaving.scan_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := normalized) in #print axioms RwLogVerified.ParallelClosure.Interleaving.scan_bound

/-- info: 'RwLogVerified.SortShapes.classify_name_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := normalized) in #print axioms RwLogVerified.SortShapes.classify_name_spec

/-- info: 'RwLogVerified.SortShapes.intersection_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := normalized) in #print axioms RwLogVerified.SortShapes.intersection_spec

/-- info: 'RwLogVerified.SortShapes.inclusion_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := normalized) in #print axioms RwLogVerified.SortShapes.inclusion_spec

/-- info: 'RwLogVerified.SortShapes.cardinality_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := normalized) in #print axioms RwLogVerified.SortShapes.cardinality_spec

/-- info: 'RwLogVerified.WordGrammarNative.try_dfa_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := normalized) in #print axioms RwLogVerified.WordGrammarNative.try_dfa_spec

/-- info: 'RwLogVerified.WordPreimagePlan.try_empty_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := normalized) in #print axioms RwLogVerified.WordPreimagePlan.try_empty_spec

/-- info: 'RwLogVerified.FailureCapture.snapshot_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FailureCapture.snapshot_spec

/-- info: 'RwLogVerified.FailureCapture.capture_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FailureCapture.capture_spec

/-- info: 'RwLogVerified.FailureCapture.captured_sourceBridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FailureCapture.captured_sourceBridge

/-- info: 'RwLogVerified.ScheduledSnapshot.observe_protected_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ScheduledSnapshot.observe_protected_eq

/-- info: 'RwLogVerified.ScheduledSnapshot.observe_snapshot_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ScheduledSnapshot.observe_snapshot_preserves

/-- info: 'RwLogVerified.ScheduledSnapshot.observe_snapshot_pairs_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ScheduledSnapshot.observe_snapshot_pairs_sound

/-- info: 'RwLogVerified.ScheduledSnapshot.observe_preserves_pinned_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ScheduledSnapshot.observe_preserves_pinned_completion

/-- info: 'RwLogVerified.unfolding_try_preimage_plan_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.unfolding_try_preimage_plan_spec

/-- info: 'RwLogVerified.advance_preimage_decline_eq_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.advance_preimage_decline_eq_pinned

/-- info: 'RwLogVerified.search_advance_preimage_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.search_advance_preimage_spec

/-- info: 'RwLogVerified.run_preimage_search_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.run_preimage_search_spec

/-- info: 'RwLogVerified.SortExcept.mask_exceptions_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SortExcept.mask_exceptions_spec

/-- info: 'RwLogVerified.SortExcept.try_except_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SortExcept.try_except_spec

/-- info: 'RwLogVerified.RequiredSchedule.scheduledPreimage_advance_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RequiredSchedule.scheduledPreimage_advance_eq

/-- info: 'RwLogVerified.CanonicalMap.compare_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalMap.compare_spec

/-- info: 'RwLogVerified.CanonicalMap.decode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalMap.decode_spec

/-- info: 'RwLogVerified.CanonicalMap.lookup_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalMap.lookup_spec

/-- info: 'RwLogVerified.CanonicalMap.union_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalMap.union_spec

/-- info: 'RwLogVerified.ConverseSchedule.canonical_coupling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ConverseSchedule.canonical_coupling

/-- info: 'RwLogVerified.ConverseSchedule.paired_readout_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ConverseSchedule.paired_readout_cost

/-- info: 'RwLogVerified.ConverseSchedule.self_converse_union_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ConverseSchedule.self_converse_union_exact

/-- info: 'RwLogVerified.ConverseSchedule.source_observation_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ConverseSchedule.source_observation_spec

/-- info: 'RwLogVerified.ConverseSchedule.preserves_pinned_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ConverseSchedule.preserves_pinned_completion

/-- info: 'RwLogVerified.DemandAlias.try_close_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.DemandAlias.try_close_spec

/-- info: 'RwLogVerified.FailureSession.session_learn_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FailureSession.session_learn_spec

/-- info: 'RwLogVerified.FailureSession.session_weaken_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FailureSession.session_weaken_spec

/-- info: 'RwLogVerified.FailureSession.session_probe_source_empty_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FailureSession.session_probe_source_empty_spec

/-- info: 'RwLogVerified.ParallelSource.source_start_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ParallelSource.source_start_spec

/-- info: 'RwLogVerified.ParallelSource.resume_pinned_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ParallelSource.resume_pinned_spec

/-- info: 'RwLogVerified.ParallelSource.Interleaving.finish_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ParallelSource.Interleaving.finish_exact

/-- info: 'RwLogVerified.ParallelSource.Interleaving.work_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ParallelSource.Interleaving.work_bound

/-- info: 'RwLogVerified.SearchFailureReplay.advance_failure_replay_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SearchFailureReplay.advance_failure_replay_spec

/-- info: 'RwLogVerified.SearchFailureReplay.advance_failure_replay_declined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SearchFailureReplay.advance_failure_replay_declined

/-- info: 'RwLogVerified.SingleGuard.try_decide_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SingleGuard.try_decide_spec

/-- info: 'RwLogVerified.WordPair.contains_source_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.WordPair.contains_source_spec

/-- info: 'RwLogVerified.WordPair.CheckAt.empty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.WordPair.CheckAt.empty_iff

/-- info: 'RwLogVerified.WordPairRows.materialize_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.WordPairRows.materialize_spec

/-- info: 'RwLogVerified.WordPairSource.try_report_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.WordPairSource.try_report_spec

/-- info: 'RwLogVerified.WordPairSource.check_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.WordPairSource.check_spec

/-- info: 'RwLogVerified.WordPreimagePlan.try_empty_multi_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.WordPreimagePlan.try_empty_multi_spec

/-- info: 'RwLogVerified.search_advance_alias_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.search_advance_alias_spec

/-- info: 'RwLogVerified.advance_alias_decline_eq_optimized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.advance_alias_decline_eq_optimized

/-- info: 'RwLogVerified.WordPairSource.try_empty_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.WordPairSource.try_empty_spec

/-- info: 'RwLogVerified.search_advance_word_pair_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.search_advance_word_pair_spec

/-- info: 'RwLogVerified.checkedWordPairSearch_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.checkedWordPairSearch_spec

/-- info: 'RwLogVerified.WordPairRestriction.restrict_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.WordPairRestriction.restrict_spec

/-- info: 'RwLogVerified.WordPairRestriction.project_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.WordPairRestriction.project_spec

/-- info: 'RwLogVerified.WordPairRestriction.projection_contains_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.WordPairRestriction.projection_contains_spec

/-- info: 'RwLogVerified.WordPairRestriction.projection_check_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.WordPairRestriction.projection_check_spec

/-- info: 'RwLogVerified.SubtermAvoidance.accepts_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SubtermAvoidance.accepts_spec

/-- info: 'RwLogVerified.SynthesisIndex.compile_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisIndex.compile_spec

/-- info: 'RwLogVerified.SynthesisIndex.count_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisIndex.count_spec

/-- info: 'RwLogVerified.SynthesisIndex.read_provenance_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisIndex.read_provenance_spec

/-- info: 'RwLogVerified.SynthesisIndex.read_table_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisIndex.read_table_spec

/-- info: 'RwLogVerified.RevisionSource.start_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RevisionSource.start_spec

/-- info: 'RwLogVerified.RevisionSource.revise_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RevisionSource.revise_spec

/-- info: 'RwLogVerified.RevisionSource.resume_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RevisionSource.resume_spec

/-- info: 'RwLogVerified.RevisionSource.report_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RevisionSource.report_spec

/-- info: 'RwLogVerified.RevisionSource.finish_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RevisionSource.finish_spec

/-- info: 'RwLogVerified.ParallelService.choose_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ParallelService.choose_spec

/-- info: 'RwLogVerified.ParallelService.enabled_apply_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ParallelService.enabled_apply_spec

/-- info: 'RwLogVerified.ParallelService.ServiceTrace.erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ParallelService.ServiceTrace.erases

/-- info: 'RwLogVerified.ParallelService.run_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ParallelService.run_spec

/-- info: 'RwLogVerified.ParallelService.paused_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ParallelService.paused_spec

/-- info: 'RwLogVerified.ParallelService.service_finishes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ParallelService.service_finishes

/-- info: 'RwLogVerified.ParallelService.service_work_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ParallelService.service_work_bound

/-- info: 'RwLogVerified.SearchRegistry.run_policy_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SearchRegistry.run_policy_spec

/-- info: 'RwLogVerified.SearchRegistry.run_initial_plans_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SearchRegistry.run_initial_plans_spec

/-- info: 'RwLogVerified.SearchRegistry.advance_with_plans_declined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SearchRegistry.advance_with_plans_declined

/-- info: 'RwLogVerified.SynthesisBuckets.same_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisBuckets.same_spec

/-- info: 'RwLogVerified.SynthesisBuckets.group_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisBuckets.group_spec

/-- info: 'RwLogVerified.SynthesisBuckets.restrict_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisBuckets.restrict_spec

/-- info: 'RwLogVerified.SynthesisBuckets.group_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisBuckets.group_witnesses

/-- info: 'RwLogVerified.SynthesisBuckets.PackedAt.provenance_at' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisBuckets.PackedAt.provenance_at

/-- info: 'RwLogVerified.SynthesisBuckets.group_extended' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisBuckets.group_extended

/-- info: 'RwLogVerified.SynthesisBuckets.group_keys_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisBuckets.group_keys_nodup

/-- info: 'RwLogVerified.ClosureCompile.linearize_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ClosureCompile.linearize_spec

/-- info: 'RwLogVerified.EquivalencePartition.compile_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.EquivalencePartition.compile_spec

/-- info: 'RwLogVerified.EquivalencePartition.same_class_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.EquivalencePartition.same_class_spec

/-- info: 'RwLogVerified.EquivalencePartition.members_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.EquivalencePartition.members_spec

/-- info: 'RwLogVerified.EquivalencePartition.compiled_same_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.EquivalencePartition.compiled_same_exact

/-- info: 'RwLogVerified.EquivalencePartition.MemberListAt.compiled_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.EquivalencePartition.MemberListAt.compiled_exact

/-- info: 'RwLogVerified.PrefixJoinNative.index_check_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.PrefixJoinNative.index_check_spec

/-- info: 'RwLogVerified.PrefixJoinNative.frame_start_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.PrefixJoinNative.frame_start_spec

/-- info: 'RwLogVerified.PrefixJoinNative.advance_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.PrefixJoinNative.advance_spec

/-- info: 'RwLogVerified.PrefixJoinNative.advance_preserves_ranges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.PrefixJoinNative.advance_preserves_ranges

/-- info: 'RwLogVerified.PrefixJoinNative.work_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.PrefixJoinNative.work_spec

/-- info: 'RwLogVerified.PrefixJoinNative.replay_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.PrefixJoinNative.replay_exact

/-- info: 'RwLogVerified.PrefixJoinNative.exact_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.PrefixJoinNative.exact_level

/-- info: 'RwLogVerified.PrefixJoinNative.seal_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.PrefixJoinNative.seal_spec

/-- info: 'RwLogVerified.PrefixJoinNative.test_next_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.PrefixJoinNative.test_next_spec

/-- info: 'RwLogVerified.PrefixJoinNative.test_work_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.PrefixJoinNative.test_work_spec

/-- info: 'RwLogVerified.PrefixJoinNative.final_report_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.PrefixJoinNative.final_report_exact

/-- info: 'RwLogVerified.TreeAutomataNative.validate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.TreeAutomataNative.validate_spec

/-- info: 'RwLogVerified.TreeAutomataNative.accepts_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.TreeAutomataNative.accepts_spec

/-- info: 'RwLogVerified.TreeAutomataNative.is_empty_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.TreeAutomataNative.is_empty_spec

/-- info: 'RwLogVerified.WordPairComposition.compose_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.WordPairComposition.compose_spec

/-- info: 'RwLogVerified.WordPairComposition.converse_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.WordPairComposition.converse_spec

/-- info: 'RwLogVerified.SynthesisStep.sum_values_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisStep.sum_values_spec

/-- info: 'RwLogVerified.SynthesisStep.constructor_source_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisStep.constructor_source_exact

/-- info: 'RwLogVerified.SynthesisStep.add_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisStep.add_spec

/-- info: 'RwLogVerified.SynthesisStep.read_step_bucket_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisStep.read_step_bucket_spec

/-- info: 'RwLogVerified.SynthesisStep.constructor_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisStep.constructor_exact

/-- info: 'RwLogVerified.LiveCompeting.audit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.LiveCompeting.audit

/-- info: 'RwLogVerified.LiveCompeting.Audit.standalone_reports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.LiveCompeting.Audit.standalone_reports

/-- info: 'RwLogVerified.LiveCompeting.Audit.public_union_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.LiveCompeting.Audit.public_union_sound

/-- info: 'RwLogVerified.LiveCompeting.Audit.complete_report' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.LiveCompeting.Audit.complete_report

/-- info: 'RwLogVerified.LiveCompeting.Audit.equal_reservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.LiveCompeting.Audit.equal_reservation

/-- info: 'RwLogVerified.LiveCompeting.Audit.required_live_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.LiveCompeting.Audit.required_live_progress

/-- info: 'RwLogVerified.LiveCompeting.Audit.alternative_live_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.LiveCompeting.Audit.alternative_live_progress

/-- info: 'RwLogVerified.LiveCompeting.Audit.selection_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.LiveCompeting.Audit.selection_budget

/-- info: 'RwLogVerified.AnswerEntry.start_configured_with_word_pair_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.AnswerEntry.start_configured_with_word_pair_spec

/-- info: 'RwLogVerified.AnswerEntry.start_word_pair_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.AnswerEntry.start_word_pair_spec

/-- info: 'RwLogVerified.AnswerEntry.contains_word_pair_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.AnswerEntry.contains_word_pair_spec

/-- info: 'RwLogVerified.AnswerEntry.is_empty_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.AnswerEntry.is_empty_spec

/-- info: 'RwLogVerified.AnswerEntry.into_parts_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.AnswerEntry.into_parts_spec

/-- info: 'RwLogVerified.SynthesisObservation.verify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisObservation.verify_spec

/-- info: 'RwLogVerified.SynthesisObservation.verified_bucket' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisObservation.verified_bucket

/-- info: 'RwLogVerified.checkedOptimizedSearch_regularSorts_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.checkedOptimizedSearch_regularSorts_spec

/-- info: 'RwLogVerified.LiveLinearized.start_linearized_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.LiveLinearized.start_linearized_spec

/-- info: 'RwLogVerified.LiveLinearized.audit_linearized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.LiveLinearized.audit_linearized

/-- info: 'RwLogVerified.LivePinned.start_pinned_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.LivePinned.start_pinned_spec

/-- info: 'RwLogVerified.LivePinned.start_linearized_pinned_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.LivePinned.start_linearized_pinned_spec

/-- info: 'RwLogVerified.LivePinned.PinnedStartAt.observe_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.LivePinned.PinnedStartAt.observe_pinned

/-- info: 'RwLogVerified.LivePinned.PinnedStartAt.covers_reference_derivation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.LivePinned.PinnedStartAt.covers_reference_derivation

/-- info: 'RwLogVerified.LivePinned.PinnedStartAt.covers_reference_emission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.LivePinned.PinnedStartAt.covers_reference_emission

/-- info: 'RwLogVerified.LivePinned.PinnedStartAt.preserves_reference_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.LivePinned.PinnedStartAt.preserves_reference_completion

/-- info: 'RwLogVerified.LivePinned.completed_equals_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.LivePinned.completed_equals_reference

/-- info: 'RwLogVerified.NonlinearClosure.saturate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NonlinearClosure.saturate_spec

/-- info: 'RwLogVerified.NonlinearClosure.try_close_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NonlinearClosure.try_close_spec

/-- info: 'RwLogVerified.NonlinearClosure.candidate_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.NonlinearClosure.candidate_owner

/-- info: 'RwLogVerified.SearchIndexedTriangle.try_join_ticks_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SearchIndexedTriangle.try_join_ticks_spec

/-- info: 'RwLogVerified.SearchIndexedTriangle.decline_eq_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SearchIndexedTriangle.decline_eq_triangle

/-- info: 'RwLogVerified.SearchIndexedTriangle.advance_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SearchIndexedTriangle.advance_spec

/-- info: 'RwLogVerified.SearchNonlinear.observe_nonlinear_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SearchNonlinear.observe_nonlinear_spec

/-- info: 'RwLogVerified.SearchNonlinear.Retains.advance_pinned_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SearchNonlinear.Retains.advance_pinned_spec

/-- info: 'RwLogVerified.PrefixTriangle.try_join_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.PrefixTriangle.try_join_spec

/-- info: 'RwLogVerified.PrefixTriangle.solve_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.PrefixTriangle.solve_spec

/-- info: 'RwLogVerified.SynthesisPoint.reserve_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisPoint.reserve_spec

/-- info: 'RwLogVerified.SynthesisPoint.prepare_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisPoint.prepare_spec

/-- info: 'RwLogVerified.WordPairIntersection.intersect_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.WordPairIntersection.intersect_spec

/-- info: 'RwLogVerified.SortAutomataNative.check_source_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SortAutomataNative.check_source_spec

/-- info: 'RwLogVerified.SortAutomataNative.accepts_source_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SortAutomataNative.accepts_source_spec

/-- info: 'RwLogVerified.SortAutomataNative.is_empty_source_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SortAutomataNative.is_empty_source_spec

/-- info: 'RwLogVerified.CanonicalMap.intersect_rows_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalMap.intersect_rows_spec

/-- info: 'RwLogVerified.CanonicalMap.intersection_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalMap.intersection_spec

/-- info: 'RwLogVerified.CanonicalMap.delete_rows_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalMap.delete_rows_spec

/-- info: 'RwLogVerified.CanonicalMap.update_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalMap.update_spec

/-- info: 'RwLogVerified.CanonicalMap.delete_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalMap.delete_spec

/-- info: 'RwLogVerified.DemandSccSource.try_close_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.DemandSccSource.try_close_spec

/-- info: 'RwLogVerified.DemandSccSource.try_close_complete_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.DemandSccSource.try_close_complete_spec

/-- info: 'RwLogVerified.DemandSccSource.try_close_source_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.DemandSccSource.try_close_source_spec

/-- info: 'RwLogVerified.SearchSeedless.observe_seedless_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SearchSeedless.observe_seedless_spec

/-- info: 'RwLogVerified.LiveCompetingWork.start_work_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.LiveCompetingWork.start_work_spec

/-- info: 'RwLogVerified.LiveCompetingWork.work_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.LiveCompetingWork.work_budget

/-- info: 'RwLogVerified.SynthesisResume.advance_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisResume.advance_spec

/-- info: 'RwLogVerified.SynthesisResume.published_bucket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisResume.published_bucket

/-- info: 'RwLogVerified.SynthesisResume.release_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisResume.release_spec

/-- info: 'RwLogVerified.SynthesisExtend.extend_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisExtend.extend_spec

/-- info: 'RwLogVerified.SynthesisExtend.advance_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisExtend.advance_spec

/-- info: 'RwLogVerified.SynthesisExtend.certified_bucket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisExtend.certified_bucket

/-- info: 'RwLogVerified.SortMutualAutomata.check_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SortMutualAutomata.check_spec

/-- info: 'RwLogVerified.SortMutualAutomata.check_source_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SortMutualAutomata.check_source_spec

/-- info: 'RwLogVerified.IntegratedEntry.start_query_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.IntegratedEntry.start_query_spec

/-- info: 'RwLogVerified.SearchRegistry.attempt_seedless_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SearchRegistry.attempt_seedless_spec

/-- info: 'RwLogVerified.SearchRegistry.run_seedless_retains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SearchRegistry.run_seedless_retains

/-- info: 'RwLogVerified.SearchRegistry.advance_seedless_registry_declined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SearchRegistry.advance_seedless_registry_declined

/-- info: 'RwLogVerified.SeparatorPath.tick_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SeparatorPath.tick_spec

/-- info: 'RwLogVerified.SeparatorPath.project_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SeparatorPath.project_spec

/-- info: 'RwLogVerified.SeparatorPath.lookup_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SeparatorPath.lookup_stable

/-- info: 'RwLogVerified.SeparatorPath.distinct_separator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SeparatorPath.distinct_separator

/-- info: 'RwLogVerified.SeparatorPath.tick_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SeparatorPath.tick_progress

/-- info: 'RwLogVerified.CanonicalMap.check_limits_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalMap.check_limits_spec

/-- info: 'RwLogVerified.CanonicalSet.decode_rows_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalSet.decode_rows_spec

/-- info: 'RwLogVerified.CanonicalSet.contains_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalSet.contains_spec

/-- info: 'RwLogVerified.CanonicalSet.disjoint_rows_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalSet.disjoint_rows_spec

/-- info: 'RwLogVerified.CanonicalSet.disjoint_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalSet.disjoint_spec

/-- info: 'RwLogVerified.CanonicalFacing.paired_prepare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalFacing.paired_prepare

/-- info: 'RwLogVerified.CanonicalFacing.start_live_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalFacing.start_live_cap

/-- info: 'RwLogVerified.CanonicalFacing.start_scheduled_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalFacing.start_scheduled_cap

/-- info: 'RwLogVerified.CanonicalFacing.paired_live_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalFacing.paired_live_ready

/-- info: 'RwLogVerified.CanonicalFacing.observe_scheduled_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalFacing.observe_scheduled_source

/-- info: 'RwLogVerified.CanonicalFacing.observe_live_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalFacing.observe_live_source

/-- info: 'RwLogVerified.CanonicalFacing.paired_live_tick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalFacing.paired_live_tick

/-- info: 'RwLogVerified.CanonicalFacing.paired_live_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalFacing.paired_live_prefix

/-- info: 'RwLogVerified.SynthesisWitness.reserve_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisWitness.reserve_spec

/-- info: 'RwLogVerified.SynthesisWitness.emit_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisWitness.emit_spec

/-- info: 'RwLogVerified.SynthesisWitness.read_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisWitness.read_spec

/-- info: 'RwLogVerified.SynthesisWitness.prepare_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisWitness.prepare_spec

/-- info: 'RwLogVerified.SynthesisWitness.point_from_witness_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisWitness.point_from_witness_spec

/-- info: 'RwLogVerified.CanonicalSet.encode_rows_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalSet.encode_rows_spec

/-- info: 'RwLogVerified.CanonicalSet.merge_rows_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalSet.merge_rows_spec

/-- info: 'RwLogVerified.CanonicalSet.union_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalSet.union_spec

/-- info: 'RwLogVerified.CanonicalSet.intersection_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalSet.intersection_spec

/-- info: 'RwLogVerified.SeparatorSource.try_path_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SeparatorSource.try_path_spec

/-- info: 'RwLogVerified.SeparatorSource.reach_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SeparatorSource.reach_source

/-- info: 'RwLogVerified.SeparatorSource.decoded_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SeparatorSource.decoded_projection

/-- info: 'RwLogVerified.SeparatorSource.complete_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SeparatorSource.complete_spec

/-- info: 'RwLogVerified.IntegratedEntry.unfolding_try_separator_plan_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.IntegratedEntry.unfolding_try_separator_plan_spec

/-- info: 'RwLogVerified.IntegratedEntry.QueryStartAt.ground_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.IntegratedEntry.QueryStartAt.ground_exact

/-- info: 'RwLogVerified.IntegratedEntry.QueryStartAt.symbolic_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.IntegratedEntry.QueryStartAt.symbolic_exact

/-- info: 'RwLogVerified.SynthesisBatch.start_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisBatch.start_spec

/-- info: 'RwLogVerified.SynthesisBatch.advance_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisBatch.advance_spec

/-- info: 'RwLogVerified.SynthesisBatch.release_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisBatch.release_spec

/-- info: 'RwLogVerified.SynthesisBatch.Trace.coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisBatch.Trace.coverage

/-- info: 'RwLogVerified.SynthesisBatch.complete_coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisBatch.complete_coverage

/-- info: 'RwLogVerified.SynthesisBatch.accepted_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisBatch.accepted_source

/-- info: 'RwLogVerified.SynthesisBatch.refuted_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisBatch.refuted_source

/-- info: 'RwLogVerified.UnionFactor.factor_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.UnionFactor.factor_spec

/-- info: 'RwLogVerified.UnionFactor.factoring_shrinks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.UnionFactor.factoring_shrinks

/-- info: 'RwLogVerified.UnionFactor.eligible_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.UnionFactor.eligible_progress

/-- info: 'RwLogVerified.LiveFactored.start_factored_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.LiveFactored.start_factored_spec

/-- info: 'RwLogVerified.LiveFactored.start_factored_ready_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.LiveFactored.start_factored_ready_eq

/-- info: 'RwLogVerified.LiveFactored.audit_required' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.LiveFactored.audit_required

/-- info: 'RwLogVerified.SortRegularAutomata.check_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SortRegularAutomata.check_spec

/-- info: 'RwLogVerified.SortRegularAutomata.check_source_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SortRegularAutomata.check_source_spec

/-- info: 'RwLogVerified.SortRegularAutomata.check_regular_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SortRegularAutomata.check_regular_spec

/-- info: 'RwLogVerified.WordPairUnion.from_reports_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.WordPairUnion.from_reports_spec

/-- info: 'RwLogVerified.WordPairUnion.append_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.WordPairUnion.append_spec

/-- info: 'RwLogVerified.WordPairUnion.contains_disjunction_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.WordPairUnion.contains_disjunction_spec

/-- info: 'RwLogVerified.WordPairUnion.check_empty_disjunction_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.WordPairUnion.check_empty_disjunction_spec

/-- info: 'RwLogVerified.RegularFamily.from_words_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RegularFamily.from_words_spec

/-- info: 'RwLogVerified.RegularFamily.intersect_regular_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RegularFamily.intersect_regular_spec

/-- info: 'RwLogVerified.ProductiveDemand.start_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ProductiveDemand.start_spec

/-- info: 'RwLogVerified.ProductiveDemand.advance_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ProductiveDemand.advance_spec

/-- info: 'RwLogVerified.ProductiveDemand.published_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ProductiveDemand.published_spec

/-- info: 'RwLogVerified.ProductiveDemand.TableAt.source_report' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ProductiveDemand.TableAt.source_report

/-- info: 'RwLogVerified.ProductiveDemand.advance_sufficient_credit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ProductiveDemand.advance_sufficient_credit

/-- info: 'RwLogVerified.OutputDrain.service_full_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.OutputDrain.service_full_eq

/-- info: 'RwLogVerified.OutputDrain.drain_reopens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.OutputDrain.drain_reopens

/-- info: 'RwLogVerified.OutputDrain.interaction_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.OutputDrain.interaction_trace

/-- info: 'RwLogVerified.OutputDrain.audit_buffered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.OutputDrain.audit_buffered

/-- info: 'RwLogVerified.OutputDrain.required_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.OutputDrain.required_trace

/-- info: 'RwLogVerified.SeparatorSession.open_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SeparatorSession.open_spec

/-- info: 'RwLogVerified.SeparatorSession.SessionAt.reach_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SeparatorSession.SessionAt.reach_pair

/-- info: 'RwLogVerified.SeparatorSession.SessionAt.oriented_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SeparatorSession.SessionAt.oriented_pair

/-- info: 'RwLogVerified.SeparatorSession.project_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SeparatorSession.project_spec

/-- info: 'RwLogVerified.SeparatorSession.two_projections_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SeparatorSession.two_projections_spec

/-- info: 'RwLogVerified.SeparatorSession.pin_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SeparatorSession.pin_spec

/-- info: 'RwLogVerified.SeparatorSession.into_arena_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SeparatorSession.into_arena_spec

/-- info: 'RwLogVerified.SynthesisCheckpoint.start_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisCheckpoint.start_spec

/-- info: 'RwLogVerified.SynthesisCheckpoint.advance_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisCheckpoint.advance_spec

/-- info: 'RwLogVerified.SynthesisCheckpoint.drain_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisCheckpoint.drain_spec

/-- info: 'RwLogVerified.SynthesisCheckpoint.finish_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisCheckpoint.finish_spec

/-- info: 'RwLogVerified.SynthesisCheckpoint.IntervalAt.source_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisCheckpoint.IntervalAt.source_partition

/-- info: 'RwLogVerified.SynthesisCheckpoint.resumed_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisCheckpoint.resumed_partition

/-- info: 'RwLogVerified.SynthesisCheckpoint.ChunksAt.partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisCheckpoint.ChunksAt.partition

/-- info: 'RwLogVerified.SynthesisCheckpoint.accepted_checked_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisCheckpoint.accepted_checked_vector

/-- info: 'RwLogVerified.SynthesisRefine.seal_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisRefine.seal_spec

/-- info: 'RwLogVerified.SynthesisRefine.start_selected_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisRefine.start_selected_spec

/-- info: 'RwLogVerified.SynthesisRefine.begin_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisRefine.begin_spec

/-- info: 'RwLogVerified.SynthesisRefine.advance_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisRefine.advance_spec

/-- info: 'RwLogVerified.SynthesisRefine.earlier_signature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisRefine.earlier_signature

/-- info: 'RwLogVerified.SynthesisRefine.accepted_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisRefine.accepted_source

/-- info: 'RwLogVerified.SynthesisRefine.refuted_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SynthesisRefine.refuted_source

/-- info: 'RwLogVerified.WordPairUnionSource.try_report_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.WordPairUnionSource.try_report_spec

/-- info: 'RwLogVerified.WordPairUnionSource.den_leaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.WordPairUnionSource.den_leaves

/-- info: 'RwLogVerified.IntegratedEntry.start_query_checked_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.IntegratedEntry.start_query_checked_spec

/-- info: 'RwLogVerified.WordPairUnionEntry.start_query_with_word_pair_union_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.WordPairUnionEntry.start_query_with_word_pair_union_spec

/-- info: 'RwLogVerified.WordPairUnionEntry.StartAt.union_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.WordPairUnionEntry.StartAt.union_exact

/-- info: 'RwLogVerified.WordPairUnionEntry.StartAt.pending_cursor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.WordPairUnionEntry.StartAt.pending_cursor

/-- info: 'RwLogVerified.WordPairUnionEntry.contains_word_pair_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.WordPairUnionEntry.contains_word_pair_spec

/-- info: 'RwLogVerified.WordPairUnionEntry.is_empty_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.WordPairUnionEntry.is_empty_spec

/-- info: 'RwLogVerified.WordPairUnionEntry.into_parts_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.WordPairUnionEntry.into_parts_spec

/-- info: 'RwLogVerified.ContextIndex.compile_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ContextIndex.compile_spec

/-- info: 'RwLogVerified.ContextIndex.span_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ContextIndex.span_spec

/-- info: 'RwLogVerified.ContextIndex.split_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ContextIndex.split_spec

/-- info: 'RwLogVerified.ContextIndex.locate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ContextIndex.locate_spec

/-- info: 'RwLogVerified.ContextIndex.at_rank_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ContextIndex.at_rank_spec

/-- info: 'RwLogVerified.ContextIndex.root_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ContextIndex.root_spec

/-- info: 'RwLogVerified.ContextIndex.child_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ContextIndex.child_spec

/-- info: 'RwLogVerified.ContextIndex.split_denote' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ContextIndex.split_denote

/-- info: 'RwLogVerified.ContextIndex.ProbeAt.visit_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ContextIndex.ProbeAt.visit_bound

/-- info: 'RwLogVerified.ProductiveDemand.TableAt.charge_limit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ProductiveDemand.TableAt.charge_limit

/-- info: 'RwLogVerified.TreeCardinalityNative.check_cardinalities_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.TreeCardinalityNative.check_cardinalities_spec

/-- info: 'RwLogVerified.TreeCardinalityNative.classify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.TreeCardinalityNative.classify_spec

/-- info: 'RwLogVerified.SortWellFormedNative.pairs_wellformed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SortWellFormedNative.pairs_wellformed

/-- info: 'RwLogVerified.SortWellFormedNative.check_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SortWellFormedNative.check_spec

/-- info: 'RwLogVerified.SortWellFormedNative.start_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SortWellFormedNative.start_spec

/-- info: 'RwLogVerified.FailureStore.retained_proof_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FailureStore.retained_proof_bound

/-- info: 'RwLogVerified.FailureStore.probe_source_empty_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FailureStore.probe_source_empty_spec

/-- info: 'RwLogVerified.FailureStore.learn_at_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FailureStore.learn_at_spec

/-- info: 'RwLogVerified.FailureStore.weaken_at_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FailureStore.weaken_at_spec

/-- info: 'RwLogVerified.SeparatorSourceDemand.projected_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SeparatorSourceDemand.projected_eq

/-- info: 'RwLogVerified.SeparatorSourceDemand.project_source_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SeparatorSourceDemand.project_source_spec

/-- info: 'RwLogVerified.SeparatorSourceDemand.repeated_source_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SeparatorSourceDemand.repeated_source_spec

/-- info: 'RwLogVerified.ContextPrefix.plug_instance_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ContextPrefix.plug_instance_iff

/-- info: 'RwLogVerified.ContextPrefix.scan_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ContextPrefix.scan_spec

/-- info: 'RwLogVerified.ContextPrefix.match_prefix_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ContextPrefix.match_prefix_spec

/-- info: 'RwLogVerified.ProductiveSource.prepare_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ProductiveSource.prepare_spec

/-- info: 'RwLogVerified.ProductiveSource.scan_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ProductiveSource.scan_spec

/-- info: 'RwLogVerified.ProductiveSource.advance_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ProductiveSource.advance_spec

/-- info: 'RwLogVerified.ProductiveSource.WalkAt.reachable_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ProductiveSource.WalkAt.reachable_exact

/-- info: 'RwLogVerified.CanonicalMap.merge_rows_bounded_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalMap.merge_rows_bounded_spec

/-- info: 'RwLogVerified.CanonicalSet.decode_rows_bounded_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalSet.decode_rows_bounded_spec

/-- info: 'RwLogVerified.CanonicalSet.EditCheck.decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalSet.EditCheck.decoded

/-- info: 'RwLogVerified.CanonicalSet.edit_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalSet.edit_spec

/-- info: 'RwLogVerified.CanonicalSet.insert_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalSet.insert_spec

/-- info: 'RwLogVerified.CanonicalSet.delete_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalSet.delete_spec

/-- info: 'RwLogVerified.ContextPrefix.suffix_fresh' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ContextPrefix.suffix_fresh

/-- info: 'RwLogVerified.MacroTree.check_program_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.MacroTree.check_program_spec

/-- info: 'RwLogVerified.MacroTree.compute_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.MacroTree.compute_spec

/-- info: 'RwLogVerified.MacroTree.decide_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.MacroTree.decide_spec

/-- info: 'RwLogVerified.MacroTree.expression_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.MacroTree.expression_value

/-- info: 'RwLogVerified.MacroTree.rule_expression_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.MacroTree.rule_expression_value

/-- info: 'RwLogVerified.MacroTree.computed_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.MacroTree.computed_value

/-- info: 'RwLogVerified.MacroTree.decision_output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.MacroTree.decision_output

/-- info: 'RwLogVerified.MacroTree.decide_preimage_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.MacroTree.decide_preimage_spec

/-- info: 'RwLogVerified.MacroTree.decide_source_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.MacroTree.decide_source_spec

/-- info: 'RwLogVerified.TreeAutomataNative.reachable_states_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.TreeAutomataNative.reachable_states_spec

/-- info: 'RwLogVerified.SortReachable.discover_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SortReachable.discover_spec

/-- info: 'RwLogVerified.SortReachable.conjunction_nonempty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SortReachable.conjunction_nonempty_iff

/-- info: 'RwLogVerified.SourceFailures.start_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SourceFailures.start_spec

/-- info: 'RwLogVerified.SourceFailures.start_checked_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SourceFailures.start_checked_spec

/-- info: 'RwLogVerified.SourceFailures.into_search_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SourceFailures.into_search_spec

/-- info: 'RwLogVerified.SourceFailures.probe_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SourceFailures.probe_spec

/-- info: 'RwLogVerified.SourceFailures.learn_at_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SourceFailures.learn_at_spec

/-- info: 'RwLogVerified.SourceFailures.weaken_at_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SourceFailures.weaken_at_spec

/-- info: 'RwLogVerified.SourceFailures.probe_query_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SourceFailures.probe_query_spec

/-- info: 'RwLogVerified.SeparatorParameter.strip_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SeparatorParameter.strip_spec

/-- info: 'RwLogVerified.SeparatorParameter.open_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SeparatorParameter.open_refuses

/-- info: 'RwLogVerified.SeparatorParameter.open_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SeparatorParameter.open_spec

/-- info: 'RwLogVerified.SeparatorParameter.observe_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SeparatorParameter.observe_spec

/-- info: 'RwLogVerified.SeparatorParameter.observe_twice_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SeparatorParameter.observe_twice_spec

/-- info: 'RwLogVerified.SeparatorParameter.into_arena_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SeparatorParameter.into_arena_spec

/-- info: 'RwLogVerified.ProductiveOrigins.productive_origin_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ProductiveOrigins.productive_origin_spec

/-- info: 'RwLogVerified.ProductiveOrigins.rankedProducer_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ProductiveOrigins.rankedProducer_checks

/-- info: 'RwLogVerified.ProductiveOrigins.productive_origins_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ProductiveOrigins.productive_origins_spec

/-- info: 'RwLogVerified.ContextCompare.start_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ContextCompare.start_spec

/-- info: 'RwLogVerified.ContextCompare.start_prefix_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ContextCompare.start_prefix_spec

/-- info: 'RwLogVerified.ContextCompare.remaining_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ContextCompare.remaining_spec

/-- info: 'RwLogVerified.ContextCompare.release_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ContextCompare.release_spec

/-- info: 'RwLogVerified.ContextCompare.front_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ContextCompare.front_spec

/-- info: 'RwLogVerified.ContextCompare.shared_skip_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ContextCompare.shared_skip_spec

/-- info: 'RwLogVerified.ContextCompare.step_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ContextCompare.step_spec

/-- info: 'RwLogVerified.ContextCompare.advance_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ContextCompare.advance_spec

/-- info: 'RwLogVerified.ContextCompare.source_outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ContextCompare.source_outcome

/-- info: 'RwLogVerified.CanonicalMap.join_rows_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalMap.join_rows_spec

/-- info: 'RwLogVerified.CanonicalMap.join_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalMap.join_spec

/-- info: 'RwLogVerified.CanonicalMap.JoinCheck.decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalMap.JoinCheck.decoded

/-- info: 'RwLogVerified.ProductiveSource.prepare_bounded_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ProductiveSource.prepare_bounded_spec

/-- info: 'RwLogVerified.ProductiveSource.dense_readProgramAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ProductiveSource.dense_readProgramAt

/-- info: 'RwLogVerified.ProductiveEntry.admit_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ProductiveEntry.admit_spec

/-- info: 'RwLogVerified.ProductiveEntry.advance_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ProductiveEntry.advance_spec

/-- info: 'RwLogVerified.ProductiveEntry.start_query_with_productive_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ProductiveEntry.start_query_with_productive_spec

/-- info: 'RwLogVerified.ProductiveEntry.fallback_pending_pinned_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ProductiveEntry.fallback_pending_pinned_spec

/-- info: 'RwLogVerified.SeparatorParameter.Separated.denote' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SeparatorParameter.Separated.denote

/-- info: 'RwLogVerified.SeparatorParameter.provided_parameter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SeparatorParameter.provided_parameter

/-- info: 'RwLogVerified.ContextCompare.prefix_outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ContextCompare.prefix_outcome

/-- info: 'RwLogVerified.SearchMigration.duplicate_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SearchMigration.duplicate_union

/-- info: 'RwLogVerified.SearchMigration.KeptCursor.readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SearchMigration.KeptCursor.readout

/-- info: 'RwLogVerified.SearchMigration.new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SearchMigration.new_spec

/-- info: 'RwLogVerified.SearchMigration.migrate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SearchMigration.migrate_spec

/-- info: 'RwLogVerified.SearchMigration.take_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SearchMigration.take_spec

/-- info: 'RwLogVerified.SearchMigration.take_twice_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SearchMigration.take_twice_spec

/-- info: 'RwLogVerified.SearchMigration.service_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SearchMigration.service_spec

/-- info: 'RwLogVerified.SearchMigration.service_closing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SearchMigration.service_closing

/-- info: 'RwLogVerified.SearchMigration.inspect_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SearchMigration.inspect_spec

/-- info: 'RwLogVerified.SearchMigration.SwitchSource.roundBudget_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SearchMigration.SwitchSource.roundBudget_le

/-- info: 'RwLogVerified.SearchMigration.migrate_take_service_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SearchMigration.migrate_take_service_spec

/-- info: 'RwLogVerified.FailureWatch.build_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FailureWatch.build_spec

/-- info: 'RwLogVerified.FailureWatch.newlyEnabled_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FailureWatch.newlyEnabled_iff

/-- info: 'RwLogVerified.FailureWatch.narrow_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FailureWatch.narrow_spec

/-- info: 'RwLogVerified.FailureWatch.NarrowAt.examined_le_occurrences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FailureWatch.NarrowAt.examined_le_occurrences

/-- info: 'RwLogVerified.FailureWatch.narrow_source_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FailureWatch.narrow_source_spec

/-- info: 'RwLogVerified.SourceFailures.applicable_excludes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SourceFailures.applicable_excludes

/-- info: 'RwLogVerified.CanonicalCodec.route_eq_tagged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalCodec.route_eq_tagged

/-- info: 'RwLogVerified.CanonicalCodec.execute_dispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalCodec.execute_dispatch

/-- info: 'RwLogVerified.CanonicalCodec.execute_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalCodec.execute_spec

/-- info: 'RwLogVerified.CanonicalCodec.OutcomeAt.effects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalCodec.OutcomeAt.effects

/-- info: 'RwLogVerified.CanonicalCodec.execute_codec_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CanonicalCodec.execute_codec_spec

/-- info: 'RwLogVerified.ContextSource.inspect_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ContextSource.inspect_spec

/-- info: 'RwLogVerified.ContextSource.span_rule_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ContextSource.span_rule_spec

/-- info: 'RwLogVerified.ContextSource.read_rows_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ContextSource.read_rows_spec

/-- info: 'RwLogVerified.ContextSource.open_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ContextSource.open_spec

/-- info: 'RwLogVerified.ContextSource.advance_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ContextSource.advance_spec

/-- info: 'RwLogVerified.ContextSource.prepare_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ContextSource.prepare_spec

/-- info: 'RwLogVerified.ContextSource.run_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ContextSource.run_spec

/-- info: 'RwLogVerified.ContextSource.unfolding_observe_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ContextSource.unfolding_observe_spec

/-- info: 'RwLogVerified.ContextSource.observe_context_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ContextSource.observe_context_spec

/-- info: 'RwLogVerified.ContextSource.CursorRetained.pinned_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ContextSource.CursorRetained.pinned_spec

/-- info: 'RwLogVerified.CardinalityGenerate.sweep_row_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CardinalityGenerate.sweep_row_spec

/-- info: 'RwLogVerified.CardinalityGenerate.finish_row_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CardinalityGenerate.finish_row_spec

/-- info: 'RwLogVerified.CardinalityGenerate.synthesize_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CardinalityGenerate.synthesize_spec

/-- info: 'RwLogVerified.CardinalityGenerate.synthesize_classify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CardinalityGenerate.synthesize_classify_spec

/-- info: 'RwLogVerified.CardinalityGenerate.synthesize_classifies_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CardinalityGenerate.synthesize_classifies_source

/-- info: 'RwLogVerified.ConflictTrail.replay_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ConflictTrail.replay_spec

/-- info: 'RwLogVerified.FailureConflict.analyze_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FailureConflict.analyze_spec

/-- info: 'RwLogVerified.FailureConflict.analyze_source_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FailureConflict.analyze_source_spec

/-- info: 'RwLogVerified.GuardedClosure.start_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GuardedClosure.start_spec

/-- info: 'RwLogVerified.GuardedClosure.advance_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GuardedClosure.advance_spec

/-- info: 'RwLogVerified.GuardedClosure.advance_enough' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GuardedClosure.advance_enough

/-- info: 'RwLogVerified.GuardedSource.table_source_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GuardedSource.table_source_exact

/-- info: 'RwLogVerified.GuardedSource.prepare_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GuardedSource.prepare_spec

/-- info: 'RwLogVerified.GuardedSource.advance_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GuardedSource.advance_spec

/-- info: 'RwLogVerified.FunctionalSource.fuse_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FunctionalSource.fuse_exact

/-- info: 'RwLogVerified.FunctionalSource.erase_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FunctionalSource.erase_exact

/-- info: 'RwLogVerified.FunctionalSource.outside_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FunctionalSource.outside_refuted

/-- info: 'RwLogVerified.FunctionalSource.fuse_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FunctionalSource.fuse_spec

/-- info: 'RwLogVerified.FunctionalSource.erase_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FunctionalSource.erase_spec

/-- info: 'RwLogVerified.FunctionalSource.rewrite_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FunctionalSource.rewrite_spec

/-- info: 'RwLogVerified.GuardedClosure.cell_unsettled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GuardedClosure.cell_unsettled

/-- info: 'RwLogVerified.TreePair.owned_view_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.TreePair.owned_view_spec

/-- info: 'RwLogVerified.TreePair.empty_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.TreePair.empty_spec

/-- info: 'RwLogVerified.TreePair.clause_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.TreePair.clause_spec

/-- info: 'RwLogVerified.TreePair.union_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.TreePair.union_spec

/-- info: 'RwLogVerified.TreePair.intersection_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.TreePair.intersection_spec

/-- info: 'RwLogVerified.TreePair.contains_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.TreePair.contains_spec

/-- info: 'RwLogVerified.TreePairEmpty.is_empty_on_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.TreePairEmpty.is_empty_on_spec

/-- info: 'RwLogVerified.SortSynthesis.classify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SortSynthesis.classify_spec

/-- info: 'RwLogVerified.SortSynthesis.classify_program_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SortSynthesis.classify_program_spec

/-- info: 'RwLogVerified.SortSynthesis.single_exclusion_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SortSynthesis.single_exclusion_spec

/-- info: 'RwLogVerified.SortSynthesis.classify_single_exclusion_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SortSynthesis.classify_single_exclusion_spec

/-- info: 'RwLogVerified.SortExplicitCompile.classify_mutual_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SortExplicitCompile.classify_mutual_spec

/-- info: 'RwLogVerified.SortExplicitCompile.classify_mutual_program_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SortExplicitCompile.classify_mutual_program_spec

/-- info: 'RwLogVerified.RankedContext.check_ground_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RankedContext.check_ground_spec

/-- info: 'RwLogVerified.RankedContext.lower_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RankedContext.lower_spec

/-- info: 'RwLogVerified.RankedContext.compile_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RankedContext.compile_spec

/-- info: 'RwLogVerified.RankedContext.instantiate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RankedContext.instantiate_spec

/-- info: 'RwLogVerified.RankedContext.read_ground_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RankedContext.read_ground_spec

/-- info: 'RwLogVerified.RankedContext.read_frame_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RankedContext.read_frame_spec

/-- info: 'RwLogVerified.RankedContext.read_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RankedContext.read_spec

/-- info: 'RwLogVerified.FailureService.install_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FailureService.install_spec

/-- info: 'RwLogVerified.FailureService.resume_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FailureService.resume_spec

/-- info: 'RwLogVerified.FailureService.Trace.complete_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FailureService.Trace.complete_exact

/-- info: 'RwLogVerified.FailureService.completed_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FailureService.completed_full

/-- info: 'RwLogVerified.GeneratedSortStart.single_name_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GeneratedSortStart.single_name_wellFormed

/-- info: 'RwLogVerified.GeneratedSortStart.start_single_exclusion_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GeneratedSortStart.start_single_exclusion_spec

/-- info: 'RwLogVerified.GeneratedSortStart.ready_iff_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GeneratedSortStart.ready_iff_wellFormed

/-- info: 'RwLogVerified.GeneratedSortStart.supplied_operation_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GeneratedSortStart.supplied_operation_spec

/-- info: 'RwLogVerified.GeneratedSortStart.ready_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GeneratedSortStart.ready_parity

/-- info: 'RwLogVerified.SparseGuarded.process_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SparseGuarded.process_spec

/-- info: 'RwLogVerified.SparseGuarded.start_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SparseGuarded.start_spec

/-- info: 'RwLogVerified.SparseGuarded.advance_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SparseGuarded.advance_spec

/-- info: 'RwLogVerified.SparseGuarded.advance_enough' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SparseGuarded.advance_enough

/-- info: 'RwLogVerified.SparseGuarded.advance_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SparseGuarded.advance_disjoint

/-- info: 'RwLogVerified.SparseGuarded.source_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SparseGuarded.source_exact

/-- info: 'RwLogVerified.SparseGuarded.advance_source_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SparseGuarded.advance_source_spec

/-- info: 'RwLogVerified.SparseGuarded.published_source_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SparseGuarded.published_source_spec

/-- info: 'RwLogVerified.Polyvariant.appendDecls.conservative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Polyvariant.appendDecls.conservative

/-- info: 'RwLogVerified.Polyvariant.pinned_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Polyvariant.pinned_exact

/-- info: 'RwLogVerified.Polyvariant.specialization_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Polyvariant.specialization_exact

/-- info: 'RwLogVerified.Polyvariant.compile_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Polyvariant.compile_spec

/-- info: 'RwLogVerified.SparseGuarded.IndexAt.lookup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SparseGuarded.IndexAt.lookup

/-- info: 'RwLogVerified.SparseGuarded.ProgressAt.complete_charges' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SparseGuarded.ProgressAt.complete_charges

/-- info: 'RwLogVerified.Runtime.Term.resolve_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Term.resolve_spec

/-- info: 'RwLogVerified.Runtime.Term.resume_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Term.resume_spec

/-- info: 'RwLogVerified.Runtime.Term.Model.insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Term.Model.insert

/-- info: 'RwLogAnswers.MergeTrace.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.MergeTrace.exact

/-- info: 'RwLogAnswers.join_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogAnswers.join_exact

/-- info: 'RwLogVerified.GraphLowering.SpanAt.source_encoded' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GraphLowering.SpanAt.source_encoded

/-- info: 'RwLogVerified.GraphLowering.emit_span_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GraphLowering.emit_span_spec

/-- info: 'RwLogVerified.RuntimeAgenda.dispatch_ticket_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeAgenda.dispatch_ticket_spec

/-- info: 'RwLogVerified.RuntimeAgenda.classify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RuntimeAgenda.classify_spec

/-- info: 'RwLogVerified.Runtime.Guard.classify_refuted_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Guard.classify_refuted_spec

/-- info: 'RwLogVerified.Runtime.Guard.ground_sort_reads_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Guard.ground_sort_reads_spec
