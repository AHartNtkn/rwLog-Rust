import RwLog
import RwLog.Optimized.Acceptance
import RwLog.Runtime.ScopedEngineCorrect

/-!
The build checks that the main semantic theorems use only Lean's standard axioms.
-/

/-- info: 'RwLog.sem_eq_derivable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.sem_eq_derivable

/-- info: 'RwLog.Naive.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Naive.sound

/-- info: 'RwLog.Naive.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Naive.complete

/-- info: 'RwLog.Naive.honest_exhaustion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Naive.honest_exhaustion

/-- info: 'RwLog.Epoch1.pairs_eq_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Epoch1.pairs_eq_reference

/-- info: 'RwLog.Optimized.compile_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.compile_pairs

/-- info: 'RwLog.Optimized.iUnion_levelPairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.iUnion_levelPairs

/-- info: 'RwLog.Optimized.Graph.holds_of_projectSlots_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.Graph.holds_of_projectSlots_eq

/-- info: 'RwLog.Optimized.FiniteFactors.booleanProduct_restrict_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.FiniteFactors.booleanProduct_restrict_all

/-- info: 'RwLog.Optimized.Closure.pairs_eq_saturate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.Closure.pairs_eq_saturate

/-- info: 'RwLog.Optimized.SortDecision.holds_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.SortDecision.holds_iff

/-- info: 'RwLog.Optimized.Validation.check_accepts_of_wellFormed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.Validation.check_accepts_of_wellFormed

/-- info: 'RwLog.Optimized.EpochTrace.trace_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.EpochTrace.trace_map

/-- info: 'RwLog.Optimized.EpochTrace.terminates_iff_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.EpochTrace.terminates_iff_reference

/-- info: 'RwLog.Optimized.EpochTrace.coversDerivable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.EpochTrace.coversDerivable

/-- info: 'RwLog.Optimized.EpochTrace.final_pairs_eq_emitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.EpochTrace.final_pairs_eq_emitted

/-- info: 'RwLog.Epoch1.Reference.derivation_coverage_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Epoch1.Reference.derivation_coverage_fixed

/--
info: 'RwLog.Optimized.WordAutomata.compileBinaryIntersectionEmpty_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms RwLog.Optimized.WordAutomata.compileBinaryIntersectionEmpty_spec

/-- info: 'RwLog.Optimized.AnswerFamily.meetChecked_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.AnswerFamily.meetChecked_exact

/-- info: 'RwLog.Optimized.Dependency.checkReuse_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.Dependency.checkReuse_sound

/--
info: 'RwLog.Optimized.GradeFrontier.Frontier.advanceWith_successful' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms RwLog.Optimized.GradeFrontier.Frontier.advanceWith_successful

/-- info: 'RwLog.Optimized.Portfolio.selectionWork_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.Portfolio.selectionWork_le

/-- info: 'RwLog.Optimized.Portfolio.runPrivate_eq_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.Portfolio.runPrivate_eq_steps

/-- info: 'RwLog.Optimized.Functional.compileProgramQuery_lowered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.Functional.compileProgramQuery_lowered

/-- info: 'RwLog.Optimized.ParallelClosure.complete_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.ParallelClosure.complete_exact

/-- info: 'RwLog.Optimized.ParallelClosure.complete_of_run_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.ParallelClosure.complete_of_run_budget

/-- info: 'RwLog.Optimized.ExceptionInclusion.decideOutside_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.ExceptionInclusion.decideOutside_correct

/-- info: 'RwLog.Optimized.ExceptionInclusion.exceptionFrames_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.ExceptionInclusion.exceptionFrames_le

/-- info: 'RwLog.Optimized.FiniteSolver.solve_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.FiniteSolver.solve_none_iff

/-- info: 'RwLog.Optimized.FailureReplay.checkReuse_source_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.FailureReplay.checkReuse_source_empty

/-- info: 'RwLog.Optimized.GradeBuckets.start_read_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.GradeBuckets.start_read_spec

/-- info: 'RwLog.Optimized.GradeBuckets.run_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.GradeBuckets.run_preserves

/--
info: 'RwLog.Optimized.ProducerStreams.resumed_after_reclaim_coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms RwLog.Optimized.ProducerStreams.resumed_after_reclaim_coverage

/-- info: 'RwLog.Optimized.ProducerStreams.unrelated_prefix_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.ProducerStreams.unrelated_prefix_work

/-- info: 'RwLog.Optimized.Synthesis.State.sourceRevision_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.Synthesis.State.sourceRevision_exact

/-- info: 'RwLog.Optimized.CanonicalDemand.compileFacing_same_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.CanonicalDemand.compileFacing_same_graph

/-- info: 'RwLog.Optimized.CanonicalDemand.compileFacing_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.CanonicalDemand.compileFacing_exact

/-- info: 'RwLog.Optimized.RootShape.rejectQuery_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.RootShape.rejectQuery_sound

/-- info: 'RwLog.Optimized.RootShape.final_eq_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.RootShape.final_eq_pairs

/-- info: 'RwLog.Optimized.RootShape.preserves_reference_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.RootShape.preserves_reference_completion

/-- info: 'RwLog.Optimized.RootShape.allEmittedPairs_eq_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.RootShape.allEmittedPairs_eq_reference

/-- info: 'RwLog.Optimized.IndexedJoins.compileGround_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.IndexedJoins.compileGround_source

/-- info: 'RwLog.Optimized.IndexedJoins.triangle_sparse_closing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.IndexedJoins.triangle_sparse_closing

/-- info: 'RwLog.Optimized.IndexedJoins.projectSplit_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.IndexedJoins.projectSplit_source

/-- info: 'RwLog.Optimized.IndexedJoins.runFrom_reuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.IndexedJoins.runFrom_reuses

/-- info: 'RwLog.Optimized.RequiredSchedule.run_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.RequiredSchedule.run_eq

/-- info: 'RwLog.Optimized.RequiredSchedule.pinned_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.RequiredSchedule.pinned_completion

/-- info: 'RwLog.Optimized.RequiredSchedule.pinned_final_report' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.RequiredSchedule.pinned_final_report

/-- info: 'RwLog.Optimized.RequiredSchedule.work_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.RequiredSchedule.work_bound

/-- info: 'RwLog.Optimized.WordGrammar.compileIntersectionEmpty_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.WordGrammar.compileIntersectionEmpty_spec

/--
info: 'RwLog.Optimized.WordGrammar.compileIntersectionEmpty_productLimit_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms RwLog.Optimized.WordGrammar.compileIntersectionEmpty_productLimit_iff

/-- info: 'RwLog.Optimized.FiniteSource.compile_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.FiniteSource.compile_correct

/-- info: 'RwLog.Optimized.FiniteSource.encoding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.FiniteSource.encoding

/-- info: 'RwLog.Optimized.FiniteSource.decideSource_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.FiniteSource.decideSource_spec

/-- info: 'RwLog.Optimized.FiniteJoinPlan.tryJoin_report' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.FiniteJoinPlan.tryJoin_report

/-- info: 'RwLog.Optimized.FiniteJoinPlan.recognize_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.FiniteJoinPlan.recognize_sound

/-- info: 'RwLog.Optimized.WordAnswer.compile_generator_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.WordAnswer.compile_generator_exact

/-- info: 'RwLog.Optimized.WordAnswer.compile_diagonal_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.WordAnswer.compile_diagonal_exact

/-- info: 'RwLog.Optimized.WordAnswer.Report.project_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.WordAnswer.Report.project_exact

/-- info: 'RwLog.Optimized.SortEvidence.wellFormed_of_recognizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.SortEvidence.wellFormed_of_recognizes

/-- info: 'RwLog.Optimized.SortEvidence.validate_valid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.SortEvidence.validate_valid_iff

/-- info: 'RwLog.Optimized.Recurrence.recognize_semAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.Recurrence.recognize_semAt

/-- info: 'RwLog.Optimized.Recurrence.tryMembership_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.Recurrence.tryMembership_exact

/-- info: 'RwLog.Optimized.Recurrence.Summary.meet_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.Recurrence.Summary.meet_pairs

/-- info: 'RwLog.Optimized.ContextGrammar.lower_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.ContextGrammar.lower_spec

/-- info: 'RwLog.Optimized.ContextGrammar.lower_powerRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.ContextGrammar.lower_powerRows

/-- info: 'RwLog.Optimized.RevisionClosure.maintain_eq_saturate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.RevisionClosure.maintain_eq_saturate

/-- info: 'RwLog.Optimized.RevisionClosure.maintain_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.RevisionClosure.maintain_work

/-- info: 'RwLog.Optimized.FiniteProductPlan.compile_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.FiniteProductPlan.compile_correct

/-- info: 'RwLog.Optimized.FiniteProductPlan.fully_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.FiniteProductPlan.fully_pinned

/--
info: 'RwLog.Optimized.FiniteProductPlan.incremental_source_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms RwLog.Optimized.FiniteProductPlan.incremental_source_restrict

/-- info: 'RwLog.Optimized.CompetingSchedule.published_union' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.CompetingSchedule.published_union

/-- info: 'RwLog.Optimized.CompetingSchedule.pinned_exact_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.CompetingSchedule.pinned_exact_completion

/-- info: 'RwLog.Optimized.CompetingSchedule.guided_work_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.CompetingSchedule.guided_work_bound

/-- info: 'RwLog.Optimized.SnapshotJoin.service_completes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.SnapshotJoin.service_completes

/-- info: 'RwLog.Optimized.SnapshotJoin.composition_answers_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.SnapshotJoin.composition_answers_exact

/-- info: 'RwLog.Optimized.SnapshotJoin.Retains.run_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.SnapshotJoin.Retains.run_eq

/-- info: 'RwLog.Optimized.WordTransducer.Machine.empty_preimage_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.WordTransducer.Machine.empty_preimage_iff

/-- info: 'RwLog.Optimized.WordTransducer.compilePreimage_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.WordTransducer.compilePreimage_exact

/-- info: 'RwLog.Optimized.FiniteSource.bitDeclaration_not_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.FiniteSource.bitDeclaration_not_wellFormed

/-- info: 'RwLog.Optimized.FiniteSource.compileTupleTests_correct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.FiniteSource.compileTupleTests_correct

/-- info: 'RwLog.Optimized.BooleanUnionPlan.compile_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.BooleanUnionPlan.compile_correct

/-- info: 'RwLog.Optimized.BooleanUnionPlan.compile_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.BooleanUnionPlan.compile_wellFormed

/-- info: 'RwLog.Optimized.BooleanUnionPlan.compile_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.BooleanUnionPlan.compile_witness

/-- info: 'RwLog.Optimized.BooleanUnionSolver.compile_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.BooleanUnionSolver.compile_correct

/-- info: 'RwLog.Optimized.BooleanUnionSolver.solve_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.BooleanUnionSolver.solve_none_iff

/-- info: 'RwLog.Optimized.BooleanUnionSolver.decideSource_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.BooleanUnionSolver.decideSource_spec

/-- info: 'RwLog.Optimized.ParameterProjection.occurs_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.ParameterProjection.occurs_iff

/-- info: 'RwLog.Optimized.ParameterProjection.project_exact_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.ParameterProjection.project_exact_at

/-- info: 'RwLog.Optimized.ParameterProjection.cacheHitCertified_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.ParameterProjection.cacheHitCertified_exact

/-- info: 'RwLog.Optimized.SortShapeInclusion.includes_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.SortShapeInclusion.includes_exact

/-- info: 'RwLog.Optimized.SortShapeInclusion.cardinality_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.SortShapeInclusion.cardinality_exact

/-- info: 'RwLog.Optimized.SortShapeInclusion.tryExcept_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.SortShapeInclusion.tryExcept_exact

/-- info: 'RwLog.Optimized.GoalClasses.merge_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.GoalClasses.merge_exact

/-- info: 'RwLog.Optimized.GoalClasses.MergeExact.resume_commutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.GoalClasses.MergeExact.resume_commutes

/-- info: 'RwLog.Optimized.GoalClasses.Producer.publication_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.GoalClasses.Producer.publication_sound

/-- info: 'RwLog.Optimized.RankedAnswers.prefix_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.RankedAnswers.prefix_order

/-- info: 'RwLog.Optimized.RankedAnswers.reportPrefix_denotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.RankedAnswers.reportPrefix_denotation

/-- info: 'RwLog.Optimized.RankedAnswers.word_membershipChecks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.RankedAnswers.word_membershipChecks

/-- info: 'RwLog.Optimized.CanonicalMaps.SourceMap.union_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.CanonicalMaps.SourceMap.union_exact

/-- info: 'RwLog.Optimized.CanonicalMaps.SourceSet.disjoint_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.CanonicalMaps.SourceSet.disjoint_exact

/-- info: 'RwLog.Optimized.IndependentClosure.independent_updates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.IndependentClosure.independent_updates

/-- info: 'RwLog.Optimized.IndependentClosure.accepts_compile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.IndependentClosure.accepts_compile

/-- info: 'RwLog.Optimized.IndependentClosure.boolean_endpoint_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.IndependentClosure.boolean_endpoint_count

/-- info: 'RwLog.Optimized.IndependentClosure.boolean_storedStates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.IndependentClosure.boolean_storedStates

/-- info: 'RwLog.Optimized.SubtermAvoidance.Machine.accepts_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.SubtermAvoidance.Machine.accepts_exact

/-- info: 'RwLog.Optimized.SubtermAvoidance.Machine.pattern_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.SubtermAvoidance.Machine.pattern_exact

/-- info: 'RwLog.Optimized.SubtermAvoidance.Machine.wake_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.SubtermAvoidance.Machine.wake_exact

/-- info: 'RwLog.Optimized.SubtermAvoidance.Machine.states_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.SubtermAvoidance.Machine.states_card

/-- info: 'RwLog.Optimized.GroundCanonicalMaps.compareGround_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.GroundCanonicalMaps.compareGround_eq

/-- info: 'RwLog.Optimized.GroundCanonicalMaps.compareGround_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.GroundCanonicalMaps.compareGround_lt

/-- info: 'RwLog.Optimized.GroundCanonicalMaps.structuralLT_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.GroundCanonicalMaps.structuralLT_trans

/-- info: 'RwLog.Optimized.GroundCanonicalMaps.SourceMap.union_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.GroundCanonicalMaps.SourceMap.union_exact

/--
info: 'RwLog.Optimized.GroundCanonicalMaps.SourceSet.disjoint_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms RwLog.Optimized.GroundCanonicalMaps.SourceSet.disjoint_exact

/-- info: 'RwLog.Optimized.DeltaJoin.owners_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.DeltaJoin.owners_exact

/-- info: 'RwLog.Optimized.DeltaJoin.owners_disjoint_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.DeltaJoin.owners_disjoint_history

/-- info: 'RwLog.Optimized.DeltaJoin.evaluate_attempts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.DeltaJoin.evaluate_attempts

/-- info: 'RwLog.Optimized.DeltaJoin.attempts_le_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.DeltaJoin.attempts_le_uniform

/-- info: 'RwLog.Optimized.DeltaJoin.prefixProbes_le_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.DeltaJoin.prefixProbes_le_uniform

/-- info: 'RwLog.Optimized.ContextMatch.matched_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := normalized) in #print axioms RwLog.Optimized.ContextMatch.matched_iff

/-- info: 'RwLog.Optimized.ContextMatch.no_match' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := normalized) in #print axioms RwLog.Optimized.ContextMatch.no_match

/-- info: 'RwLog.Optimized.DemandScc.component_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := normalized) in #print axioms RwLog.Optimized.DemandScc.component_exact

/-- info: 'RwLog.Optimized.DemandScc.productive_unfold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := normalized) in #print axioms RwLog.Optimized.DemandScc.productive_unfold

/-- info: 'RwLog.Optimized.DemandScc.Compiled.tryEmpty_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := normalized) in #print axioms RwLog.Optimized.DemandScc.Compiled.tryEmpty_sound

/-- info: 'RwLog.Optimized.WordRows.composeRows_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := normalized) in #print axioms RwLog.Optimized.WordRows.composeRows_exact

/-- info: 'RwLog.Optimized.WordRows.composeRows_recordCount' depends on axioms: [propext] -/
#guard_msgs (whitespace := normalized) in #print axioms RwLog.Optimized.WordRows.composeRows_recordCount

/-- info: 'RwLog.Optimized.WordRows.Joined.rightEndpoints_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := normalized) in #print axioms RwLog.Optimized.WordRows.Joined.rightEndpoints_exact

/-- info: 'RwLog.Optimized.WordRows.Joined.isEmpty_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := normalized) in #print axioms RwLog.Optimized.WordRows.Joined.isEmpty_exact

/-- info: 'RwLog.Optimized.WordPair.compile_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := normalized) in #print axioms RwLog.Optimized.WordPair.compile_exact

/-- info: 'RwLog.Optimized.WordPair.Report.check_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := normalized) in #print axioms RwLog.Optimized.WordPair.Report.check_empty

/-- info: 'RwLog.Optimized.WordPair.Report.atRank_fair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := normalized) in #print axioms RwLog.Optimized.WordPair.Report.atRank_fair

/-- info: 'RwLog.Optimized.WordPair.Report.projectRight_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := normalized) in #print axioms RwLog.Optimized.WordPair.Report.projectRight_exact

/-- info: 'RwLog.Optimized.SortShapeOutside.includesOutside_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.SortShapeOutside.includesOutside_exact

/-- info: 'RwLog.Optimized.SortShapeOutside.agrees_tryExcept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.SortShapeOutside.agrees_tryExcept

/-- info: 'RwLog.Optimized.DemandSccSource.tryEmpty_component_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.DemandSccSource.tryEmpty_component_exact

/-- info: 'RwLog.Optimized.DemandSccSource.tryEmptyName_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.DemandSccSource.tryEmptyName_exact

/-- info: 'RwLog.Optimized.RecurrenceBounds.compile_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.RecurrenceBounds.compile_exact

/-- info: 'RwLog.Optimized.RecurrenceBounds.Report.containsPair_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.RecurrenceBounds.Report.containsPair_exact

/-- info: 'RwLog.Optimized.RecurrenceBounds.Report.witness_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.RecurrenceBounds.Report.witness_exact

/-- info: 'RwLog.Optimized.MirroredSchedule.trace_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MirroredSchedule.trace_eq

/-- info: 'RwLog.Optimized.MirroredSchedule.work_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MirroredSchedule.work_eq

/-- info: 'RwLog.Optimized.MirroredSchedule.peak_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MirroredSchedule.peak_eq

/-- info: 'RwLog.Optimized.MirroredSchedule.publicTrace_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MirroredSchedule.publicTrace_mirror

/-- info: 'RwLog.Optimized.MirroredSchedule.exact_oriented_report' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MirroredSchedule.exact_oriented_report

/-- info: 'RwLog.Optimized.SynthesisIndex.index_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.SynthesisIndex.index_exact

/-- info: 'RwLog.Optimized.SynthesisIndex.stateIndex_source_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.SynthesisIndex.stateIndex_source_exact

/-- info: 'RwLog.Optimized.SynthesisIndex.advance_done' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.SynthesisIndex.advance_done

/-- info: 'RwLog.Optimized.DemandAlias.Path.cycle_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.DemandAlias.Path.cycle_empty

/-- info: 'RwLog.Optimized.DemandAlias.Path.zero_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.DemandAlias.Path.zero_empty

/-- info: 'RwLog.Optimized.SingleGuard.empty_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.SingleGuard.empty_exact

/-- info: 'RwLog.Optimized.PrefixJoin.level_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.PrefixJoin.level_exact

/-- info: 'RwLog.Optimized.PrefixJoin.level_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.PrefixJoin.level_nodup

/-- info: 'RwLog.Optimized.PrefixJoin.replay_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.PrefixJoin.replay_exact

/-- info: 'RwLog.Optimized.PrefixJoin.finish_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.PrefixJoin.finish_exact

/-- info: 'RwLog.Optimized.PrefixJoin.prefixCount_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.PrefixJoin.prefixCount_bound

/-- info: 'RwLog.Optimized.TreeAutomata.Automaton.mem_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.TreeAutomata.Automaton.mem_reachable

/-- info: 'RwLog.Optimized.TreeAutomata.Automaton.isEmpty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.TreeAutomata.Automaton.isEmpty_iff

/-- info: 'RwLog.Optimized.TreeAutomata.Automaton.includedIn_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.TreeAutomata.Automaton.includedIn_iff

/-- info: 'RwLog.Optimized.TreeAutomata.Automaton.saturation_applicationAttempts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.TreeAutomata.Automaton.saturation_applicationAttempts

/-- info: 'RwLog.Optimized.TreeAutomata.Automaton.inverse_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.TreeAutomata.Automaton.inverse_accepts

/-- info: 'RwLog.Optimized.TreeAutomata.DenseRows.check_accepts_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.TreeAutomata.DenseRows.check_accepts_iff

/-- info: 'RwLog.Optimized.TreeAutomata.Examples.parity_intersection_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.TreeAutomata.Examples.parity_intersection_empty

/-- info: 'RwLog.Optimized.TreeAutomata.Examples.parity_pair_attempts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.TreeAutomata.Examples.parity_pair_attempts

/-- info: 'RwLog.Optimized.ClosureLinearization.linear_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.ClosureLinearization.linear_meaning

/-- info: 'RwLog.Optimized.ClosureLinearization.meaning_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.ClosureLinearization.meaning_eq

/-- info: 'RwLog.Optimized.ClosureLinearization.replace_with_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.ClosureLinearization.replace_with_linear

/-- info: 'RwLog.Optimized.EquivalencePartition.same_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.EquivalencePartition.same_exact

/-- info: 'RwLog.Optimized.EquivalencePartition.representative_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.EquivalencePartition.representative_minimum

/-- info: 'RwLog.Optimized.EquivalencePartition.member_projection_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.EquivalencePartition.member_projection_exact

/-- info: 'RwLog.Optimized.EquivalencePartition.compile_work' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.EquivalencePartition.compile_work

/-- info: 'RwLog.Optimized.EquivalencePartition.members_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.EquivalencePartition.members_nodup

/-- info: 'RwLog.Optimized.ClosureLinearization.replace_with_linear_wellFormed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.ClosureLinearization.replace_with_linear_wellFormed

/-- info: 'RwLog.Optimized.SortAutomata.accepts_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.SortAutomata.accepts_exact

/-- info: 'RwLog.Optimized.SortAutomata.tryCompile_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.SortAutomata.tryCompile_spec

/-- info: 'RwLog.Optimized.SortAutomata.tryEmpty_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.SortAutomata.tryEmpty_spec

/-- info: 'RwLog.Optimized.SortAutomata.Examples.unseeded_cycle_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.SortAutomata.Examples.unseeded_cycle_empty

/-- info: 'RwLog.Optimized.SortAutomata.checkDense_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.SortAutomata.checkDense_exact

/-- info: 'RwLog.Optimized.SortAutomata.checkDense_empty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.SortAutomata.checkDense_empty_iff

/-- info: 'RwLog.Optimized.SortAutomata.tryWellFormed_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.SortAutomata.tryWellFormed_spec

/-- info: 'RwLog.Optimized.SortAutomata.tryWellFormed_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.SortAutomata.tryWellFormed_accepts

/-- info: 'RwLog.Optimized.TreeAutomata.Cardinality.isInfinite_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.TreeAutomata.Cardinality.isInfinite_iff

/-- info: 'RwLog.Optimized.TreeAutomata.Cardinality.hasTwo_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.TreeAutomata.Cardinality.hasTwo_iff

/-- info: 'RwLog.Optimized.TreeAutomata.Cardinality.admissible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.TreeAutomata.Cardinality.admissible_iff

/-- info: 'RwLog.Optimized.NonlinearClosure.source_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.NonlinearClosure.source_exact

/-- info: 'RwLog.Optimized.NonlinearClosure.candidates_disjoint_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.NonlinearClosure.candidates_disjoint_later

/-- info: 'RwLog.Optimized.NonlinearClosure.RunAt.attempts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.NonlinearClosure.RunAt.attempts

/-- info: 'RwLog.Optimized.NonlinearClosure.RunAt.resume_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.NonlinearClosure.RunAt.resume_sound

/-- info: 'RwLog.Optimized.NonlinearClosure.tryRun_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.NonlinearClosure.tryRun_spec

/-- info: 'RwLog.Optimized.NonlinearClosure.tryRun_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.NonlinearClosure.tryRun_complete

/-- info: 'RwLog.Optimized.NonlinearClosure.recognize_exact' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.NonlinearClosure.recognize_exact

/-- info: 'RwLog.Optimized.RegularSorts.allowed_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.RegularSorts.allowed_exact

/-- info: 'RwLog.Optimized.RegularSorts.accepts_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.RegularSorts.accepts_exact

/-- info: 'RwLog.Optimized.RegularSorts.tryCompile_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.RegularSorts.tryCompile_spec

/-- info: 'RwLog.Optimized.RegularSorts.tryWellFormed_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.RegularSorts.tryWellFormed_spec

/-- info: 'RwLog.Optimized.RegularSorts.tryWellFormed_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.RegularSorts.tryWellFormed_accepts

/-- info: 'RwLog.Optimized.DemandSccSource.closedNames_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.DemandSccSource.closedNames_exact

/-- info: 'RwLog.Optimized.DemandUnion.capture_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.DemandUnion.capture_checked

/-- info: 'RwLog.Optimized.DemandUnion.GraphAt.source_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.DemandUnion.GraphAt.source_exact

/-- info: 'RwLog.Optimized.DemandUnion.StartedAt.work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.DemandUnion.StartedAt.work

/-- info: 'RwLog.Optimized.DemandUnion.tryRun_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.DemandUnion.tryRun_spec

/-- info: 'RwLog.Optimized.DemandUnion.StartedAt.complete_report' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.DemandUnion.StartedAt.complete_report

/-- info: 'RwLog.Optimized.DemandUnion.StartedAt.complete_at_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.DemandUnion.StartedAt.complete_at_capacity

/-- info: 'RwLog.Optimized.DemandUnion.StartedAt.resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.DemandUnion.StartedAt.resume

/-- info: 'RwLog.Optimized.MacroTree.Tree.encode_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.Tree.encode_injective

/-- info: 'RwLog.Optimized.MacroTree.Machine.restricted_preimage_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.Machine.restricted_preimage_accepts

/-- info: 'RwLog.Optimized.MacroTree.BottomUp.mem_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.BottomUp.mem_reachable

/-- info: 'RwLog.Optimized.MacroTree.Machine.tryRestrictedEmpty_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.Machine.tryRestrictedEmpty_spec

/-- info: 'RwLog.Optimized.MacroTree.SourceAt.tryRestrictedEmpty_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.SourceAt.tryRestrictedEmpty_spec

/-- info: 'RwLog.Optimized.GroundCanonicalMaps.Map.map_unionRows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.GroundCanonicalMaps.Map.map_unionRows

/-- info: 'RwLog.Optimized.GroundCanonicalMaps.Map.map_intersectionRows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.GroundCanonicalMaps.Map.map_intersectionRows

/-- info: 'RwLog.Optimized.UnionFactor.replace_pairs_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.UnionFactor.replace_pairs_eq

/-- info: 'RwLog.Optimized.MsoTree.allSets_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.allSets_length

/-- info: 'RwLog.Optimized.MsoTree.Formula.evaluate_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Formula.evaluate_iff

/-- info: 'RwLog.Optimized.MsoTree.Interpretation.evaluate_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Interpretation.evaluate_spec

/-- info: 'RwLog.Optimized.MsoTree.Relations.check_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Relations.check_some_iff

/-- info: 'RwLog.Optimized.MsoTree.Relations.Ranked.path_length_unique' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Relations.Ranked.path_length_unique

/-- info: 'RwLog.Optimized.MsoTree.Relations.Ranked.no_cycle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Relations.Ranked.no_cycle

/-- info: 'RwLog.Optimized.MsoTree.Relations.Ranked.root_unique' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Relations.Ranked.root_unique

/-- info: 'RwLog.Optimized.MsoTree.Interpretation.evaluateChecked_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Interpretation.evaluateChecked_spec

/-- info: 'RwLog.Optimized.TreeAutomata.CardinalityCertificate.Certificate.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.TreeAutomata.CardinalityCertificate.Certificate.exact

/-- info: 'RwLog.Optimized.SortCardinalityPairs.checks_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.SortCardinalityPairs.checks_iff

/-- info: 'RwLog.Optimized.SortCardinalityPairs.checks_iff_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.SortCardinalityPairs.checks_iff_wellFormed

/-- info: 'RwLog.Optimized.MacroTree.UnarySource.Shape.source_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.UnarySource.Shape.source_pairs

/-- info: 'RwLog.Optimized.MacroTree.UnarySource.Shape.separated_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.UnarySource.Shape.separated_source

/-- info: 'RwLog.Optimized.MacroTree.UnarySource.Shape.topDown_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.UnarySource.Shape.topDown_source

/-- info: 'RwLog.Optimized.MacroTree.UnarySource.Shape.compile_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.UnarySource.Shape.compile_spec

/-- info: 'RwLog.Optimized.MacroTree.UnarySource.Shape.checked_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.UnarySource.Shape.checked_equivalence

/-- info: 'RwLog.Optimized.MsoTree.Formula.holds_rename' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Formula.holds_rename

/-- info: 'RwLog.Optimized.MsoTree.Formula.evaluate_rename' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Formula.evaluate_rename

/-- info: 'RwLog.Optimized.MsoTree.Formula.holdsOn_chooseSets' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Formula.holdsOn_chooseSets

/-- info: 'RwLog.Optimized.MsoTree.Interpretation.pullback_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Interpretation.pullback_exact

/-- info: 'RwLog.Optimized.MsoTree.Interpretation.compose_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Interpretation.compose_domain

/-- info: 'RwLog.Optimized.MsoTree.Interpretation.compose_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Interpretation.compose_labels

/-- info: 'RwLog.Optimized.MsoTree.Interpretation.compose_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Interpretation.compose_children

/-- info: 'RwLog.Optimized.MsoTree.UnaryExpansion.child_rank_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.UnaryExpansion.child_rank_iff

/-- info: 'RwLog.Optimized.MsoTree.UnaryExpansion.expansion_ranked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.UnaryExpansion.expansion_ranked

/-- info: 'RwLog.Optimized.MsoTree.UnaryExpansion.compile_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.UnaryExpansion.compile_source

/-- info: 'RwLog.Optimized.MacroTree.BottomUp.project_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.BottomUp.project_run

/-- info: 'RwLog.Optimized.MacroTree.BottomUp.project_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.BottomUp.project_accepts

/-- info: 'RwLog.Optimized.MacroTree.singletonMark_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.singletonMark_accepts

/-- info: 'RwLog.Optimized.MacroTree.allNodes_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.allNodes_accepts

/-- info: 'RwLog.Optimized.MacroTree.markedEdge_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.markedEdge_accepts

/-- info: 'RwLog.Optimized.MacroTree.BottomUp.relabel_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.BottomUp.relabel_accepts

/-- info: 'RwLog.Optimized.MsoTree.Formula.compileMarked_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Formula.compileMarked_exact

/-- info: 'RwLog.Optimized.MsoTree.Formula.compileClosed_markedExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Formula.compileClosed_markedExact

/-- info: 'RwLog.Optimized.MacroTree.Tree.ext_atAddress' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.Tree.ext_atAddress

/-- info: 'RwLog.Optimized.MacroTree.Tree.markedEdge_iff_atAddress' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.Tree.markedEdge_iff_atAddress

/-- info: 'RwLog.Optimized.MacroTree.Tree.markCount_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.Tree.markCount_one_iff

/-- info: 'RwLog.Optimized.MsoTree.Formula.markedDenote_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Formula.markedDenote_exact

/-- info: 'RwLog.Optimized.MsoTree.Formula.compileClosed_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Formula.compileClosed_exact

/-- info: 'RwLog.Optimized.MsoTree.FiniteView.holds_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.FiniteView.holds_exact

/-- info: 'RwLog.Optimized.MacroTree.Tree.flatten_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.Tree.flatten_exact

/-- info: 'RwLog.Optimized.MsoTree.acceptanceSentence_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.acceptanceSentence_exact

/-- info: 'RwLog.Optimized.MsoTree.Interpretation.compilePreimage_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Interpretation.compilePreimage_exact

/-- info: 'RwLog.Optimized.MsoTree.Interpretation.compilePreimage_declined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Interpretation.compilePreimage_declined

/-- info: 'RwLog.Optimized.MsoTree.Interpretation.compileRestrictedPreimage_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Interpretation.compileRestrictedPreimage_exact

/-- info: 'RwLog.Optimized.MsoTree.Relations.rankedSentence_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Relations.rankedSentence_exact

/-- info: 'RwLog.Optimized.MsoTree.Interpretation.endpointSentence_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Interpretation.endpointSentence_exact

/-- info: 'RwLog.Optimized.MsoTree.Interpretation.invalidOutputSentence_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Interpretation.invalidOutputSentence_exact

/-- info: 'RwLog.Optimized.MsoTree.FiniteMachine.empty_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.FiniteMachine.empty_exact

/-- info: 'RwLog.Optimized.MsoTree.Interpretation.checkDomain_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Interpretation.checkDomain_exact

/-- info: 'RwLog.Optimized.MsoTree.FiniteMachine.isSubset_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.FiniteMachine.isSubset_exact

/-- info: 'RwLog.Optimized.MsoTree.FiniteMachine.sameLanguage_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.FiniteMachine.sameLanguage_exact

/-- info: 'RwLog.Optimized.MsoTree.Interpretation.compileDomain_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Interpretation.compileDomain_exact

/-- info: 'RwLog.Optimized.MsoTree.Interpretation.sameDomain_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Interpretation.sameDomain_exact

/-- info: 'RwLog.Optimized.CanonicalMapJoin.joinRows_project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.CanonicalMapJoin.joinRows_project

/-- info: 'RwLog.Optimized.CanonicalMapJoin.joinRows_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.CanonicalMapJoin.joinRows_length

/-- info: 'RwLog.Optimized.CanonicalMapJoin.lookup_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.CanonicalMapJoin.lookup_join

/-- info: 'RwLog.Optimized.CanonicalMapJoin.source_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.CanonicalMapJoin.source_exact

/-- info: 'RwLog.Optimized.MsoTree.Interpretation.preimageFormula_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Interpretation.preimageFormula_exact

/-- info: 'RwLog.Optimized.MsoTree.Interpretation.preimageFormula_declined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Interpretation.preimageFormula_declined

/-- info: 'RwLog.Optimized.MsoTree.treeSentence_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.treeSentence_exact

/-- info: 'RwLog.Optimized.MsoTree.Interpretation.checkOutputCover_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Interpretation.checkOutputCover_exact

/-- info: 'RwLog.Optimized.MsoTree.Interpretation.checkFiniteEquivalent_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Interpretation.checkFiniteEquivalent_exact

/-- info: 'RwLog.Optimized.MsoTree.outputCatalog_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.outputCatalog_exact

/-- info: 'RwLog.Optimized.MsoTree.Interpretation.rankedViews_of_checkDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Interpretation.rankedViews_of_checkDomain

/-- info: 'RwLog.Optimized.MsoTree.Interpretation.renders_evaluateTree_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Interpretation.renders_evaluateTree_exact

/-- info: 'RwLog.Optimized.MsoTree.Interpretation.checkBoundedEquivalent_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Interpretation.checkBoundedEquivalent_exact

/-- info: 'RwLog.Optimized.MsoTree.Interpretation.checkBoundedEquivalent_decides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Interpretation.checkBoundedEquivalent_decides

/-- info: 'RwLog.Optimized.MacroTree.LookaheadMachine.evaluate_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.LookaheadMachine.evaluate_node

/-- info: 'RwLog.Optimized.MacroTree.LookaheadMachine.preimage_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.LookaheadMachine.preimage_run

/-- info: 'RwLog.Optimized.MacroTree.LookaheadMachine.restricted_preimage_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.LookaheadMachine.restricted_preimage_accepts

/-- info: 'RwLog.Optimized.MacroTree.LookaheadMachine.restricted_preimage_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.LookaheadMachine.restricted_preimage_empty

/-- info: 'RwLog.Optimized.MsoTree.Relations.Ranked.follow_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Relations.Ranked.follow_injective

/-- info: 'RwLog.Optimized.MsoTree.Relations.Ranked.pathLength_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Relations.Ranked.pathLength_lt

/-- info: 'RwLog.Optimized.MsoTree.Relations.Ranked.buildAt_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Relations.Ranked.buildAt_exists

/-- info: 'RwLog.Optimized.MsoTree.Relations.buildAt_address' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Relations.buildAt_address

/-- info: 'RwLog.Optimized.MsoTree.Relations.reconstruct_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Relations.reconstruct_checked

/-- info: 'RwLog.Optimized.MsoTree.Relations.reconstruct_finiteView' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Relations.reconstruct_finiteView

/-- info: 'RwLog.Optimized.MsoTree.Interpretation.compilePreimage_reconstructed_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Interpretation.compilePreimage_reconstructed_exact

/-- info: 'RwLog.Optimized.MsoTree.Interpretation.compilePreimage_evaluateTree_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Interpretation.compilePreimage_evaluateTree_exact

/-- info: 'RwLog.Optimized.TreeAutomata.FiniteTerm.accepts_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.TreeAutomata.FiniteTerm.accepts_exact

/-- info: 'RwLog.Optimized.MacroTree.RegularPreimages.preimage_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.RegularPreimages.preimage_singleton

/-- info: 'RwLog.Optimized.MacroTree.RegularPreimages.covers_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.RegularPreimages.covers_exact

/-- info: 'RwLog.Optimized.MacroTree.RegularPreimages.tryEquivalent_decides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.RegularPreimages.tryEquivalent_decides

/-- info: 'RwLog.Optimized.MacroTree.RegularPreimages.tryEquivalent_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.RegularPreimages.tryEquivalent_exact

/-- info: 'RwLog.Optimized.MsoTree.UnaryExpansion.reconstruct_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.UnaryExpansion.reconstruct_exact

/-- info: 'RwLog.Optimized.MsoTree.UnaryExpansion.outputChain_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.UnaryExpansion.outputChain_encode

/-- info: 'RwLog.Optimized.MsoTree.UnaryExpansion.compile_tree_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.UnaryExpansion.compile_tree_source

/-- info: 'RwLog.Optimized.ContextSource.Compiled.pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.ContextSource.Compiled.pairs

/-- info: 'RwLog.Optimized.ContextSource.graph_meet_different' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.ContextSource.graph_meet_different

/-- info: 'RwLog.Optimized.GuardedClosure.source_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.GuardedClosure.source_exact

/-- info: 'RwLog.Optimized.Table.runDiscovered_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.Table.runDiscovered_done

/-- info: 'RwLog.Optimized.Table.discover_eq_saturate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.Table.discover_eq_saturate

/-- info: 'RwLog.Optimized.MacroTree.BottomUp.isEmptyDiscovered_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.BottomUp.isEmptyDiscovered_exact

/-- info: 'RwLog.Optimized.MsoTree.Formula.simplify_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Formula.simplify_exact

/-- info: 'RwLog.Optimized.MsoTree.Formula.compileSimplified_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Formula.compileSimplified_exact

/-- info: 'RwLog.Optimized.MsoTree.Relations.GraphMap.rank' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Relations.GraphMap.rank

/-- info: 'RwLog.Optimized.MsoTree.Relations.GraphMap.reconstruct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Relations.GraphMap.reconstruct

/-- info: 'RwLog.Optimized.MsoTree.Interpretation.compose_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Interpretation.compose_none_iff

/-- info: 'RwLog.Optimized.MsoTree.Interpretation.compose_graphMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Interpretation.compose_graphMap

/-- info: 'RwLog.Optimized.MsoTree.Interpretation.compose_evaluateTree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Interpretation.compose_evaluateTree

/-- info: 'RwLog.Optimized.MsoTree.Interpretation.evaluateTree_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Interpretation.evaluateTree_none_iff

/-- info: 'RwLog.Optimized.MsoTree.Interpretation.preimageFormula_evaluateTree_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Interpretation.preimageFormula_evaluateTree_exact

/-- info: 'RwLog.Optimized.MsoTree.Interpretation.compilePipelinePreimage_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Interpretation.compilePipelinePreimage_exact

/-- info: 'RwLog.Optimized.MacroTree.WeightedUnary.equivalent_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.WeightedUnary.equivalent_exact

/-- info: 'RwLog.Optimized.MacroTree.WeightedUnary.topDown_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.WeightedUnary.topDown_length

/-- info: 'RwLog.Optimized.MacroTree.WeightedUnary.equivalent_topDown_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.WeightedUnary.equivalent_topDown_exact

/-- info: 'RwLog.Optimized.MutualComposition.source_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MutualComposition.source_exact

/-- info: 'RwLog.Optimized.MutualComposition.prepare_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MutualComposition.prepare_spec

/-- info: 'RwLog.Optimized.MutualComposition.mem_delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MutualComposition.mem_delta

/-- info: 'RwLog.Optimized.MutualComposition.mem_next_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MutualComposition.mem_next_pending

/-- info: 'RwLog.Optimized.MutualComposition.candidates_disjoint_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MutualComposition.candidates_disjoint_later

/-- info: 'RwLog.Optimized.MutualComposition.run_work_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MutualComposition.run_work_bound

/-- info: 'RwLog.Optimized.MutualComposition.run_resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MutualComposition.run_resume

/-- info: 'RwLog.Optimized.MutualComposition.Plan.resume_work_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MutualComposition.Plan.resume_work_bound

/-- info: 'RwLog.Optimized.MutualComposition.Plan.advance_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MutualComposition.Plan.advance_spec

/-- info: 'RwLog.Optimized.MutualComposition.Plan.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MutualComposition.Plan.complete

/-- info: 'RwLog.Optimized.RankedContext.Frame.live_child' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.RankedContext.Frame.live_child

/-- info: 'RwLog.Optimized.RankedContext.plug_injective' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.RankedContext.plug_injective

/-- info: 'RwLog.Optimized.RankedContext.plug_rename' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.RankedContext.plug_rename

/-- info: 'RwLog.Optimized.SparseJoin.disjointEdges_candidate_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.SparseJoin.disjointEdges_candidate_work

/-- info: 'RwLog.Optimized.TreePair.StateFamily.mem_inflate' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.TreePair.StateFamily.mem_inflate

/-- info: 'RwLog.Optimized.TreePair.StateFamily.nonempty_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.TreePair.StateFamily.nonempty_iff

/-- info: 'RwLog.Optimized.MacroTree.WeightedUnary.SourcePlan.source_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.WeightedUnary.SourcePlan.source_exact

/-- info: 'RwLog.Optimized.MacroTree.WeightedUnary.SourcePlan.compile_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.WeightedUnary.SourcePlan.compile_spec

/-- info: 'RwLog.Optimized.MacroTree.WeightedUnary.SourcePlan.checked_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.WeightedUnary.SourcePlan.checked_equivalence

/-- info: 'RwLog.Optimized.MacroTree.Machine.preimageInitial_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.Machine.preimageInitial_exact

/-- info: 'RwLog.Optimized.MacroTree.LookaheadMachine.preimageInitial_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.LookaheadMachine.preimageInitial_exact

/-- info: 'RwLog.Optimized.MacroTree.LookaheadMachine.restrictedInitial_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.LookaheadMachine.restrictedInitial_exact

/-- info: 'RwLog.Optimized.MacroTree.Separated.Context.lowerWith_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.Separated.Context.lowerWith_bind

/-- info: 'RwLog.Optimized.MacroTree.Separated.Basic.evaluate_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.Separated.Basic.evaluate_lower

/-- info: 'RwLog.Optimized.MacroTree.Separated.Basic.evaluateInitial_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.Separated.Basic.evaluateInitial_lower

/-- info: 'RwLog.Optimized.MacroTree.Separated.Basic.tryPreimage_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.Separated.Basic.tryPreimage_exact

/-- info: 'RwLog.Optimized.MacroTree.Separated.Alphabet.labelFor_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.Separated.Alphabet.labelFor_complete

/-- info: 'RwLog.Optimized.MacroTree.Separated.Alphabet.decode_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.Separated.Alphabet.decode_sound

/-- info: 'RwLog.Optimized.MacroTree.Separated.Alphabet.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.Separated.Alphabet.decode_encode

/-- info: 'RwLog.Optimized.MacroTree.Separated.Alphabet.termAutomaton_accepts_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.Separated.Alphabet.termAutomaton_accepts_encode

/-- info: 'RwLog.Optimized.MacroTree.Separated.Alphabet.termAutomaton_accepts_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.Separated.Alphabet.termAutomaton_accepts_exact

/-- info: 'RwLog.Optimized.MacroTree.Separated.Alphabet.codedTermAutomaton_accepts_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.Separated.Alphabet.codedTermAutomaton_accepts_exact

/-- info: 'RwLog.Optimized.MacroTree.Separated.Pipeline.evaluate_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.Separated.Pipeline.evaluate_exact

/-- info: 'RwLog.Optimized.MacroTree.Separated.Pipeline.preimage_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.Separated.Pipeline.preimage_exact

/-- info: 'RwLog.Optimized.MacroTree.Separated.Pipeline.evaluateGround_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.Separated.Pipeline.evaluateGround_source

/-- info: 'RwLog.Optimized.MacroTree.Separated.Pipeline.preimage_source_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.Separated.Pipeline.preimage_source_exact

/-- info: 'RwLog.Optimized.MacroTree.BottomUp.sameDomain_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.BottomUp.sameDomain_exact

/-- info: 'RwLog.Optimized.MacroTree.Separated.Basic.checkRankedOutput_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.Separated.Basic.checkRankedOutput_exact

/-- info: 'RwLog.Optimized.MacroTree.Separated.Alphabet.rankedWidth_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.Separated.Alphabet.rankedWidth_exact

/-- info: 'RwLog.Optimized.MacroTree.Separated.Alphabet.StateCodes.bottomUp_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.Separated.Alphabet.StateCodes.bottomUp_accepts

/-- info: 'RwLog.Optimized.MacroTree.Separated.RankedStage.compose' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.Separated.RankedStage.compose

/-- info: 'RwLog.Optimized.MacroTree.Separated.RankedStage.compose_associative' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.Separated.RankedStage.compose_associative

/-- info: 'RwLog.Optimized.MacroTree.Separated.Basic.rankedStage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.Separated.Basic.rankedStage

/-- info: 'RwLog.Optimized.MacroTree.TopDownRelabel.run_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.TopDownRelabel.run_node

/-- info: 'RwLog.Optimized.MacroTree.TopDownRelabel.mismatch_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.TopDownRelabel.mismatch_exact

/-- info: 'RwLog.Optimized.MacroTree.TopDownRelabel.compare_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.TopDownRelabel.compare_exact

/-- info: 'RwLog.Optimized.MacroTree.TopDownRelabel.sameDomain_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.TopDownRelabel.sameDomain_exact

/-- info: 'RwLog.Optimized.MacroTree.TopDownRelabel.agreesOnOverlap_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.TopDownRelabel.agreesOnOverlap_exact

/-- info: 'RwLog.Optimized.MacroTree.TopDownRelabel.equivalent_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.TopDownRelabel.equivalent_exact

/-- info: 'RwLog.Optimized.MacroTree.TopDownRelabel.equivalent_evaluateOn_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.TopDownRelabel.equivalent_evaluateOn_exact

/-- info: 'RwLog.Optimized.MacroTree.TopDownRelabel.equivalentTotal_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.TopDownRelabel.equivalentTotal_exact

/-- info: 'RwLog.Optimized.MacroTree.TopDownRelabel.comparison_state_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.TopDownRelabel.comparison_state_count

/-- info: 'RwLog.Optimized.MacroTree.TopDownRelabel.lower_evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.TopDownRelabel.lower_evaluate

/-- info: 'RwLog.Optimized.MacroTree.TopDownRelabel.lower_preimage_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.TopDownRelabel.lower_preimage_exact

/-- info: 'RwLog.Optimized.MacroTree.TopDownRelabel.evaluateLowerOn_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.TopDownRelabel.evaluateLowerOn_exact

/-- info: 'RwLog.Optimized.MacroTree.TopDownRelabel.equivalent_lower_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.TopDownRelabel.equivalent_lower_exact

/-- info: 'RwLog.Optimized.MacroTree.Tree.preorderWord_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.Tree.preorderWord_cancel

/-- info: 'RwLog.Optimized.MacroTree.Tree.preorderWord_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.Tree.preorderWord_difference

/-- info: 'RwLog.Optimized.MacroTree.Tree.addresses_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.Tree.addresses_ordered

/-- info: 'RwLog.Optimized.MacroTree.Tree.coordinate_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.Tree.coordinate_before

/-- info: 'RwLog.Optimized.MsoTree.Formula.reaches_ranked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Formula.reaches_ranked

/-- info: 'RwLog.Optimized.MsoTree.Formula.preorderBefore_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Formula.preorderBefore_exact

/-- info: 'RwLog.Optimized.MsoTree.Relations.reconstruct_preorder_label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Relations.reconstruct_preorder_label

/-- info: 'RwLog.Optimized.MsoTree.Relations.preorderBefore_addresses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Relations.preorderBefore_addresses

/-- info: 'RwLog.Optimized.MsoTree.Relations.reconstruct_preorder_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Relations.reconstruct_preorder_index

/-- info: 'RwLog.Optimized.MsoTree.Relations.reconstruct_predecessor_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Relations.reconstruct_predecessor_count

/-- info: 'RwLog.Optimized.MsoTree.Relations.reconstruct_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Relations.reconstruct_difference

/-- info: 'RwLog.Optimized.MsoTree.Interpretation.predecessorMarks_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Interpretation.predecessorMarks_exact

/-- info: 'RwLog.Optimized.MsoTree.Interpretation.predecessorMarks_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Interpretation.predecessorMarks_count

/-- info: 'RwLog.Optimized.MsoTree.Interpretation.markedDifference_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.Interpretation.markedDifference_exact

/-- info: 'RwLog.Optimized.MsoTree.markedLabelWitness_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.markedLabelWitness_exact

/-- info: 'RwLog.Optimized.MsoTree.reconstructed_marked_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.reconstructed_marked_mismatch

/-- info: 'RwLog.Optimized.MacroTree.WeightedTree.evaluate_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.WeightedTree.evaluate_state

/-- info: 'RwLog.Optimized.MacroTree.WeightedTree.evaluate_weight_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.WeightedTree.evaluate_weight_node

/-- info: 'RwLog.Optimized.MacroTree.WeightedTree.mem_candidates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.WeightedTree.mem_candidates

/-- info: 'RwLog.Optimized.MacroTree.WeightedTree.candidates_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.WeightedTree.candidates_length

/-- info: 'RwLog.Optimized.MacroTree.WeightedTree.records_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.WeightedTree.records_bound

/-- info: 'RwLog.Optimized.MacroTree.WeightedTree.retained_sized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.WeightedTree.retained_sized

/-- info: 'RwLog.Optimized.MacroTree.WeightedTree.retained_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.WeightedTree.retained_sound

/-- info: 'RwLog.Optimized.MacroTree.WeightedTree.retained_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.WeightedTree.retained_closed

/-- info: 'RwLog.Optimized.MacroTree.WeightedTree.retained_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.WeightedTree.retained_covers

/-- info: 'RwLog.Optimized.MacroTree.WeightedTree.hasNonzero_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.WeightedTree.hasNonzero_exact

/-- info: 'RwLog.Optimized.MacroTree.WeightedTree.all_accepted_zero_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.WeightedTree.all_accepted_zero_exact

/-- info: 'RwLog.Optimized.MacroTree.WeightedTree.discover_eq_saturate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.WeightedTree.discover_eq_saturate

/-- info: 'RwLog.Optimized.MacroTree.WeightedTree.hasNonzeroDiscovered_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.WeightedTree.hasNonzeroDiscovered_exact

/-- info: 'RwLog.Optimized.MsoTree.OutputSize.compile_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.OutputSize.compile_exact

/-- info: 'RwLog.Optimized.MsoTree.OutputSize.markActual_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.OutputSize.markActual_accepted

/-- info: 'RwLog.Optimized.MsoTree.OutputSize.activeVertices_evaluated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.OutputSize.activeVertices_evaluated

/-- info: 'RwLog.Optimized.MsoTree.OutputSize.markTally_activeSize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.OutputSize.markTally_activeSize

/-- info: 'RwLog.Optimized.MsoTree.OutputSize.total_eq_size_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.OutputSize.total_eq_size_difference

/-- info: 'RwLog.Optimized.MsoTree.OutputSize.hasSizeDifference_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.OutputSize.hasSizeDifference_exact

/-- info: 'RwLog.Optimized.MsoTree.OutputSize.activeSize_evaluateTree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.OutputSize.activeSize_evaluateTree

/-- info: 'RwLog.Optimized.MsoTree.OutputSize.hasSizeDifference_evaluateTree_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MsoTree.OutputSize.hasSizeDifference_evaluateTree_exact

/-- info: 'RwLog.Optimized.MacroTree.WeightedTree.histogram_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.WeightedTree.histogram_balanced

/-- info: 'RwLog.Optimized.MacroTree.WeightedTree.histogram_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.WeightedTree.histogram_reachable

/-- info: 'RwLog.Optimized.MacroTree.WeightedTree.Reachable.slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.WeightedTree.Reachable.slot

/-- info: 'RwLog.Optimized.MacroTree.WeightedTree.histogram_weight_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.WeightedTree.histogram_weight_exact

/-- info: 'RwLog.Optimized.MacroTree.WeightedTree.accepted_zero_has_histogram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.WeightedTree.accepted_zero_has_histogram

/-- info: 'RwLog.Optimized.MacroTree.WeightedTree.unit_histogram_of_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.WeightedTree.unit_histogram_of_balanced

/-- info: 'RwLog.Optimized.MacroTree.WeightedTree.unit_accepted_zero_iff_histogram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.WeightedTree.unit_accepted_zero_iff_histogram

/-- info: 'RwLog.Optimized.MacroTree.WeightedTree.unit_accepted_zero_iff_balance_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.WeightedTree.unit_accepted_zero_iff_balance_weight

/-- info: 'RwLog.Optimized.MacroTree.Separated.Alphabet.rankedTermTable_symbols' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.Separated.Alphabet.rankedTermTable_symbols

/-- info: 'RwLog.Optimized.MacroTree.Separated.Alphabet.rankedTermTable_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.Separated.Alphabet.rankedTermTable_sorted

/-- info: 'RwLog.Optimized.MacroTree.Separated.Alphabet.rankedTermTable_accepting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.Separated.Alphabet.rankedTermTable_accepting

/-- info: 'RwLog.Optimized.MacroTree.Separated.Alphabet.rankedTermTable_application' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.Separated.Alphabet.rankedTermTable_application

/-- info: 'RwLog.Optimized.MacroTree.Separated.Alphabet.rankedTermTable_symbol_encoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Optimized.MacroTree.Separated.Alphabet.rankedTermTable_symbol_encoded

/-- info: 'RwLog.Runtime.DecodedPlan.root_matches_epoch_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Runtime.DecodedPlan.root_matches_epoch_reference

/-- info: 'RwLog.Runtime.DecodedPlan.completed_report_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Runtime.DecodedPlan.completed_report_exact

/-- info: 'RwLog.Runtime.HeadKey.compatible_of_common_column' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Runtime.HeadKey.compatible_of_common_column

/-- info: 'RwLog.Runtime.ScopedEngineCorrect.root_matches_epoch_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Runtime.ScopedEngineCorrect.root_matches_epoch_reference

/-- info: 'RwLog.Runtime.ScopedEngineCorrect.completed_report_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Runtime.ScopedEngineCorrect.completed_report_exact
