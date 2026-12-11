import RwLog
import RwLog.Optimized.Acceptance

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
