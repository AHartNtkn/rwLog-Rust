import RwLog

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

/-- info: 'RwLog.Optimized.Graph.holds_of_projectSlots_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RwLog.Optimized.Graph.holds_of_projectSlots_eq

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

/-- info: 'RwLog.Runtime.HeadKey.compatible_of_common_column' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Runtime.HeadKey.compatible_of_common_column

/-- info: 'RwLog.Runtime.ScopedEngineCorrect.root_matches_epoch_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Runtime.ScopedEngineCorrect.root_matches_epoch_reference

/-- info: 'RwLog.Runtime.ScopedEngineCorrect.completed_report_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Runtime.ScopedEngineCorrect.completed_report_exact

/-- info: 'RwLog.Runtime.OpenCalls.exact_of_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Runtime.OpenCalls.exact_of_empty

/-- info: 'RwLog.Runtime.OpenCalls.reference_final_refutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Runtime.OpenCalls.reference_final_refutes

/-- info: 'RwLog.Runtime.OpenCalls.reference_final_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLog.Runtime.OpenCalls.reference_final_exact
