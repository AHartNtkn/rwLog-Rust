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
