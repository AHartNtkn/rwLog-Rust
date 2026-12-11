import RwLog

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
