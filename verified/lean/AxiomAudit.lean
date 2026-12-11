import RwLogVerified
import RwLog.Naive.Correct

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
