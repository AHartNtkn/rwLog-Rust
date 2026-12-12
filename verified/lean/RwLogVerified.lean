import AxiomAudit
import RwLogVerified.Arena
import RwLogVerified.Images
import RwLogVerified.Refutation
import RwLogVerified.Rows
import RwLogVerified.SortCertificate.SortWellFormedNative

/-- info: 'RwLogVerified.Images.check_images_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RwLogVerified.Images.check_images_spec

/-- info: 'RwLogVerified.Runtime.Sorts.SortWellFormedNative.check_prepared_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Sorts.SortWellFormedNative.check_prepared_spec

/-- info: 'RwLogVerified.Rows.check_subsumption_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Rows.check_subsumption_spec

/-- info: 'RwLogVerified.Rows.check_intersection_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Rows.check_intersection_spec

/-- info: 'RwLogVerified.Rows.check_composition_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Rows.check_composition_spec

/-- info: 'RwLogVerified.Arena.check_arena_suffix_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Arena.check_arena_suffix_spec

/-- info: 'RwLogVerified.Refutation.check_clash_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Refutation.check_clash_sound

/-- info: 'RwLogVerified.Refutation.check_occurs_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Refutation.check_occurs_sound
