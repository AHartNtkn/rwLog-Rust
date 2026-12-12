import AxiomAudit
import RwLogVerified.Images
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
