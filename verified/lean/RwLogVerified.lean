import RwLogVerified.DirectReference.CrossPair
import RwLogVerified.DirectReference.LeafVisit
import RwLogVerified.DirectReference.PublicContract
import RwLogVerified.DirectReference.Readout
import RwLogVerified.DirectReference.NormalizeRun
import AxiomAudit
import RwLogVerified.FamilyContract
import RwLogVerified.RecurrenceMembership
import RwLogVerified.Arena
import RwLogVerified.CheckedFusion
import RwLogVerified.DirectReference.CrossRun
import RwLogVerified.DirectReference.CrossWork
import RwLogVerified.DirectReference.GuardCursor
import RwLogVerified.DirectReference.Leaf
import RwLogVerified.DirectReference.Normalization
import RwLogVerified.DirectReference.ObserveRound
import RwLogVerified.DirectReference.UnionRun
import RwLogVerified.DirectReference.ReadDriver
import RwLogVerified.DirectReference.ReadExecution
import RwLogVerified.DirectReference.ReadBank
import RwLogVerified.DirectReference.ReadFamily
import RwLogVerified.Gate
import RwLogVerified.DirectTerm.Termination
import RwLogVerified.GuardCoverage
import RwLogVerified.Generality
import RwLogVerified.Images
import RwLogVerified.Portfolio
import RwLogVerified.Refutation
import RwLogVerified.Rows
import RwLogVerified.SpanFusion
import RwLogVerified.SpanRefutation
import RwLogVerified.SortCertificate.SortWellFormedNative
import RwLogVerified.SourceCertificate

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

/-- info: 'RwLogVerified.GuardCoverage.intersection_coverage_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GuardCoverage.intersection_coverage_spec

/-- info: 'RwLogVerified.GuardCoverage.composition_coverage_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GuardCoverage.composition_coverage_spec

/-- info: 'RwLogVerified.SpanRefutation.clash_prunes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SpanRefutation.clash_prunes

/-- info: 'RwLogVerified.SpanRefutation.occurs_prunes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SpanRefutation.occurs_prunes

/-- info: 'RwLogVerified.SpanFusion.intersection_exact_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SpanFusion.intersection_exact_spec

/-- info: 'RwLogVerified.SpanFusion.composition_exact_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SpanFusion.composition_exact_spec

/-- info: 'RwLogVerified.Generality.check_generality_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Generality.check_generality_spec

/-- info: 'RwLogVerified.SourceCertificate.spelled_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SourceCertificate.spelled_at

/-- info: 'RwLogVerified.SourceCertificate.check_source_term_records_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SourceCertificate.check_source_term_records_spec

/-- info: 'RwLogVerified.CheckedFusion.intersection_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CheckedFusion.intersection_exact

/-- info: 'RwLogVerified.CheckedFusion.composition_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CheckedFusion.composition_exact

/-- info: 'RwLogVerified.SpanRefutation.reference_of_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SpanRefutation.reference_of_exact

/-- info: 'RwLogVerified.Portfolio.reference_reservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Portfolio.reference_reservation

/-- info: 'RwLogVerified.SourceCertificate.check_source_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SourceCertificate.check_source_sound

/-- info: 'RwLogVerified.SourceCertificate.SourceAt.resolve_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SourceCertificate.SourceAt.resolve_call

/-- info: 'RwLogVerified.Gate.start_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Gate.start_source

/-- info: 'RwLogVerified.Gate.advance_publication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Gate.advance_publication

/-- info: 'RwLogVerified.Gate.Service.completed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Gate.Service.completed

/-- info: 'RwLogVerified.Gate.answer_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Gate.answer_readback

/-- info: 'RwLogVerified.Runtime.Term.new_terminates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Term.new_terminates

/-- info: 'RwLogVerified.DirectReference.step_observation_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.DirectReference.step_observation_spec

/-- info: 'RwLogVerified.Gate.advance_executes_native_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Gate.advance_executes_native_run

/-- info: 'RwLogVerified.DirectReference.reifier_step_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.DirectReference.reifier_step_spec

/-- info: 'RwLogVerified.DirectReference.read_span_finishes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.DirectReference.read_span_finishes

/-- info: 'RwLogVerified.Gate.start_sorts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Gate.start_sorts

/-- info: 'RwLogVerified.SourceCertificate.SourceAt.name_decoding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SourceCertificate.SourceAt.name_decoding

/-- info: 'RwLogVerified.DirectReference.source_call_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.DirectReference.source_call_body

/-- info: 'RwLogVerified.Gate.startup_well_formed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Gate.startup_well_formed

/-- info: 'RwLogVerified.DirectReference.complete_guard_ranges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.DirectReference.complete_guard_ranges

/-- info: 'RwLogVerified.DirectReference.finish_emitting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.DirectReference.finish_emitting

/-- info: 'RwLogVerified.DirectReference.observe_pinned_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.DirectReference.observe_pinned_round

/-- info: 'RwLogVerified.Gate.startup_checked_well_formed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Gate.startup_checked_well_formed

/-- info: 'RwLogVerified.DirectReference.concrete_pair_finishes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.DirectReference.concrete_pair_finishes

/-- info: 'RwLogVerified.DirectReference.leaf_visit_finishes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.DirectReference.leaf_visit_finishes

/-- info: 'RwLogVerified.DirectReference.visit_finishes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.DirectReference.visit_finishes

/-- info: 'RwLogVerified.DirectReference.finish_protected_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.DirectReference.finish_protected_round

/-- info: 'RwLogVerified.DirectReference.finish_protected_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.DirectReference.finish_protected_prefix

/-- info: 'RwLogVerified.DirectReference.checked_public_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.DirectReference.checked_public_contract

/-- info: 'RwLogVerified.DirectReference.gate_direct_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.DirectReference.gate_direct_equivalence

/-- info: 'RwLogVerified.DirectReference.read_answer_decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.DirectReference.read_answer_decoded

/-- info: 'RwLogVerified.FamilyGate.checked_family_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyGate.checked_family_contract

/-- info: 'RwLogVerified.FamilyCertificate.check_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyCertificate.check_exact

/-- info: 'RwLogVerified.FamilyGate.read_family_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyGate.read_family_node

/-- info: 'RwLogVerified.RecurrenceCertificate.check_exact_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RecurrenceCertificate.check_exact_pairs

/-- info: 'RwLogVerified.RecurrenceMembership.contains_ground' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RecurrenceMembership.contains_ground

/-- info: 'RwLogVerified.FamilyGate.Run.protected_service' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyGate.Run.protected_service

/-- info: 'RwLogVerified.DirectReference.reference_coverage_through' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.DirectReference.reference_coverage_through
