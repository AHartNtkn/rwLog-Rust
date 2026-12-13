import RwLogVerified.DirectReference.CrossPair
import RwLogVerified.DirectReference.LeafVisit
import RwLogVerified.DirectReference.PublicContract
import RwLogVerified.DirectReference.Readout
import RwLogVerified.DirectReference.NormalizeRun
import AxiomAudit
import RwLogVerified.FamilyContract
import RwLogVerified.FamilyCount
import RwLogVerified.FamilyMembership
import RwLogVerified.FamilyRankRead
import RwLogVerified.FamilyViews
import RwLogVerified.FamilySpans
import RwLogVerified.RecurrenceMembership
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
import RwLogVerified.Portfolio
import RwLogVerified.SortCertificate.SortWellFormedNative
import RwLogVerified.SourceCertificate

/-- info: 'RwLogVerified.Runtime.Sorts.SortWellFormedNative.check_prepared_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Runtime.Sorts.SortWellFormedNative.check_prepared_spec

/-- info: 'RwLogVerified.SourceCertificate.spelled_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SourceCertificate.spelled_at

/-- info: 'RwLogVerified.Portfolio.reference_reservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Portfolio.reference_reservation

/-- info: 'RwLogVerified.SourceCertificate.check_source_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SourceCertificate.check_source_sound

/-- info: 'RwLogVerified.SourceCertificate.SourceAt.resolve_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SourceCertificate.SourceAt.resolve_call

/-- info: 'RwLogVerified.Gate.start_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Gate.start_source

/-- info: 'RwLogVerified.Gate.start_ground_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Gate.start_ground_keys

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

/-- info: 'RwLogVerified.FamilyGate.Run.public_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyGate.Run.public_slots

/-- info: 'RwLogVerified.FamilyGate.read_answer_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyGate.read_answer_view

/-- info: 'RwLogVerified.FamilyCertificate.check_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyCertificate.check_exact

/-- info: 'RwLogVerified.FamilyCertificate.check_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyCertificate.check_budget

/-- info: 'RwLogVerified.GuardPrefix.window_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GuardPrefix.window_exact

/-- info: 'RwLogVerified.SourceCertificate.check_disequality_name_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SourceCertificate.check_disequality_name_sound

/-- info: 'RwLogVerified.GroundCertificate.guards_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GroundCertificate.guards_correct

/-- info: 'RwLogVerified.FamilyMembership.public_contains_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyMembership.public_contains_exact

/-- info: 'RwLogVerified.FamilyMembership.public_root_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyMembership.public_root_contains

/-- info: 'RwLogVerified.FamilyMembership.public_contains_partial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyMembership.public_contains_partial

/-- info: 'RwLogVerified.FamilyCount.advance_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyCount.advance_exact

/-- info: 'RwLogVerified.FamilyCount.public_root_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyCount.public_root_start

/-- info: 'RwLogVerified.FamilyCount.public_start_partial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyCount.public_start_partial

/-- info: 'RwLogVerified.FamilyCount.emptiness_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyCount.emptiness_exact

/-- info: 'RwLogVerified.FamilyViews.public_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyViews.public_span

/-- info: 'RwLogVerified.FamilyViews.public_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyViews.public_table

/-- info: 'RwLogVerified.FamilyViews.public_partial_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyViews.public_partial_table

/-- info: 'RwLogVerified.FamilyViews.rows_enumerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyViews.rows_enumerate

/-- info: 'RwLogVerified.FamilyViews.rows_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyViews.rows_span

/-- info: 'RwLogVerified.FamilyRankMeaning.cached_enumerates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyRankMeaning.cached_enumerates

/-- info: 'RwLogVerified.FamilyRankRead.pair_at_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyRankRead.pair_at_exact

/-- info: 'RwLogVerified.FamilyRankRead.finite_pair_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyRankRead.finite_pair_at

/-- info: 'RwLogVerified.FamilyRankRead.finite_pair_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyRankRead.finite_pair_runs

/-- info: 'RwLogVerified.PartialAdmission.check_rows_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.PartialAdmission.check_rows_preserves

/-- info: 'RwLogVerified.FamilyKeys.ground_key_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyKeys.ground_key_exact

/-- info: 'RwLogVerified.FamilyGate.read_family_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyGate.read_family_node

/-- info: 'RwLogVerified.TableCertificate.exact_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.TableCertificate.exact_pairs

/-- info: 'RwLogVerified.TableScan.checked_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.TableScan.checked_lookup

/-- info: 'RwLogVerified.GroundCertificate.pair_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GroundCertificate.pair_meaning

/-- info: 'RwLogVerified.GroundCertificate.empty_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GroundCertificate.empty_meaning

/-- info: 'RwLogVerified.TableScan.contains_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.TableScan.contains_spec

/-- info: 'RwLogVerified.RecurrenceCertificate.check_exact_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RecurrenceCertificate.check_exact_pairs

/-- info: 'RwLogVerified.RecurrenceMembership.contains_ground' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RecurrenceMembership.contains_ground

/-- info: 'RwLogVerified.FamilyGate.Run.complete_after_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyGate.Run.complete_after_reference

/-- info: 'RwLogVerified.FamilyGate.advance_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyGate.advance_budget

/-- info: 'RwLogVerified.FamilyGate.Run.protected_service' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyGate.Run.protected_service

/-- info: 'RwLogVerified.DirectReference.reference_coverage_through' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.DirectReference.reference_coverage_through

/-- info: 'RwLogVerified.FamilySpans.checked_compiled_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilySpans.checked_compiled_span

/-- info: 'RwLogVerified.SpanGuardMembership.window_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SpanGuardMembership.window_exact
