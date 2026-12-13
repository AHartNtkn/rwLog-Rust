import RwLogVerified.DirectReference.CrossPair
import RwLogVerified.DirectReference.LeafVisit
import RwLogVerified.DirectReference.PublicContract
import RwLogVerified.DirectReference.Readout
import RwLogVerified.DirectReference.NormalizeRun
import AxiomAudit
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
import RwLogVerified.GateBudget
import RwLogVerified.DirectTerm.Termination
import RwLogVerified.Portfolio
import RwLogVerified.SortCertificate.SortWellFormedNative
import RwLogVerified.SourceCertificate
import RwLogVerified.GroundAutomaton
import RwLogVerified.Publication
import RwLogVerified.RelationalAdvance
import RwLogVerified.RelationalReserve
import RwLogVerified.RelationalFrontier
import RwLogVerified.RelationalPattern
import RwLogVerified.RelationalConverse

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

/-- info: 'RwLogVerified.GuardPrefix.window_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GuardPrefix.window_exact

/-- info: 'RwLogVerified.SourceCertificate.check_disequality_name_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.SourceCertificate.check_disequality_name_sound

/-- info: 'RwLogVerified.GroundCertificate.guards_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GroundCertificate.guards_correct

/-- info: 'RwLogVerified.GroundCertificate.pair_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GroundCertificate.pair_meaning

/-- info: 'RwLogVerified.GroundCertificate.empty_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.GroundCertificate.empty_meaning

/-- info: 'RwLogVerified.DirectReference.reference_coverage_through' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.DirectReference.reference_coverage_through
/-- info: 'RwLogVerified.DirectReference.checked_public_budget_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.DirectReference.checked_public_budget_contract

/-- info: 'RwLogVerified.RelationalIndex.get_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RelationalIndex.get_steps

/-- info: 'RwLogVerified.RelationalIndex.insert_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RelationalIndex.insert_exact

/-- info: 'RwLogVerified.RelationalIndex.insert_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RelationalIndex.insert_steps

/-- info: 'RwLogVerified.RelationalQueue.take_first_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RelationalQueue.take_first_spec

/-- info: 'RwLogVerified.RelationalQueue.push_last_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RelationalQueue.push_last_spec

/-- info: 'RwLogVerified.RelationalRegion.lower_seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RelationalRegion.lower_seq

/-- info: 'RwLogVerified.RelationalRegion.lower_choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RelationalRegion.lower_choice

/-- info: 'RwLogVerified.RelationalReserve.reserve_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RelationalReserve.reserve_fresh

/-- info: 'RwLogVerified.RelationalReserve.new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RelationalReserve.new_spec

/-- info: 'RwLogVerified.RelationalSource.plan_record_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RelationalSource.plan_record_exact

/-- info: 'RwLogVerified.RelationalAdvance.advance_from_grant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RelationalAdvance.advance_from_grant

/-- info: 'RwLogVerified.RelationalTrie.extend_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RelationalTrie.extend_effect

/-- info: 'RwLogVerified.RelationalKey.intern_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RelationalKey.intern_exact

/-- info: 'RwLogVerified.RelationalKey.reuse_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RelationalKey.reuse_iff

/-- info: 'RwLogVerified.RelationalColumns.scatter_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RelationalColumns.scatter_spec

/-- info: 'RwLogVerified.RelationalPattern.include_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RelationalPattern.include_exact

/-- info: 'RwLogVerified.RelationalFrontier.open_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RelationalFrontier.open_exact

/-- info: 'RwLogVerified.RelationalFrontier.new_demand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RelationalFrontier.new_demand

/-- info: 'RwLogVerified.CombinedService.checked_combined_service' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CombinedService.checked_combined_service

/-- info: 'RwLogVerified.CombinedService.advance_receipt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CombinedService.advance_receipt

/-- info: 'RwLogVerified.CombinedService.mixed_guarantees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CombinedService.mixed_guarantees

/-- info: 'RwLogVerified.CombinedService.observations_eq_of_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CombinedService.observations_eq_of_progress

/-- info: 'RwLogVerified.RelationalConverse.mixed_membership' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RelationalConverse.mixed_membership

/-- info: 'RwLogVerified.RelationalConverse.mixed_completed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RelationalConverse.mixed_completed
