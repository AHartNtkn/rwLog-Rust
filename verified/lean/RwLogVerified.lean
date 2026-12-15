import RwLogVerified.FiniteFamilies
import RwLogVerified.OccursFamily
import RwLogVerified.ScopeFamily
import RwLogVerified.IdentityFamily
import RwLogVerified.FamilyScope
import RwLogVerified.FamilyGuards
import RwLogVerified.FamilyCandidate
import RwLogVerified.DemandLeaf
import RwLogVerified.DemandInvariant
import RwLogVerified.LiveReplay
import RwLogVerified.LiveDemand
import RwLogVerified.DemandExample
import RwLogVerified.ComponentResources
import RwLogVerified.DemandRun
import RwLogVerified.DemandExhausted
import RwLogVerified.DemandSemantics
import RwLogVerified.DemandSafety
import RwLogVerified.DemandCost
import RwLogVerified.DemandStep
import RwLogVerified.DemandHistory
import RwLogVerified.RuntimeSpace
import RwLogVerified.ReferenceSpace
import RwLogVerified.RuntimeGrowth
import RwLogVerified.ComponentRetention
import RwLogVerified.RuntimeExamples
import RwLogVerified.RuntimeService
import RwLogVerified.RuntimeContract
import RwLogVerified.RelationalAdmission
import RwLogVerified.RelationalSeed
import RwLogVerified.FactorBoolean
import RwLogVerified.RelationalGrant
import RwLogVerified.FamilyTick
import RwLogVerified.FamilyGuardStep
import RwLogVerified.FamilyReadback
import RwLogVerified.FamilyProjection
import RwLogVerified.RegionSolve
import RwLogVerified.RegionArena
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

/-- info: 'RwLogVerified.RelationalPattern.include_symbolic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RelationalPattern.include_symbolic

/-- info: 'RwLogVerified.RegionArena.fresh_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RegionArena.fresh_spec

/-- info: 'RwLogVerified.RegionArena.equate_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RegionArena.equate_readback

/-- info: 'RwLogVerified.RegionArena.inspect_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RegionArena.inspect_spec

/-- info: 'RwLogVerified.RegionSolve.solve_terminates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RegionSolve.solve_terminates

/-- info: 'RwLogVerified.FamilyCandidate.selected_terminates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyCandidate.selected_terminates

/-- info: 'RwLogVerified.FamilyCandidate.Decides.projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyCandidate.Decides.projection

/-- info: 'RwLogVerified.FamilyCandidate.Decides.occurs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyCandidate.Decides.occurs

/-- info: 'RwLogVerified.FamilyReadback.project_columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyReadback.project_columns

/-- info: 'RwLogVerified.FamilyReadback.completed_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyReadback.completed_finish

/-- info: 'RwLogVerified.FamilyReadback.solved_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyReadback.solved_step

/-- info: 'RwLogVerified.FamilyGuardStep.step_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyGuardStep.step_guard

/-- info: 'RwLogVerified.FamilyTick.Active.dispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyTick.Active.dispatch

/-- info: 'RwLogVerified.FamilyTick.Active.matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyTick.Active.matching

/-- info: 'RwLogVerified.FamilyTick.Active.reject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyTick.Active.reject

/-- info: 'RwLogVerified.FamilyTick.Active.store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyTick.Active.store

/-- info: 'RwLogVerified.RelationalAdvance.Run.realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RelationalAdvance.Run.realize

/-- info: 'RwLogVerified.CombinedService.advance_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CombinedService.advance_prefix

/-- info: 'RwLogVerified.CombinedService.advance_occurs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CombinedService.advance_occurs

/-- info: 'RwLogVerified.CombinedService.advance_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.CombinedService.advance_store

/-- info: 'RwLogVerified.Factor.checked_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Factor.checked_start

/-- info: 'RwLogVerified.Factor.start_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Factor.start_total

/-- info: 'RwLogVerified.Factor.advance_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Factor.advance_transition

/-- info: 'RwLogVerified.Factor.reported_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Factor.reported_complete

/-- info: 'RwLogVerified.Factor.count_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Factor.count_exact

/-- info: 'RwLogVerified.Factor.entry_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Factor.entry_exact

/-- info: 'RwLogVerified.Factor.Started.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Factor.Started.sound

/-- info: 'RwLogVerified.Factor.Started.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Factor.Started.complete

/-- info: 'RwLogVerified.Factor.Started.symbolic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Factor.Started.symbolic

/-- info: 'RwLogVerified.Factor.Started.completeReport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Factor.Started.completeReport

/-- info: 'RwLogVerified.Factor.Started.preservesTermination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Factor.Started.preservesTermination

/-- info: 'RwLogVerified.Factor.Started.public_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Factor.Started.public_contract

/-- info: 'RwLogVerified.Factor.step_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Factor.step_total

/-- info: 'RwLogVerified.Factor.unit_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Factor.unit_total

/-- info: 'RwLogVerified.Factor.step_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Factor.step_exact

/-- info: 'RwLogVerified.Factor.probe_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Factor.probe_progress

/-- info: 'RwLogVerified.Factor.Started.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Factor.Started.bound

/-- info: 'RwLogVerified.Factor.Started.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Factor.Started.finish

/-- info: 'RwLogVerified.Factor.fixed_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Factor.fixed_complete

/-- info: 'RwLogVerified.Factor.unrestricted_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Factor.unrestricted_complete

/-- info: 'RwLogVerified.Factor.fixed_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Factor.fixed_entry

/-- info: 'RwLogVerified.Factor.fixed_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Factor.fixed_work

/-- info: 'RwLogVerified.Factor.fixed_records' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Factor.fixed_records

/-- info: 'RwLogVerified.BooleanProduct.fixture_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.BooleanProduct.fixture_exact

/-- info: 'RwLogVerified.BooleanProduct.nilPairs_encard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.BooleanProduct.nilPairs_encard

/-- info: 'RwLogVerified.RelationalSeed.pin_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RelationalSeed.pin_spec

/-- info: 'RwLogVerified.RelationalSeed.seed_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RelationalSeed.seed_spec

/-- info: 'RwLogVerified.RelationalDiscrimination.compatible_terminates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RelationalDiscrimination.compatible_terminates

/-- info: 'RwLogVerified.RelationalDiscrimination.compatible_of_equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RelationalDiscrimination.compatible_of_equal

/-- info: 'RwLogVerified.RelationalDiscrimination.project_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RelationalDiscrimination.project_sound

/-- info: 'RwLogVerified.RelationalAdmission.AlternativeAt.terms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RelationalAdmission.AlternativeAt.terms

/-- info: 'RwLogVerified.RelationalAdmission.AlternativeAt.column' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RelationalAdmission.AlternativeAt.column

/-- info: 'RwLogVerified.RelationalAdmission.admits_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RelationalAdmission.admits_exact

/-- info: 'RwLogVerified.RelationalAdmission.admits_false_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RelationalAdmission.admits_false_iff

/-- info: 'RwLogVerified.RelationalAdmission.admits_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RelationalAdmission.admits_true_iff

/-- info: 'RwLogVerified.RelationalAdmission.admits_of_equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.RelationalAdmission.admits_of_equal

/-- info: 'RwLogVerified.Factor.fixed_grants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Factor.fixed_grants

/-- info: 'RwLogVerified.Factor.Grants.accounted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Factor.Grants.accounted

/-- info: 'RwLogVerified.Factor.Started.grant_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Factor.Started.grant_contract

/-- info: 'RwLogVerified.Factor.unrestricted_grants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Factor.unrestricted_grants

/-- info: 'RwLogVerified.Live.Started.public_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Live.Started.public_contract

/-- info: 'RwLogVerified.Live.finite_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Live.finite_bounds

/-- info: 'RwLogVerified.Live.finite_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Live.finite_progress

/-- info: 'RwLogVerified.Live.finite_deadline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Live.finite_deadline

/-- info: 'RwLogVerified.Live.finite_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Live.finite_contract

/-- info: 'RwLogVerified.Live.reported_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Live.reported_complete

/-- info: 'RwLogVerified.Live.checked_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Live.checked_start

/-- info: 'RwLogVerified.Live.start_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Live.start_total

/-- info: 'RwLogVerified.Component.Started.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Component.Started.finish

/-- info: 'RwLogVerified.Component.Started.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Component.Started.exact

/-- info: 'RwLogVerified.Component.dispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Component.dispatch

/-- info: 'RwLogVerified.Component.has_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Component.has_exact

/-- info: 'RwLogVerified.Component.runtime_count_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Component.runtime_count_exact

/-- info: 'RwLogVerified.Component.entry_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Component.entry_exact

/-- info: 'RwLogVerified.Component.exact_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Component.exact_eq

/-- info: 'RwLogVerified.Closure.good_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Closure.good_exact

/-- info: 'RwLogVerified.Gate.finite_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Gate.finite_read

/-- info: 'RwLogVerified.Gate.unit_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Gate.unit_total

/-- info: 'RwLogVerified.Live.finite_service' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Live.finite_service

/-- info: 'RwLogVerified.Live.finite_schedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Live.finite_schedule

/-- info: 'RwLogVerified.Live.finite_termination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Live.finite_termination

/-- info: 'RwLogVerified.Live.finite_requests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Live.finite_requests

/-- info: 'RwLogVerified.Live.finite_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Live.finite_start

/-- info: 'RwLogVerified.Live.unseeded_public' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Live.unseeded_public

/-- info: 'RwLogVerified.Live.seeded_public' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Live.seeded_public

/-- info: 'RwLogVerified.Live.outruns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Live.outruns

/-- info: 'RwLogVerified.Component.Started.retains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Component.Started.retains

/-- info: 'RwLogVerified.Component.Started.replay_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Component.Started.replay_eq

/-- info: 'RwLogVerified.Component.Started.late_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Component.Started.late_read

/-- info: 'RwLogVerified.Live.finite_membership' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Live.finite_membership

/-- info: 'RwLogVerified.DirectReference.resident_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.DirectReference.resident_step

/-- info: 'RwLogVerified.DirectReference.reader_space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.DirectReference.reader_space

/-- info: 'RwLogVerified.Live.finite_space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Live.finite_space

/-- info: 'RwLogVerified.DirectReference.scratch_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.DirectReference.scratch_step

/-- info: 'RwLogVerified.DirectReference.finish_protected_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.DirectReference.finish_protected_slots

/-- info: 'RwLogVerified.Closure.tick_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Closure.tick_history

/-- info: 'RwLogVerified.Closure.History.exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Closure.History.exhausted

/-- info: 'RwLogVerified.Closure.step_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Closure.step_total

/-- info: 'RwLogVerified.Closure.Cost.reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Closure.Cost.reached

/-- info: 'RwLogVerified.Closure.tick_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Closure.tick_cost

/-- info: 'RwLogVerified.Closure.tick_safety' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Closure.tick_safety

/-- info: 'RwLogVerified.Closure.demand_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Closure.demand_exact

/-- info: 'RwLogVerified.Closure.Exhausted.closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Closure.Exhausted.closed

/-- info: 'RwLogVerified.Closure.Exhausted.resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Closure.Exhausted.resume

/-- info: 'RwLogVerified.Closure.join_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Closure.join_exact

/-- info: 'RwLogVerified.Closure.run_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Closure.run_exact

/-- info: 'RwLogVerified.Component.Started.resources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Component.Started.resources

/-- info: 'RwLogVerified.Component.Started.keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Component.Started.keeps

/-- info: 'RwLogVerified.Component.Started.subscription_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Component.Started.subscription_replay

/-- info: 'RwLogVerified.Component.Started.subscription_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Component.Started.subscription_family

/-- info: 'RwLogVerified.Component.Started.join_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Component.Started.join_replay

/-- info: 'RwLogVerified.Live.reached_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Live.reached_work

/-- info: 'RwLogVerified.DemandExample.producer_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.DemandExample.producer_infinite

/-- info: 'RwLogVerified.DemandExample.restricted_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.DemandExample.restricted_exact

/-- info: 'RwLogVerified.DemandExample.pinned_generated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.DemandExample.pinned_generated

/-- info: 'RwLogVerified.Live.demand_public' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Live.demand_public

/-- info: 'RwLogVerified.Live.producer_public' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Live.producer_public

/-- info: 'RwLogVerified.DemandExample.restricted_diverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.DemandExample.restricted_diverges

/-- info: 'RwLogVerified.Live.replay_deadline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Live.replay_deadline

/-- info: 'RwLogVerified.Live.producer_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Live.producer_prefix

/-- info: 'RwLogVerified.Live.Run.projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Live.Run.projection

/-- info: 'RwLogVerified.Closure.tick_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Closure.tick_good

/-- info: 'RwLogVerified.Demand.accepts_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Demand.accepts_exact

/-- info: 'RwLogVerified.Demand.leaf_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Demand.leaf_inverse

/-- info: 'RwLogVerified.Component.Started.live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Component.Started.live

/-- info: 'RwLogVerified.Component.Started.retains_job' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Component.Started.retains_job

/-- info: 'RwLogVerified.DemandExample.pinned_restricted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.DemandExample.pinned_restricted

/-- info: 'RwLogVerified.DemandExample.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.DemandExample.selected

/-- info: 'RwLogVerified.DemandExample.producer_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.DemandExample.producer_exact

/-- info: 'RwLogVerified.Closure.key_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Closure.key_exact

/-- info: 'RwLogVerified.Live.delivery_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.Live.delivery_exact

/-- info: 'RwLogVerified.FamilyGuards.decide_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyGuards.decide_sound

/-- info: 'RwLogVerified.FamilyScope.allocate_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyScope.allocate_exact

/-- info: 'RwLogVerified.FamilyScope.include_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyScope.include_done

/-- info: 'RwLogVerified.FamilyScope.include_ready_column' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyScope.include_ready_column

/-- info: 'RwLogVerified.FamilyScope.include_ready_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyScope.include_ready_guard

/-- info: 'RwLogVerified.FamilyScope.import_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FamilyScope.import_fresh

/-- info: 'RwLogVerified.IdentityFamily.identity_symbolic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.IdentityFamily.identity_symbolic

/-- info: 'RwLogVerified.IdentityFamily.identity_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.IdentityFamily.identity_completion

/-- info: 'RwLogVerified.IdentityFamily.identity_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.IdentityFamily.identity_readout

/-- info: 'RwLogVerified.IdentityFamily.zero_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.IdentityFamily.zero_completion

/-- info: 'RwLogVerified.IdentityFamily.zero_no_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.IdentityFamily.zero_no_rows

/-- info: 'RwLogVerified.IdentityFamily.first_round_public' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.IdentityFamily.first_round_public

/-- info: 'RwLogVerified.IdentityFamily.diagonal_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.IdentityFamily.diagonal_infinite

/-- info: 'RwLogVerified.ScopeFamily.mixed_membership' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ScopeFamily.mixed_membership

/-- info: 'RwLogVerified.ScopeFamily.mixed_completed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ScopeFamily.mixed_completed

/-- info: 'RwLogVerified.ScopeFamily.mixed_independent_instances' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.ScopeFamily.mixed_independent_instances

/-- info: 'RwLogVerified.OccursFamily.checked_occurs_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.OccursFamily.checked_occurs_family

/-- info: 'RwLogVerified.OccursFamily.round_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.OccursFamily.round_zero

/-- info: 'RwLogVerified.OccursFamily.compose_rejects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.OccursFamily.compose_rejects

/-- info: 'RwLogVerified.FiniteFamilies.checked_finite_families' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FiniteFamilies.checked_finite_families

/-- info: 'RwLogVerified.FiniteFamilies.equal_projections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FiniteFamilies.equal_projections

/-- info: 'RwLogVerified.FiniteFamilies.split_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RwLogVerified.FiniteFamilies.split_witnesses
