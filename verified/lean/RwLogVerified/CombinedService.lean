import RwlogDriver.Funs
import RwLogVerified.RelationalAdvance
import RwLogVerified.RelationalReserve
import RwLogVerified.GateBudget

/-! The extracted driver schedules the concrete checked gate and relational executor. -/

namespace RwLogVerified.CombinedService

open Aeneas Aeneas.Std Result rwlog_certificate rwlog_relational rwlog_driver RwLog
open SourceCertificate (returnedBind RawProgram RawExpr)
open DirectReference (PublicContract)

/-- The engine's owned `PlanTape` has exactly one admitted source field. -/
structure PlanTape where
  admitted : gate.AdmittedSource

def protectedPort : Protected PlanTape gate.Advance where
  root tape := ok tape.admitted.protected.reference.input.root
  advance tape work available := do
    let (report, next) ← tape.admitted.protected.advance work available
    ok (report, ⟨{ tape.admitted with «protected» := next }⟩)
  slots report := ok report.graph_slots

def relationalPort : Relational RelationalAdvance.State PlanTape where
  new := demand.Execution.new FamilyPorts.Joint
  available := demand.Execution.available
  advance execution tape slots :=
    demand.Execution.advance RelationalSource.admittedReader RelationalSource.patternReader FamilyPorts.jointProduct
      execution tape.admitted slots

abbrev State := Cursor PlanTape RelationalAdvance.State

def protectedState (state : State) : gate.Query := state.gate.admitted.protected

theorem start_receipt {admitted : gate.AdmittedSource} {started : State}
    (actual : Cursor.start protectedPort relationalPort ⟨admitted⟩ = .ok started) :
    started.gate = ⟨admitted⟩ ∧
      demand.Execution.new FamilyPorts.Joint admitted.protected.reference.input.root = .ok started.graph := by
  simp only [Cursor.start, protectedPort, relationalPort, bind_ok] at actual
  obtain ⟨graph, initialized, result⟩ := returnedBind actual
  obtain rfl := (Result.ok_injective result).symm
  exact ⟨rfl, initialized⟩

/-- Starting the concrete driver needs room for one root entry and its
machine-word trie path. That path always fits in the native index range. -/
theorem start_total (admitted : gate.AdmittedSource) :
    ∃ started, Cursor.start protectedPort relationalPort ⟨admitted⟩ = .ok started := by
  let root := admitted.protected.reference.input.root
  have logarithmic := RelationalIndex.keyWidth_logarithmic root.val
  have rootLog : root.val.log2 < Usize.numBits := by
    by_cases zero : root.val = 0
    · simp [zero, Usize.numBits]
    · exact (Nat.log2_lt zero).mpr (by simpa [Usize.numBits] using root.hBounds)
  have indexRoom : Usize.numBits + 1 ≤ Usize.max := by
    rcases System.Platform.numBits_eq with bits | bits <;> simp [Usize.max, Usize.numBits, bits]
  have room : 1 + RelationalIndex.keyWidth root.val ≤ Usize.max := by omega
  obtain ⟨plan, planned, _⟩ := Gate.result_witness (RelationalReserve.new_spec root room)
  obtain ⟨radix, indexed, _, _⟩ := RelationalIndex.new_at
  have atRoot : planner.PlannerRadixQueueWork.new admitted.protected.reference.input.root = .ok plan := planned
  refine ⟨⟨⟨admitted⟩, ⟨plan, radix, alloc.vec.Vec.new demand.Table,
    alloc.vec.Vec.new (Option (demand.Task FamilyPorts.Joint)), 0#usize⟩⟩, ?_⟩
  simp only [Cursor.start, protectedPort, relationalPort, demand.Execution.new, atRoot, indexed, bind_ok]

/-- The two jobs in one successful driver advance run in order. The gate
chooses the relational grant from the actual availability of this executor. -/
structure Phases (before after : State) (work : Usize) (report : gate.Advance)
    (probes reuses : Usize) : Prop where
  gated : ∃ available, before.graph.available = .ok available ∧
    (protectedState before).advance work available = .ok (report, protectedState after)
  sameAutomaton : after.gate.admitted.automaton = before.gate.admitted.automaton
  executed : demand.Execution.advance RelationalSource.admittedReader RelationalSource.patternReader FamilyPorts.jointProduct
    before.graph after.gate.admitted report.graph_slots = .ok ((probes, reuses), after.graph)

theorem advance_phases {before after : State} {work : Usize} {report : gate.Advance}
    {probes reuses : Usize}
    (actual : Cursor.advance protectedPort relationalPort before work =
      .ok ((report, probes, reuses), after)) : Phases before after work report probes reuses := by
  simp only [Cursor.advance, relationalPort, protectedPort, bind_ok] at actual
  obtain ⟨available, tested, actual⟩ := returnedBind actual
  obtain ⟨⟨emitted, gated⟩, gateCall, actual⟩ := returnedBind actual
  obtain ⟨⟨gateReport, gateAfter⟩, served, gateResult⟩ := returnedBind gateCall
  cases Result.ok_injective gateResult
  obtain ⟨⟨⟨p, r⟩, graph⟩, stepped, final⟩ := returnedBind actual
  cases Result.ok_injective final
  exact ⟨⟨available, tested, served⟩, rfl, stepped⟩

theorem Phases.accounted {before after : State} {work : Usize} {report : gate.Advance}
    {probes reuses : Usize} (phases : Phases before after work report probes reuses) :
    ∃ used, RelationalAdvance.Run after.gate.admitted before.graph used probes.val reuses.val after.graph ∧
      used ≤ report.graph_slots.val ∧ probes.val ≤ report.graph_slots.val ∧
      reuses.val ≤ report.graph_slots.val ∧ report.graph_slots.val ≤ work.val := by
  obtain ⟨available, _, served⟩ := phases.gated
  have retained : { before.gate.admitted with «protected» := protectedState after } = after.gate.admitted := by
    exact congrArg (fun automaton => (⟨protectedState after, automaton⟩ : gate.AdmittedSource))
      phases.sameAutomaton.symm
  have stepped := phases.executed
  rw [← retained] at stepped
  obtain ⟨used, run, bounds⟩ := RelationalAdvance.advance_from_grant served stepped
  exact ⟨used, retained ▸ run, bounds⟩

theorem advance_receipt {before after : State} {work : Usize} {report : gate.Advance}
    {probes reuses : Usize}
    (actual : Cursor.advance protectedPort relationalPort before work =
      .ok ((report, probes, reuses), after)) :
    Phases before after work report probes reuses ∧
      ∃ used, RelationalAdvance.Run after.gate.admitted before.graph used probes.val reuses.val after.graph ∧
        used ≤ report.graph_slots.val ∧ probes.val ≤ report.graph_slots.val ∧
        reuses.val ≤ report.graph_slots.val ∧ report.graph_slots.val ≤ work.val :=
  let phases := advance_phases actual
  ⟨phases, phases.accounted⟩

/-- Each call in a mixed trace is an actual extracted driver advance. -/
inductive Run : State → Nat → State → Prop where
  | stop (state : State) : Run state 0 state
  | more {before middle after : State} {work : Usize} {report : gate.Advance}
      {probes reuses : Usize} {spent : Nat}
      (actual : Cursor.advance protectedPort relationalPort before work =
        .ok ((report, probes, reuses), middle))
      (remaining : Run middle spent after) : Run before (report.spent.val + spent) after

theorem Run.protected_run {before after : State} {spent : Nat} (actual : Run before spent after) :
    Gate.BudgetRun (protectedState before) spent (protectedState after) := by
  induction actual with
  | stop state => exact .stop (protectedState state)
  | more called _ ih =>
    obtain ⟨_, _, served⟩ := (advance_phases called).gated
    exact .more served ih

theorem Run.automaton_kept {before after : State} {spent : Nat} (actual : Run before spent after) :
    after.gate.admitted.automaton = before.gate.admitted.automaton := by
  induction actual with
  | stop => rfl
  | more called _ ih => exact ih.trans (advance_phases called).sameAutomaton

/-- The public observations and completion flag of every successful mixed
trace inherit the checked gate's universal guarantees. -/
theorem mixed_guarantees {P : Program} {query : Rel} {started : State}
    {pairs : gate.Query → PRel} {complete : gate.Query → Prop}
    (contract : PublicContract P query Gate.BudgetRun pairs complete (protectedState started)) :
    (∀ {after spent}, Run started spent after → pairs (protectedState after) ⊆ P.pairs query) ∧
    (∀ n, ∃ required : Nat, ∀ {after spent}, Run started spent after → required ≤ spent →
      Optimized.EpochTrace.runtime.emittedPairs P query n ⊆ pairs (protectedState after)) ∧
    (∀ {after spent}, Run started spent after → complete (protectedState after) →
      pairs (protectedState after) = P.pairs query) ∧
    (Epoch1.Reference.Terminates (Epoch1.ofProgram P) (Epoch1.ofRel query) →
      ∃ required : Nat, ∀ {after spent}, Run started spent after → required ≤ spent →
        complete (protectedState after)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun actual => contract.sound actual.protected_run
  · intro n
    obtain ⟨required, covered⟩ := contract.symbolic n
    exact ⟨required, fun actual enough => covered actual.protected_run enough⟩
  · exact fun actual completed => contract.completeReport actual.protected_run completed
  · intro pinned
    obtain ⟨required, terminal⟩ := contract.preservesTermination pinned
    exact ⟨required, fun actual enough => terminal actual.protected_run enough⟩

theorem mixed_complete {P : Program} {query : Rel} {started : State}
    {pairs : gate.Query → PRel} {complete : gate.Query → Prop}
    (contract : PublicContract P query Gate.BudgetRun pairs complete (protectedState started))
    (point : GTerm × GTerm) (member : point ∈ P.pairs query) :
    ∃ required : Nat, ∀ {after spent}, Run started spent after → required ≤ spent →
      point ∈ pairs (protectedState after) := by
  obtain ⟨required, covered⟩ := contract.complete point member
  exact ⟨required, fun actual enough => covered actual.protected_run enough⟩

theorem observations_subset {P : Program} {query : Rel} {started : State}
    {pairs : gate.Query → PRel} {complete : gate.Query → Prop}
    (contract : PublicContract P query Gate.BudgetRun pairs complete (protectedState started)) :
    {point | ∃ after spent, Run started spent after ∧ point ∈ pairs (protectedState after)} ⊆
      Optimized.EpochTrace.runtime.allEmittedPairs P query := by
  rw [← contract.equivalent]
  rintro point ⟨after, spent, actual, member⟩
  exact ⟨protectedState after, spent, actual.protected_run, member⟩

/-- Actual successful calls with arbitrarily much service, or an actual complete
call sequence, suffice to observe the entire pinned relation. -/
theorem observations_eq_of_progress {P : Program} {query : Rel} {started : State}
    {pairs : gate.Query → PRel} {complete : gate.Query → Prop}
    (contract : PublicContract P query Gate.BudgetRun pairs complete (protectedState started))
    (progress : (∀ required : Nat, ∃ after spent, Run started spent after ∧ required ≤ spent) ∨
      (∃ after spent, Run started spent after ∧ complete (protectedState after))) :
    {point | ∃ after spent, Run started spent after ∧ point ∈ pairs (protectedState after)} =
      Optimized.EpochTrace.runtime.allEmittedPairs P query := by
  apply Set.Subset.antisymm (observations_subset contract)
  rw [Optimized.EpochTrace.allEmittedPairs_eq_pairs contract.wellFormed]
  intro point member
  rcases progress with continuing | ⟨after, spent, actual, completed⟩
  · obtain ⟨required, reaches⟩ := mixed_complete contract point member
    obtain ⟨after, spent, actual, enough⟩ := continuing required
    exact ⟨after, spent, actual, reaches actual enough⟩
  · have report := contract.completeReport actual.protected_run completed
    exact ⟨after, spent, actual, report.symm ▸ member⟩

/-- Checked source admission and the extracted start preserve the same gate
contract, with the relational executor initialized at the checked root. -/
theorem checked_combined_service {Reader : Type} {view : source.NameBytes Reader} {reader : Reader}
    {Names : Type} {index : rwlog_graph.source_structure.DefinitionNames Names} {before after : Names}
    {raw : RawProgram} {query : RawExpr} {input : machine.Input} {claims : gate.SourceClaims}
    {admitted : gate.AdmittedSource} {started : State} {structureAt : gate.CheckedStructure}
    {pending : gate.PendingStartup} {work left : Usize}
    {witness : Option (rwlog_certificate.rwlog_sorts.sort_wellformed.OwnedCertificate ×
      rwlog_certificate.rwlog_sorts.sort_wellformed.Limits)}
    (bytesAt : SourceCertificate.NameBytesAt view reader)
    (structureRun : gate.check_structure index raw query before = .ok (.Ok structureAt, after))
    (pendingRun : gate.Query.start_with_names view reader structureAt input claims work =
      .ok (.Ok (some pending), left))
    (finished : pending.finish witness = .ok (.Ok admitted))
    (initialized : Cursor.start protectedPort relationalPort ⟨admitted⟩ = .ok started) :
    ∃ spell,
      DirectReference.CheckedGate raw query (Gate.inputTape input claims) spell (protectedState started) ∧
      demand.Execution.new FamilyPorts.Joint admitted.protected.reference.input.root = .ok started.graph ∧
      (DirectReference.GateRoom (protectedState started) →
        PublicContract (DirectReference.sourceProgram raw) (SourceCertificate.sourceRel query)
          Gate.BudgetRun (fun state => DirectReference.publishedPairs spell state
            (DirectReference.sourceProgram raw).sorts.interp)
          (fun state => state.status = .Complete) (protectedState started)) := by
  obtain ⟨gateAt, graphAt⟩ := start_receipt initialized
  obtain ⟨spell, checked, contract⟩ :=
    DirectReference.checked_public_budget_contract bytesAt structureRun pendingRun finished
  have startedAt : protectedState started = admitted.protected := by simp [protectedState, gateAt]
  exact ⟨spell, startedAt.symm ▸ checked, graphAt, startedAt.symm ▸ contract⟩

end RwLogVerified.CombinedService
