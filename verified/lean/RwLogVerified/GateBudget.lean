import RwLogVerified.DirectReference.PublicContract

/-! Total charged work of actual Rust gate calls, including reserved graph slots. -/

namespace RwLogVerified.Gate

open Aeneas Aeneas.Std Result rwlog_certificate

/-- Each call contributes the slots it actually spends. The caller's budget and
graph availability may vary freely, and a terminal call contributes no slots. -/
inductive BudgetRun : gate.Query → Nat → gate.Query → Prop where
  | stop (query : gate.Query) : BudgetRun query 0 query
  | more {before middle after : gate.Query} {work : Usize} {available : Bool}
      {out : gate.Advance} {spent : Nat}
      (executed : before.advance work available = .ok (out, middle))
      (suffix : BudgetRun middle spent after) :
      BudgetRun before (out.spent.val + spent) after

/-- The same calls contribute only protected steps to `PublicRun`. The retained
reservation accounts for a graph slot at a call boundary. -/
theorem BudgetRun.to_public {before after : gate.Query} {spent : Nat}
    (actual : BudgetRun before spent after) :
    ∃ credits, PublicRun before credits after ∧ credits ≤ spent ∧
      spent + reservationDebt before.reservation ≤ 2 * credits + reservationDebt after.reservation := by
  induction actual with
  | stop state => exact ⟨0, .stop state, by simp, by simp⟩
  | @more before middle after work available out spent executed suffix ih =>
    obtain ⟨credits, trace, fewer, carried⟩ := ih
    have charged := (advance_portfolio_credits executed).2.2
    exact ⟨out.spent.val - out.graph_slots.val + credits, .more executed trace, by omega, by omega⟩

theorem PublicRun.to_budget {before after : gate.Query} {credits : Nat}
    (actual : PublicRun before credits after) :
    ∃ spent, BudgetRun before spent after ∧ credits ≤ spent := by
  induction actual with
  | stop state => exact ⟨0, .stop state, le_rfl⟩
  | @more before middle after work available out credits executed suffix ih =>
    obtain ⟨spent, trace, fewer⟩ := ih
    exact ⟨out.spent.val + spent, .more executed trace, by omega⟩

theorem BudgetRun.enough {before after : gate.Query} {spent required : Nat}
    (actual : BudgetRun before spent after) (enough : 2 * required ≤ spent) :
    ∃ credits, PublicRun before credits after ∧ required ≤ credits := by
  obtain ⟨credits, trace, _, charged⟩ := actual.to_public
  have debt := reservationDebt_le_one after.reservation
  exact ⟨credits, trace, by omega⟩

end RwLogVerified.Gate

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result rwlog_certificate RwLog

/-- State observations agree along the same calls. Twice the protected credit
threshold suffices for every successful total-budget trace. -/
theorem PublicContract.total_budget {P : Program} {root : Rel} {started : gate.Query}
    {pairs : gate.Query → PRel} {finished : gate.Query → Prop}
    (contract : PublicContract P root Gate.PublicRun pairs finished started) :
    PublicContract P root Gate.BudgetRun pairs finished started := by
  refine ⟨contract.wellFormed, ?_, ?_, ?_, ?_, ?_⟩
  · intro after spent actual
    obtain ⟨_, trace, _, _⟩ := actual.to_public
    exact contract.sound trace
  · intro n
    obtain ⟨required, covered⟩ := contract.symbolic n
    refine ⟨2 * required, ?_⟩
    intro after spent actual enough
    obtain ⟨_, trace, charged⟩ := actual.enough enough
    exact covered trace charged
  · intro after spent actual completed
    obtain ⟨_, trace, _, _⟩ := actual.to_public
    exact contract.completeReport trace completed
  · intro pinned
    obtain ⟨required, terminates⟩ := contract.preservesTermination pinned
    refine ⟨2 * required, ?_⟩
    intro after spent actual enough
    obtain ⟨_, trace, charged⟩ := actual.enough enough
    exact terminates trace charged
  · rw [← contract.equivalent]
    ext point
    constructor
    · rintro ⟨after, spent, actual, member⟩
      obtain ⟨credits, trace, _, _⟩ := actual.to_public
      exact ⟨after, credits, trace, member⟩
    · rintro ⟨after, credits, actual, member⟩
      obtain ⟨spent, trace, _⟩ := actual.to_budget
      exact ⟨after, spent, trace, member⟩

/-- Checked source startup establishes the pinned contract measured in total
spent slots, under the same native capacity premise. -/
theorem checked_public_budget_contract {Reader : Type} {view : source.NameBytes Reader}
    {reader : Reader} {Names : Type}
    {index : rwlog_graph.source_structure.DefinitionNames Names} {before after : Names}
    {raw : SourceCertificate.RawProgram} {query : SourceCertificate.RawExpr} {input : machine.Input}
    {claims : gate.SourceClaims} {started : gate.AdmittedSource}
    {structureAt : gate.CheckedStructure} {pending : gate.PendingStartup} {work left : Usize}
    {witness : Option (rwlog_certificate.rwlog_sorts.sort_wellformed.OwnedCertificate ×
      rwlog_certificate.rwlog_sorts.sort_wellformed.Limits)}
    (bytesAt : SourceCertificate.NameBytesAt view reader)
    (structureRun : gate.check_structure index raw query before = .ok (.Ok structureAt, after))
    (pendingRun : gate.Query.start_with_names view reader structureAt input claims work =
      .ok (.Ok (some pending), left))
    (finished : pending.finish witness = .ok (.Ok started)) :
    ∃ spell, CheckedGate raw query (Gate.inputTape input claims) spell started.protected ∧
      (GateRoom started.protected → PublicContract (sourceProgram raw) (SourceCertificate.sourceRel query)
        Gate.BudgetRun (fun state => publishedPairs spell state (sourceProgram raw).sorts.interp)
        (fun state => state.status = .Complete) started.protected) := by
  obtain ⟨spell, checked, contract⟩ := checked_public_contract bytesAt structureRun pendingRun finished
  exact ⟨spell, checked, fun room => (contract room).total_budget⟩

end RwLogVerified.DirectReference
