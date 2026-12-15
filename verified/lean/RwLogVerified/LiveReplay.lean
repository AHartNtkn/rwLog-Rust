import RwLogVerified.DemandExample
import RwLogVerified.ComponentRetention
import RwLogVerified.RuntimeService

/-! A finite demand can finish while the protected computation still has
a recursive obligation. At this public deadline, replay covers all
subscribers, even when they opened on different producer prefixes. -/
namespace RwLogVerified.DemandExample
open RwLog RwLog.Optimized EpochNormalize SourceCertificate DirectReference

private theorem open_product (n : Nat) :
    ∃ p ∈ EpochNormalize.normalize (sourceProgram program) n false (sourceRel producer),
      (toRel p).calls = ["p"] ∧ (z, tower n, ∅) ∈ denote (fun _ => Set.univ) (toRel p) := by
  let P := sourceProgram program
  change ∃ p ∈ EpochNormalize.normalize P n false (.call "p"), _
  induction n with
  | zero =>
    rw [EpochNormalize.normalize]
    exact ⟨[.call "p"], List.mem_singleton_self _, rfl, Set.mem_univ _⟩
  | succ n ih =>
    obtain ⟨p, mem, calls, instanceAt⟩ := ih
    have hit : (z, tower (n+1), ∅) ∈ (denote (fun _ => Set.univ) (toRel p)).comp
        (denote (fun _ => Set.univ) (toRel [sourceRel wrap])) :=
      ⟨tower n, ∅, ∅, instanceAt, ⟨fun _ => tower n, rfl⟩, by simp⟩
    obtain ⟨r, joined, sat, kept⟩ := joinSeq_witness _ hit
    have body : P.body "p" = .or (sourceRel seed) (.seq (.call "p") (sourceRel wrap)) := rfl
    rw [EpochNormalize.normalize, body, EpochNormalize.normalize, EpochNormalize.normalize]
    refine ⟨r, List.mem_append_right _ ?_, ?_, sat⟩
    · have leaf : EpochNormalize.normalize P n false (sourceRel wrap) = [[sourceRel wrap]] := by
        simp [wrap, sourceRel, EpochNormalize.normalize]
      simp only [Bool.false_eq_true, ite_false, leaf]
      exact List.mem_flatMap.mpr ⟨p, mem, List.mem_filterMap.mpr ⟨_, List.mem_singleton_self _, joined⟩⟩
    · rw [kept, calls]
      rfl

theorem restricted_diverges (sat : Bool) (depth : Nat) :
    ¬ Epoch1.Reference.Terminates (Epoch1.ofProgram (sourceProgram program))
      (Epoch1.ofRel (sourceRel (query sat depth))) := by
  intro halts
  obtain ⟨n, done⟩ := EpochTrace.terminates_iff_finalRound.mp
    ((EpochTrace.terminates_iff_reference _ _).mp halts)
  obtain ⟨p, mem, calls, _⟩ := open_product n
  let r : RwLog.Rel := .and (toRel p) (sourceRel (point sat depth))
  have join : mkAnd p [sourceRel (point sat depth)] = some [r] := by
    unfold mkAnd
    split
    · simp [toRel, RelOf.calls] at calls
    · rfl
  have prod : [r] ∈ products (sourceProgram program) (sourceRel (query sat depth)) n := by
    rw [← normalize_products]
    change [r] ∈ EpochNormalize.normalize _ _ _ (.and (sourceRel producer) (sourceRel (point sat depth)))
    rw [EpochNormalize.normalize]
    have leaf : EpochNormalize.normalize (sourceProgram program) n false (sourceRel (point sat depth)) =
        [[sourceRel (point sat depth)]] := by simp [point, sourceRel, EpochNormalize.normalize]
    rw [leaf]
    exact List.mem_flatMap.mpr ⟨p, mem, List.mem_filterMap.mpr ⟨_, List.mem_singleton_self _, join⟩⟩
  have impossible := (roundFinal_iff.mp done) _ prod
  change (toRel p).calls ++ (sourceRel (point sat depth)).calls = [] at impossible
  simp [calls] at impossible

end RwLogVerified.DemandExample

namespace RwLogVerified.Live
open Aeneas Aeneas.Std RwLog rwlog_certificate rwlog_driver Component Closure
open SourceCertificate (RawProgram RawExpr sourceRel)
open DirectReference (sourceProgram)

theorem replay_deadline {ctx : Factor.Context} {raw : RawProgram} {q : RawExpr}
    {tape : source.SourceTape} {s : State} {budgets : List Usize} {d : Driver}
    (init : Component.Started ctx raw q tape s) (room : Room s)
    (diverges : ¬ Epoch1.Reference.Terminates (Epoch1.ofProgram (sourceProgram raw))
      (Epoch1.ofRel (sourceRel q)))
    (trace : Schedule (.Component s) budgets d)
    (enough : limit (inputOf s) ≤ requests budgets) :
    ∃ t, d = .Component t ∧ (gateOf t).status = .Pending ∧ t.tables.closed = true ∧
      pairs ctx raw d = (sourceProgram raw).pairs (sourceRel q) ∧
      ∀ k r, Seen s t (fun a => posted a.tables (.Need k (some r))) →
        Seen s t (fun a => known (inputOf a) a.tables k) →
          posted t.tables (resume r) ∧ Outcome (inputOf t) t.tables (resume r) := by
  obtain ⟨done, exactRoot⟩ := finite_deadline init room trace.grants enough
  obtain ⟨t, rfl, calls⟩ := trace.grants.component
  obtain ⟨_, run, _⟩ := calls.accounted
  have obs := Gate.finite_read init.checked init.formed run.budget (init.native room run)
  have pending := obs.2.1.resolve_right (fun h => diverges (obs.2.2 h).2)
  change Component.Complete t at done
  have closed := done.resolve_right (fun h => by rw [pending] at h; cases h)
  exact ⟨t, rfl, pending, closed, exactRoot, fun _ _ => init.subscription_replay run closed⟩

end RwLogVerified.Live
