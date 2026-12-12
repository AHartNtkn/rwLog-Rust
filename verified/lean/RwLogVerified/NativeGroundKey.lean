import RwlogEngine.Start
import RwLogVerified.NativeObservation
import RwLogVerified.RuntimeKeyRestriction
import RwlogNativeAnswers.StorageLaw

open Aeneas Aeneas.Std Result RwLog alloc.vec rwlog_native_answers

noncomputable section

namespace RwLogVerified.NativeGroundKey

open RuntimeDemand (cells decodeBindings)
open RuntimeKeyRestriction (RestrictionAt)
open RwLog.Runtime.DemandSemantics

abbrev keyFields (key : rwlog_native_graph.demand.GroundKey) : RuntimeDemand.Key :=
  ⟨key.first, key.second⟩

private abbrev allocator := CheckedReserve.Insts.Rwlog_answersAssembleReserve

private theorem append_spec {T : Type} (items : Vec T) (item : T) :
    assemble.push allocator items item ⦃ out =>
      out.1 = .Ok () → out.2.val = items.val ++ [item] ⦄ := by
  unfold assemble.push
  dsimp only
  by_cases full : items.len = core.num.Usize.MAX
  · simp [full, WP.spec_ok]
  have room : items.val.length < Usize.max := by
    have bounded := items.property
    have smaller : items.len.val ≠ Usize.max := fun same => full (UScalar.val_eq_imp _ _ same)
    change items.val.length ≤ Usize.max at bounded
    change items.val.length ≠ Usize.max at smaller
    omega
  obtain ⟨status, reserved⟩ :=
    StdStorage.reserve_payload .vector T items items.val.length 1#usize
  simp only [ite_eq_right full,
    CheckedReserve.Insts.Rwlog_answersAssembleReserve.reserve, alloc.vec.Vec.try_reserve, reserved, Std.bind_ok]
  cases status with
  | Err error => simp [core.result.Result.is_ok, WP.spec_ok]
  | Ok value =>
    simp [core.result.Result.is_ok]
    step with Vec.push_spec items item room as ⟨updated, appended⟩
    exact fun _ => appended

/-- The actual native restriction constructor stores precisely the demand
bindings and contains no residual guards. -/
theorem restriction_spec (key : rwlog_native_graph.demand.GroundKey) :
    Answer.ground_restriction key ⦃ out => ∀ row, out = .Ok row →
      RestrictionAt (cells (keyFields key)) (NativeObservation.rowFields row) ⦄ := by
  rcases key with ⟨first, second⟩
  simp only [Answer.ground_restriction, rwlog_native_graph.demand.GroundKey.cells, Std.bind_ok]
  cases first <;> cases second
  · simp [assemble.restriction, Answer.unit, RestrictionAt, cells, NativeObservation.rowFields]
  · rename_i binding
    simp only [assemble.restriction, Answer.unit, Std.bind_ok]
    step with append_spec _ binding as ⟨status, columns, appended⟩
    cases status with
    | Err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok]
    | Ok result =>
      cases result
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.spec_ok]
      rintro _ ⟨rfl⟩
      exact ⟨rfl, rfl, appended rfl, rfl⟩
  · rename_i binding
    simp only [assemble.restriction, Answer.unit, Std.bind_ok]
    step with append_spec _ binding as ⟨status, columns, appended⟩
    cases status with
    | Err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok]
    | Ok result =>
      cases result
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.spec_ok]
      rintro _ ⟨rfl⟩
      exact ⟨rfl, rfl, appended rfl, rfl⟩
  · rename_i first second
    simp only [assemble.restriction, Answer.unit, Std.bind_ok]
    step with append_spec _ first as ⟨status, kept, appended⟩
    cases status with
    | Err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok]
    | Ok result =>
      cases result
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      step with append_spec kept second as ⟨status, columns, added⟩
      cases status with
      | Err =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok]
      | Ok result =>
        cases result
        simp only [Std.bind_ok, WP.spec_ok]
        rintro _ ⟨rfl⟩
        refine ⟨rfl, rfl, ?_, rfl⟩
        change columns.val = [first, second]
        rw [added rfl, appended rfl]
        rfl

/-- Restricting a table to a concrete demand produces exactly the assignments
allowed by its ground key, in the actual query arena. -/
theorem restriction_denotation {query : rwlog_engine.Query} {names : Nat → Sym}
    {key : rwlog_native_graph.demand.GroundKey} {row : Answer} {identify : Usize → GTerm}
    (returned : Answer.ground_restriction key = .ok (.Ok row))
    (ground : ∀ cell ∈ cells (keyFields key), Runtime.Term.TermAt
      (NativeObservation.termSlice query.engine.plan.arena) names 0
      ⟨cell.2, 0#usize⟩ ((identify cell.2).rename Empty.elim)) :
    RuntimeRowArena.Captured (NativeObservation.termSlice query.engine.plan.arena) names
      (NativeObservation.rowFields row) ∧ ∀ (M : Interp) (σ : Optimized.Assignment),
      NativeObservation.answerDenotation M names query row σ ↔
        Holds (decodeBindings identify (keyFields key)) σ := by
  have built := restriction_spec key
  rw [returned, WP.spec_ok] at built
  have shape := built row rfl
  have width : row.width.val = 0 := by
    change (NativeObservation.rowFields row).width.val = 0
    simp [shape.1]
  refine ⟨?_, ?_⟩
  · rintro handle (⟨slot, recorded⟩ | guard)
    · have inKey : (slot, handle) ∈ cells (keyFields key) := by rwa [shape.2.2.1] at recorded
      refine ⟨(identify handle).rename Empty.elim, ?_⟩
      change Runtime.Term.TermAt _ _ row.width.val _ _
      rw [width]
      exact ground (slot, handle) inKey
    · simp [shape.2.2.2] at guard
  · intro M σ
    apply RuntimeKeyRestriction.restriction_den shape M _ identify _ σ
    intro cell present witness
    change (RuntimeRowArena.decode _ _ row.width.val (RwLogAnswers.ScopeAssembly.localView cell.2)).bind witness = _
    rw [width, RuntimeRowArena.decode_eq (view := RwLogAnswers.ScopeAssembly.localView cell.2)
      (ground cell present), RwLog.rename_bind]
    have noVariables : witness ∘ (Empty.elim : Empty → Nat) = Term.var := by
      funext impossible
      exact impossible.elim
    rw [noVariables, Term.bind_var_id]

open rwlog_engine (NativeEngine nativeStorage returnedBind)

open rwlog_engine.engine (Engine) in
/-- The live unit instruction sends its exact ground restriction straight to
publication, since that row has no guards to reduce. -/
theorem unit_starts_publication {before after : NativeEngine} {target : Usize}
    {key : rwlog_native_graph.demand.GroundKey}
    (returned : Engine.unit nativeStorage before target key = .ok (.Ok (), after)) :
    ∃ row, Answer.ground_restriction key = .ok (.Ok row) ∧
      Engine.start_publication nativeStorage before target row = .ok (.Ok (), after) := by
  unfold Engine.unit at returned
  obtain ⟨result, built, remaining⟩ := returnedBind returned
  cases result with
  | Err error =>
    simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      Engine.unit.closure.Insts.CoreOpsFunctionFnOnceTupleAnswerErrorEngineError.call_once,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at remaining
  | Ok row =>
    have started : Engine.start_reduction nativeStorage before target row = .ok (.Ok (), after) := by
      simpa [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch] using remaining
    have spec := restriction_spec key
    rw [built, WP.spec_ok] at spec
    have empty : row.constraints.val = [] := (spec row rfl).2.2.2
    refine ⟨row, built, ?_⟩
    simpa [Engine.start_reduction, alloc.vec.Vec.is_empty, alloc.vec.Vec.length, empty,
      rwlog_engine.alloc.sync.Arc.new] using started

end RwLogVerified.NativeGroundKey
