import RwlogEngine.Entry
import RwlogEngine.Start
import RwLogVerified.NativeCopy

open Aeneas Aeneas.Std Result alloc.vec

namespace RwLogVerified.NativeCompletionLayer

open rwlog_native_graph

/-- The actual plan extension stores the emitted tape and exact layer state.
    Resizing the metadata and inheriting join slots preserves the arena,
    source root, and source call ports. -/
theorem extend_completion_returned {before after : plan.Plan}
    {layers cursor : open_calls.CompletionLayers} {progress : Option open_calls.LayerProgress}
    (called : before.extend_completion layers = .ok (progress, after, cursor)) :
    ∃ layer, open_calls.CompletionLayers.step layers before.nodes before.completion_ports.deref before.root =
      .ok (layer, cursor, after.nodes) ∧
      progress = layer.map (·.progress) ∧ after.arena = before.arena ∧ after.root = before.root ∧
      after.completion_ports = before.completion_ports := by
  unfold plan.Plan.extend_completion at called
  obtain ⟨⟨outcome, state, nodes⟩, ran, continued⟩ := rwlog_engine.returnedBind called
  obtain ⟨facts, _, continued⟩ := rwlog_engine.returnedBind continued
  obtain ⟨emptyFacts, _, continued⟩ := rwlog_engine.returnedBind continued
  obtain ⟨slots, _, continued⟩ := rwlog_engine.returnedBind continued
  cases outcome with
  | none =>
    cases Result.ok_injective continued
    exact ⟨none, ran, rfl, rfl, rfl, rfl⟩
  | some step =>
    obtain ⟨joined, _, packed⟩ := rwlog_engine.returnedBind continued
    cases Result.ok_injective packed
    exact ⟨some step, ran, rfl, rfl, rfl, rfl⟩

open rwlog_engine

/-- A successful Engine layer extension returns exactly the new step's
    two producer addresses when the layer is ready. -/
theorem extend_layer_returned {before after : NativeEngine} {controller : engine.CompletionSearch}
    {addresses : Option (Usize × Usize)}
    (active : before.completion = some controller)
    (called : engine.Engine.extend_layer nativeStorage before = .ok (.Ok addresses, after)) :
    ∃ layer cursor plan,
      open_calls.CompletionLayers.step controller.layers before.plan.nodes before.plan.completion_ports.deref
        before.plan.root = .ok (some layer, cursor, plan.nodes) ∧
      (match layer.progress with
      | .Working => addresses = none
      | .Ready probe => addresses = some (probe.with_call, probe.without_calls)) ∧
      after = { before with plan, completion := some { controller with layers := cursor } } ∧
      plan.arena = before.plan.arena ∧ plan.root = before.plan.root ∧
      plan.completion_ports = before.plan.completion_ports := by
  unfold engine.Engine.extend_layer at called
  simp [active, core.option.Option.as_mut] at called
  obtain ⟨⟨outcome, plan, cursor⟩, extended, finish⟩ := returnedBind called
  obtain ⟨layer, step, progress, arena, root, ports⟩ := extend_completion_returned extended
  cases outcome with
  | none =>
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at finish
  | some status =>
    cases layer with
    | none => simp at progress
    | some layer =>
      simp only [Option.map_some, Option.some.injEq] at progress
      cases status with
      | Working =>
        simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch] at finish
        exact ⟨layer, cursor, plan, step, by simp [← progress, finish.1], finish.2.symm, arena, root, ports⟩
      | Ready probe =>
        simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch] at finish
        exact ⟨layer, cursor, plan, step, by simp [← progress, finish.1], finish.2.symm, arena, root, ports⟩

open rwlog_engine.rwlog_agenda.completion (RootPhase)

private theorem build_phase_write {before after : NativeEngine}
    {effect : engine.StepEffect} {phase : RootPhase}
    (called : (do
      let (result, next) ← engine.Engine.set_completion_phase nativeStorage before phase
      let flow ← core.result.Result.Insts.CoreOpsTry.branch result
      match flow with
      | .Continue _ => ok (core.result.Result.Ok engine.StepEffect.CheckedCompletion, next)
      | .Break residual =>
        let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          engine.StepEffect (core.convert.FromSame engine.EngineError) residual
        ok (error, next)) = .ok (.Ok effect, after)) :
    after.completion.map (·.phase) = some phase ∧ after.tables = before.tables := by
  obtain ⟨⟨status, written⟩, write, finish⟩ := returnedBind called
  cases status with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at finish
  | Ok result =>
    obtain ⟨controller, active, output⟩ := set_completion_phase_returned write
    simp [core.result.Result.Insts.CoreOpsTry.branch] at finish
    obtain ⟨_, rfl⟩ := finish
    exact ⟨by rw [output]; rfl, by rw [output]⟩

/-- Build→Test installs the native watch for the upper address returned by
    the actual completed layer, retaining the paired call-free address. -/
theorem build_completion_watches {before after : NativeEngine} {root upper retained : Usize}
    {controller : engine.CompletionSearch} {effect : engine.StepEffect}
    (active : before.completion = some controller) (building : controller.phase = .Build)
    (rootRead : before.root = some root)
    (called : engine.Engine.build_completion nativeStorage before = .ok (.Ok effect, after))
    (testing : after.completion.map (·.phase) = some (.Test upper retained)) :
    ∃ instruction extended watched,
      engine.Engine.extend_layer nativeStorage before = .ok (.Ok (some (instruction, retained)), extended) ∧
      engine.Engine.watch nativeStorage extended root instruction = .ok (.Ok upper, watched) ∧
      after.tables = watched.tables := by
  unfold engine.Engine.build_completion at called
  simp [active, building, rootRead, core.option.Option.as_ref, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, engine.builds_completion] at called
  obtain ⟨⟨status, extended⟩, extension, afterExtension⟩ := returnedBind called
  cases status with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at afterExtension
  | Ok pair =>
    simp at afterExtension
    cases pair with
    | none =>
      obtain ⟨⟨scheduled, _⟩, _, finish⟩ := returnedBind afterExtension
      cases scheduled with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at finish
      | Ok accepted =>
        simp at finish
        have write := (build_phase_write finish).1
        rw [testing] at write
        cases Option.some.inj write
    | some addresses =>
      obtain ⟨instruction, kept⟩ := addresses
      obtain ⟨⟨subscribed, watched⟩, watch, finish⟩ := returnedBind afterExtension
      cases subscribed with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at finish
      | Ok source =>
        simp at finish
        obtain ⟨written, sameTables⟩ := build_phase_write finish
        have ⟨rfl, rfl⟩ := RootPhase.Test.inj (Option.some.inj (written.symm.trans testing))
        exact ⟨instruction, extended, watched, extension, watch, sameTables⟩

end RwLogVerified.NativeCompletionLayer
