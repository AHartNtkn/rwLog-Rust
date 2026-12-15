import RwLogVerified.DemandInvariant
import RwLogVerified.ComponentTransition

/-! Cumulative service and live publication bounds of the extracted component.
A paid transition advances one allocation or one queued job. Closed components and zero-budget calls leave the store intact. -/
namespace RwLogVerified.Component

open Aeneas Aeneas.Std rwlog_certificate rwlog_driver
open SourceCertificate (RawExpr RawProgram)
open Factor (Context InputAt reader)
open Closure

variable {s t : State} {spent : Nat}
    {ctx : Context} {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}

theorem Run.stable (run : Run s spent t) : inputOf t = inputOf s := by
  induction run with
  | stop => rfl
  | more call _ ih => exact ih.trans (step_transition call).stable

theorem Run.keeps (run : Run s spent t) (valid : InputAt ctx raw query tape (inputOf s))
    (ok : Good ctx raw tape (inputOf s) s.tables) :
    InputAt ctx raw query tape (inputOf t) ∧ Good ctx raw tape (inputOf t) t.tables ∧
      clock t.tables = clock s.tables + spent := by
  induction run with
  | stop => exact ⟨valid, ok, rfl⟩
  | @more s m t work out _ call _ ih =>
    have a := step_transition call
    rw [← a.stable] at valid ok
    by_cases idle : out.reference.spent.val = 0
    · rw [← a.idle idle] at ok
      rw [idle, Nat.zero_add, ← a.idle idle]
      exact ih valid ok
    obtain ⟨tables, ran, tick⟩ := Closure.step_total (reader := reader) (extent := extent)
      (source := m.gate) ok.selected ok.ready (RelationalSource.plan_record_exact (gateOf m)) rfl rfl rfl
    cases Result.ok_injective (ran.symm.trans (a.progress idle).2)
    obtain ⟨after, good, eq⟩ := ih valid (tick_good valid ok tick)
    have one := tick.paid (a.progress idle).1
    have limited := a.budget.2
    exact ⟨after, good, by omega⟩

theorem Started.keeps (init : Started ctx raw query tape s) (run : Run s spent t) :
    InputAt ctx raw query tape (inputOf t) ∧ Good ctx raw tape (inputOf t) t.tables ∧
      clock t.tables = spent := by
  obtain ⟨good, zero⟩ := init_good init.valid init.selected init.empty
  simpa only [zero, Nat.zero_add] using run.keeps init.valid good

theorem Started.resources (init : Started ctx raw query tape s) (run : Run s spent t) :
    spent ≤ limit (inputOf s) ∧ t.tables.store.bits.val.length ≤ capacity (inputOf s) ∧
      (limit (inputOf s) ≤ spent → t.tables.closed = true) := by
  obtain ⟨_, good, paid⟩ := init.keeps run
  rw [← run.stable]
  have size := good.cost.size
  have cursor := good.cost.cursor
  have jobs := good.cost.jobs good.selected.1
  unfold clock at paid
  unfold limit
  exact ⟨by omega, size, fun _ => good.cost.closed.mpr (by omega)⟩

private theorem emitted_le (events : List (Option machine.Step)) :
    (events.flatMap Gate.emission).length ≤ events.length := by
  induction events with
  | nil => exact le_rfl
  | cons e es ih =>
    have one : (Gate.emission e).length ≤ 1 := by
      rcases e with _ | (_ | _ | _ | _) <;> simp [Gate.emission]
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem Run.row_bound (run : Run s spent t) :
    (gateOf t).published.val.length ≤ (gateOf s).published.val.length + spent := by
  induction run with
  | stop => simp
  | @more s m t work out spent call _ ih =>
    obtain ⟨_, served⟩ := (step_transition call).served
    obtain ⟨events, service, _, _, emitted, _⟩ := Gate.advance_publication served
    have clock : out.reference.spent.val = events.length := by
      simpa [Gate.state, Gate.spent] using service.summary.1
    have h : (gateOf m).published.val.length =
        (gateOf s).published.val.length + (events.flatMap Gate.emission).length :=
      (congrArg List.length emitted).trans List.length_append
    have small := emitted_le events
    omega

end RwLogVerified.Component
