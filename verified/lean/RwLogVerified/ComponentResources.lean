import RwLogVerified.ComponentTransition

/-! Cumulative service and live publication bounds of the extracted component.
A paid transition either strictly advances the table rank or closes the
component. Closed components and zero-budget calls leave the store intact. -/
namespace RwLogVerified.Component

open Aeneas Aeneas.Std rwlog_certificate rwlog_driver
open SourceCertificate (RawExpr RawProgram)
open Factor (Context reader)
open Closure

variable {s t : State} {input : machine.Input} {spent : Nat}
    {ctx : Context} {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}

private def value (input : machine.Input) (a : closure.Tables) :=
  if a.closed then limit input else rank input a

private theorem accepted {a b : closure.Tables}
    (selected : Selected input) (live : a.declined = false) (tick : Tick input a b) :
    b.declined = false := by
  cases tick with
  | idle | grow => exact live
  | reject bad => exact (bad ⟨selected.1, selected.2.1⟩).elim
  | visit _ _ _ _ _ _ _ _ on _ => exact on

private theorem charge {work : Usize} {out : Report}
    (tr : Transition s t work out) (same : inputOf s = input)
    (selected : Selected input) (bounds : Bounds input s.tables)
    (valid : ValidChange s.tables) (live : s.tables.declined = false) :
    Bounds input t.tables ∧ ValidChange t.tables ∧ t.tables.declined = false ∧
      value input s.tables + out.reference.spent.val ≤ value input t.tables := by
  by_cases zero : out.reference.spent.val = 0
  · rw [tr.idle zero, zero]
    exact ⟨bounds, valid, live, le_rfl⟩
  obtain ⟨running, paid⟩ := tr.progress zero
  subst input
  have after : inputOf t = inputOf s := tr.stable
  rw [← after] at bounds
  obtain ⟨tables, stepped, tick⟩ := Closure.step_total
    (reader := reader) (extent := extent) (source := t.gate) bounds
    (RelationalSource.plan_record_exact (gateOf t)) rfl rfl rfl
  cases Result.ok_injective (stepped.symm.trans paid)
  rw [after] at bounds tick
  have kept := accepted selected live tick
  refine ⟨tick_bounds bounds tick, tick_change bounds tick valid, kept, ?_⟩
  have cost := tr.budget.2
  unfold value
  rw [running]
  cases closed : t.tables.closed with
  | true =>
    have lt := rank_lt selected.1 bounds ⟨running, live⟩
    simp only [Bool.false_eq_true, ite_false, ite_true]
    omega
  | false =>
    have lt := tick_rank bounds tick ⟨running, live⟩ ⟨closed, kept⟩ valid
    simp only [Bool.false_eq_true, ite_false]
    omega

private theorem emitted_le (events : List (Option machine.Step)) :
    (events.flatMap Gate.emission).length ≤ events.length := by
  induction events with
  | nil => exact le_rfl
  | cons e es ih =>
    have one : (Gate.emission e).length ≤ 1 := by
      rcases e with _ | (_ | _ | _ | _) <;> simp [Gate.emission]
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

private theorem accounting (run : Run s spent t) (same : inputOf s = input)
    (selected : Selected input) (bounds : Bounds input s.tables)
    (valid : ValidChange s.tables) (live : s.tables.declined = false) :
    Bounds input t.tables ∧ t.tables.declined = false ∧
      value input s.tables + spent ≤ value input t.tables := by
  induction run with
  | stop => exact ⟨bounds, live, le_rfl⟩
  | more call _ ih =>
    have tr := step_transition call
    obtain ⟨size, effect, kept, paid⟩ := charge tr same selected bounds valid live
    obtain ⟨final, done, cost⟩ := ih (tr.stable.trans same) size effect kept
    exact ⟨final, done, by omega⟩

theorem Started.resources (init : Started ctx raw query tape s) (run : Run s spent t) :
    spent ≤ limit (inputOf s) ∧ t.tables.store.bits.val.length ≤ capacity (inputOf s) ∧
      (limit (inputOf s) ≤ spent → t.tables.closed = true) := by
  have live : s.tables.declined = false := by
    have empty := init.empty
    simp only [closure.Tables.new, closure.Store.new, bind_ok] at empty
    rw [← Result.ok_injective empty]
  obtain ⟨size, kept, cost⟩ := accounting run rfl init.selected
    (init_bounds init.empty) (init_change init.empty) live
  have paid := (Nat.le_add_left spent _).trans cost
  unfold value at paid
  cases done : t.tables.closed with
  | true => exact ⟨by simpa [done] using paid, size.size, fun _ => rfl⟩
  | false =>
    have lt := rank_lt init.selected.1 size ⟨done, kept⟩
    simp only [done, Bool.false_eq_true, ite_false] at paid
    exact ⟨paid.trans lt.le, size.size, fun h => (Nat.not_le_of_gt lt (h.trans paid)).elim⟩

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
