import RwLogVerified.Component

/-! Budget, publication and executable progress of a finite component slot. -/
namespace RwLogVerified.Component

open Aeneas Aeneas.Std Result rwlog_certificate rwlog_driver
open CombinedService (PlanTape protectedPort)
open Factor (reader counters)
open SourceCertificate (returnedBind)

theorem count_exact (rows : Usize) (closed : Bool) :
    runtime.count rows closed ⦃ total => total.val = rows.val + closed.toNat ⦄ := by
  cases closed with
  | true =>
    simpa [runtime.count, rwlog_driver.Cell.count, rwlog_driver.Cell.width] using
      Factor.count_exact .Identity rows
  | false =>
    have limit : rows.val ≤ Usize.max := by scalar_tac
    simp [runtime.count]
    rcases Usize.bounds_eq with bound | bound <;>
      simp only [bound, U32.max_eq, U64.max_eq] at limit <;> omega

private theorem grant_bound {closed : Bool} {work grant : Usize}
    (ran : (if closed then ok 0#usize else if work = 0#usize then ok 0#usize
      else ok 1#usize) = .ok grant) :
    grant.val ≤ work.val ∧ grant.val ≤ 1 ∧ (grant.val ≠ 0 → closed = false) ∧
      (work.val ≠ 0 → closed = false → grant.val = 1) := by
  cases closed <;> simp only [Bool.false_eq_true, ↓reduceIte] at ran
  · split at ran <;> cases Result.ok_injective ran <;> simp_all; scalar_tac
  · cases Result.ok_injective ran
    simp

theorem step_transition {s t : State} {work : Usize} {out : Report}
    (call : step s work = .ok (out, t)) : Transition s t work out := by
  unfold step runtime.Component.advance at call
  obtain ⟨grant, granted, call⟩ := returnedBind call
  obtain ⟨within, limited, active, single⟩ := grant_bound granted
  obtain ⟨⟨report, tape⟩, protectedCall, call⟩ := returnedBind call
  simp only [protectedPort] at protectedCall
  obtain ⟨⟨ref, after⟩, served, finished⟩ := returnedBind protectedCall
  cases (Result.ok_injective finished).symm
  have stable := Gate.advance_keeps_input served
  have spent := (Gate.advance_portfolio_credits served).2.1
  obtain ⟨_, trace, first, last, status⟩ := Gate.advance_trace served
  simp only [counters, bind_ok] at call
  obtain ⟨tables, stepped, call⟩ := returnedBind call
  obtain ⟨fromIndex, counted, call⟩ := returnedBind call
  obtain ⟨toIndex, recounted, call⟩ := returnedBind call
  cases Result.ok_injective call
  refine ⟨⟨grant, served⟩, stable, ⟨spent.trans within, spent.trans limited⟩, ?_, ?_, ?_, ?_⟩
  · intro positive
    change report.spent.val ≠ 0 at positive
    have nonzero : report.spent ≠ 0#usize := by scalar_tac
    refine ⟨active (by omega), ?_⟩
    simpa only [bne_iff_ne, ite_eq_left nonzero, protectedPort, inputOf, gateOf, bind_ok] using stepped
  · intro idle
    have zero : report.spent = 0#usize := UScalar.eq_of_val_eq idle
    simp only [zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at stepped
    exact (Result.ok_injective stepped).symm
  · intro positive opened
    rcases trace.summary.2.2.2.1 with full | done
    · change grant.val ≤ report.spent.val at full
      exact .inl ((le_antisymm spent full).trans (single positive opened))
    · exact .inr done
  · have beforeCount := count_exact report.first s.tables.closed
    have afterCount := count_exact report.end tables.closed
    rw [counted, WP.spec_ok, first] at beforeCount
    rw [recounted, WP.spec_ok, last] at afterCount
    exact ⟨rfl, status, beforeCount, afterCount⟩

/-- The gate supplies the updated input to the same finite table. Only
a spent gate slot advances the table, including on the final slot. -/
theorem unit_total {s : State} (selected : Closure.Selected (inputOf s))
    (bounds : Closure.Ready (inputOf s) s.tables)
    (openRoot : s.tables.closed = false)
    (served : ∃ out next, (gateOf s).advance 1#usize true = .ok (out,next)) :
    ∃ out t, step s 1#usize = .ok (out,t) := by
  obtain ⟨out, next, gateCall⟩ := served
  let tape : PlanTape := ⟨{ s.gate.admitted with «protected» := next }⟩
  have ready : protectedPort.advance s.gate 1#usize true = .ok (out, tape) := by
    unfold gateOf at gateCall
    simp only [protectedPort, gateCall, bind_ok]
    rfl
  have stable : next.reference.input = inputOf s := Gate.advance_keeps_input gateCall
  have supported : Closure.Selected next.reference.input := stable.symm ▸ selected
  have kept : Closure.Ready next.reference.input s.tables := stable.symm ▸ bounds
  obtain ⟨updated, tick, _⟩ := Closure.step_total (reader := reader) (extent := extent)
    (source := tape) supported kept (RelationalSource.plan_record_exact next) rfl rfl rfl
  obtain ⟨tables, progress⟩ : ∃ tables, (if out.spent != 0#usize then
      s.tables.step reader extent tape next.reference.input.root else ok s.tables) = .ok tables := by
    split
    · exact ⟨updated, tick⟩
    · exact ⟨s.tables, rfl⟩
  obtain ⟨first, before, _⟩ := Gate.result_witness (count_exact out.first s.tables.closed)
  obtain ⟨last, after, _⟩ := Gate.result_witness (count_exact out.end tables.closed)
  rw [openRoot] at before
  simp only [step, runtime.Component.advance, openRoot, Bool.false_eq_true, ↓reduceIte,
    show 1#usize ≠ 0#usize by decide, ready, bind_ok, counters]
  refine ⟨⟨out, 0#usize, 0#usize, tables.closed, first, last⟩, ⟨tape, tables⟩, ?_⟩
  change Aeneas.Std.bind _ _ = _
  have root : protectedPort.root tape = .ok next.reference.input.root := rfl
  simp only [root, progress, bind_ok, before, after]

end RwLogVerified.Component
