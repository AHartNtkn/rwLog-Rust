import RwlogDriver.Funs
import RwLogVerified.CombinedService
import RwLogVerified.RelationalSource

/-! Readout of the protected prefix and the optional exact family. -/
namespace RwLogVerified.Factor

open Aeneas Aeneas.Std Result rwlog_driver family
open scoped Classical

theorem exact_iff {c : family.Cell} {b : Bool} (ran : rwlog_driver.Cell.exact c = .ok b) :
    b = true ↔ c ≠ .Open := by
  cases c <;> cases b <;> simp_all [rwlog_driver.Cell.exact]

/-- An exact empty cell closes the query but occupies no answer slot. -/
private theorem width_eq (c : family.Cell) :
    rwlog_driver.Cell.width c = .ok (if c ≠ .Open ∧ c ≠ .Empty then 1#u128 else 0#u128) := by
  cases c <;> simp [rwlog_driver.Cell.width]

/-- Widening the protected prefix leaves room for a single family even
when every machine-word row index below the final position is in use. -/
theorem count_exact (c : family.Cell) (rows : Usize) :
    rwlog_driver.Cell.count c rows ⦃ total =>
      total.val = if c ≠ .Open ∧ c ≠ .Empty then rows.val + 1 else rows.val ⦄ := by
  have space : Usize.max + 1 ≤ U128.max := by
    rcases Usize.bounds_eq with bound | bound <;>
      simp only [bound, U32.max_eq, U64.max_eq, U128.max_eq] <;> omega
  have limit : rows.val ≤ Usize.max := by scalar_tac
  have fits : rows.val ≤ UScalar.max .U128 := by
    rw [show UScalar.max .U128 = U128.max by simp [U128.max, U128.numBits]]
    omega
  unfold rwlog_driver.Cell.count
  step with UScalar.cast_inBounds_spec .U128 rows fits as ⟨base, widened⟩
  rw [width_eq, bind_ok]
  split <;> step <;> scalar_tac

/-- The family, when present, follows every protected row. No other
position after the prefix denotes an answer. -/
theorem entry_exact (c : family.Cell) (rows index : Usize) :
    rwlog_driver.Cell.entry c rows index = .ok
      (if index < rows then .Row index
       else if index = rows ∧ c ≠ .Open ∧ c ≠ .Empty then .Family c else .Missing) := by
  unfold rwlog_driver.Cell.entry
  by_cases prior : index < rows
  · simp [prior]
  by_cases last : index = rows
  · subst index
    by_cases present : c ≠ .Open ∧ c ≠ .Empty <;> simp [width_eq, present]
  · simp [prior, last]

theorem family_entry {c : family.Cell} (has : c ≠ .Open) (nonempty : c ≠ .Empty) (rows : Usize) :
    rwlog_driver.Cell.entry c rows rows = .ok (.Family c) := by
  simp [entry_exact, has, nonempty]

end RwLogVerified.Factor

/-! The production instances for the extracted public cursor. -/
namespace RwLogVerified.Factor

open Aeneas Aeneas.Std rwlog_certificate rwlog_driver family
open CombinedService (PlanTape protectedPort relationalPort protectedState)

def reader : family.Source PlanTape where
  record s := s.admitted.protected.plan_record
  terms s := .ok s.admitted.protected.reference.input.terms.deref
  ground s := .ok s.admitted.protected.reference.input.term_ground.deref

def counters : Counters PlanTape gate.Advance where
  counters _ r := .ok (r.spent, r.first, r.end)

abbrev State := rwlog_driver.Query PlanTape RelationalAdvance.State
abbrev Report := Receipt gate.Advance
abbrev start := rwlog_driver.Query.start protectedPort reader counters relationalPort
abbrev advance := rwlog_driver.Query.advance protectedPort reader counters relationalPort
abbrev result := rwlog_driver.Query.result protectedPort reader counters relationalPort
def gateState (s : State) := protectedState s.cursor
def inputOf (s : State) := (gateState s).reference.input

structure Transition (s t : State) (work : Usize) (out : Report) : Prop where
  served : ∃ grant : Usize, grant.val ≤ work.val ∧
    Cursor.advance protectedPort relationalPort s.cursor grant =
      .ok ((out.reference, out.probes, out.reuses), t.cursor)
  stable : inputOf t = inputOf s
  budget : out.reference.spent.val ≤ work.val
  progress : s.table.cells.len ≤ (inputOf s).root → out.reference.spent.val ≠ 0 →
    out.reference.spent.val = 1 ∧ s.table.step reader t.cursor.gate = .ok t.table
  idle : (¬ s.table.cells.len ≤ (inputOf s).root ∨ out.reference.spent.val = 0) → t.table = s.table
  observation : ∃ old new, result s = .ok old ∧ result t = .ok new ∧
    (out.exact = true ↔ new ≠ .Open) ∧
    rwlog_driver.Cell.count old (gateState s).published.len = .ok out.first ∧
    rwlog_driver.Cell.count new (gateState t).published.len = .ok out.end ∧
    out.reference.status = (gateState t).status

inductive Run : State → Nat → State → Prop where
  | stop (s : State) : Run s 0 s
  | more {s m t : State} {work : Usize} {out : Report} {spent : Nat}
      (call : advance s work = .ok (out, m)) (rest : Run m spent t) :
      Run s (out.reference.spent.val + spent) t
end RwLogVerified.Factor

/-! Work, table progress and published observations of one extracted advance. -/
namespace RwLogVerified.Factor

open Aeneas Aeneas.Std Result rwlog_certificate rwlog_driver family
open CombinedService (protectedPort relationalPort protectedState)
open SourceCertificate (returnedBind)

private theorem grant_bound {ready : Bool} {next root work grant : Usize}
    (ran : (if ready then ok 0#usize else if next ≤ root then
      if work != 0#usize then ok 1#usize else ok work else ok work) = .ok grant) :
    grant.val ≤ work.val ∧ (next ≤ root → grant.val ≤ 1) := by
  simp only [bne_iff_ne] at ran
  split_ifs at ran <;> cases Result.ok_injective ran <;> scalar_tac

private theorem root_at (s : State) :
    protectedPort.root s.cursor.gate = .ok (inputOf s).root := rfl

private theorem result_at {s : State} {value : family.Cell}
    (seen : s.table.cell (inputOf s).root = .ok value) : result s = .ok value := by
  rw [result, rwlog_driver.Query.result, root_at, bind_ok]
  exact seen

private theorem advance_effects {s t : State} {work : Usize} {out : Report}
    (call : advance s work = .ok (out, t)) :
    Transition s t work out ∧ (result s ≠ .ok .Open → out.reference.spent.val = 0) ∧
    (work.val ≠ 0 → result s = .ok .Open →
      0 < out.reference.spent.val ∨ (gateState t).status ≠ .Pending) := by
  rw [advance, rwlog_driver.Query.advance, root_at, bind_ok] at call
  obtain ⟨old, original, call⟩ := returnedBind call
  rw [family.Table.len, bind_ok] at call
  obtain ⟨ready, checked, call⟩ := returnedBind call
  obtain ⟨grant, granted, call⟩ := returnedBind call
  obtain ⟨within, limited⟩ := grant_bound granted
  obtain ⟨⟨⟨reference, probes, reuses⟩, cursor⟩, served, call⟩ := returnedBind call
  obtain ⟨available, _, gated⟩ := (CombinedService.advance_phases served).gated
  have stable := Gate.advance_keeps_input gated
  have spent := (Gate.advance_portfolio_credits gated).2.1
  obtain ⟨_, trace, first, last, status⟩ := Gate.advance_trace gated
  simp only [counters, bind_ok] at call
  obtain ⟨table, stepped, call⟩ := returnedBind call
  obtain ⟨new, current, call⟩ := returnedBind call
  obtain ⟨flag, tested, call⟩ := returnedBind call
  obtain ⟨fromIndex, counted, call⟩ := returnedBind call
  obtain ⟨toIndex, recounted, call⟩ := returnedBind call
  cases Result.ok_injective call
  constructor
  case right =>
    constructor
    · intro closed
      have yes : ready = true := (exact_iff checked).mpr (by
        intro empty
        exact closed (empty ▸ result_at original))
      rw [ite_eq_left yes] at granted
      cases Result.ok_injective granted
      exact Nat.eq_zero_of_le_zero spent
    intro unit notExact
    have isOpen := Result.ok_injective ((result_at original).symm.trans notExact)
    have notReady : ready ≠ true := fun yes => (exact_iff checked).mp yes isOpen
    have positive : 0 < grant.val := by
      have nonzero : work ≠ 0#usize := by scalar_tac
      simp [notReady, nonzero] at granted
      split at granted <;> cases Result.ok_injective granted <;> scalar_tac
    rcases trace.summary.2.2.2.1 with full | done
    · change grant.val ≤ reference.spent.val at full
      exact .inl (positive.trans_le full)
    · exact .inr done
  refine ⟨⟨grant, within, served⟩, stable, spent.trans within, ?_, ?_, ?_⟩
  · intro active positive
    change reference.spent.val ≠ 0 at positive
    have nonzero : reference.spent ≠ 0#usize := by scalar_tac
    have one := spent.trans (limited active)
    refine ⟨show reference.spent.val = 1 by omega, ?_⟩
    simpa only [ite_eq_left active, bne_iff_ne, ite_eq_left nonzero] using stepped
  · rintro (finished | idle)
    · rw [ite_eq_right finished] at stepped
      exact (Result.ok_injective stepped).symm
    · have zero : reference.spent = 0#usize := UScalar.eq_of_val_eq idle
      simp only [zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ite_self] at stepped
      exact (Result.ok_injective stepped).symm
  · refine ⟨old, new, result_at original, result_at ?_, exact_iff tested, ?_, ?_, status⟩
    · change table.cell (protectedState cursor).reference.input.root = .ok new
      rw [stable]
      exact current
    · rw [show reference.first = (protectedState s.cursor).published.len from
        UScalar.eq_of_val_eq (first.trans (alloc.vec.Vec.len_val _).symm)] at counted
      exact counted
    · rw [show reference.end = (protectedState cursor).published.len from
        UScalar.eq_of_val_eq (last.trans (alloc.vec.Vec.len_val _).symm)] at recounted
      exact recounted

theorem advance_transition {s t : State} {work : Usize} {out : Report}
    (call : advance s work = .ok (out, t)) : Transition s t work out :=
  (advance_effects call).1

theorem paid_service {s t : State} {out : Report} {work : Usize}
    (call : advance s work = .ok (out, t)) (positive : work.val ≠ 0)
    (notExact : result s = .ok .Open) :
    0 < out.reference.spent.val ∨ (gateState t).status ≠ .Pending :=
  (advance_effects call).2.2 positive notExact

/-- An open root can only spend less than its single credit on a terminal gate. -/
theorem unit_service {s t : State} {out : Report}
    (call : advance s 1#usize = .ok (out, t)) (notExact : result s = .ok .Open) :
    out.reference.spent.val = 1 ∨ (gateState t).status ≠ .Pending := by
  have limit : out.reference.spent.val ≤ 1 := (advance_transition call).budget
  exact (paid_service call (by decide) notExact).imp_left (fun _ => by omega)

theorem sealed_cost {s t : State} {out : Report} {work : Usize}
    (call : advance s work = .ok (out, t)) (closed : result s ≠ .ok .Open) :
    out.reference.spent.val = 0 :=
  (advance_effects call).2.1 closed

end RwLogVerified.Factor

/-! Totality of the extracted family driver. The only growing store is the cell table. -/
namespace RwLogVerified.Factor

open Aeneas Aeneas.Std Result rwlog_driver family

private abbrev Total {α : Type} (op : Result α) := ∃ value, op = .ok value

private theorem total_bind {α β : Type} {op : Result α} {next : α → Result β}
    (first : Total op) (rest : ∀ x, Total (next x)) : Total (Std.bind op next) := by
  obtain ⟨x, got⟩ := first
  rw [got, bind_ok]
  exact rest x

private theorem read_total (cells : Slice Cell) (i : Usize) : Total (family.read cells i) := by
  simp only [family.read, StorageRead.read_slice, bind_ok]
  split <;> exact ⟨_, rfl⟩

private theorem union_total (a b : Cell) : Total (a.union b) := by
  unfold family.Cell.union
  repeat' first | exact ⟨_, rfl⟩ | split

private theorem compose_total (a b : Cell) (i : Usize) : Total (a.compose i b) := by
  unfold family.Cell.compose
  repeat' first | exact ⟨_, rfl⟩ | split

private theorem restrict_total (x y : Usize) (c : Cell) : Total (family.restrict x y c) := by
  unfold family.restrict
  repeat' first | exact ⟨_, rfl⟩ | simp only [bind_ok] | split

private theorem meet_total (a b : Cell) : Total (family.meet a b) := by
  unfold family.meet
  repeat' first | exact ⟨_, rfl⟩ | apply restrict_total | split

private theorem probe_total (p : Probe) (terms : Slice (U8 × Usize × Usize)) (cells : Slice Cell) :
    Total (p.step terms cells) := by
  obtain ⟨⟨x, y⟩, base, current, layer⟩ := p
  simp only [Probe.step, StorageRead.read_slice, bind_ok]
  repeat' first | exact ⟨_, rfl⟩ | (apply total_bind (read_total _ _); intro v) | (casesm* (_ × _); try simp) | split

set_option maxHeartbeats 800000 in
private theorem leaf_total (terms : Slice (U8 × Usize × Usize)) (flags : Slice Bool) (x y : Usize) :
    Total (family.leaf terms flags x y) := by
  simp only [family.leaf, StorageRead.read_slice, bind_ok]
  repeat' first | exact ⟨_, rfl⟩ | (casesm* (_ × _); try simp) | split

private theorem lower_total (cells : Slice Cell) (terms : Slice (U8 × Usize × Usize))
    (flags : Slice Bool) (record : RelationalSource.Record) :
    Total (family.lower cells terms flags record) := by
  obtain ⟨op, x, y, first, last⟩ := record
  obtain ⟨left, readL⟩ := read_total cells x
  obtain ⟨right, readR⟩ := read_total cells y
  obtain ⟨_, leaf⟩ := leaf_total terms flags x y
  obtain ⟨_, union⟩ := union_total left right
  obtain ⟨_, compose⟩ := compose_total left right x
  obtain ⟨_, meet⟩ := meet_total left right
  simp [family.lower, readL, readR, leaf, union, compose, meet]
  split <;> try exact ⟨_, rfl⟩
  · split <;> exact ⟨_, rfl⟩
  · cases left <;> simp [family.Cell.converse]

private theorem push_total (cells : alloc.vec.Vec Cell) (value : Cell)
    (room : cells.val.length < Usize.max) : Total (cells.push value) := by
  have spec := alloc.vec.Vec.push_spec cells value room
  generalize cells.push value = op at spec ⊢
  induction op using Result.cases with
  | ret _ => exact ⟨_, rfl⟩
  | vis _ _ | div => simp at spec

/-- A table step needs at most one free cell, including after a suspended probe. -/
theorem step_total (s : State) (t : CombinedService.State)
    (room : s.table.cells.val.length < Usize.max) :
    ∃ a, s.table.step reader t.gate = .ok a := by
  simp only [family.Table.step, reader, RelationalSource.plan_record_exact, bind_ok]
  apply total_bind
  · split
    · split
      · exact ⟨_, rfl⟩
      · apply lower_total
    · apply probe_total
  · intro d
    cases d with
    | Done c =>
      obtain ⟨_, pushed⟩ := push_total s.table.cells c room
      simp only [pushed, bind_ok]
      exact ⟨_, rfl⟩
    | More _ => exact ⟨_, rfl⟩

end RwLogVerified.Factor
