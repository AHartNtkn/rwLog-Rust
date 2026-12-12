import RwLogVerified.DirectReference.ReadDriver

/-! Exact appends, duplicate detection, and finite scan work of the native
guard cursor. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open Runtime.Term (Node View)

structure GuardScanning (reader : readback.Readback) (guards : alloc.vec.Vec Usize)
    (term scan : Usize) : Prop where
  active : reader.append_guard = some (term, scan)
  afterStart : reader.row.first_guard.val ≤ scan.val
  beforeEnd : scan.val ≤ guards.val.length
  absent : ∀ i, reader.row.first_guard.val ≤ i → i < scan.val → guards.val[i]? ≠ some term

inductive GuardCredit (reader : readback.Readback) (guards : alloc.vec.Vec Usize)
    (term scan : Usize) : readback.Readback → alloc.vec.Vec Usize → Prop where
  | append {recent} : recent.val = guards.val ++ [term] →
      GuardCredit reader guards term scan { reader with append_guard := none } recent
  | duplicate : guards.val[scan.val]? = some term →
      GuardCredit reader guards term scan { reader with append_guard := none } guards
  | search (next : Usize) : next.val = scan.val + 1 →
      GuardScanning { reader with append_guard := some (term, next) } guards term next →
      GuardCredit reader guards term scan { reader with append_guard := some (term, next) } guards

/-- A physical guard credit either appends the exact handle, observes the
same handle already in this row, or increments the checked scan cursor. -/
theorem guard_credit_spec (reader : readback.Readback) (input : machine.Input)
    (nodes : alloc.vec.Vec Node) (guards : alloc.vec.Vec Usize) (term scan : Usize)
    (state : GuardScanning reader guards term scan) (room : guards.val.length < Usize.max) :
    reader.step input nodes guards ⦃ event after recent kept =>
      event = .Pending ∧ recent = nodes ∧ GuardCredit reader guards term scan after kept ⦄ := by
  simp only [readback.Readback.step, state.active]
  change (if scan = guards.len then
      do let appended ← alloc.vec.Vec.push guards term
         ok (readback.ReadStep.Pending, { reader with append_guard := none }, nodes, appended)
    else do
      let found ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) guards scan
      if found = term then ok (readback.ReadStep.Pending, { reader with append_guard := none }, nodes, guards)
      else do
        let next ← scan + 1#usize
        ok (readback.ReadStep.Pending, { reader with append_guard := some (term, next) }, nodes, guards)) ⦃
    event after recent kept => event = .Pending ∧ recent = nodes ∧ GuardCredit reader guards term scan after kept ⦄
  split
  · step with alloc.vec.Vec.push_spec guards term room as ⟨recent, appended⟩
    exact .append appended
  · rename_i notEnd
    have inside : scan.val < guards.val.length := Nat.lt_of_le_of_ne state.beforeEnd
      (fun equal => notEnd (UScalar.eq_of_val_eq equal))
    step with alloc.vec.Vec.index_usize_spec guards scan inside as ⟨found, read⟩
    split
    · rename_i same
      exact (WP.spec_ok _).mpr ⟨rfl, rfl, .duplicate ((List.getElem?_eq_getElem inside).trans (congrArg some (read.symm.trans same)))⟩
    · rename_i different
      step with UScalar.add_spec (x := scan) (y := 1#usize) (by scalar_tac) as ⟨next, increment⟩
      refine .search next (by scalar_tac) ⟨rfl, ?_, by scalar_tac, ?_⟩
      · change reader.row.first_guard.val ≤ next.val
        have lower := state.afterStart
        scalar_tac
      · intro i lower upper present
        by_cases earlier : i < scan.val
        · exact state.absent i lower earlier present
        · have same : i = scan.val := by scalar_tac
          subst i
          exact different (read.trans (Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans present)))

inductive ReadRun (input : machine.Input) :
    readback.Readback → alloc.vec.Vec Node → alloc.vec.Vec Usize → Nat →
    readback.Readback → alloc.vec.Vec Node → alloc.vec.Vec Usize → Prop where
  | root (reader nodes guards) : ReadRun input reader nodes guards 0 reader nodes guards
  | step {initial nodes guards n before work stored after recent retained} :
      ReadRun input initial nodes guards n before work stored →
      before.step input work stored = .ok (.Pending, after, recent, retained) →
      ReadRun input initial nodes guards (n + 1) after recent retained

theorem ReadRun.append {input : machine.Input} {first middle last : readback.Readback}
    {nodes midNodes outNodes : alloc.vec.Vec Node} {guards midGuards outGuards : alloc.vec.Vec Usize} {a b : Nat}
    (prior : ReadRun input first nodes guards a middle midNodes midGuards)
    (later : ReadRun input middle midNodes midGuards b last outNodes outGuards) :
    ReadRun input first nodes guards (a + b) last outNodes outGuards := by
  induction later with
  | root => simpa using prior
  | step _ physical ih => exact ih.step physical

theorem read_result {A : Type} {computation : Result A} {P : A → Prop}
    (checked : computation ⦃ P ⦄) : ∃ output, computation = .ok output ∧ P output := by
  cases computation with
  | ret value => exact ⟨value, rfl, (WP.spec_ok _).mp checked⟩
  | vis effect k => exact ((WP.spec_vis effect k).mp checked).elim
  | div => exact (WP.spec_div.mp checked).elim

/-- The duplicate scan pauses after at most one credit per remaining retained
guard plus its terminal append. This counts actual Rust cursor steps. -/
theorem guard_scan_finishes (reader : readback.Readback) (input : machine.Input)
    (nodes : alloc.vec.Vec Node) (guards : alloc.vec.Vec Usize) (term scan : Usize)
    (growing : GuardScanning reader guards term scan) (room : guards.val.length < Usize.max) :
    ∃ credits recent, credits ≤ guards.val.length - scan.val + 1 ∧
      ReadRun input reader nodes guards credits { reader with append_guard := none } nodes recent ∧
      (recent.val = guards.val ++ [term] ∨
        recent = guards ∧ ∃ i, reader.row.first_guard.val ≤ i ∧ guards.val[i]? = some term) := by
  let Claim (left : Nat) := ∀ (now : readback.Readback) (cursor : Usize),
    GuardScanning now guards term cursor → guards.val.length - cursor.val = left →
    ∃ credits recent, credits ≤ left + 1 ∧
      ReadRun input now nodes guards credits { now with append_guard := none } nodes recent ∧
      (recent.val = guards.val ++ [term] ∨
        recent = guards ∧ ∃ i, now.row.first_guard.val ≤ i ∧ guards.val[i]? = some term)
  have iterate (left : Nat) : Claim left := by
    induction left using Nat.strong_induction_on with
    | h left ih =>
      intro now cursor state remaining
      obtain ⟨⟨event, after, n, retained⟩, actual, reported, sameNodes, effect⟩ :=
        read_result (guard_credit_spec now input nodes guards term cursor state room)
      subst event
      subst n
      cases effect with
      | append stored => exact ⟨1, _, by omega, (ReadRun.root _ _ _).step actual, .inl stored⟩
      | duplicate read =>
        exact ⟨1, _, by omega, (ReadRun.root _ _ _).step actual, .inr ⟨rfl, cursor.val, state.afterStart, read⟩⟩
      | search next increment scanning =>
        have bound : guards.val.length - next.val < left := by
          have le := scanning.beforeEnd
          omega
        obtain ⟨credits, recent, finite, execution, preserved⟩ :=
          ih _ bound _ next scanning rfl
        have first : ReadRun input now nodes guards 1 _ nodes guards := (ReadRun.root _ _ _).step actual
        exact ⟨1 + credits, recent, by omega, first.append execution, preserved⟩
  exact iterate _ reader scan growing rfl

end RwLogVerified.DirectReference
