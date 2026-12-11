import RwLogVerified.Runtime.Term.Views

/-! Stack updates and precise work-bounded replay for extracted unification. -/

namespace RwLogVerified.Runtime.Term

open Aeneas Aeneas.Std Result ControlFlow rwlog_term

abbrev KernelState := unify.Unification
abbrev ScanFrame := unify.ScanFrame
abbrev Phase := unify.Phase
abbrev Status := unify.Status

variable {M : Type} (impl : unify.OccursMemo M)

structure MemoLaws (impl : unify.OccursMemo M) (members : M → Set View) : Prop where
  empty : impl.empty ⦃ fresh => members fresh = ∅ ⦄
  contains : ∀ memo candidate, impl.contains memo candidate ⦃ found =>
    found = true ↔ candidate ∈ members memo ⦄
  remember : ∀ memo candidate, impl.remember memo candidate ⦃ updated =>
    members updated = insert candidate (members memo) ⦄
  discardOne : ∀ memo, impl.discard_one memo ⦃ removed updated =>
    if removed then
      ∃ candidate ∈ members memo, members updated = members memo \ {candidate}
    else members memo = ∅ ∧ members updated = ∅ ⦄

def Taken {α : Type} (before : List α) (item : Option α) (after : List α) : Prop :=
  match item with
  | none => before = [] ∧ after = []
  | some top => before = after ++ [top]

theorem take_last_spec {α : Type} (copy : core.marker.Copy α) (stack : alloc.vec.Vec α) :
    unify.take_last copy stack ⦃ item after => Taken stack.val item after.val ⦄ := by
  rw [unify.take_last]
  split
  · have empty : stack.val = [] := List.length_eq_zero_iff.mp (by scalar_tac)
    exact (WP.spec_ok _).mpr ⟨empty, empty⟩
  · step with Usize.sub_spec (x := stack.len) (y := 1#usize) (by scalar_tac) as ⟨topIndex, before⟩
    have inRange : topIndex.val < stack.val.length := by scalar_tac
    step with alloc.vec.Vec.index_usize_spec stack topIndex inRange as ⟨top, read⟩
    have shrink : topIndex.val < stack.length := inRange
    rw [alloc.vec.Vec.resize, ite_eq_left shrink, bind_ok]
    apply (WP.spec_ok _).mpr
    simp only [WP.uncurry', Taken, alloc.vec.Vec.from_val]
    have last : stack.val.length = topIndex.val + 1 := by scalar_tac
    simp only [List.resize, Nat.zero_le, ite_true, Nat.sub_eq_zero_of_le inRange.le,
      List.replicate_zero, List.append_nil, read]
    rw [← List.take_succ_eq_append_getElem inRange, ← last, List.take_length]

inductive Trace (transition : KernelState M → KernelState M → Prop) (start : KernelState M) : Nat → KernelState M → Prop where
  | root : Trace transition start 0 start
  | extend {n : Nat} {current next : KernelState M} (past : Trace transition start n current)
      (edge : transition current next) : Trace transition start (n + 1) next

def Stopped (phase : Phase) (work : Usize) : Prop :=
  match phase with
  | .Done _ => True
  | _ => work.val = 0

def StatusAt (status : Status) (phase : Phase) (work : Usize) : Prop :=
  match phase with
  | .Done finished => status = finished
  | _ => status = .Paused ∧ work.val = 0

private def Progress (valid : KernelState M → Usize → Prop) (transition : KernelState M → KernelState M → Prop)
    (start after : KernelState M) (work remaining : Usize) : Prop :=
  ∃ used, valid after remaining ∧ Trace transition start used after ∧ used + remaining.val = work.val

private theorem resume_loop_spec (valid : KernelState M → Usize → Prop) (transition : KernelState M → KernelState M → Prop)
    (nodes : Slice Node) (start : KernelState M) (work : Usize) (initial : valid start work)
    (each : ∀ state available remaining, remaining.val + 1 = available.val → valid state available →
      unify.Unification.step impl state nodes ⦃ after => valid after remaining ∧ transition state after ⦄) :
    unify.Unification.resume_loop impl start nodes work ⦃ bindings pending occurs phase memo remaining =>
      Progress valid transition start ⟨bindings, pending, occurs, phase, memo⟩ work remaining ∧ Stopped phase remaining ⦄ := by
  rw [unify.Unification.resume_loop]
  apply loop.spec_decr_nat (fun cursor : KernelState M × Usize => cursor.2.val)
    (fun cursor => Progress valid transition start cursor.1 work cursor.2)
  · rintro ⟨current, available⟩ ⟨spent, represented, past, accounted⟩
    dsimp only at represented past accounted ⊢
    rw [unify.Unification.resume_loop.body]
    cases phaseAt : current.phase
    case Done terminal =>
      apply (WP.spec_ok _).mpr
      refine ⟨?_, trivial⟩
      rw [← phaseAt]
      exact ⟨spent, represented, past, accounted⟩
    all_goals
      dsimp only
      step with charge_spec available as ⟨paid, left, consumed, exhausted⟩
      cases paid with
      | false =>
        obtain ⟨same, used⟩ := exhausted rfl
        apply (WP.spec_ok _).mpr
        rw [same]
        simp only [← phaseAt]
        exact ⟨⟨spent, represented, past, accounted⟩, by simpa only [phaseAt, Stopped] using used⟩
      | true =>
        simp only [ite_true]
        have used := consumed rfl
        step with each current available left used represented as ⟨next, warranted, edge⟩
        exact ⟨⟨spent + 1, warranted, .extend past edge, by omega⟩, by omega⟩
  · exact ⟨0, initial, .root, by simp⟩

theorem resume_budget_spec (valid : KernelState M → Usize → Prop) (transition : KernelState M → KernelState M → Prop)
    (nodes : Slice Node) (start : KernelState M) (work : Usize) (initial : valid start work)
    (each : ∀ state available remaining, remaining.val + 1 = available.val → valid state available →
      unify.Unification.step impl state nodes ⦃ after => valid after remaining ∧ transition state after ⦄) :
    unify.Unification.resume impl start nodes work ⦃ status after remaining =>
      (∃ used, valid after remaining ∧ Trace transition start used after ∧ used + remaining.val = work.val) ∧
        StatusAt status after.phase remaining ⦄ := by
  rw [unify.Unification.resume]
  step with resume_loop_spec impl valid transition nodes start work initial each
    as ⟨bindings, pending, occurs, phase, memo, remaining, taken, stopped⟩
  cases phase <;> exact (WP.spec_ok _).mpr ⟨taken, by first | exact rfl | exact ⟨rfl, stopped⟩⟩

theorem resume_spec (valid : KernelState M → Prop) (transition : KernelState M → KernelState M → Prop)
    (nodes : Slice Node) (start : KernelState M) (work : Usize) (initial : valid start)
    (each : ∀ state, valid state → unify.Unification.step impl state nodes ⦃ after => valid after ∧ transition state after ⦄) :
    unify.Unification.resume impl start nodes work ⦃ status after remaining =>
      (∃ used, valid after ∧ Trace transition start used after ∧ used + remaining.val = work.val) ∧
        StatusAt status after.phase remaining ⦄ :=
  resume_budget_spec impl (fun state _ => valid state) transition nodes start work initial
    (fun state _ _ _ known => each state known)

end RwLogVerified.Runtime.Term
