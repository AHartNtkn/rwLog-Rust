import RwLogVerified.DirectReference.ReadOrder
import RwLogVerified.DirectReference.ReadTerm
import RwLogVerified.DirectReference.GuardCredit

/-! The protected readback's actual credits decrease a finite measure:
pending tree work, then the remaining scan in the current small array. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result RwLog rwlog_certificate rwlog_certificate.rwlog_term
open Runtime.Term (Node View)

def frameWork (rank : View → Nat) : readback.Frame → Nat
  | .Visit view => 8 * rank view + 1
  | .Apply _ => 3

def frameStackWork (rank : View → Nat) (stack : List readback.Frame) : Nat :=
  (stack.map (frameWork rank)).sum

@[simp] theorem frameStackWork_put (rank : View → Nat) (stack : List readback.Frame) (frame : readback.Frame) :
    frameStackWork rank (stack ++ [frame]) = frameStackWork rank stack + frameWork rank frame := by
  simp [frameStackWork]

def nodeWork (rank : View → Nat) (state : readback.Reifier) : Nat :=
  frameStackWork rank state.stack.val + match state.phase with
  | .Stack => 0
  | .Memo v _ => 8 * rank v
  | .Inspect _ v => 8 * rank v
  | .Variable _ _ _ => 3
  | .Append _ _ => 2

def cursorWork (state : readback.Reifier) : Nat :=
  match state.phase with
  | .Memo _ index => state.memo.val.length - index.val + 1
  | .Variable _ _ index => state.names.val.length - index.val + 1
  | _ => 0

def readWork (rank : View → Nat) (state : readback.Reifier) : Nat × Nat :=
  (nodeWork rank state, cursorWork state)

def ReadLess : (Nat × Nat) → (Nat × Nat) → Prop := Prod.Lex (· < ·) (· < ·)

theorem read_less_wellFounded : WellFounded ReadLess := (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf

private theorem less_nodes {rank : View → Nat} {before after : readback.Reifier}
    (lower : nodeWork rank after < nodeWork rank before) : ReadLess (readWork rank after) (readWork rank before) :=
  .left _ _ lower

private theorem less_cursor {rank : View → Nat} {before after : readback.Reifier}
    (same : nodeWork rank after = nodeWork rank before) (lower : cursorWork after < cursorWork before) :
    ReadLess (readWork rank after) (readWork rank before) := by
  unfold readWork
  rw [same]
  exact .right _ lower

private theorem pop_run {A : Type} (copy : core.marker.Copy A) (stack : alloc.vec.Vec A) :
    readback.take_last copy stack ⦃ item result =>
      Runtime.Term.Taken stack.val item result.val ⦄ := by
  have same : readback.take_last copy stack = rwlog_term.direct.take_last copy stack := by
    unfold readback.take_last rwlog_term.direct.take_last alloc.vec.Vec.is_empty
    simp only [bind_ok]
    by_cases empty : stack.val.length = 0
    · have zero : stack.len = 0#usize := UScalar.eq_of_val_eq (by simpa using empty)
      simp [empty]
    · have nonzero : stack.len ≠ 0#usize := by
        intro zero
        exact empty (by simpa using congrArg (fun n : Usize => n.val) zero)
      simp [nonzero, empty]
  rw [same]
  exact Runtime.Term.take_last_spec copy stack

private theorem stack_work_decreases (ctx : ReadContext) (rank : View → Nat)
    (state : readback.Reifier) (nodes : alloc.vec.Vec Node) (phase : state.phase = .Stack) :
    state.step ctx.scope ctx.source nodes ⦃ event after _ =>
      event = .Pending → ReadLess (readWork rank after) (readWork rank state) ⦄ := by
  simp only [readback.Reifier.step, phase]
  step with pop_run readback.Frame.Insts.CoreMarkerCopy state.stack as ⟨frame, retained, popped⟩
  cases frame with
  | none =>
    step with pop_run core.marker.CopyUsize state.values as ⟨result, _, _⟩
    cases result <;> simp
  | some frame =>
    simp only [Runtime.Term.Taken] at popped
    cases frame with
    | Visit root =>
      refine (WP.spec_ok _).mpr (fun _ => less_nodes ?_)
      simp [nodeWork, phase, popped, frameWork]
    | Apply root =>
      step with pop_run core.marker.CopyUsize state.values as ⟨right, values, _⟩
      cases right with
      | none => simp
      | some x =>
        step with pop_run core.marker.CopyUsize values as ⟨left, _, _⟩
        cases left with
        | none => simp
        | some f =>
          refine (WP.spec_ok _).mpr (fun _ => less_nodes ?_)
          simp [nodeWork, phase, popped, frameWork]

private theorem memo_work_decreases (ctx : ReadContext) (rank : View → Nat)
    (state : readback.Reifier) (nodes : alloc.vec.Vec Node) (root : View) (index : Usize)
    (phase : state.phase = .Memo root index) (positive : 0 < rank root)
    (room : TermRoom state nodes) :
    state.step ctx.scope ctx.source nodes ⦃ event after _ =>
      event = .Pending → ReadLess (readWork rank after) (readWork rank state) ⦄ := by
  simp only [readback.Reifier.step, phase]
  rw [Runtime.Term.slice_get_list, Runtime.Term.deref_list, bind_ok]
  cases loaded : state.memo.val[index.val]? with
  | none =>
    refine (WP.spec_ok _).mpr (fun _ => less_cursor ?_ ?_)
    · simp [nodeWork, phase]
    · simp [cursorWork, phase]
  | some pair =>
    obtain ⟨key, handle⟩ := pair
    have earlier := (List.getElem?_eq_some_iff.mp loaded).1
    change (if key.term = root.term then
      if key.offset = root.offset then do
        let v ← alloc.vec.Vec.push state.values handle
        ok (readback.TermStep.Pending, { state with phase := .Stack, values := v }, nodes)
      else do
        let i ← index + 1#usize
        ok (readback.TermStep.Pending, { state with phase := .Memo root i }, nodes)
      else do
        let i ← index + 1#usize
        ok (readback.TermStep.Pending, { state with phase := .Memo root i }, nodes)) ⦃
      event after recent => event = .Pending → ReadLess (readWork rank after) (readWork rank state) ⦄
    split
    · split
      · step with alloc.vec.Vec.push_spec state.values handle room.values as ⟨_, _⟩
        intro _
        apply less_nodes
        simp [nodeWork, phase]
        omega
      · step with UScalar.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, moved⟩
        intro _
        apply less_cursor
        · simp [nodeWork, phase]
        · simp [cursorWork, phase]
          scalar_tac
    · step with UScalar.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, moved⟩
      intro _
      apply less_cursor
      · simp [nodeWork, phase]
      · simp [cursorWork, phase]
        scalar_tac

private theorem inspect_work_decreases (ctx : ReadContext) (rank : View → Nat)
    (state : readback.Reifier) (nodes : alloc.vec.Vec Node) (root current : View) (p : Pat)
    (phase : state.phase = .Inspect root current) (order : ReadOrder ctx rank)
    (arena : Keeps ctx.base nodes.deref) (source : ctx.Input current p) (room : TermRoom state nodes) :
    state.step ctx.scope ctx.source nodes ⦃ event after _ =>
      event = .Pending → ReadLess (readWork rank after) (readWork rank state) ⦄ := by
  have positive := order.positive source
  simp only [readback.Reifier.step, phase]
  step with inspect_order_spec ctx nodes.deref current p rank order arena source as ⟨outcome, measured⟩
  cases outcome with
  | none => simp
  | some hop =>
    cases hop with
    | Link next =>
      refine (WP.spec_ok _).mpr (fun _ => less_nodes ?_)
      change rank next < rank current at measured
      simp [nodeWork, phase]
      omega
    | Ready head =>
      cases head with
      | Var _ | Sym _ =>
        refine (WP.spec_ok _).mpr (fun _ => less_nodes ?_)
        simp [nodeWork, phase]
        omega
      | App left right =>
        have stackRoom := room.stack
        change rank left + rank right < rank current at measured
        dsimp only
        step with alloc.vec.Vec.push_spec state.stack (.Apply root) (by scalar_tac) as ⟨applyStack, applied⟩
        step with alloc.vec.Vec.push_spec applyStack (.Visit right) (by rw [applied]; simp; scalar_tac) as ⟨rightStack, addedRight⟩
        step with alloc.vec.Vec.push_spec rightStack (.Visit left) (by rw [addedRight, applied]; simp; scalar_tac) as ⟨leftStack, addedLeft⟩
        intro _
        apply less_nodes
        simp only [nodeWork, phase, addedLeft, addedRight, applied, frameStackWork_put, frameWork, Nat.add_zero]
        omega

/-- Every pending result of the stock-extracted term reifier makes finite
progress on the actual stored work. -/
theorem reifier_work_decreases (ctx : ReadContext) (rank : View → Nat) (order : ReadOrder ctx rank)
    (state : readback.Reifier) (nodes : alloc.vec.Vec Node) (target : Pat)
    (ready : ReifierAt ctx state nodes.deref target) (room : TermRoom state nodes) :
    state.step ctx.scope ctx.source nodes ⦃ event after _ =>
      event = .Pending → ReadLess (readWork rank after) (readWork rank state) ⦄ := by
  obtain ⟨values, _, interpreted⟩ := ready.pending
  cases phase : state.phase with
  | Stack => exact stack_work_decreases ctx rank state nodes phase
  | Memo root index =>
    simp only [PhaseAt, phase] at interpreted
    obtain ⟨_, input, _, _⟩ := interpreted
    exact memo_work_decreases ctx rank state nodes root index phase (order.positive input) room
  | Inspect root current =>
    simp only [PhaseAt, phase] at interpreted
    obtain ⟨p, _, input, _⟩ := interpreted
    exact inspect_work_decreases ctx rank state nodes root current p phase order ready.keepBase input room
  | Variable root raw index =>
    simp only [PhaseAt, phase] at interpreted
    obtain ⟨_, _, active⟩ := interpreted
    apply WP.spec_mono (variable_step_spec state ctx nodes root raw index phase active ready.alphaDistinct room.names)
    rintro ⟨event, after, recent⟩ ⟨rfl, _, effect⟩ _
    cases effect with
    | resolve names _ _ _ =>
      apply less_nodes
      simp [nodeWork, phase]
    | search next moved _ =>
      apply less_cursor
      · simp [nodeWork, phase]
      · have earlier : index.val < state.names.val.length := by
          have nextActive := ‹AlphaCursor _ _ _›.1
          scalar_tac
        simp [cursorWork, phase]
        scalar_tac
  | Append root node =>
    simp only [PhaseAt, phase] at interpreted
    obtain ⟨p, _, _, meaning⟩ := interpreted
    apply WP.spec_mono (append_step_spec ctx state nodes root node p phase ready.topological meaning
      room.nodes room.memo room.values)
    rintro ⟨event, after, recent⟩ ⟨rfl, effect⟩ _
    apply less_nodes
    rw [effect.reifier]
    simp [nodeWork, phase]

end RwLogVerified.DirectReference
