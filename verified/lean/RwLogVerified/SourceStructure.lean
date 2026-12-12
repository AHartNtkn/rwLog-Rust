import RwLogVerified.NativeValidationEntry
import RwLogVerified.GraphStack

/-! The semantics of the concrete source scanner used at the public start boundary. -/

open Aeneas Aeneas.Std Result

namespace RwLogVerified.NativeSourceStack

/-- The validation extraction emits its own nominal type for the shared Rust stack.
    Its operation equations let the existing lowering-stack proofs apply. -/
abbrev Stack := rwlog_validation_source.rwlog_graph.lowering.Stack

private abbrev toLegacy {T : Type} (stack : Stack T) : GraphStack.Stack T :=
  ⟨stack.slots, stack.used⟩

private abbrev fromLegacy {T : Type} (stack : GraphStack.Stack T) : Stack T :=
  ⟨stack.slots, stack.used⟩

abbrev StackAt {T : Type} (stack : Stack T) (items : List T) : Prop :=
  GraphStack.StackAt (toLegacy stack) items

private theorem push_eq {T : Type} (stack : Stack T) (item : T) :
    rwlog_validation_source.rwlog_graph.lowering.stack_push stack item = (do
      let out ← rwlog_native_graph.lowering.stack_push (toLegacy stack) item
      ok (fromLegacy out)) := by
  unfold rwlog_validation_source.rwlog_graph.lowering.stack_push rwlog_native_graph.lowering.stack_push
  simp only [Aeneas.Std.bind_assoc, bind_ok]

private theorem pop_eq {T : Type} (stack : Stack T) :
    rwlog_validation_source.rwlog_graph.lowering.stack_pop stack = (do
      let (item, out) ← rwlog_native_graph.lowering.stack_pop (toLegacy stack)
      ok (item, fromLegacy out)) := by
  unfold rwlog_validation_source.rwlog_graph.lowering.stack_pop rwlog_native_graph.lowering.stack_pop
  by_cases empty : stack.used = 0#usize
  · simp only [empty, ite_true, bind_ok]
    cases stack
    rfl
  · simp only [empty, ite_false, Aeneas.Std.bind_assoc]
    congr 1
    funext count
    congr 1
    funext cell
    rcases cell with ⟨item, write⟩
    change ok ((item, ⟨write none, count⟩) : Option T × Stack T) =
      Aeneas.Std.bind (ok ((item, ⟨write none, count⟩) : Option T × GraphStack.Stack T))
        (fun pair => ok (pair.1, fromLegacy pair.2))
    rw [bind_ok]

theorem stack_push_spec {T : Type} (stack : Stack T) (item : T) (items : List T)
    (known : StackAt stack items) (room : items.length < Usize.max) :
    rwlog_validation_source.rwlog_graph.lowering.stack_push stack item ⦃ next => StackAt next (item :: items) ⦄ := by
  rw [push_eq]
  refine WP.spec_bind (GraphStack.stack_push_spec (toLegacy stack) item items known room) ?_
  intro next h
  cases next
  exact (WP.spec_ok _).mpr h

theorem stack_pop_spec {T : Type} (stack : Stack T) (items : List T) (known : StackAt stack items) :
    rwlog_validation_source.rwlog_graph.lowering.stack_pop stack ⦃ out =>
      match items with
      | [] => out.1 = none ∧ StackAt out.2 []
      | top :: tail => out.1 = some top ∧ StackAt out.2 tail ⦄ := by
  rw [pop_eq]
  refine WP.spec_bind (GraphStack.stack_pop_spec (toLegacy stack) items known) ?_
  rintro ⟨item, ⟨slots, used⟩⟩ h
  cases items <;> exact (WP.spec_ok _).mpr h

end RwLogVerified.NativeSourceStack

open Aeneas Aeneas.Std Result ControlFlow alloc.vec RwLog
open rwlog_validation_source
open rwlog_validation_source.rwlog_graph

namespace RwLogVerified.NativeValidationEntry

open NativeSourceStack (Stack StackAt stack_push_spec stack_pop_spec)
open rwlog_native_graph

abbrev RawTerm := source.SourceTerm

def term (raw : RawTerm) : Pat :=
  match raw with
  | .Var index => .var index.val
  | .Sym spelling => .sym spelling
  | .App f argument => .app (term f) (term argument)

def termCost : RawTerm → Nat
  | .Var _ | .Sym _ => 1
  | .App left right => termCost left + termCost right + 1

private theorem termCost_pos (raw : RawTerm) : 0 < termCost raw := by
  cases raw <;> simp [termCost]

private abbrev work {T : Type} (size : T → Nat) (items : List T) : Nat :=
  (items.map size).sum

private def stackWork {T : Type} (size : T → Nat) (stack : Stack T) : Nat :=
  (stack.slots.val.map (fun cell => cell.elim 0 size)).sum

private theorem stack_work_eq {T : Type} (size : T → Nat) {stack : Stack T} {items : List T}
    (known : StackAt stack items) : stackWork size stack = work size items := by
  obtain ⟨_, spare, slots⟩ := known
  unfold stackWork
  rw [slots]
  simp [List.map_map, Function.comp_def, List.map_reverse]

private theorem length_le_work {T : Type} {size : T → Nat} (positive : ∀ t, 0 < size t)
    (items : List T) : items.length ≤ work size items := by
  induction items with
  | nil => exact Nat.zero_le _
  | cons head tail ih =>
    have hp := positive head
    change tail.length + 1 ≤ size head + work size tail
    omega

private def firstOrder (raw : RawTerm) : Bool := (term raw).firstOrder

private theorem first_order_loop_spec (initial : Stack RawTerm) (items : List RawTerm)
    (known : StackAt initial items) (room : work termCost items ≤ Usize.max) :
    source_structure.first_order_loop initial ⦃ result => result = items.all firstOrder ⦄ := by
  let expected := items.all firstOrder
  unfold source_structure.first_order_loop
  apply loop.spec_decr_nat (stackWork termCost)
    (fun stack => ∃ todo, StackAt stack todo ∧ work termCost todo ≤ Usize.max ∧ todo.all firstOrder = expected)
  · intro stack ⟨todo, atStack, capacity, previous⟩
    unfold source_structure.first_order_loop.body
    cases todo with
    | nil =>
      step with stack_pop_spec stack [] atStack as ⟨observed, popped, matched⟩
      rw [matched.1]
      exact (WP.spec_ok _).mpr previous
    | cons raw tail =>
      step with stack_pop_spec stack (raw :: tail) atStack as ⟨observed, popped, matched⟩
      rw [matched.1]
      have before := stack_work_eq termCost atStack
      have after := stack_work_eq termCost matched.2
      have leaf (hgood : firstOrder raw = true) :
          (∃ todo, StackAt popped todo ∧ work termCost todo ≤ Usize.max ∧
            todo.all firstOrder = expected) ∧ stackWork termCost popped < stackWork termCost stack := by
        have positive := termCost_pos raw
        change termCost raw + work termCost tail ≤ Usize.max at capacity
        change stackWork termCost stack = termCost raw + work termCost tail at before
        have htail : tail.all firstOrder = expected := by simpa [hgood] using previous
        exact ⟨⟨tail, matched.2, by omega, htail⟩, by omega⟩
      cases raw with
      | Var key => exact (WP.spec_ok _).mpr (leaf rfl)
      | Sym symbol => exact (WP.spec_ok _).mpr (leaf rfl)
      | App left right =>
        have cost : work termCost (left :: right :: tail) + 1 =
            work termCost (.App left right :: tail) := by
          change termCost left + (termCost right + work termCost tail) + 1 =
            termCost left + termCost right + 1 + work termCost tail
          omega
        cases left with
        | Var key =>
          simp only [bind_ok, ite_true]
          apply (WP.spec_ok _).mpr
          change false = expected
          simpa only [List.all_cons, firstOrder, term, Term.firstOrder,
            Bool.false_and] using previous
        | Sym symbol =>
          simp only [bind_ok, Bool.false_eq_true, ite_false]
          let left := source.SourceTerm.Sym symbol
          have count := length_le_work termCost_pos (left :: right :: tail)
          simp only [List.length_cons] at count
          dsimp only [left] at count
          step with stack_push_spec popped right tail matched.2 (by omega) as ⟨next, hasRight⟩
          step with stack_push_spec next left (right :: tail) hasRight (by simp only [List.length_cons]; omega)
            as ⟨out, both⟩
          have afterBoth := stack_work_eq termCost both
          have capNext : work termCost (left :: right :: tail) ≤ Usize.max := by
            dsimp [left] at *
            omega
          refine ⟨⟨left :: right :: tail, both, capNext, ?_⟩, ?_⟩
          rotate_left
          · rw [afterBoth, before]
            dsimp [left] at *
            omega
          have good : firstOrder (.App left right) = (firstOrder left && firstOrder right) := rfl
          change (firstOrder (.App left right) && tail.all firstOrder) = expected at previous
          simpa only [List.all_cons, good, Bool.and_assoc] using previous
        | App function argument =>
          simp only [bind_ok, Bool.false_eq_true, ite_false]
          let left := source.SourceTerm.App function argument
          have count := length_le_work termCost_pos (left :: right :: tail)
          simp only [List.length_cons] at count
          dsimp only [left] at count
          step with stack_push_spec popped right tail matched.2 (by omega) as ⟨next, hasRight⟩
          step with stack_push_spec next left (right :: tail) hasRight (by simp only [List.length_cons]; omega)
            as ⟨out, both⟩
          have afterBoth := stack_work_eq termCost both
          have capNext : work termCost (left :: right :: tail) ≤ Usize.max := by
            dsimp [left] at *
            omega
          refine ⟨⟨left :: right :: tail, both, capNext, ?_⟩, ?_⟩
          rotate_left
          · rw [afterBoth, before]
            dsimp [left] at *
            omega
          have good : firstOrder (.App left right) = (firstOrder left && firstOrder right) := rfl
          change (firstOrder (.App left right) && tail.all firstOrder) = expected at previous
          simpa only [List.all_cons, good, Bool.and_assoc] using previous
  · exact ⟨items, known, room, rfl⟩

theorem first_order_spec (raw : RawTerm) (room : termCost raw ≤ Usize.max) :
    source_structure.first_order raw ⦃ result => result = (term raw).firstOrder ⦄ := by
  unfold source_structure.first_order
  have empty : StackAt { slots := Vec.new (Option RawTerm), used := 0#usize } [] := ⟨rfl, 0, rfl⟩
  have nonzero : 0 < Usize.max := (termCost_pos raw).trans_le room
  step with stack_push_spec _ raw [] empty nonzero as ⟨todo, queued⟩
  have cost : work termCost [raw] ≤ Usize.max := by
    change termCost raw + 0 ≤ Usize.max
    omega
  refine WP.spec_mono (first_order_loop_spec todo [raw] queued cost) ?_
  intro result exact
  simpa only [List.all_cons, List.all_nil, Bool.and_true, firstOrder] using exact


def decodeSpan (raw : source.Span) : Span :=
  ⟨term raw.l, term raw.r, raw.c.val.map term⟩

private def atom (raw : RawTerm) : Bool := (term raw).isAtom

private def AtomsBefore (constraints : Vec RawTerm) (count : Nat) : Prop :=
  ∀ raw ∈ constraints.val.take count, atom raw = true

private theorem check_constraints_spec (constraints : Vec RawTerm) (initial : Usize)
    (room : ∀ raw ∈ constraints.val, termCost raw ≤ Usize.max) (bound : initial.val ≤ constraints.val.length)
    (checked : AtomsBefore constraints initial.val) :
    source_structure.check_span_loop constraints initial ⦃ answer => answer = constraints.val.all atom ⦄ := by
  unfold source_structure.check_span_loop
  apply loop.spec_decr_nat (fun index : Usize => constraints.val.length - index.val)
    (fun index => index.val ≤ constraints.val.length ∧ AtomsBefore constraints index.val)
  · intro index ⟨idx, good⟩
    unfold source_structure.check_span_loop.body
    dsimp only
    split
    · have inside : index.val < constraints.val.length := by scalar_tac
      step with Vec.index_usize_spec constraints index inside as ⟨raw, read⟩
      have member : raw ∈ constraints.val := read ▸ List.getElem_mem inside
      have reject (bad : atom raw = false) : false = constraints.val.all atom := by
        cases equation : constraints.val.all atom with
        | false => rfl
        | true => exact Bool.noConfusion (bad.symm.trans ((List.all_eq_true.mp equation) raw member))
      have inspect (ordinary : atom raw = firstOrder raw) :
          (do
            let okAtom ← source_structure.first_order raw
            if okAtom = true then
              let next ← index + 1#usize
              ok (cont next)
            else ok (done false)) ⦃ answer =>
              match answer with
              | .done result => result = constraints.val.all atom
              | .cont next => next.val ≤ constraints.val.length ∧ AtomsBefore constraints next.val ∧
                  constraints.val.length - next.val < constraints.val.length - index.val ⦄ := by
        step with first_order_spec raw (room raw member) as ⟨valid, validEq⟩
        split
        · rename_i accepted
          step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, nextEq⟩
          have increment : next.val = index.val + 1 := nextEq
          refine ⟨by omega, ?_, by omega⟩
          unfold AtomsBefore
          rw [increment, List.take_succ_eq_append_getElem inside, ← read]
          intro t present
          rcases List.mem_append.mp present with earlier | current
          · exact good t earlier
          · obtain rfl := List.mem_singleton.mp current
            exact ordinary.trans (validEq.symm.trans accepted)
        · rename_i rejected
          exact (WP.spec_ok _).mpr (reject (ordinary.trans (validEq.symm.trans (Bool.eq_false_iff.mpr rejected))))
      cases raw with
      | Var key =>
        simp only [bind_ok, ite_true]
        exact (WP.spec_ok _).mpr (reject rfl)
      | Sym symbol =>
        simp only [bind_ok, Bool.false_eq_true, ite_false]
        refine WP.spec_mono (inspect rfl) ?_
        intro out exact
        cases out <;> exact exact
      | App left right =>
        simp only [bind_ok, Bool.false_eq_true, ite_false]
        refine WP.spec_mono (inspect rfl) ?_
        intro out exact
        cases out <;> exact exact
    · have last : index.val = constraints.val.length := by scalar_tac
      have done := List.all_eq_true.mpr (by simpa [AtomsBefore, last] using good : ∀ t ∈ constraints.val, atom t = true)
      exact (WP.spec_ok _).mpr done.symm
  · exact ⟨bound, checked⟩

private theorem span_room (raw : source.Span)
    (fits : ∀ t ∈ raw.l :: raw.r :: raw.c.val, termCost t ≤ Usize.max) :
    source_structure.check_span raw ⦃ answer => answer = (decodeSpan raw).firstOrder ⦄ := by
  unfold source_structure.check_span
  step with first_order_spec raw.l (fits _ (by simp)) as ⟨left, leftEq⟩
  split
  · rename_i leftTrue
    step with first_order_spec raw.r (fits _ (by simp)) as ⟨right, rightEq⟩
    split
    · rename_i rightTrue
      step with check_constraints_spec raw.c 0#usize (fun t seen => fits t (by simp [seen])) (by simp)
        (by simp [AtomsBefore]) as ⟨result, resultEq⟩
      unfold atom at resultEq
      simpa [decodeSpan, Span.firstOrder, Function.comp_def, ← leftEq, ← rightEq, leftTrue, rightTrue] using resultEq
    · rename_i rightFalse
      exact (WP.spec_ok _).mpr (by
        simp [decodeSpan, Span.firstOrder, ← leftEq, ← rightEq, leftTrue, Bool.eq_false_iff.mpr rightFalse])
  · rename_i leftFalse
    exact (WP.spec_ok _).mpr (by
      simp [decodeSpan, Span.firstOrder, ← leftEq, Bool.eq_false_iff.mpr leftFalse])


def decodeExpr : RawExpr → Rel
  | .Zero => .zero
  | .Span raw => .span (decodeSpan raw)
  | .Or a b => .or (decodeExpr a) (decodeExpr b)
  | .And a b => .and (decodeExpr a) (decodeExpr b)
  | .Seq a b => .seq (decodeExpr a) (decodeExpr b)
  | .Conv a => .conv (decodeExpr a)
  | .Call function => .call function

def exprCost : RawExpr → Nat
  | .Zero | .Call _ => 1
  | .Span raw => 1 + work termCost (raw.l :: raw.r :: raw.c.val)
  | .Or a b | .And a b | .Seq a b => exprCost a + exprCost b + 1
  | .Conv a => exprCost a + 1

private theorem exprCost_pos (raw : RawExpr) : 0 < exprCost raw := by
  cases raw <;> simp [exprCost]

private theorem member_cost_le {T : Type} (size : T → Nat) {items : List T} {item : T}
    (present : item ∈ items) : size item ≤ work size items := by
  induction items with
  | nil => simp at present
  | cons head tail ih =>
    change size item ≤ size head + work size tail
    rcases List.mem_cons.mp present with rfl | later
    · omega
    · have := ih later
      omega

def goodExpr (names : List Name) (raw : RawExpr) : Bool :=
  ((decodeExpr raw).calls.all (fun n => names.contains n)) &&
    ((decodeExpr raw).spans.all Span.firstOrder)

private theorem goodExpr_join (names : List Name) (a b : RawExpr) :
    goodExpr names (.Or a b) = (goodExpr names a && goodExpr names b) ∧
    goodExpr names (.And a b) = (goodExpr names a && goodExpr names b) ∧
    goodExpr names (.Seq a b) = (goodExpr names a && goodExpr names b) := by
  simp [goodExpr, decodeExpr, RelOf.calls, RelOf.spans, Bool.and_assoc, Bool.and_left_comm]

/-- Every call spelling can be read by Rust's borrowed-string operation. -/
def CallsFit (raw : RawExpr) : Prop :=
  ∀ spelling ∈ (decodeExpr raw).calls, (nameBytes spelling).length ≤ Usize.max

private theorem check_expr_loop_spec (names : Names) (known : List Name)
    (faithful : Represents names known) (initial : Stack RawExpr)
    (items : List RawExpr) (pending : StackAt initial items) (room : work exprCost items ≤ Usize.max)
    (spellingRoom : ∀ raw ∈ items, CallsFit raw) :
    source_structure.check_expr_loop index names initial ⦃ result =>
      result = .Ok () ↔ items.all (goodExpr known) = true ⦄ := by
  let expected := items.all (goodExpr known)
  let At (stack : Stack RawExpr) := ∃ todo, StackAt stack todo ∧ work exprCost todo ≤ Usize.max ∧
    todo.all (goodExpr known) = expected ∧ ∀ raw ∈ todo, CallsFit raw
  unfold source_structure.check_expr_loop
  apply loop.spec_decr_nat (stackWork exprCost) At
  · intro stack ⟨todo, atStack, capacity, previous, fitsNames⟩
    unfold source_structure.check_expr_loop.body
    cases todo with
    | nil =>
      step with stack_pop_spec stack [] atStack as ⟨observed, popped, matched⟩
      rw [matched.1]
      exact (WP.spec_ok _).mpr (by simp [expected, ← previous])
    | cons raw tail =>
      step with stack_pop_spec stack (raw :: tail) atStack as ⟨observed, popped, matched⟩
      rw [matched.1]
      have before := stack_work_eq exprCost atStack
      have after := stack_work_eq exprCost matched.2
      have remaining : exprCost raw + work exprCost tail ≤ Usize.max := capacity
      have tailFits (item : RawExpr) (member : item ∈ tail) : CallsFit item :=
        fitsNames item (List.mem_cons_of_mem _ member)
      have rawFits : CallsFit raw := fitsNames raw (by simp)
      have leaf (valid : goodExpr known raw = true) :
          At popped ∧ stackWork exprCost popped < stackWork exprCost stack := by
        have positive := exprCost_pos raw
        change stackWork exprCost stack = exprCost raw + work exprCost tail at before
        exact ⟨⟨tail, matched.2, by omega,
          by simpa only [List.all_cons, valid, Bool.true_and] using previous, tailFits⟩, by omega⟩
      have reject (bad : goodExpr known raw = false) (error : source_structure.StructureError) :
          (core.result.Result.Err error : RawVerdict) = .Ok () ↔ expected = true := by
        have negative : false = expected := by simpa only [List.all_cons, bad, Bool.false_and] using previous
        simp [← negative]
      have push_one (child : RawExpr) (smaller : exprCost child < exprCost raw)
          (same : goodExpr known child = goodExpr known raw) (childFits : CallsFit child) :
          (do
            let next ← rwlog_validation_source.rwlog_graph.lowering.stack_push popped child
            ok (cont next)) ⦃ out =>
              match out with
              | .done (result : RawVerdict) => result = .Ok () ↔ items.all (goodExpr known) = true
              | .cont next =>
                At next ∧ stackWork exprCost next < stackWork exprCost stack ⦄ := by
        have count := length_le_work exprCost_pos (child :: tail)
        change tail.length + 1 ≤ exprCost child + work exprCost tail at count
        step with stack_push_spec popped child tail matched.2 (by omega) as ⟨next, queued⟩
        have afterPush := stack_work_eq exprCost queued
        change stackWork exprCost next = exprCost child + work exprCost tail at afterPush
        change stackWork exprCost stack = exprCost raw + work exprCost tail at before
        refine ⟨⟨child :: tail, queued, by change exprCost child + work exprCost tail ≤ _; omega,
          by simpa only [List.all_cons, same] using previous, ?_⟩, by omega⟩
        intro item member
        rcases List.mem_cons.mp member with rfl | later
        · exact childFits
        · exact tailFits item later
      have push_both (a b : RawExpr) (smaller : exprCost a + exprCost b < exprCost raw)
          (same : (goodExpr known a && goodExpr known b) = goodExpr known raw)
          (leftFits : CallsFit a) (rightFits : CallsFit b) :
          (do
            let next ← rwlog_validation_source.rwlog_graph.lowering.stack_push popped b
            let next2 ← rwlog_validation_source.rwlog_graph.lowering.stack_push next a
            ok (cont next2)) ⦃ out =>
              match out with
              | .done (result : RawVerdict) => result = .Ok () ↔ items.all (goodExpr known) = true
              | .cont next =>
                At next ∧ stackWork exprCost next < stackWork exprCost stack ⦄ := by
        have count := length_le_work exprCost_pos (a :: b :: tail)
        change tail.length + 2 ≤ exprCost a + (exprCost b + work exprCost tail) at count
        step with stack_push_spec popped b tail matched.2 (by omega) as ⟨next, queued⟩
        step with stack_push_spec next a (b :: tail) queued (by simp only [List.length_cons]; omega)
          as ⟨next2, both⟩
        have afterPush := stack_work_eq exprCost both
        change stackWork exprCost next2 = exprCost a + (exprCost b + work exprCost tail) at afterPush
        change stackWork exprCost stack = exprCost raw + work exprCost tail at before
        refine ⟨⟨a :: b :: tail, both,
          by change exprCost a + (exprCost b + work exprCost tail) ≤ _; omega, ?_, ?_⟩, by omega⟩
        · simp only [List.all_cons] at previous ⊢
          rw [← Bool.and_assoc, same]
          exact previous
        · intro item member
          rcases List.mem_cons.mp member with rfl | remaining
          · exact leftFits
          · rcases List.mem_cons.mp remaining with rfl | later
            · exact rightFits
            · exact tailFits item later
      cases raw with
      | Zero => exact (WP.spec_ok _).mpr (leaf rfl)
      | Span rawSpan =>
        have fits (t : RawTerm) (present : t ∈ rawSpan.l :: rawSpan.r :: rawSpan.c.val) :
            termCost t ≤ Usize.max := by
          have := member_cost_le termCost present
          change 1 + work termCost (rawSpan.l :: rawSpan.r :: rawSpan.c.val) + work exprCost tail ≤ _ at remaining
          omega
        step with span_room rawSpan fits as ⟨accepted, read⟩
        split
        · rename_i valid
          exact (WP.spec_ok _).mpr (leaf (by simpa only [goodExpr, decodeExpr, RelOf.calls, RelOf.spans,
            List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, ← read] using valid))
        · rename_i invalid
          exact (WP.spec_ok _).mpr (reject (by
            simpa only [goodExpr, decodeExpr, RelOf.calls, RelOf.spans, List.all_cons, List.all_nil,
              Bool.and_true, Bool.true_and, ← read] using Bool.eq_false_iff.mpr invalid) _)
      | Or left right =>
        refine WP.spec_mono (push_both left right
          (by change exprCost left + exprCost right < exprCost left + exprCost right + 1; omega)
          (goodExpr_join known left right).1.symm
          (fun spelling seen => rawFits spelling (List.mem_append_left _ seen))
          (fun spelling seen => rawFits spelling (List.mem_append_right _ seen))) ?_
        intro out h
        cases out <;> exact h
      | And left right =>
        refine WP.spec_mono (push_both left right
          (by change exprCost left + exprCost right < exprCost left + exprCost right + 1; omega)
          (goodExpr_join known left right).2.1.symm
          (fun spelling seen => rawFits spelling (List.mem_append_left _ seen))
          (fun spelling seen => rawFits spelling (List.mem_append_right _ seen))) ?_
        intro out h
        cases out <;> exact h
      | Seq left right =>
        refine WP.spec_mono (push_both left right
          (by change exprCost left + exprCost right < exprCost left + exprCost right + 1; omega)
          (goodExpr_join known left right).2.2.symm
          (fun spelling seen => rawFits spelling (List.mem_append_left _ seen))
          (fun spelling seen => rawFits spelling (List.mem_append_right _ seen))) ?_
        intro out h
        cases out <;> exact h
      | Conv child =>
        refine WP.spec_mono (push_one child (Nat.lt_succ_self _) rfl rawFits) ?_
        intro out h
        cases out <;> exact h
      | Call function =>
        have functionFits : (nameBytes function).length ≤ Usize.max := rawFits function (by simp [decodeExpr, RelOf.calls])
        step with names_contains_spec names known function faithful functionFits as ⟨present, read⟩
        split
        · rename_i valid
          exact (WP.spec_ok _).mpr (leaf (by simpa only [goodExpr, decodeExpr, RelOf.calls, RelOf.spans,
            List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, ← read] using valid))
        · rename_i invalid
          exact (WP.spec_ok _).mpr (reject (by
            simpa only [goodExpr, decodeExpr, RelOf.calls, RelOf.spans, List.all_cons, List.all_nil,
              Bool.and_true, Bool.true_and, ← read] using Bool.eq_false_iff.mpr invalid) _)
  · exact ⟨items, pending, room, rfl, spellingRoom⟩

theorem check_expr_spec (names : Names) (known : List Name) (faithful : Represents names known)
    (raw : RawExpr) (room : exprCost raw ≤ Usize.max) (spellingRoom : CallsFit raw) :
    source_structure.check_expr index raw names ⦃ result => result = .Ok () ↔ goodExpr known raw = true ⦄ := by
  unfold source_structure.check_expr
  have empty : StackAt { slots := Vec.new (Option RawExpr), used := 0#usize } [] := ⟨rfl, 0, rfl⟩
  have nonzero : 0 < Usize.max := (exprCost_pos raw).trans_le room
  step with stack_push_spec _ raw [] empty nonzero as ⟨todo, queued⟩
  have cost : work exprCost [raw] ≤ Usize.max := by
    change exprCost raw + 0 ≤ Usize.max
    omega
  refine WP.spec_mono (check_expr_loop_spec names known faithful todo [raw] queued cost
    (by simpa using spellingRoom)) ?_
  intro result exact
  simpa only [List.all_cons, List.all_nil, Bool.and_true] using exact

theorem check_bodies_spec (defs : Slice (Name × RawExpr)) (names : Names) (known : List Name)
    (represented : Represents names known)
    (fits : ∀ row ∈ defs.val, exprCost row.2 ≤ Usize.max)
    (spellingRoom : ∀ row ∈ defs.val, CallsFit row.2) :
    source_structure.check_bodies index defs names ⦃ result =>
      result = .Ok () ↔ defs.val.all (fun row => goodExpr known row.2) = true ⦄ := by
  unfold source_structure.check_bodies source_structure.check_bodies_loop
  apply loop.spec_decr_nat (fun cursor : Usize => defs.val.length - cursor.val)
    (fun cursor => cursor.val ≤ defs.val.length ∧
      (defs.val.take cursor.val).all (fun row => goodExpr known row.2) = true)
  · intro cursor ⟨range, checked⟩
    unfold source_structure.check_bodies_loop.body
    dsimp only
    split
    · have last : cursor.val = defs.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (by simpa [last] using checked)
    · have inside : cursor.val < defs.val.length := by scalar_tac
      step with Slice.index_usize_spec defs cursor inside as ⟨key, body, read⟩
      have member : (key, body) ∈ defs.val := read ▸ List.getElem_mem inside
      step with check_expr_spec names known represented body (fits (key, body) member)
        (spellingRoom (key, body) member) as ⟨result, accepts⟩
      cases result with
      | Ok finished =>
        cases finished
        step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, added⟩
        have increment : next.val = cursor.val + 1 := added
        refine ⟨by omega, ?_, by omega⟩
        rw [increment, List.take_succ_eq_append_getElem inside, ← read]
        simp [checked, accepts.mp rfl]
      | Err err =>
        have rejected : defs.val.all (fun row => goodExpr known row.2) ≠ true := by
          intro all
          have valid := (List.all_eq_true.mp all) (key, body) member
          cases accepts.mpr valid
        exact (WP.spec_ok _).mpr (by simp [rejected])
  · simp

/-- Decode the same Rust source definitions at their original ordered names. -/
def decodeProgram (defs : List (Name × RawExpr)) (sorts : Sorts) : Program :=
  ⟨defs.map (fun row => (row.1, decodeExpr row.2)), sorts⟩

private theorem structural_iff (defs : List (Name × RawExpr)) (sorts : Sorts) (query : RawExpr) :
    Optimized.Validation.structural (decodeProgram defs sorts) (decodeExpr query) = true ↔
      (defs.map Prod.fst).Nodup ∧ goodExpr (defs.map Prod.fst) query = true ∧
        defs.all (fun row => goodExpr (defs.map Prod.fst) row.2) = true := by
  simp only [Optimized.Validation.structural, decodeProgram, List.map_map, Function.comp_def,
    List.flatMap_map, List.all_append, List.all_flatMap, List.all_eq_true, decide_eq_true_eq,
    Bool.and_eq_true, goodExpr]
  simp only [forall_and]
  tauto


/-- The emitted concrete scanner decides the structural component of the same
    ordered source definitions and query. Its capacity premises describe the
    traversal stack and the borrowed spellings. -/
theorem check_spec (defs : Slice (Name × RawExpr)) (query : RawExpr) (sorts : Sorts)
    (queryRoom : exprCost query ≤ Usize.max) (queryNames : CallsFit query)
    (bodyRoom : ∀ row ∈ defs.val, exprCost row.2 ≤ Usize.max)
    (bodyNames : ∀ row ∈ defs.val, CallsFit row.2)
    (defNames : ∀ row ∈ defs.val, (nameBytes row.1).length ≤ Usize.max) :
    source_structure.check index defs query [] ⦃ (result, _) =>
      result = .Ok () ↔ Optimized.Validation.structural
        (decodeProgram defs.val sorts) (decodeExpr query) = true ⦄ := by
  simp only [structural_iff]
  unfold source_structure.check
  step with check_names_spec defs defNames as ⟨nameVerdict, names⟩
  rename_i namesChecked
  cases nameVerdict with
  | Err reason =>
    obtain ⟨spelling, rfl, _, duplicate⟩ := namesChecked
    dsimp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    simp [duplicate]
  | Ok done =>
    cases done
    obtain ⟨distinct, represented⟩ := namesChecked
    dsimp only [core.result.Result.Insts.CoreOpsTry.branch]
    simp only [bind_ok]
    step with check_expr_spec names (defs.val.map Prod.fst) represented query queryRoom queryNames
      as ⟨queryVerdict, queryOk⟩
    cases queryVerdict with
    | Err reason =>
      have invalid : goodExpr (defs.val.map Prod.fst) query ≠ true :=
        fun seen => by cases queryOk.mpr seen
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, invalid]
    | Ok done =>
      cases done
      dsimp only [core.result.Result.Insts.CoreOpsTry.branch]
      simp only [bind_ok]
      step with check_bodies_spec defs names (defs.val.map Prod.fst) represented bodyRoom bodyNames
        as ⟨bodyVerdict, bodiesOk⟩
      simpa [distinct, queryOk.mp rfl] using bodiesOk

/-- The concrete validation function used by `start` accepts exactly the
    structural part of source well-formedness under native input capacity. -/
theorem validate_structure_spec (program : RawProgram) (query : RawExpr) (sorts : Sorts)
    (queryRoom : exprCost query ≤ Usize.max) (queryNames : CallsFit query)
    (bodyRoom : ∀ row ∈ program.defs.val, exprCost row.2 ≤ Usize.max)
    (bodyNames : ∀ row ∈ program.defs.val, CallsFit row.2)
    (defNames : ∀ row ∈ program.defs.val, (nameBytes row.1).length ≤ Usize.max) :
    validation.validate_structure program query ⦃ result =>
      result = .Ok () ↔ Optimized.Validation.structural
        (decodeProgram program.defs.val sorts) (decodeExpr query) = true ⦄ := by
  apply validate_structure_spec_of_scan
  have contents : (Vec.deref program.defs).val = program.defs.val := Slice.from_val ..
  have scan := check_spec (Vec.deref program.defs) query sorts queryRoom queryNames
    (by simpa only [contents] using bodyRoom) (by simpa only [contents] using bodyNames)
    (by simpa only [contents] using defNames)
  simpa only [contents] using scan

end RwLogVerified.NativeValidationEntry
