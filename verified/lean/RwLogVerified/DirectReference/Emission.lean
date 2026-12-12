import RwlogCertificate.Funs
import RwLog.Optimized.EpochCollect

/-! Exact observation by the extracted epoch-1 reference machine. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result
open rwlog_certificate

/-- The native output cursor handles the actual product at the current index.
Rows, nodes and guards stay unchanged throughout this transition. -/
inductive EmitTransition (before : machine.Reference) (current : machine.Range) (closed : Bool) :
    machine.Step → machine.Reference → Prop where
  | row {id : Usize} {next : Usize}
      (read : before.products.val[current.first.val]? = some (.Closed id))
      (inside : current.first.val < current.end.val) (advance : next.val = current.first.val + 1) :
      EmitTransition before current closed (.Emit id)
        { before with phase := .Emitting { current with first := next } closed }
  | openProduct {left right : Option Usize} {next : Usize}
      (read : before.products.val[current.first.val]? = some (.Open left right))
      (inside : current.first.val < current.end.val) (advance : next.val = current.first.val + 1) :
      EmitTransition before current closed .Pending
        { before with phase := .Emitting { current with first := next } false }
  | complete (exhausted : current.end.val ≤ current.first.val) (allClosed : closed = true) :
      EmitTransition before current closed .Complete { before with phase := .Complete }
  | nextRound {depth : Usize} {products : alloc.vec.Vec machine.Product}
      {frames : alloc.vec.Vec machine.Frame}
      (exhausted : current.end.val ≤ current.first.val) (openProduct : closed = false)
      (advance : depth.val = before.depth.val + 1) (cleared : products.val = [])
      (restart : frames.val = before.frames.val ++
        [.Visit ⟨before.input.root, depth, false⟩]) :
      EmitTransition before current closed .Pending
        { before with phase := .Normalize, products, frames, depth }
  | limit (exhausted : current.end.val ≤ current.first.val) (openProduct : closed = false)
      (limit : Usize.max < before.depth.val + 1) :
      EmitTransition before current closed .Malformed { before with phase := .Malformed }

private def latch (event : machine.Step) (after : machine.Reference) : machine.Reference :=
  match event with
  | .Malformed => { after with phase := .Malformed }
  | _ => after

private theorem emit_spec (before : machine.Reference) (current : machine.Range) (closed : Bool)
    (bound : current.end.val ≤ before.products.val.length)
    (room : before.frames.val.length < Usize.max) :
    ({ before with phase := machine.Phase.Normalize } : machine.Reference).emit current closed
      ⦃ event after => EmitTransition before current closed event (latch event after) ⦄ := by
  unfold machine.Reference.emit
  dsimp only
  split
  · rename_i atIndex
    have inside : current.first.val < current.end.val := by scalar_tac
    have physical : current.first.val < before.products.val.length := by omega
    step with Usize.add_spec (x := current.first) (y := 1#usize) (by scalar_tac) as ⟨next, tick⟩
    step with alloc.vec.Vec.index_usize_spec before.products current.first physical as ⟨product, read⟩
    have exactRead : before.products.val[current.first.val]? = some product :=
      List.getElem?_eq_some_iff.mpr ⟨physical, read.symm⟩
    cases product with
    | Closed id => exact (WP.spec_ok _).mpr (.row exactRead inside tick)
    | Open left right => exact (WP.spec_ok _).mpr (.openProduct exactRead inside tick)
  · rename_i atEnd
    have exhausted : current.end.val ≤ current.first.val := by scalar_tac
    cases closed with
    | true => exact (WP.spec_ok _).mpr (.complete exhausted rfl)
    | false =>
      simp only [Bool.false_eq_true, ite_false, lift, bind_ok]
      have added := Usize.checked_add_bv_spec before.depth 1#usize
      cases h : Usize.checked_add before.depth 1#usize with
      | none =>
        rw [h] at added
        exact (WP.spec_ok _).mpr (.limit exhausted rfl added)
      | some depth =>
        rw [h] at added
        step with alloc.vec.Vec.resize_spec machine.Product.Insts.CoreCloneClone
          before.products 0#usize (.Open none none) rfl as ⟨products, resized⟩
        have cleared : products.val = [] := by simpa [List.resize] using resized
        step with alloc.vec.Vec.push_spec before.frames
          (.Visit ⟨before.input.root, depth, false⟩) room as ⟨frames, appended⟩
        exact EmitTransition.nextRound exhausted rfl added.2.1 cleared appended

/-- Exact emission, one skipped open product, closure, or next-depth restart,
through the actual public Rust step, including checked overflow. -/
theorem step_emitting_spec (before : machine.Reference) (current : machine.Range) (closed : Bool)
    (phase : before.phase = .Emitting current closed)
    (bound : current.end.val ≤ before.products.val.length)
    (room : before.frames.val.length < Usize.max) :
    before.step ⦃ event after => EmitTransition before current closed event after ⦄ := by
  unfold machine.Reference.step
  simp only [phase, core.mem.replace]
  refine WP.spec_bind (Pₘ := fun out : machine.Reference × machine.Step =>
    EmitTransition before current closed out.2 (latch out.2 out.1)) ?_ ?_
  · change (do
      let (event, after) ← ({ before with phase := .Normalize } : machine.Reference).emit current closed
      ok (after, event)) ⦃ after event => EmitTransition before current closed event (latch event after) ⦄
    refine WP.spec_bind (emit_spec before current closed bound room) ?_
    rintro ⟨event, after⟩ receipt
    exact (WP.spec_ok _).mpr receipt
  · rintro ⟨after, event⟩ receipt
    cases event <;> simpa [WP.spec_ok, latch] using receipt

/-- Only singleton spans are reportable; open products may still have span
boundaries that the normalization worklist uses in later operators. -/
def emission : machine.Product → Option Usize
  | .Closed id => some id
  | .Open .. => none

def window {α : Type} (values : List α) (first stop : Nat) : List α :=
  (values.drop first).take (stop - first)

def allClosed (products : List machine.Product) : Bool := products.all fun p => (emission p).isSome

private theorem window_tick {α : Type} {values : List α} {first stop : Nat} {item : α}
    (ordered : first ≤ stop) (read : values[stop]? = some item) :
    window values first (stop + 1) = window values first stop ++ [item] := by
  unfold window
  rw [show stop + 1 - first = (stop - first) + 1 by omega, List.take_add_one,
    List.getElem?_drop, Nat.add_sub_of_le ordered, read]
  rfl

/-- The exact prefix already inspected by the real emission phase. The flag
records every encountered open product, and the saved stream preserves order. -/
structure EmittingPrefix (state : machine.Reference) (start : Nat) (current : machine.Range)
    (closed : Bool) (emitted : List Usize) : Prop where
  phase : state.phase = .Emitting current closed
  fromStart : start ≤ current.first.val
  beforeEnd : current.first.val ≤ current.end.val
  inTape : current.end.val ≤ state.products.val.length
  framesEmpty : state.frames.val = []
  seen : emitted = (window state.products.val start current.first.val).filterMap emission
  closedSeen : closed = allClosed (window state.products.val start current.first.val)

/-- Entry to emission records no seen products and starts with the true flag. -/
theorem EmittingPrefix.start {state : machine.Reference} {range : machine.Range}
    (phase : state.phase = .Emitting range true) (ordered : range.first.val ≤ range.end.val)
    (bound : range.end.val ≤ state.products.val.length) (frames : state.frames.val = []) :
    EmittingPrefix state range.first.val range true [] := by
  exact ⟨phase, le_rfl, ordered, bound, frames, by simp [window], by simp [window, allClosed]⟩

private theorem EmittingPrefix.consume {state : machine.Reference} {start : Nat}
    {range : machine.Range} {closed : Bool} {past : List Usize}
    (known : EmittingPrefix state start range closed past)
    {product : machine.Product} (read : state.products.val[range.first.val]? = some product)
    (inside : range.first.val < range.end.val) {next : Usize}
    (advance : next.val = range.first.val + 1) :
    let flag := closed && (emission product).isSome
    let cursor := { range with first := next }
    EmittingPrefix { state with phase := .Emitting cursor flag }
      start cursor flag (past ++ (emission product).toList) := by
  refine ⟨rfl, by change start ≤ next.val; have := known.fromStart; omega, by change next.val ≤ range.end.val; omega, known.inTape, known.framesEmpty, ?_, ?_⟩
  · simp only [advance, window_tick known.fromStart read, List.filterMap_append, known.seen]
    cases product <;> rfl
  · simp [advance, window_tick known.fromStart read, allClosed, known.closedSeen]

/-- Report meanings exposed by a single concrete step while emitting a known
round. Completion and next-depth descent occur at the same exhausted range;
only the closed-bit cases differ. -/
def Observation (before : machine.Reference) (start : Nat) (range : machine.Range)
    (past : List Usize) (event : machine.Step) (after : machine.Reference) : Prop :=
  match event with
  | .Emit id => ∃ next closed,
      next.first.val = range.first.val + 1 ∧ next.end = range.end ∧
      EmittingPrefix after start next closed (past ++ [id])
  | .Pending =>
      (∃ next, next.first.val = range.first.val + 1 ∧ next.end = range.end ∧
        EmittingPrefix after start next false past) ∨
      (range.first = range.end ∧ allClosed (window before.products.val start range.end.val) = false ∧
        after.depth.val = before.depth.val + 1 ∧ after.phase = .Normalize ∧ after.products.val = [] ∧
        after.frames.val = [.Visit ⟨before.input.root, after.depth, false⟩] ∧
        past = (window before.products.val start range.end.val).filterMap emission)
  | .Complete =>
      range.first = range.end ∧ allClosed (window before.products.val start range.end.val) = true ∧
      after.phase = .Complete ∧
      past = (window before.products.val start range.end.val).filterMap emission
  | .Malformed => Usize.max < before.depth.val + 1

theorem EmittingPrefix.observe {before after : machine.Reference} {start : Nat}
    {range : machine.Range} {closed : Bool} {past : List Usize} {event : machine.Step}
    (known : EmittingPrefix before start range closed past)
    (actual : EmitTransition before range closed event after) :
    Observation before start range past event after := by
  cases actual with
  | @row id next read inside advance =>
    refine ⟨{ range with first := next }, closed, advance, rfl, ?_⟩
    simpa [emission] using known.consume read inside advance
  | @openProduct left right next read inside advance =>
    refine Or.inl ⟨{ range with first := next }, advance, rfl, ?_⟩
    simpa [emission] using known.consume read inside advance
  | complete exhausted all =>
    have done : range.first = range.end := UScalar.eq_of_val_eq (by have := known.beforeEnd; omega)
    exact ⟨done, by simpa [done, all] using known.closedSeen.symm, rfl,
      by simpa [done] using known.seen⟩
  | @nextRound depth _ _ exhausted openProduct advance cleared restart =>
    have done : range.first = range.end := UScalar.eq_of_val_eq (by have := known.beforeEnd; omega)
    exact Or.inr ⟨done, by simpa [done, openProduct] using known.closedSeen.symm,
      advance, rfl, cleared, by simpa [known.framesEmpty] using restart, by simpa [done] using known.seen⟩
  | limit _ _ limit => exact limit

/-- Any completed emission from this prefix has read the entire range, and
there is no open product anywhere in it. -/
theorem step_observation_spec {before : machine.Reference} {start : Nat} {range : machine.Range}
    {closed : Bool} {past : List Usize} (known : EmittingPrefix before start range closed past) :
    before.step ⦃ event after => Observation before start range past event after ⦄ := by
  apply WP.spec_mono (step_emitting_spec before range closed known.phase known.inTape _)
  · exact fun _ actual => known.observe actual
  · simp [known.framesEmpty]
    scalar_tac


open RwLog
open RwLog.Optimized.EpochNormalize

/-- If the worklist has the ordered compressed products of the pinned round,
the actual emission and closure observations coincide with that round. The
relation supplying the compressed products is established by normalization. -/
theorem pinned_collection {P : Program} {q : Rel} {depth : Nat}
    (physical : List machine.Product) (decode : Usize → Span)
    (represents : physical.map (fun p => (emission p).map decode) =
      (products P q depth).map productSpan) :
    ((physical.filterMap emission).map decode, allClosed physical) =
      (roundSpans P q depth, roundFinal P q depth) := by
  congr 1
  · have h := congrArg (List.filterMap id) represents
    rw [List.map_filterMap]
    simpa [List.filterMap_map, Function.comp_def, filterProductSpans_eq_roundSpans] using h
  · have h := congrArg (List.all · Option.isSome) represents
    simpa [List.all_map, Function.comp_def, allClosed, allProductSpan_isSome_eq_roundFinal] using h

end RwLogVerified.DirectReference
