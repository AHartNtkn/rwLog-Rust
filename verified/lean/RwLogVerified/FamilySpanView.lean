import RwLogVerified.FamilyCertificate

/-! The native borrowed span view retains both source patterns and the
original ordered guard sequence. -/
namespace RwLogVerified.FamilySpanView

open Aeneas Aeneas.Std Result rwlog_certificate
open SourceCertificate (ExprAt RawSpan RawTerm SpanAt TermAt)

structure At (tape : source.SourceTape) (address : Usize) (raw : RawSpan)
    (window : source.Window) (view : family_view.SymbolicSpan) : Prop where
  instruction : tape.expressions.val[address.val]? = some (.Span view.left view.right window)
  typed : SpanAt tape raw view.left view.right window
  guards : view.guards.val = tape.guards.val.slice window.first.val window.end.val

theorem At.length {tape : source.SourceTape} {address : Usize} {raw : RawSpan} {window : source.Window}
    {view : family_view.SymbolicSpan} (exactView : At tape address raw window view) :
    view.guards.val.length = raw.c.val.length := by
  rw [exactView.guards, List.slice_length, Nat.min_eq_right]
  · exact exactView.typed.window.2.2
  · have bounded := exactView.typed.window.2.1
    omega

/-- Reading a guard through the borrowed window preserves its position and
raw term typing, including any shared source variable slots. -/
theorem At.guard {tape : source.SourceTape} {address : Usize} {raw : RawSpan} {window : source.Window}
    {view : family_view.SymbolicSpan} (exactView : At tape address raw window view)
    {position : Nat} {constraint : RawTerm} (read : raw.c.val[position]? = some constraint) :
    ∃ handle, view.guards.val[position]? = some handle ∧
      TermAt tape.symbols tape.terms handle constraint := by
  have inside := (List.getElem?_eq_some_iff.mp read).choose
  obtain ⟨handle, sourceAt, typed⟩ := exactView.typed.terms position constraint (Nat.zero_le _) read
  have before : window.first.val + position < window.end.val := by
    have ordered := exactView.typed.window.1
    have count := exactView.typed.window.2.2
    omega
  refine ⟨handle, ?_, typed⟩
  rwa [exactView.guards, List.getElem?_slice _ _ _ _ ⟨exactView.typed.window.2.1, before⟩]

private theorem get_window (values : Slice Usize) (window : source.Window)
    (ordered : window.first.val ≤ window.end.val) (bounded : window.end.val ≤ values.val.length) :
    ∃ selected, core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Usize)
      values ⟨window.first, window.end⟩ = .ok (some selected) ∧
      selected.val = values.val.slice window.first.val window.end.val := by
  have fits : window.first ≤ window.end ∧ window.end ≤ values.length := by
    constructor <;> scalar_tac
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, fits]
  exact ⟨_, rfl, Slice.from_val _ _⟩

/-- The actual family view resolves the checked span instruction and borrows
exactly the corresponding guard window. -/
theorem read_span_spec {scope : ground.Scope} {claim : family.FamilyClaim} {tape : source.SourceTape}
    {id address : Usize} {entry : family.ClaimEntry} {raw : RawSpan}
    (expressions : tape.expressions.val = scope.input.instructions.val)
    (guards : tape.guards.val = scope.input.guards.val)
    (accepted : FamilyCertificate.CheckedPrefix scope claim .Accepted)
    (found : claim.entries.val[id.val]? = some entry) (node : entry.node = .Span address)
    (typed : ExprAt tape entry.instruction (.Span raw)) :
    ∃ window view, family_view.read scope.input claim (.Span address) = .ok (some (.Span view)) ∧
      At tape address raw window view := by
  have same := (FamilyCertificate.span_source accepted found node).1
  have atAddress : ExprAt tape address (.Span raw) := same.symm ▸ typed
  cases atAddress with
  | @span _ _ left right window record shape =>
    have stored : scope.input.instructions.val[address.val]? = some (.Span left right window) :=
      expressions ▸ record
    have bounded : window.end.val ≤ scope.input.guards.deref.val.length := by
      rw [Runtime.Term.deref_list, ← guards]
      exact shape.window.2.1
    obtain ⟨selected, read, exactSlice⟩ := get_window scope.input.guards.deref window shape.window.1 bounded
    refine ⟨window, ⟨left, right, selected⟩, ?_, ⟨record, shape, ?_⟩⟩
    · simp only [family_view.read, TableScan.read_vec, bind_ok, stored, read]
    · rwa [Runtime.Term.deref_list, ← guards] at exactSlice

end RwLogVerified.FamilySpanView
