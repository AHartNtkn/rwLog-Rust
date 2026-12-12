import RwLogAnswers.JobMemo
import RwLogAnswers.ReadbackTermination
import RwLogAnswers.RowReadback
import RwLogVerified.RuntimeRowArena
import Mathlib.Order.Prod.Lex.Basic

/-! The native readback adapter classifies the actual binding hop and
updates the memo at the original and resolved scoped handles. -/

namespace RwLogVerified.RuntimeReadStore

open Aeneas Aeneas.Std Result RwLog rwlog_answers
open Runtime.Term (Node View Head RootPath hop_spec)
open RuntimeRowArena (viewOf)
open RwLogAnswers (MemoAt Reifies finish_cached)
open RwLogAnswers.JoinAssembly (NativeView)
open RwLogAnswers.ReadbackFlow (IfOk RootAt)

/-- Row readback uses the current root and its suspended reifier stack.
Writing a root decreases the remaining columns and guards. A pause on
that root decreases the reifier work under the captured binding scope. -/
theorem pending_row_decreases {S Store Row : Type}
    {native : readback.RowSink S NativeView Row} {recorded : S → RwLogAnswers.RowReadback.Recorded}
    {width : S → Nat} {reified : S → NativeView → Usize → Prop}
    {payload : Row → RwLogAnswers.RowReadback.Recorded × Nat}
    {store : readback.ReadStore Store View} {memo : Store → View → Option Usize}
    {observed : Store → View → readback.Root View → Prop}
    (copy : core.marker.Copy View) (laws : RwLogAnswers.ReadbackFlow.StoreLaws store memo observed)
    {nodes : Slice Node} {env : Slice (Option View)} {symbol : Nat → Sym}
    {allowed : Finset View} {rank : View → Nat}
    (capture : RwLogAnswers.OccursBudget.CapturedViews nodes env symbol allowed rank)
    (inspected : ∀ state key head, key ∈ allowed → observed state key head → RootAt nodes env key head)
    {columns : List (Usize × NativeView)} {constraints : List NativeView} {before after : S}
    {cursor next : readback.RowCursor}
    (frames : S → alloc.vec.Vec (readback.Frame View)) (storage : S → Store)
    (root : readback.RowCursor → View)
    (reify : ∀ item, RwLogAnswers.RowReadback.ReadAt columns constraints cursor (some item) →
      native.reify before item.root = .ok (.Ok none, after) →
      RwLogAnswers.ReadbackFlow.StackScoped allowed
        (RwLogAnswers.ReadbackFlow.startupStack (frames before).val (root cursor)) ∧
      readback.service copy store (frames before) (storage before) (root cursor) =
        .ok (.Ok none, frames after, storage after))
    (step : RwLogAnswers.RowReadback.ServiceAt recorded width reified payload native.reify
      columns constraints before cursor (.Ok none, after, next)) :
    let work := fun atCursor state => toLex
      (RwLogAnswers.RowReadback.remainingRoots columns.length constraints.length atCursor,
        RwLogAnswers.ReadbackFlow.stackWeight rank
          (RwLogAnswers.ReadbackFlow.startupStack (frames state).val (root atCursor)))
    work next after < (work cursor before : Nat ×ₗ Nat) := by
  rcases step.2 with ⟨rfl, _, item, selected, ran⟩ | ⟨item, _, _, _, moved, _, _, _, _, decreased⟩
  · obtain ⟨validStack, serviced⟩ := reify item selected ran
    have progressed := RwLogAnswers.ReadbackFlow.pending_stack_decreases copy laws capture
      inspected validStack serviced
    exact Prod.Lex.lt_iff.mpr (.inr ⟨rfl, progressed.2⟩)
  · change next = item.after at moved
    subst next
    apply Prod.Lex.lt_iff.mpr
    left
    change RwLogAnswers.RowReadback.remainingRoots columns.length constraints.length item.after <
      RwLogAnswers.RowReadback.remainingRoots columns.length constraints.length cursor
    omega

def answerView (view : View) : NativeView := ⟨view.term, view.offset⟩

private theorem roundtrip (view : View) : viewOf (answerView view) = view := by cases view; rfl

def answerHead : Head → rwlog_answers.rwlog_term.view.Head
  | .Var slot => .Var slot
  | .Sym code => .Sym code
  | .App left right => .App (answerView left) (answerView right)

def answerHop : rwlog_term.view.Hop → rwlog_answers.rwlog_term.view.Hop
  | .Ready head => .Ready (answerHead head)
  | .Link next => .Link (answerView next)

def termRoot : readback.Root NativeView → readback.Root View
  | .Link next => .Link (viewOf next)
  | .Variable slot => .Variable slot
  | .Symbol => .Symbol
  | .Application left right => .Application (viewOf left) (viewOf right)

/-- Inspecting a bound view preserves the kind, scoped child handles, or
next binding from the extracted term kernel. -/
theorem root_from_hop_spec (nodes : Slice Node) (bindings : Slice (Option View)) (key : View)
    (hop : rwlog_term.view.Hop) (read : Runtime.Term.HopAt nodes bindings key (.Ok hop)) :
    readback.root_from_hop (answerHop hop) ⦃ root => RootAt nodes bindings key (termRoot root) ⦄ := by
  cases hop with
  | Link next => exact (WP.spec_ok _).mpr read
  | Ready head =>
    cases head with
    | Var slot => exact (WP.spec_ok _).mpr read
    | Sym code => exact (WP.spec_ok _).mpr ⟨code, read⟩
    | App left right => exact (WP.spec_ok _).mpr read.1

theorem inspect_bound (nodes : Slice Node) (bindings : Slice (Option View)) (key : View) :
    (do
      let hop ← rwlog_term.view.hop nodes bindings key
      match hop with
      | .Err _ => ok (.Err AnswerError.Malformed : core.result.Result (readback.Root NativeView) AnswerError)
      | .Ok next =>
        let root ← readback.root_from_hop (answerHop next)
        ok (.Ok root : core.result.Result (readback.Root NativeView) AnswerError)) ⦃ result =>
      IfOk result fun root => RootAt nodes bindings key (termRoot root) ⦄ := by
  step with hop_spec nodes bindings key as ⟨result, read⟩
  cases result with
  | Err => exact (WP.spec_ok _).mpr trivial
  | Ok hop =>
    step with root_from_hop_spec nodes bindings key hop read as ⟨root, observed⟩
    exact observed

theorem inspect_unbound (nodes : Slice Node) (bindings : Slice (Option View)) (key : View)
    (empty : ∀ slot < bindings.val.length, bindings.val[slot]? = some none) :
    (do
      let parsed ← rwlog_term.view.read nodes key bindings.len
      match parsed with
      | .Err _ => ok (.Err AnswerError.Malformed : core.result.Result (readback.Root NativeView) AnswerError)
      | .Ok head =>
        let root ← readback.root_from_hop (answerHop (.Ready head))
        ok (.Ok root : core.result.Result (readback.Root NativeView) AnswerError)) ⦃ result =>
      IfOk result fun root => RootAt nodes bindings key (termRoot root) ⦄ := by
  step with Runtime.Term.read_spec nodes key bindings.len as ⟨result, read⟩
  cases result with
  | Err => exact (WP.spec_ok _).mpr trivial
  | Ok head =>
    have valid : Runtime.Term.HeadAt nodes bindings.val.length key head := by
      simpa [Runtime.Term.ReadAt] using read
    have free : Runtime.Term.FreeHead bindings head := by
      cases head with
      | Var slot =>
        obtain ⟨_, _, _, bound⟩ := valid
        exact empty slot.val bound
      | Sym => trivial
      | App => trivial
    step with root_from_hop_spec nodes bindings key (.Ready head) ⟨valid, free⟩ as ⟨root, observed⟩
    exact observed

end RwLogVerified.RuntimeReadStore
