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
open RwLogAnswers.ReadbackFlow (IfOk Writes RootAt)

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

private theorem view_eq {a b : NativeView} (term : a.term = b.term) (offset : a.offset = b.offset) :
    a = b := by cases a; cases b; cases term; cases offset; rfl

theorem save_spec {Store : Type} (native : readback.ReadStore Store NativeView)
    (memo : Store → NativeView → Option Usize)
    (remember : ∀ state key term, native.remember state key term ⦃ (result, after) =>
      IfOk result fun _ => Writes (memo state) (memo after) [key] term ⦄)
    (store : Store) (original resolved : NativeView) (term : Usize) :
    readback.save native store original resolved term ⦃ (result, after) =>
      IfOk result fun _ => Writes (memo store) (memo after) [original, resolved] term ⦄ := by
  have both :
      (do
        let (result, after) ← native.remember store resolved term
        let choice ← core.result.Result.Insts.CoreOpsTry.branch result
        match choice with
        | .Continue _ => native.remember after original term
        | .Break residual => do
          let failed ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame AnswerError) residual
          ok (failed, after)) ⦃ (result, after) =>
        IfOk result fun _ => Writes (memo store) (memo after) [original, resolved] term ⦄ := by
    step with remember store resolved term as ⟨result, after, first⟩
    cases result with
    | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, IfOk, WP.spec_ok]
    | Ok =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      refine WP.spec_mono (remember after original term) ?_
      rintro ⟨outcome, final⟩ second
      cases outcome with
      | Err => trivial
      | Ok =>
        constructor
        · intro key present
          rcases List.mem_cons.mp present with rfl | hit
          · exact second.1 _ (List.mem_singleton_self _)
          · by_cases same : key = original
            · exact second.1 _ (List.mem_singleton.mpr same)
            · exact (second.2 _ (by simpa using same)).trans (first.1 _ hit)
        · intro key absent
          have neither : key ≠ original ∧ key ≠ resolved := by simpa using absent
          exact (second.2 _ (by simpa using neither.1)).trans (first.2 _ (by simpa using neither.2))
  unfold readback.save
  split
  · exact both
  · rename_i sameTerm
    split
    · exact both
    · rename_i sameOffset
      have termEq : original.term = resolved.term := UScalar.eq_of_val_eq (by simpa using sameTerm)
      have offsetEq : original.offset = resolved.offset := UScalar.eq_of_val_eq (by simpa using sameOffset)
      have eq := view_eq termEq offsetEq
      subst resolved
      refine WP.spec_mono (remember store original term) ?_
      rintro ⟨result, after⟩ written
      cases result <;> simp [IfOk, Writes] at written ⊢
      exact written

/-- The live memo write preserves the meaning of every retained view.
Both entries refer to the same reified handle along a checked binding path. -/
theorem save_preserves_memo {Store : Type} (native : readback.ReadStore Store NativeView)
    (memo : Store → NativeView → Option Usize)
    (remember : ∀ state key term, native.remember state key term ⦃ (result, after) =>
      IfOk result fun _ => Writes (memo state) (memo after) [key] term ⦄)
    (state : Store) (nodes : Slice Node) (bindings : Slice (Option View)) (allocated : List Nat)
    (original resolved : View) (term : Usize) (hops : Nat)
    (known : MemoAt nodes bindings allocated (memo state ∘ answerView))
    (path : RootPath nodes bindings original hops resolved)
    (actual : Reifies nodes bindings allocated resolved term) :
    readback.save native state (answerView original) (answerView resolved) term ⦃ (result, after) =>
      IfOk result fun _ => MemoAt nodes bindings allocated (memo after ∘ answerView) ∧
        memo after (answerView original) = some term ∧ memo after (answerView resolved) = some term ⦄ := by
  refine WP.spec_mono (save_spec native memo remember state (answerView original) (answerView resolved) term) ?_
  rintro ⟨result, after⟩ saved
  cases result with
  | Err => trivial
  | Ok =>
    have originalAt := saved.1 (answerView original) (by simp)
    have resolvedAt := saved.1 (answerView resolved) (by simp)
    refine ⟨?_, originalAt, resolvedAt⟩
    intro key output read
    change memo after (answerView key) = some output at read
    by_cases first : key = original
    · subst key
      have exactHandle := Option.some.inj (originalAt.symm.trans read)
      exact exactHandle ▸ finish_cached path actual
    by_cases second : key = resolved
    · subst key
      have exactHandle := Option.some.inj (resolvedAt.symm.trans read)
      exact exactHandle ▸ actual
    · refine known key output ?_
      have different : answerView key ∉ [answerView original, answerView resolved] := by
        intro present
        rcases List.mem_cons.mp present with same | later
        · apply first
          simpa only [roundtrip] using congrArg viewOf same
        · apply second
          simpa only [roundtrip] using congrArg viewOf (List.mem_singleton.mp later)
      exact (saved.2 _ different).symm.trans read

end RwLogVerified.RuntimeReadStore
