import RwLogVerified.DirectReference.GuardRanges

/-! Finishing a selected guard in the real row driver extends the interpreted
guard buffer and discharges its bounded pending write. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open Runtime.Term (Node)

inductive GuardSide where
  | first
  | second

def GuardSide.root : GuardSide → Usize → readback.Root
  | .first => .First
  | .second => .Second

def GuardSide.range (reader : readback.Readback) : GuardSide → readback.GuardRange
  | .first => reader.first
  | .second => reader.second

def ReaderGuardPending (before : readback.Readback) (side : GuardSide)
    (next : Usize) (reifier : readback.Reifier) (id : Usize) : readback.Readback :=
  { before with reifier, root := side.root next, running := false, append_guard := some (id, before.row.first_guard) }

def ReaderGuardSettled (before : readback.Readback) (side : GuardSide)
    (next : Usize) (reifier : readback.Reifier) : readback.Readback :=
  { before with reifier, root := side.root next, running := false, append_guard := none }

theorem finish_guard_position {before after : readback.Readback} {reifier : readback.Reifier}
    {id cursor : Usize} {side : GuardSide} (root : before.root = side.root cursor)
    (finished : FinishRoot before reifier id after) :
    ∃ next : Usize, next.val = cursor.val + 1 ∧ after = ReaderGuardPending before side next reifier id := by
  cases side <;> simpa only [FinishRoot, root, GuardSide.root, ReaderGuardPending] using finished

structure ReaderIdle (ctx : ReadContext) (reader : readback.Readback) (nodes : Slice Node) : Prop where
  arena : Keeps ctx.base nodes
  topological : Topological nodes
  alpha : reader.reifier.names.val.Nodup
  memo : MemoAt ctx reader.reifier nodes
  phase : reader.reifier.phase = .Stack
  emptyFrames : reader.reifier.stack.val = []
  emptyValues : reader.reifier.values.val = []
  idle : reader.running = false
  noAppend : reader.append_guard = none

/-- A completed root preserves both endpoints and extends the interpreted
guard prefix only after the physical duplicate cursor has finished. -/
theorem collect_finished_guard (ctx : ReadContext) (before after : readback.Readback)
    (input : machine.Input) (nodes recent : alloc.vec.Vec Node)
    (guards : alloc.vec.Vec Usize) (base : List Usize)
    (side : GuardSide) (cursor id : Usize) (left right guard : Pat) (stored : List Pat)
    (root : before.root = side.root cursor) (arena : Keeps ctx.base nodes.deref)
    (lhs : OutputAt ctx.spell nodes.deref before.reifier.names.val before.row.left left)
    (rhs : OutputAt ctx.spell nodes.deref before.reifier.names.val before.row.right right)
    (buffer : GuardBuffer ctx base before nodes.deref guards stored)
    (position : FinishRoot before after.reifier id after)
    (read : ReifierObservation ctx before.reifier nodes.deref guard (.Ready id) after.reifier recent.deref)
    (room : guards.val.length < Usize.max) :
    ∃ (next : Usize) (output : alloc.vec.Vec Usize) (credits : Nat), next.val = cursor.val + 1 ∧
      credits ≤ guards.val.length - before.row.first_guard.val + 1 ∧
      let settled := ReaderGuardSettled before side next after.reifier
      ReadRun input after recent guards credits settled recent output ∧
      ReaderIdle ctx settled recent.deref ∧
      OutputAt ctx.spell recent.deref settled.reifier.names.val settled.row.left left ∧
      OutputAt ctx.spell recent.deref settled.reifier.names.val settled.row.right right ∧
      GuardBuffer ctx base settled recent.deref output (stored ++ [guard]) := by
  obtain ⟨next, increment, shape⟩ := finish_guard_position root position
  obtain ⟨keeps, names, topology, distinct, memo, frames, values, phase, decoded⟩ := read
  have start : after.row.first_guard = before.row.first_guard := by rw [shape]; rfl
  have updated := buffer.kept start keeps names
  have pending : after.append_guard = some (id, after.row.first_guard) := by rw [shape]; rfl
  have scan := guard_scanning_start ctx base after recent.deref guards stored id updated pending
  obtain ⟨credit, final, bound, run, receipt⟩ :=
    guard_scan_finishes after input recent guards id after.row.first_guard scan room
  have guardsAt := guard_buffer_finish updated decoded receipt
  have ready : ReaderIdle ctx ({ after with append_guard := none }) recent.deref :=
    ⟨arena.trans keeps, topology, distinct, memo, phase, frames, values, by rw [shape]; rfl, rfl⟩
  have same : { after with append_guard := none } = ReaderGuardSettled before side next after.reifier := by
    rw [shape]
    rfl
  rw [same] at run guardsAt ready
  have leftAt : (ReaderGuardSettled before side next after.reifier).row.left = before.row.left := rfl
  have rightAt : (ReaderGuardSettled before side next after.reifier).row.right = before.row.right := rfl
  rw [start] at bound
  exact ⟨next, final, credit, increment, bound, run, ready,
    leftAt.symm ▸ output_kept lhs keeps names, rightAt.symm ▸ output_kept rhs keeps names, guardsAt⟩

/-- Service the actual running guard once. A retained term obligation keeps
the prefix, and a reified guard enters its actual finite duplicate scan. -/
theorem guard_service (ctx : ReadContext) (reader : readback.Readback)
    (input : machine.Input) (nodes : alloc.vec.Vec Node) (guards : alloc.vec.Vec Usize)
    (base : List Usize) (side : GuardSide) (cursor : Usize) (left right target : Pat) (stored : List Pat)
    (well : ctx.Well) (source : input.terms.deref = ctx.source) (scope : reader.scope = ctx.scope)
    (working : reader.running = true) (appendIdle : reader.append_guard = none)
    (root : reader.root = side.root cursor) (inside : cursor < (side.range reader).end)
    (represented : ReifierAt ctx reader.reifier nodes.deref target)
    (lhs : OutputAt ctx.spell nodes.deref reader.reifier.names.val reader.row.left left)
    (rhs : OutputAt ctx.spell nodes.deref reader.reifier.names.val reader.row.right right)
    (buffer : GuardBuffer ctx base reader nodes.deref guards stored)
    (termRoom : TermRoom reader.reifier nodes) (guardRoom : guards.val.length < Usize.max) :
    reader.step input nodes guards ⦃ event after recent keep =>
      event = .Pending ∧ keep = guards ∧
      ((after = { reader with reifier := after.reifier } ∧
        ReifierAt ctx after.reifier recent.deref target ∧
        OutputAt ctx.spell recent.deref after.reifier.names.val after.row.left left ∧
        OutputAt ctx.spell recent.deref after.reifier.names.val after.row.right right ∧
        GuardBuffer ctx base after recent.deref guards stored) ∨
      ∃ (next : Usize) (written : alloc.vec.Vec Usize) (credits : Nat),
        next.val = cursor.val + 1 ∧ credits ≤ guards.val.length - reader.row.first_guard.val + 1 ∧
        let settled := ReaderGuardSettled reader side next after.reifier
        ReadRun input after recent guards credits settled recent written ∧ ReaderIdle ctx settled recent.deref ∧
        OutputAt ctx.spell recent.deref settled.reifier.names.val settled.row.left left ∧
        OutputAt ctx.spell recent.deref settled.reifier.names.val settled.row.right right ∧
        GuardBuffer ctx base settled recent.deref written (stored ++ [target])) ⦄ := by
  have active : RootInside reader := by cases side <;> simpa [RootInside, root, GuardSide.root, GuardSide.range] using inside
  apply WP.spec_mono (running_readback_spec ctx reader input nodes guards target well source scope working
    appendIdle active represented termRoom)
  rintro ⟨event, after, recent, keep⟩ ⟨reported, kept, effect⟩
  subst event
  subst keep
  rcases effect with pending | ready
  · obtain ⟨shape, kept, names, next⟩ := pending
    have lhsAt : after.row.left = reader.row.left := by rw [shape]
    have rhsAt : after.row.right = reader.row.right := by rw [shape]
    have start : after.row.first_guard = reader.row.first_guard := by rw [shape]
    exact ⟨rfl, rfl, .inl ⟨shape, next, lhsAt.symm ▸ output_kept lhs kept names,
      rhsAt.symm ▸ output_kept rhs kept names, buffer.kept start kept names⟩⟩
  · obtain ⟨id, position, read⟩ := ready
    exact ⟨rfl, rfl, .inr (collect_finished_guard ctx reader after input nodes recent guards base side cursor id
      left right target stored root represented.keepBase lhs rhs buffer position read guardRoom)⟩

end RwLogVerified.DirectReference
