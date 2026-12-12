import RwLogVerified.DirectReference.GuardProgress

/-! A single guard-prefix invariant connects native range selection, each
bounded guard write, and the final Ready row. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open Runtime.Term (Node)

structure GuardCursorAt (ctx : ReadContext) (input : machine.Input) (base : List Usize) (side : GuardSide)
    (cursor : Usize) (reader : readback.Readback) (nodes : Slice Node) (guards : alloc.vec.Vec Usize)
    (left right : Pat) (past consumed pending : List Pat) : Prop where
  scope : reader.scope = ctx.scope
  root : reader.root = side.root cursor
  position : cursor.val = (side.range reader).first.val + consumed.length
  range : GuardRangeAt ctx input base (side.range reader) (consumed ++ pending)
  leftAt : OutputAt ctx.spell nodes reader.reifier.names.val reader.row.left left
  rightAt : OutputAt ctx.spell nodes reader.reifier.names.val reader.row.right right
  buffer : GuardBuffer ctx base reader nodes guards (past ++ consumed)

theorem GuardCursorAt.inside {ctx : ReadContext} {input : machine.Input} {base : List Usize}
    {side : GuardSide} {cursor : Usize} {reader : readback.Readback} {nodes : Slice Node} {guards : alloc.vec.Vec Usize}
    {left right p : Pat} {past consumed pending : List Pat}
    (known : GuardCursorAt ctx input base side cursor reader nodes guards left right past consumed (p :: pending)) :
    cursor < (side.range reader).end := by
  have count := known.range.count
  have start := known.position
  simp only [List.length_append, List.length_cons] at count
  scalar_tac

theorem GuardCursorAt.end_position {ctx : ReadContext} {input : machine.Input} {base : List Usize}
    {side : GuardSide} {cursor : Usize} {reader : readback.Readback} {nodes : Slice Node} {guards : alloc.vec.Vec Usize}
    {left right : Pat} {past consumed : List Pat}
    (known : GuardCursorAt ctx input base side cursor reader nodes guards left right past consumed []) :
    reader.root = side.root (side.range reader).end := by
  have equal : cursor = (side.range reader).end :=
    UScalar.eq_of_val_eq (known.position.trans (by simpa using known.range.count))
  rw [known.root, equal]

/-- Select the exact immutable in-range guard, then initialize the actual
native term cursor for that guard. -/
theorem begin_guard (ctx : ReadContext) (input : machine.Input) (base : List Usize)
    (side : GuardSide) (reader : readback.Readback) (cursor : Usize)
    (nodes : alloc.vec.Vec Node) (guards : alloc.vec.Vec Usize) (left right target : Pat) (past done later : List Pat)
    (state : GuardCursorAt ctx input base side cursor reader nodes.deref guards left right past done (target :: later))
    (idle : ReaderIdle ctx reader nodes.deref) :
    reader.step input nodes guards ⦃ event after recent retained =>
      event = .Pending ∧ recent = nodes ∧ retained = guards ∧ after.running = true ∧
      after.append_guard = none ∧ ReifierAt ctx after.reifier nodes.deref target ∧
      GuardCursorAt ctx input base side cursor after nodes.deref guards left right past done (target :: later) ⦄ := by
  obtain ⟨ids, _, physical, _⟩ := state.buffer.values
  obtain ⟨view, physicalRead, exactTarget⟩ :=
    guard_range_input state.range rfl state.position state.scope physical
  have selected : reader.root_view input guards.deref = .ok (some view) := by
    cases side <;> simpa only [readback.Readback.root_view, state.root, GuardSide.root, GuardSide.range] using physicalRead
  have inside : RootInside reader := by
    cases side <;> simpa only [RootInside, state.root, GuardSide.root, GuardSide.range] using state.inside
  apply WP.spec_mono (begin_root_spec ctx reader input nodes guards target view exactTarget selected idle.idle
    idle.noAppend inside idle.phase idle.emptyFrames idle.emptyValues idle.arena idle.topological idle.alpha idle.memo)
  rintro ⟨event, after, recent, retained⟩ ⟨reported, sameNodes, sameGuards, ⟨frames, shape⟩, ready⟩
  subst event
  subst recent
  subst retained
  subst after
  exact ⟨rfl, rfl, rfl, rfl, idle.noAppend, ready, state.scope, state.root, state.position,
    state.range, state.leftAt, state.rightAt, state.buffer.kept rfl (.refl _) (.refl _)⟩

theorem guard_cursor_advance {ctx : ReadContext} {input : machine.Input} {base : List Usize}
    {side : GuardSide} {cursor next : Usize} {reader : readback.Readback} {reifier : readback.Reifier}
    {nodes recent : Slice Node} {guards output : alloc.vec.Vec Usize} {left right target : Pat} {past done later : List Pat}
    (before : GuardCursorAt ctx input base side cursor reader nodes guards left right past done (target :: later))
    (moved : next.val = cursor.val + 1)
    (lhs : OutputAt ctx.spell recent reifier.names.val reader.row.left left)
    (rhs : OutputAt ctx.spell recent reifier.names.val reader.row.right right)
    (buffer : GuardBuffer ctx base (ReaderGuardSettled reader side next reifier) recent output
      ((past ++ done) ++ [target])) :
    GuardCursorAt ctx input base side next (ReaderGuardSettled reader side next reifier) recent output
      left right past (done ++ [target]) later := by
  refine ⟨before.scope, rfl, ?_, ?_, lhs, rhs, ?_⟩
  · have same : side.range (ReaderGuardSettled reader side next reifier) = side.range reader := by cases side <;> rfl
    rw [same, moved, before.position, List.length_append, List.length_singleton]
    omega
  · have same : side.range (ReaderGuardSettled reader side next reifier) = side.range reader := by cases side <;> rfl
    simpa only [same, List.append_assoc, List.singleton_append] using before.range
  · simpa only [List.append_assoc] using buffer

/-- The cursor carries exactly the consumed guard prefix as it executes the
native single-credit term and duplicate-scan path. -/
theorem service_guard_cursor (ctx : ReadContext) (input : machine.Input) (base : List Usize)
    (side : GuardSide) (reader : readback.Readback) (cursor : Usize)
    (nodes : alloc.vec.Vec Node) (guards : alloc.vec.Vec Usize) (left right target : Pat) (past done later : List Pat)
    (state : GuardCursorAt ctx input base side cursor reader nodes.deref guards left right past done (target :: later))
    (well : ctx.Well) (source : input.terms.deref = ctx.source)
    (running : reader.running = true) (unblocked : reader.append_guard = none)
    (represented : ReifierAt ctx reader.reifier nodes.deref target)
    (termRoom : TermRoom reader.reifier nodes) (guardRoom : guards.val.length < Usize.max) :
    reader.step input nodes guards ⦃ event after recent retained =>
      event = .Pending ∧ retained = guards ∧
      ((after = { reader with reifier := after.reifier } ∧ ReifierAt ctx after.reifier recent.deref target ∧
        GuardCursorAt ctx input base side cursor after recent.deref guards left right past done (target :: later)) ∨
       ∃ (next : Usize) (written : alloc.vec.Vec Usize) (credits : Nat),
        let settled := ReaderGuardSettled reader side next after.reifier
        credits ≤ guards.val.length - reader.row.first_guard.val + 1 ∧
        ReadRun input after recent guards credits settled recent written ∧ ReaderIdle ctx settled recent.deref ∧
        GuardCursorAt ctx input base side next settled recent.deref written left right past (done ++ [target]) later) ⦄ := by
  apply WP.spec_mono (guard_service ctx reader input nodes guards base side cursor left right target (past ++ done)
    well source state.scope running unblocked state.root state.inside represented state.leftAt state.rightAt state.buffer termRoom guardRoom)
  rintro ⟨event, after, recent, retained⟩ ⟨reported, same, progress⟩
  subst event
  subst retained
  refine ⟨rfl, rfl, ?_⟩
  rcases progress with ⟨shape, termAt, lhs, rhs, buffer⟩ | ⟨next, written, credits, moved, bound, run, idle, lhs, rhs, buffer⟩
  · refine .inl ⟨shape, termAt, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, lhs, rhs, buffer⟩ <;> rw [shape]
    · exact state.scope
    · exact state.root
    · cases side <;> exact state.position
    · cases side <;> exact state.range
  · exact .inr ⟨next, written, credits, bound, run, idle, guard_cursor_advance state moved lhs rhs buffer⟩

/-- On exhausting the first physical guard range, transfer its exact
consumed prefix to the new second-range cursor. -/
theorem begin_second_range (ctx : ReadContext) (input : machine.Input) (base : List Usize)
    (cursor : Usize) (reader : readback.Readback) (nodes : alloc.vec.Vec Node) (guards : alloc.vec.Vec Usize)
    (left right : Pat) (first second : List Pat)
    (old : GuardCursorAt ctx input base .first cursor reader nodes.deref guards left right [] first [])
    (idle : ReaderIdle ctx reader nodes.deref)
    (following : GuardRangeAt ctx input base reader.second second) :
    ∃ after, reader.step input nodes guards = .ok (.Pending, after, nodes, guards) ∧
      ReaderIdle ctx after nodes.deref ∧
      GuardCursorAt ctx input base .second reader.second.first after nodes.deref guards left right first [] second := by
  let after := { reader with root := .Second reader.second.first }
  refine ⟨after, first_range_done reader input nodes guards old.end_position idle.noAppend, ?_, ?_⟩
  · exact ⟨idle.arena, idle.topological, idle.alpha, idle.memo, idle.phase,
      idle.emptyFrames, idle.emptyValues, idle.idle, idle.noAppend⟩
  · exact ⟨old.scope, rfl, by simp [GuardSide.range, after], following, old.leftAt, old.rightAt,
      by simpa using old.buffer.kept (after := after) rfl (.refl _) (.refl _)⟩

/-- The exhausted second range takes one actual Pending credit to Done and
the next native credit returns the exact interpreted row. -/
theorem complete_guard_ranges (ctx : ReadContext) (input : machine.Input) (base : List Usize)
    (cursor : Usize) (reader : readback.Readback) (nodes : alloc.vec.Vec Node) (guards : alloc.vec.Vec Usize)
    (original : Span) (first second : List Pat) (M : Interp)
    (split : original.c = first ++ second)
    (final : GuardCursorAt ctx input base .second cursor reader nodes.deref guards original.l original.r first second [])
    (idle : ReaderIdle ctx reader nodes.deref) :
    ∃ (settled : readback.Readback) (row : machine.Row) (dense : Span) (ready : readback.Readback),
      reader.step input nodes guards = .ok (.Pending, settled, nodes, guards) ∧
      settled.step input nodes guards = .ok (.Ready row, ready, nodes, guards) ∧
      Runtime.Term.TermAt nodes.deref ctx.spell settled.reifier.names.val.length ⟨row.left, 0#usize⟩ dense.l ∧
      Runtime.Term.TermAt nodes.deref ctx.spell settled.reifier.names.val.length ⟨row.right, 0#usize⟩ dense.r ∧
      List.Forall₂ (fun id p => Runtime.Term.TermAt nodes.deref ctx.spell settled.reifier.names.val.length ⟨id, 0#usize⟩ p)
        ((guards.val.drop row.first_guard.val).take (row.end_guard.val - row.first_guard.val)) dense.c ∧
      dense.denAt M = original.denAt M := by
  let settled := { reader with root := .Done }
  have terminalBuffer : GuardBuffer ctx base settled nodes.deref guards original.c := by
    rw [split]
    exact final.buffer.kept rfl (.refl _) (.refl _)
  obtain ⟨⟨event, ready, recent, retained⟩, actual, kept, same, row, dense, reported, _, lhs, rhs, gs, pairs⟩ :=
    read_result (ready_guard_denotation ctx original base settled input nodes guards M
      rfl idle.noAppend idle.alpha final.leftAt final.rightAt terminalBuffer)
  subst event
  subst recent
  subst retained
  exact ⟨settled, row, dense, ready, second_range_done reader input nodes guards final.end_position idle.noAppend,
    actual, lhs, rhs, gs, pairs⟩

/-- The actual return from the right endpoint initializes the guard-prefix
invariant. Both endpoint handles are interpreted under the updated shared
name bank. -/
theorem right_endpoint_guard_cursor (ctx : ReadContext) (input : machine.Input) (base : List Usize)
    (reader : readback.Readback) (nodes : alloc.vec.Vec Node) (guards : alloc.vec.Vec Usize)
    (left right : Pat) (first : List Pat)
    (scope : reader.scope = ctx.scope) (root : reader.root = .Right)
    (working : reader.running = true) (noAppend : reader.append_guard = none)
    (well : ctx.Well) (source : input.terms.deref = ctx.source)
    (running : ReifierAt ctx reader.reifier nodes.deref right)
    (lhs : OutputAt ctx.spell nodes.deref reader.reifier.names.val reader.row.left left)
    (noneRead : GuardBuffer ctx base reader nodes.deref guards [])
    (range : GuardRangeAt ctx input base reader.first first)
    (room : TermRoom reader.reifier nodes) :
    reader.step input nodes guards ⦃ event after recent kept =>
      event = .Pending ∧ kept = guards ∧
      ((after = { reader with reifier := after.reifier } ∧ ReifierAt ctx after.reifier recent.deref right ∧
        OutputAt ctx.spell recent.deref after.reifier.names.val after.row.left left ∧
        GuardBuffer ctx base after recent.deref guards []) ∨
      (ReaderIdle ctx after recent.deref ∧
        GuardCursorAt ctx input base .first reader.first.first after recent.deref guards left right [] [] first)) ⦄ := by
  have inside : RootInside reader := by simp [RootInside, root]
  apply WP.spec_mono (running_readback_spec ctx reader input nodes guards right well source scope
    working noAppend inside running room)
  rintro ⟨event, after, recent, retained⟩ ⟨reported, kept, credit⟩
  subst event
  subst retained
  refine ⟨rfl, rfl, ?_⟩
  rcases credit with ⟨shape, retains, names, live⟩ | ⟨id, finished, retains, names, topo, distinct, memo, frames, values, phase, decoded⟩
  · have leftAt : after.row.left = reader.row.left := by rw [shape]
    have guardAt : after.row.first_guard = reader.row.first_guard := by rw [shape]
    exact .inl ⟨shape, live, leftAt.symm ▸ output_kept lhs retains names, noneRead.kept guardAt retains names⟩
  · have shape := finished
    simp only [FinishRoot, root] at shape
    have idle : ReaderIdle ctx after recent.deref :=
      ⟨running.keepBase.trans retains, topo, distinct, memo, phase, frames, values,
        by rw [shape], by rw [shape]; exact noAppend⟩
    have leftAt : after.row.left = reader.row.left := by rw [shape]
    have rightAt : after.row.right = id := by rw [shape]
    have guardAt : after.row.first_guard = reader.row.first_guard := by rw [shape]
    refine .inr ⟨idle, ?_⟩
    exact ⟨by rw [shape]; exact scope, by rw [shape]; rfl,
      by rw [shape]; simp [GuardSide.range],
      by rw [shape]; exact range, leftAt.symm ▸ output_kept lhs retains names,
      rightAt.symm ▸ decoded, noneRead.kept guardAt retains names⟩

end RwLogVerified.DirectReference
