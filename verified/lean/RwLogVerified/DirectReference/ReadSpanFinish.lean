import RwLogVerified.DirectReference.GuardRangeFinish

/-! End-to-end finite readback of both endpoints and both guard ranges of
a checked source leaf or one successfully solved merge. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open Runtime.Term (Node View)

theorem ReaderStart.idle_at {ctx : ReadContext} {reader : readback.Readback} {nodes : Slice Node}
    {left right : View} {first second : readback.GuardRange} {start : Usize}
    (layout : ReaderStart reader ctx.scope left right first second start)
    (arena : Keeps ctx.base nodes) (topo : Topological nodes) : ReaderIdle ctx reader nodes := by
  refine ⟨arena, topo, ?_, ?_, layout.phase, layout.stack, layout.values, layout.idle, layout.pending⟩
  · rw [layout.names]
    exact .nil
  · intro pair member
    simp [layout.memo] at member

private theorem idle_from_endpoint {ctx : ReadContext} {before after : readback.Readback}
    {nodes recent : Slice Node} {id : Usize} {target : Pat}
    (root : before.root = .Left ∨ before.root = .Right) (prior : ReaderIdle ctx before nodes)
    (position : FinishRoot before after.reifier id after)
    (result : ReifierObservation ctx before.reifier nodes target (.Ready id) after.reifier recent) :
    ReaderIdle ctx after recent := by
  obtain ⟨kept, names, topo, distinct, memo, frames, values, phase, decoded⟩ := result
  refine ⟨prior.arena.trans kept, topo, distinct, memo, phase, frames, values, ?_, ?_⟩
  · rcases root with r | r <;> simp only [FinishRoot, r] at position <;> rw [position]
  · rcases root with r | r <;> simp only [FinishRoot, r] at position <;> rw [position] <;> exact prior.noAppend

/-- Begin and finish the selected physical root. The resulting trace uses
only real reader credits and leaves the existing guard table untouched. -/
theorem selected_root_finishes (ctx : ReadContext) (input : machine.Input) (reader : readback.Readback)
    (nodes : alloc.vec.Vec Node) (guards : alloc.vec.Vec Usize) (view : View) (target : Pat)
    (rank : View → Nat) (order : ReadOrder ctx rank) (well : ctx.Well) (source : input.terms.deref = ctx.source)
    (scope : reader.scope = ctx.scope) (active : RootInside reader) (idle : ReaderIdle ctx reader nodes.deref)
    (physical : reader.root_view input guards.deref = .ok (some view)) (meaning : ctx.Input view target)
    (space : ∀ n current recent written, ReadRun input reader nodes guards n current recent written →
      ReaderRoom current recent written) :
    ∃ n after recent id, ReadRun input reader nodes guards n after recent guards ∧
      FinishRoot reader after.reifier id after ∧
      ReifierObservation ctx reader.reifier nodes.deref target (.Ready id) after.reifier recent.deref := by
  obtain ⟨⟨event, after, recent, kept⟩, actual, reported, sameNodes, sameGuards, ⟨stack, layout⟩, wellAt⟩ :=
    read_result (begin_root_spec ctx reader input nodes guards target view meaning physical idle.idle
      idle.noAppend active idle.phase idle.emptyFrames idle.emptyValues idle.arena idle.topological idle.alpha idle.memo)
  subst event
  subst recent
  subst kept
  subst after
  let started := { reader with reifier := { reader.reifier with stack }, running := true }
  have credit : ReadRun input reader nodes guards 1 started nodes guards := (ReadRun.root _ _ _).step actual
  have more : ∀ n current recent, ReadRun input started nodes guards n { started with reifier := current } recent guards →
      TermRoom current recent := fun _ _ _ path => (space _ _ _ _ (credit.append path)).1
  obtain ⟨n, after, recent, id, run, position, exactTerm⟩ :=
    running_root_finishes ctx input started nodes guards target rank order well source scope rfl
      idle.noAppend active wellAt more
  refine ⟨1 + n, after, recent, id, credit.append run, ?_, exactTerm⟩
  cases physicalRoot : reader.root <;> simp only [FinishRoot, started, physicalRoot] at position ⊢ <;> exact position

/-- A typed native reader reaches its real Ready event with precisely the
source or solved span family, assuming room at every reachable credit. -/
theorem read_span_finishes (ctx : ReadContext) (input : machine.Input) (reader : readback.Readback)
    (nodes : alloc.vec.Vec Node) (guards : alloc.vec.Vec Usize) (lhs rhs : View)
    (firstRange secondRange : readback.GuardRange) (original : Span) (first second : List Pat) (M : Interp)
    (rank : View → Nat) (order : ReadOrder ctx rank) (well : ctx.Well) (source : input.terms.deref = ctx.source)
    (layout : ReaderStart reader ctx.scope lhs rhs firstRange secondRange guards.len)
    (arena : Keeps ctx.base nodes.deref) (topo : Topological nodes.deref)
    (left : ctx.Input lhs original.l) (right : ctx.Input rhs original.r)
    (firstAt : GuardRangeAt ctx input guards.val firstRange first)
    (secondAt : GuardRangeAt ctx input guards.val secondRange second)
    (originalGuards : original.c = first ++ second)
    (space : ∀ n current recent written, ReadRun input reader nodes guards n current recent written →
      ReaderRoom current recent written) :
    ∃ n settled built output row, ∃ dense : Span, ∃ ready,
      ReadRun input reader nodes guards n settled built output ∧
      settled.step input built output = .ok (.Ready row, ready, built, output) ∧
      Runtime.Term.TermAt built.deref ctx.spell settled.reifier.names.val.length ⟨row.left, 0#usize⟩ dense.l ∧
      Runtime.Term.TermAt built.deref ctx.spell settled.reifier.names.val.length ⟨row.right, 0#usize⟩ dense.r ∧
      List.Forall₂ (fun id p => Runtime.Term.TermAt built.deref ctx.spell settled.reifier.names.val.length ⟨id, 0#usize⟩ p)
        ((output.val.drop row.first_guard.val).take (row.end_guard.val - row.first_guard.val)) dense.c ∧
      dense.denAt M = original.denAt M := by
  have idle := layout.idle_at arena topo
  have firstRoot : reader.root_view input guards.deref = .ok (some lhs) := by
    simp [readback.Readback.root_view, layout.root, layout.leftAt]
  have active : RootInside reader := by simp [RootInside, layout.root]
  obtain ⟨leftWork, afterLeft, leftNodes, leftId, leftPath, leftFinish, readLeft⟩ :=
    selected_root_finishes ctx input reader nodes guards lhs original.l rank order well source layout.scopeAt active
      idle firstRoot left space
  have leftIdle := idle_from_endpoint (Or.inl layout.root) idle leftFinish readLeft
  have leftShape := leftFinish
  simp only [FinishRoot, layout.root] at leftShape
  have rightRoot : afterLeft.root = .Right := by rw [leftShape]
  have rightScope : afterLeft.scope = ctx.scope := by rw [leftShape]; exact layout.scopeAt
  have rightSelected : afterLeft.root_view input guards.deref = .ok (some rhs) := by
    have rightId : afterLeft.right = rhs := by rw [leftShape]; exact layout.rightAt
    simp only [readback.Readback.root_view, rightRoot, rightId]
  have rightActive : RootInside afterLeft := by simp [RootInside, rightRoot]
  have roomRight : ∀ n current recent written, ReadRun input afterLeft leftNodes guards n current recent written →
      ReaderRoom current recent written := fun _ _ _ _ path => space _ _ _ _ (leftPath.append path)
  obtain ⟨rightWork, afterRight, portNodes, rightId, rightPath, rightFinish, readRight⟩ :=
    selected_root_finishes ctx input afterLeft leftNodes guards rhs original.r rank order well source rightScope
      rightActive leftIdle rightSelected right roomRight
  have portsIdle := idle_from_endpoint (Or.inr rightRoot) leftIdle rightFinish readRight
  have rightShape := rightFinish
  simp only [FinishRoot, rightRoot] at rightShape
  have leftStored : afterRight.row.left = leftId := by rw [rightShape, leftShape]
  have rightStored : afterRight.row.right = rightId := by rw [rightShape]
  have guardStart : afterRight.row.first_guard.val = guards.val.length := by
    rw [rightShape, leftShape]
    exact congrArg UScalar.val layout.guardStart
  have actualFirst : afterRight.first = firstRange := by rw [rightShape, leftShape]; exact layout.firstAt
  have actualSecond : afterRight.second = secondRange := by rw [rightShape, leftShape]; exact layout.secondAt
  have portScope : afterRight.scope = ctx.scope := by rw [rightShape]; exact rightScope
  have portRoot : afterRight.root = .First firstRange.first := by rw [rightShape, leftShape, layout.firstAt]
  have firstCursor : GuardCursorAt ctx input guards.val .first firstRange.first afterRight portNodes.deref guards
      original.l original.r [] [] first := by
    refine ⟨portScope, portRoot, ?_, ?_, ?_, ?_, GuardBuffer.empty ctx afterRight portNodes.deref guards guardStart⟩
    · simp [GuardSide.range, actualFirst]
    · change GuardRangeAt ctx input guards.val afterRight.first first
      rw [actualFirst]
      exact firstAt
    · exact leftStored.symm ▸ output_kept readLeft.2.2.2.2.2.2.2.2 readRight.1 readRight.2.1
    · exact rightStored.symm ▸ readRight.2.2.2.2.2.2.2.2
  have fromPorts := leftPath.append rightPath
  have roomFirst : ∀ n current recent written, ReadRun input afterRight portNodes guards n current recent written →
      ReaderRoom current recent written := fun _ _ _ _ path => space _ _ _ _ (fromPorts.append path)
  obtain ⟨firstWork, afterFirst, firstNodes, firstGuards, firstEnd, firstPath, firstIdle, firstKnown, _, keepsSecond⟩ :=
    guard_range_finishes ctx input guards.val .first afterRight firstRange.first portNodes guards
      original.l original.r [] [] first firstCursor portsIdle rank order well source roomFirst
  have following : GuardRangeAt ctx input guards.val afterFirst.second second := by
    rw [keepsSecond, actualSecond]
    exact secondAt
  obtain ⟨secondStart, switched, secondIdle, secondCursor⟩ :=
    begin_second_range ctx input guards.val firstEnd afterFirst firstNodes firstGuards
      original.l original.r first second firstKnown firstIdle following
  have switchPath : ReadRun input afterFirst firstNodes firstGuards 1 secondStart firstNodes firstGuards :=
    (ReadRun.root _ _ _).step switched
  have fromFirst := (fromPorts.append firstPath).append switchPath
  have roomSecond : ∀ n current recent written, ReadRun input secondStart firstNodes firstGuards n current recent written →
      ReaderRoom current recent written := fun _ _ _ _ path => space _ _ _ _ (fromFirst.append path)
  obtain ⟨secondWork, afterSecond, lastNodes, lastGuards, secondEnd, secondPath, secondDone, secondKnown, _, _⟩ :=
    guard_range_finishes ctx input guards.val .second secondStart afterFirst.second.first firstNodes firstGuards
      original.l original.r first [] second secondCursor secondIdle rank order well source roomSecond
  obtain ⟨settled, row, dense, ready, closed, actual, leftAt, rightAt, guardsAt, denotes⟩ :=
    complete_guard_ranges ctx input guards.val secondEnd afterSecond lastNodes lastGuards original first second M
      originalGuards secondKnown secondDone
  have closePath : ReadRun input afterSecond lastNodes lastGuards 1 settled lastNodes lastGuards :=
    (ReadRun.root _ _ _).step closed
  exact ⟨_, settled, lastNodes, lastGuards, row, dense, ready, (fromFirst.append secondPath).append closePath,
    actual, leftAt, rightAt, guardsAt, denotes⟩

end RwLogVerified.DirectReference
