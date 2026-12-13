import RwLogVerified.SortReduction

/-! Discovery of the variables that occur below recognized sort guards. -/
namespace RwLogVerified.SortDiscovery

open Aeneas Aeneas.Std Result rwlog_certificate
open SourceCertificate (StackAt returnedBind stack_pop_sound stack_push_sound)
open rwlog_graph.lowering (Stack stack_pop stack_push)
open sort_reduction (RowSortReduction ReductionStep Anchor)
open Runtime.Term (Node slice_get_list)
open SortReduction (AnchorsAt)
open alloc.vec (Vec)

/-- Every live work item came from a recognized sort column. -/
def PendingColumnsAt (scope : ground.Scope) (stack : Stack (Usize × Usize)) : Prop :=
  ∃ pending, StackAt stack pending ∧ ∀ pair ∈ pending,
    ∃ code, ground.sort_column scope.automaton code = .ok (some pair.2)

theorem pending_empty {scope : ground.Scope} {stack : Stack (Usize × Usize)}
    (empty : stack.used = 0#usize) : PendingColumnsAt scope stack := by
  exact ⟨[], ⟨by simp [empty], stack.slots.val, by simp⟩, by simp⟩

theorem pending_push {scope : ground.Scope} {before after : Stack (Usize × Usize)}
    {pair : Usize × Usize} (known : PendingColumnsAt scope before)
    (column : ∃ code, ground.sort_column scope.automaton code = .ok (some pair.2))
    (ran : stack_push before pair = .ok after) : PendingColumnsAt scope after := by
  obtain ⟨items, stacked, columns⟩ := known
  refine ⟨pair :: items, stack_push_sound stacked ran, ?_⟩
  intro item found
  rcases List.mem_cons.mp found with rfl | prior
  · exact column
  · exact columns item prior

private theorem pending_pop {scope : ground.Scope} {before after : Stack (Usize × Usize)}
    {entry : Option (Usize × Usize)} (known : PendingColumnsAt scope before)
    (ran : stack_pop before = .ok (entry, after)) : PendingColumnsAt scope after ∧
      ∀ pair, entry = some pair → ∃ code, ground.sort_column scope.automaton code = .ok (some pair.2) := by
  obtain ⟨items, stacked, columns⟩ := known
  obtain ⟨head, tail⟩ := stack_pop_sound stacked ran
  cases items with
  | nil => exact ⟨⟨[], tail, by simp⟩, by simp [head]⟩
  | cons first rest =>
    refine ⟨⟨rest, tail, fun pair used => columns pair (List.mem_cons_of_mem _ used)⟩, ?_⟩
    intro pair took
    obtain rfl := Option.some.inj (took.symm.trans head)
    exact columns _ List.mem_cons_self

/-- Discovery either stays in the same phase or delegates to the search opener. -/
theorem discover_exact {scope nodes guards row status after} {work : RowSortReduction}
    (aligned : work.row = row) (anchors : AnchorsAt scope nodes guards row work.anchors.val)
    (queued : PendingColumnsAt scope work.pending) (phase : work.phase = .Discover)
    (ran : work.discover nodes.deref = .ok (status, after)) :
    (status = .Pending ∧ after.phase = .Discover ∧ after.row = row ∧
      AnchorsAt scope nodes guards row after.anchors.val ∧ PendingColumnsAt scope after.pending) ∨
    ∃ exhausted : RowSortReduction, exhausted.row = row ∧
      AnchorsAt scope nodes guards row exhausted.anchors.val ∧ exhausted.begin_search = .ok (status, after) := by
  let outcome : Prop := (status = .Pending ∧ after.phase = .Discover ∧ after.row = row ∧
      AnchorsAt scope nodes guards row after.anchors.val ∧ PendingColumnsAt scope after.pending) ∨
    ∃ exhausted : RowSortReduction, exhausted.row = row ∧
      AnchorsAt scope nodes guards row exhausted.anchors.val ∧ exhausted.begin_search = .ok (status, after)
  change outcome
  have stay {changed : RowSortReduction} (still : changed.phase = .Discover)
      (same : changed.row = row) (kept : AnchorsAt scope nodes guards row changed.anchors.val)
      (pending : PendingColumnsAt scope changed.pending)
      (done : (ok (.Pending, changed) : Result (ReductionStep × RowSortReduction)) = .ok (status, after)) : outcome := by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective done).symm
    exact .inl ⟨rfl, still, same, kept, pending⟩
  unfold RowSortReduction.discover at ran
  obtain ⟨⟨entry, remaining⟩, popped, rest⟩ := returnedBind ran
  obtain ⟨pending, known⟩ := pending_pop queued popped
  cases entry with
  | none => exact .inr ⟨{ work with pending := remaining }, aligned, anchors, rest⟩
  | some pair =>
    obtain ⟨term, column⟩ := pair
    have checkedColumn : ∃ code, ground.sort_column scope.automaton code = .ok (some column) :=
      known (term, column) rfl
    simp only [lift, bind_ok] at rest
    conv at rest => lhs; whnf
    cases localized : Usize.checked_sub term work.first_node with
    | none =>
      rw [localized] at rest
      exact stay (changed := { work with pending := remaining }) phase aligned anchors pending rest
    | some localTerm =>
      rw [localized] at rest
      change (if term ≥ work.end_node then ok (.Pending, { work with pending := remaining }) else _) =
        .ok (status, after) at rest
      split at rest
      · exact stay (changed := { work with pending := remaining }) phase aligned anchors pending rest
      · split at rest
        · obtain ⟨grown, _, requeue⟩ := returnedBind rest
          obtain ⟨later, inserted, done⟩ := returnedBind requeue
          exact stay (changed := { work with pending := later, seen := grown })
            phase aligned anchors (pending_push pending checkedColumn inserted) done
        · obtain ⟨seen, _, expanded⟩ := returnedBind rest
          cases seen with
          | true => exact stay (changed := { work with pending := remaining }) phase aligned anchors pending expanded
          | false =>
            have marked {current : RowSortReduction}
                (still : current.phase = .Discover) (same : current.row = row)
                (kept : AnchorsAt scope nodes guards row current.anchors.val)
                (live : PendingColumnsAt scope current.pending)
                (finished : (do
                  let (_, write) ← Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) current.seen localTerm
                  ok (ReductionStep.Pending, { current with seen := write true })) = .ok (status, after)) : outcome := by
              obtain ⟨⟨_, write⟩, _, done⟩ := returnedBind finished
              exact stay (changed := { current with seen := write true }) still same kept live done
            simp only [slice_get_list, bind_ok] at expanded
            cases read : nodes.deref.val[term.val]? with
            | none =>
              simp only [read] at expanded
              exact marked (current := { work with pending := remaining }) phase aligned anchors pending expanded
            | some node =>
              simp only [read] at expanded
              cases node with
              | Sym _ =>
                exact marked (current := { work with pending := remaining }) phase aligned anchors pending expanded
              | App function argument =>
                obtain ⟨arguments, first, back⟩ := returnedBind expanded
                obtain ⟨next, second, markedAt⟩ := returnedBind back
                exact marked (current := { work with pending := next }) phase aligned anchors
                  (pending_push (pending_push pending checkedColumn first) checkedColumn second) markedAt
              | Var slot =>
                change (if slot < work.row.width then _ else _ : Result (ReductionStep × RowSortReduction)) =
                  .ok (status, after) at expanded
                split at expanded
                · obtain ⟨⟨done, next⟩, registered, more⟩ := returnedBind expanded
                  obtain ⟨kept, _, _, frame⟩ := SortReduction.register_preserves
                    (before := { work with pending := remaining }) (anchor := ⟨slot, column, false⟩) anchors
                    (SortReduction.derived_anchor_at checkedColumn rfl) registered
                  have same : next.row = row := by rw [frame]; exact aligned
                  have still : next.phase = .Discover := by rw [frame]; exact phase
                  have live : PendingColumnsAt scope next.pending := by rw [frame]; exact pending
                  cases done with
                  | true => exact marked still same kept live more
                  | false =>
                    obtain ⟨later, requeued, finished⟩ := returnedBind more
                    exact stay (changed := { next with pending := later })
                      still same kept (pending_push live checkedColumn requeued) finished
                · exact marked (current := { work with pending := remaining }) phase aligned anchors pending expanded

end RwLogVerified.SortDiscovery
