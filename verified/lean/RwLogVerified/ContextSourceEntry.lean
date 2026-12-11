import RwLogVerified.ContextSource
import RwLogVerified.SearchPinned

open Aeneas Aeneas.Std Result alloc.vec rwlog_core RwLog

namespace RwLogVerified.ContextSource

theorem unfolding_observe_spec (nm : Option Nat → Sym) (names : Nat → Name)
    (hNames : Function.Injective nm) {P : Program} {query : Rel} (before : eval.Unfolding)
    (native : eval.Expr) (limit allowance : Usize)
    (h : UnfoldingAt nm names P before) (hQuery : ExprAt nm names before.arena native query)
    (hRoom : Room before.arena (5 * before.definitions.val.length)) :
    eval.Unfolding.observe_context before native limit allowance ⦃ report after =>
      ReportAt nm P query allowance report ∧ UnfoldingAt nm names P after ∧
      after.definitions = before.definitions ∧ after.memo = before.memo ∧
      ReadFrame before.arena after.arena (5 * before.definitions.val.length) ⦄ := by
  unfold eval.Unfolding.observe_context
  step with run_spec nm names hNames P query before.arena before.definitions.deref native limit allowance
    h.arena h.definitions hQuery (by simpa only [Vec.deref, Slice.from_val] using hRoom) as ⟨report, arena, hFrame, hReport⟩
  have he := Extends.of_eq (congrArg Vec.val hFrame.nodes)
  refine ⟨hReport, ⟨hFrame.inv, h.definitions.extends he, h.memo.extends he⟩, ?_⟩
  simpa only [Vec.deref, Slice.from_val] using hFrame

/-- A compressed report can be consumed independently of the cursor.
Refusal and pausing preserve the original pinned evaluation obligation. -/
structure CursorRetained (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (query : Rel)
    (before after : search.Search) : Prop where
  state : SearchAt nm names P query after
  query_eq : after.query = before.query
  depth : after.depth = before.depth
  flags : after.flags = before.flags
  defs : after.unfolding.definitions = before.unfolding.definitions
  memo : after.unfolding.memo = before.unfolding.memo
  arena : ReadFrame before.unfolding.arena after.unfolding.arena
    (5 * before.unfolding.definitions.val.length)

theorem observe_context_spec (nm : Option Nat → Sym) (names : Nat → Name)
    (hNames : Function.Injective nm) {P : Program} {query : Rel}
    (before : search.Search) (limit allowance : Usize) (h : SearchAt nm names P query before)
    (hRoom : Room before.unfolding.arena (5 * before.unfolding.definitions.val.length)) :
    search.Search.observe_context before limit allowance ⦃ report after =>
      ReportAt nm P query allowance report ∧ CursorRetained nm names P query before after ⦄ := by
  unfold search.Search.observe_context
  step with unfolding_observe_spec nm names hNames before.unfolding before.query limit allowance
    h.unfolding h.query hRoom as ⟨report, after, hReport, hUnfolding, hDefs, hMemo, hFrame⟩
  have he := Extends.of_eq (congrArg Vec.val hFrame.nodes)
  exact ⟨hReport, ⟨hUnfolding, h.query.extends he, h.flagsUpper,
    by simpa only [hDefs] using h.flagsLength⟩, rfl, rfl, rfl, hDefs, hMemo, hFrame⟩

theorem CursorRetained.pinned_spec {nm : Option Nat → Sym} {names : Nat → Name}
    {P : Program} {query : Rel} {before after : search.Search}
    (h : CursorRetained nm names P query before after) (hnm : Function.Injective nm)
    (hNames : Function.Injective names)
    (hRoom : Room after.unfolding.arena
      ((pinnedPolicy (nm none) P query).budget before.depth.val)) :
    after.advance_pinned ⦃ PolicyStep nm names (pinnedPolicy (nm none) P query) after ⦄ := by
  apply search_advance_pinned_spec hnm hNames after h.state
  simpa only [h.depth] using hRoom

end RwLogVerified.ContextSource
