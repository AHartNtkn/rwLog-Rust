import RwLogVerified.Search
import RwLogVerified.SourceValidation

/-!
# Checked search initialization

Structural rejection returns the input snapshot with its existing memo and
arena nodes. A ready cursor begins at depth zero with checked productivity
flags. Proofs of the source sort condition can be supplied independently.
-/

open Aeneas Aeneas.Std Result

namespace rwlog_core.search.SearchInit

/-- Both outcomes expose the retained unfolding snapshot. -/
def unfolding : search.SearchInit → eval.Unfolding
  | .Ready state => state.unfolding
  | .Invalid snapshot => snapshot

/-- Only a validated query starts a search. -/
def isReady : search.SearchInit → Prop
  | .Ready _ => True
  | .Invalid _ => False

end rwlog_core.search.SearchInit

namespace RwLogVerified

open rwlog_core RwLog RwLog.Optimized
open RwLogVerified.SourceValidation (DenseProgramAt checkBudget check_spec)

variable {nm : Option Nat → Sym} {names : Nat → Name}

/-- Validation preserves the represented program, the query handles and the
memo, even when the structural check fails. -/
structure ValidationSnapshot (nm : Option Nat → Sym) (names : Nat → Name)
    (P : Program) (q : Rel) (query : eval.Expr) (initial next : eval.Unfolding) : Prop where
  unfolding : UnfoldingAt nm names P next
  dense : DenseProgramAt nm names next.arena next.definitions.deref P
  query : ExprAt nm names next.arena query q
  definitions : next.definitions = initial.definitions
  memo : next.memo = initial.memo
  nodes : next.arena.nodes.val = initial.arena.nodes.val
  ticks : next.arena.ticks.val ≤ initial.arena.ticks.val + checkBudget P q

/-- The consuming validation wrapper keeps the cache and source handles and
returns exactly the native structural decision. -/
theorem unfolding_validate_source_spec (hnm : Function.Injective nm) (session : eval.Unfolding)
    (P : Program) (q : Rel) (query : eval.Expr) (hs : UnfoldingAt nm names P session)
    (hd : DenseProgramAt nm names session.arena session.definitions.deref P)
    (hq : ExprAt nm names session.arena query q) (hr : Room session.arena (checkBudget P q)) :
    eval.Unfolding.validate_source session query ⦃ valid next =>
      ValidationSnapshot nm names P q query session next ∧
        (valid = true ↔ Validation.structural P q = true) ⦄ := by
  unfold eval.Unfolding.validate_source
  dsimp only
  step with check_spec hnm session.arena session.definitions.deref P query q hs.arena hd hq hr
    as ⟨valid, arena, hi, hn, ht, hvalid⟩
  have he := Extends.of_eq hn
  have hnext : UnfoldingAt nm names P { session with arena := arena } :=
    ⟨hi, hs.definitions.extends he, hs.memo.extends he⟩
  exact ⟨⟨hnext, hd.extends he, hq.extends he, rfl, rfl, hn, ht⟩, hvalid⟩

/-- The initialization decision records which source condition admits the
query, and a ready cursor stores the same query at depth zero. -/
structure CheckedSearchInit (nm : Option Nat → Sym) (names : Nat → Name)
    (P : Program) (q : Rel) (query : eval.Expr) (session : eval.Unfolding)
    (admissible : Prop) (result : search.SearchInit) : Prop where
  snapshot : ValidationSnapshot nm names P q query session result.unfolding
  ready : result.isReady ↔ admissible
  start : match result with
    | .Ready state => SearchAt nm names P q state ∧ state.query = query ∧ state.depth.val = 0
    | .Invalid _ => True

/-- The checked constructor starts precisely when the represented source
passes structural validation. -/
theorem search_new_checked_spec (hnm : Function.Injective nm) (session : eval.Unfolding)
    (P : Program) (q : Rel) (query : eval.Expr) (hs : UnfoldingAt nm names P session)
    (hd : DenseProgramAt nm names session.arena session.definitions.deref P)
    (hq : ExprAt nm names session.arena query q) (hr : Room session.arena (checkBudget P q)) :
    search.Search.new_checked session query ⦃ result =>
      CheckedSearchInit nm names P q query session (Validation.structural P q = true) result ⦄ := by
  unfold search.Search.new_checked
  step with unfolding_validate_source_spec hnm session P q query hs hd hq hr
    as ⟨valid, next, hnext, hvalid⟩
  cases valid with
  | false =>
    rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
    exact ⟨hnext, ⟨False.elim, fun h => by simpa using hvalid.mpr h⟩, trivial⟩
  | true =>
    rw [ite_eq_left (rfl : (true : Bool) = true)]
    step with search_new_spec hd.injective next P q query hnext.unfolding hnext.query
      as ⟨state, hstate, hunfolding, hquery, hdepth⟩
    have hretained : ValidationSnapshot nm names P q query session state.unfolding :=
      hunfolding.symm ▸ hnext
    exact ⟨hretained, ⟨fun _ => hvalid.mp rfl, fun _ => trivial⟩, hstate, hquery, hdepth⟩

/-- When the program carries independent sort evidence, ready initialization
is equivalent to full source well-formedness. -/
theorem search_new_checked_wellFormed_spec (hnm : Function.Injective nm) (session : eval.Unfolding)
    (P : Program) (q : Rel) (query : eval.Expr) (hs : UnfoldingAt nm names P session)
    (hd : DenseProgramAt nm names session.arena session.definitions.deref P)
    (hq : ExprAt nm names session.arena query q) (hsorts : P.sorts.WellFormed)
    (hr : Room session.arena (checkBudget P q)) :
    search.Search.new_checked session query ⦃ result =>
      CheckedSearchInit nm names P q query session (P.WellFormed q) result ⦄ := by
  refine WP.spec_mono (search_new_checked_spec hnm session P q query hs hd hq hr) ?_
  intro result h
  refine ⟨h.snapshot, h.ready.trans ?_, ?_⟩
  · exact ⟨fun h => (Validation.wellFormed_iff P q).mpr ⟨h, hsorts⟩,
      fun h => ((Validation.wellFormed_iff P q).mp h).1⟩
  · cases result <;> exact h.start

end RwLogVerified
