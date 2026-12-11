import RwLogVerified.Search

/-!
# Inspecting an emitted answer without consuming its continuation

Read a node in the arena associated with the emitted span, preserving the
query, memo, and all previous term identifiers.
-/

open Aeneas Aeneas.Std Result

namespace RwLogVerified

open rwlog_core RwLog

variable {nm : Option Nat → Sym} {names : Nat → Name}

theorem inspect_store_spec (arena : store.Store) (term : store.TermId)
    (hi : Inv arena) (hroom : Room arena 1) :
    store.Store.inspect arena term ⦃ node next =>
      node = arena.nodes.val[term.val]? ∧ next.nodes.val = arena.nodes.val ∧ Inv next ∧
        next.ticks.val ≤ arena.ticks.val + 1 ⦄ := by
  rw [store.Store.inspect]
  split
  · rename_i hbound
    have hiBound : term.val < arena.nodes.val.length := by scalar_tac
    step with read_spec arena term hi hiBound hroom as ⟨node, next, heq, hkept⟩
    exact ⟨heq.symm, hkept.nodes, hkept.inv, hkept.ticks.le⟩
  · rename_i hbound
    rw [WP.spec_ok]
    have ht : arena.nodes.val.length ≤ term.val := by scalar_tac
    exact ⟨(List.getElem?_eq_none ht).symm, rfl, hi, Nat.le_succ _⟩

theorem unfolding_inspect_spec {P : Program} (session : eval.Unfolding) (term : store.TermId)
    (hs : UnfoldingAt nm names P session) (hroom : Room session.arena 1) :
    eval.Unfolding.inspect session term ⦃ node next =>
      node = session.arena.nodes.val[term.val]? ∧ UnfoldingAt nm names P next ∧
      next.definitions = session.definitions ∧ next.memo = session.memo ∧
      next.arena.nodes.val = session.arena.nodes.val ∧ next.arena.ticks.val ≤ session.arena.ticks.val + 1 ⦄ := by
  rw [eval.Unfolding.inspect]
  step with inspect_store_spec session.arena term hs.arena hroom as ⟨node, arena, hnode, heq, hi, ht⟩
  have he := Extends.of_eq heq
  exact ⟨hnode, ⟨hi, hs.definitions.extends he, hs.memo.extends he⟩, heq, ht⟩

theorem search_inspect_spec {P : Program} {q : Rel} (state : search.Search) (term : store.TermId)
    (hs : SearchAt nm names P q state) (hroom : Room state.unfolding.arena 1) :
    search.Search.inspect state term ⦃ node next =>
      node = state.unfolding.arena.nodes.val[term.val]? ∧
      SearchAt nm names P q next ∧ next.depth = state.depth ∧ next.query = state.query ∧
      next.flags = state.flags ∧ next.unfolding.memo = state.unfolding.memo ∧
      next.unfolding.arena.nodes.val = state.unfolding.arena.nodes.val ∧
      next.unfolding.arena.ticks.val ≤ state.unfolding.arena.ticks.val + 1 ⦄ := by
  rw [search.Search.inspect]
  step with unfolding_inspect_spec state.unfolding term hs.unfolding hroom as ⟨node, next, hn, hu, hd, hm, heq, ht⟩
  have he := Extends.of_eq heq
  have hlength : state.flags.val.length = next.definitions.val.length := hd.symm ▸ hs.flagsLength
  exact ⟨hn, ⟨hu, hs.query.extends he, hs.flagsUpper, hlength⟩, hm, heq, ht⟩

end RwLogVerified
