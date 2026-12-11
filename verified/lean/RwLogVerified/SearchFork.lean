import RwLogVerified.SearchInit

/-! Independent working cursors for the same checked source snapshot. -/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core RwLog

namespace RwLogVerified

variable {nm : Option Nat → Sym} {names : Nat → Name}

theorem copy_expr_spec (query : eval.Expr) : eval.copy_expr query ⦃ out => out = query ⦄ := by
  induction query with
  | Zero | Span | Call => rw [eval.copy_expr, WP.spec_ok]
  | Conv body ih =>
    rw [eval.copy_expr]
    step with ih as ⟨copy, he⟩
    exact congrArg eval.Expr.Conv he
  | Or a b iha ihb | Seq a b iha ihb | And a b iha ihb =>
    rw [eval.copy_expr]
    step with iha as ⟨left, hl⟩
    step with ihb as ⟨right, hr⟩
    rw [hl, hr]

private theorem copy_records_spec {α : Type} (copy : core.marker.Copy α) (records : Slice α) :
    store.copy_records copy records ⦃ out => out.val = records.val ⦄ := by
  unfold store.copy_records store.copy_records_loop
  apply loop.spec_decr_nat (fun copied : Vec α => records.val.length - copied.val.length)
    (fun copied => copied.val.length ≤ records.val.length ∧ copied.val = records.val.take copied.val.length)
  · rintro copied ⟨hlen, heq⟩
    unfold store.copy_records_loop.body
    dsimp only
    split
    · rename_i htest
      have hi : copied.val.length < records.val.length := htest
      step with Slice.index_usize_spec records copied.len hi as ⟨value, hvalue⟩
      change value = records.val[copied.val.length] at hvalue
      step with Vec.push_spec copied value (hi.trans_le records.length_ineq) as ⟨next, hnext⟩
      have hsize : next.val.length = copied.val.length + 1 := by simp [hnext]
      refine ⟨by omega, ?_, by omega⟩
      rw [hsize, List.take_succ_eq_append_getElem hi, ← hvalue, ← heq, hnext]
    · rename_i htest
      have he : records.val.length ≤ copied.val.length := Nat.le_of_not_gt htest
      rw [WP.spec_ok]
      simpa only [List.take_of_length_le he] using heq
  · simp [Vec.new]

theorem store_fork_spec (arena : store.Store) : store.Store.fork arena ⦃ out => out = arena ⦄ := by
  unfold store.Store.fork
  step with copy_records_spec store.Node.Insts.CoreMarkerCopy arena.nodes.deref as ⟨nodes, hn⟩
  step with copy_records_spec store.Slot.Insts.CoreMarkerCopy arena.slots.deref as ⟨slots, hs⟩
  step with copy_records_spec store.Trie.Insts.CoreMarkerCopy arena.trie.deref as ⟨trie, ht⟩
  have hnodes : nodes = arena.nodes := Vec.ext _ _ (by simpa only [Vec.deref, Slice.from_val] using hn)
  have hslots : slots = arena.slots := Vec.ext _ _ (by simpa only [Vec.deref, Slice.from_val] using hs)
  have htrie : trie = arena.trie := Vec.ext _ _ (by simpa only [Vec.deref, Slice.from_val] using ht)
  rw [hnodes, hslots, htrie]

private theorem fork_definitions_spec (session : eval.Unfolding) :
    eval.Unfolding.fork_source_loop session (Vec.new eval.Expr) ⦃ arena defs =>
      arena = session.arena ∧ defs = session.definitions ⦄ := by
  unfold eval.Unfolding.fork_source_loop
  apply loop.spec_decr_nat (fun copied : Vec eval.Expr => session.definitions.val.length - copied.val.length)
    (fun copied => copied.val.length ≤ session.definitions.val.length ∧
      copied.val = session.definitions.val.take copied.val.length)
  · rintro copied ⟨hlen, heq⟩
    unfold eval.Unfolding.fork_source_loop.body
    dsimp only
    split
    · rename_i htest
      have hi : copied.val.length < session.definitions.val.length := htest
      step with Vec.index_usize_spec session.definitions copied.len hi as ⟨source, hsource⟩
      change source = session.definitions.val[copied.val.length] at hsource
      step with copy_expr_spec source as ⟨value, hvalue⟩
      have hcapacity : session.definitions.val.length ≤ Usize.max := by
        simpa only [Vec.deref, Slice.from_val] using session.definitions.deref.length_ineq
      step with Vec.push_spec copied value (hi.trans_le hcapacity) as ⟨next, hnext⟩
      have hsize : next.val.length = copied.val.length + 1 := by simp [hnext]
      refine ⟨by omega, ?_, by omega⟩
      rw [hsize, List.take_succ_eq_append_getElem hi, ← hsource, ← hvalue, ← heq, hnext]
    · rename_i htest
      have he : session.definitions.val.length ≤ copied.val.length := Nat.le_of_not_gt htest
      rw [WP.spec_ok]
      exact ⟨rfl, Vec.ext copied session.definitions (by simpa only [List.take_of_length_le he] using heq)⟩
  · simp [Vec.new]

/-- The new cursor owns the same source, including all raw term IDs.
Its memo starts empty, so later cache writes in one cursor cannot affect the other. -/
theorem unfolding_fork_source_spec (session : eval.Unfolding) :
    eval.Unfolding.fork_source session ⦃ out =>
      out = { session with memo := .Empty } ⦄ := by
  unfold eval.Unfolding.fork_source
  step with fork_definitions_spec session as ⟨arena, defs, ha, hd⟩
  step with store_fork_spec arena as ⟨copy, hc⟩
  simp only [ha, hd, hc, eval.Unfolding.new, WP.spec_ok]

theorem search_fork_source_spec (hnames : Function.Injective names) {P : Program} {q : Rel}
    (state : search.Search) (hs : SearchAt nm names P q state) :
    state.fork_source ⦃ out =>
      SearchAt nm names P q out ∧ out.query = state.query ∧ out.depth.val = 0 ∧
      out.unfolding = { state.unfolding with memo := .Empty } ⦄ := by
  unfold search.Search.fork_source
  step with unfolding_fork_source_spec state.unfolding as ⟨session, hsession⟩
  subst session
  step with copy_expr_spec state.query as ⟨query, hquery⟩
  subst query
  step with search_new_spec hnames { state.unfolding with memo := .Empty } P q state.query
    ⟨hs.unfolding.arena, hs.unfolding.definitions, .empty⟩ hs.query as ⟨out, hmain, hsource, he, hz⟩
  exact ⟨hmain, he, hz, hsource⟩

end RwLogVerified
