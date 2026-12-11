import RwLogVerified.RankedContext.Model

open Aeneas Aeneas.Std Result ControlFlow alloc.vec rwlog_core RwLog

namespace RwLogVerified.RankedContext

open RwLog.Optimized.RankedContext (ground)

private theorem GroundAt.empty (names : Nat → Sym) : GroundAt names [] [] :=
  ⟨rfl, by simp⟩

private theorem GroundAt.append {names : Nat → Sym} {nodes : List ranked_context.GroundNode}
    {terms : List GTerm} (h : GroundAt names nodes terms) (node : ranked_context.GroundNode)
    (term : GTerm) (hTerm : groundRow names terms node = some term) :
    GroundAt names (nodes ++ [node]) (terms ++ [term]) := by
  refine ⟨by simp [h.size], ?_⟩
  intro i raw hi
  by_cases hb : i < nodes.length
  · rw [List.getElem?_append_left hb] at hi
    have ht : i < terms.length := h.size ▸ hb
    obtain ⟨result, hResult, hrow⟩ := h.row i raw hi
    exact ⟨result, by rwa [List.getElem?_append_left ht],
      by rwa [List.take_append_of_le_length ht.le]⟩
  · have hmax := (List.getElem?_eq_some_iff.mp hi).1
    simp only [List.length_append, List.length_singleton] at hmax
    have he : i = nodes.length := by omega
    subst i
    rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at hi
    cases hi
    refine ⟨term, ?_, ?_⟩
    · rw [h.size, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
    · rwa [h.size, List.take_append_length]

theorem groundAt_of_checked (names : Nat → Sym) (nodes : List ranked_context.GroundNode)
    (h : GroundChecked nodes) : ∃ terms, GroundAt names nodes terms := by
  have prefixAt (n : Nat) (hn : n ≤ nodes.length) : ∃ terms, GroundAt names (nodes.take n) terms := by
    induction n with
    | zero => exact ⟨[], GroundAt.empty names⟩
    | succ n ih =>
      have hi : n < nodes.length := by omega
      obtain ⟨terms, hTerms⟩ := ih hi.le
      have hlen : terms.length = n := by
        rw [← hTerms.size, List.length_take, Nat.min_eq_left hi.le]
      have hRaw : nodes[n]? = some nodes[n] := List.getElem?_eq_getElem hi
      rw [List.take_succ_eq_append_getElem hi]
      cases hNode : nodes[n] with
      | Atom atom =>
        exact ⟨_, hTerms.append _ (.sym (names atom.val)) rfl⟩
      | App l r =>
        rw [hNode] at hRaw
        obtain ⟨hl, hr⟩ := h n l r hRaw
        have hLeft : l.val < terms.length := hlen.symm ▸ hl
        have hRight : r.val < terms.length := hlen.symm ▸ hr
        refine ⟨_, hTerms.append _ (.app terms[l.val] terms[r.val]) ?_⟩
        simp [groundRow, List.getElem?_eq_getElem hLeft, List.getElem?_eq_getElem hRight]
  simpa using prefixAt nodes.length le_rfl

def GroundBefore (nodes : List ranked_context.GroundNode) (cursor : Usize) : Prop :=
  cursor.val ≤ nodes.length ∧
  ∀ i (l r : Usize), i < cursor.val → nodes[i]? = some (.App l r) → l.val < i ∧ r.val < i

private theorem nextGround {nodes : List ranked_context.GroundNode} {cursor next : Usize}
    {raw : ranked_context.GroundNode} (h : GroundBefore nodes cursor) (hi : cursor.val < nodes.length)
    (hGet : nodes[cursor.val]? = some raw) (hNext : next.val = cursor.val + 1)
    (hRaw : ∀ l r : Usize, raw = .App l r → l.val < cursor.val ∧ r.val < cursor.val) :
    GroundBefore nodes next := by
  refine ⟨by omega, ?_⟩
  intro i l r hb hn
  by_cases he : i < cursor.val
  · exact h.2 i l r he hn
  · have hn' : i = cursor.val := by omega
    subst i
    exact hRaw l r (Option.some.inj (hGet.symm.trans hn))

theorem check_ground_spec (nodes : Slice ranked_context.GroundNode) :
    ranked_context.check_ground nodes ⦃ out => out = true ↔ GroundChecked nodes.val ⦄ := by
  unfold ranked_context.check_ground ranked_context.check_ground_loop
  apply loop.spec_decr_nat (fun cursor : Usize => nodes.val.length - cursor.val)
    (GroundBefore nodes.val)
  · intro cursor h
    unfold ranked_context.check_ground_loop.body
    dsimp only
    split
    · have hi : cursor.val < nodes.val.length := by scalar_tac
      step with Slice.index_usize_spec nodes cursor hi as ⟨raw, hRaw⟩
      have hGet : nodes.val[cursor.val]? = some raw := by
        rw [List.getElem?_eq_getElem hi, ← hRaw]
      cases raw with
      | Atom atom =>
        dsimp only
        step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        exact ⟨nextGround h hi hGet hn (by intros; contradiction), by omega⟩
      | App l r =>
        dsimp only
        split
        · have hBad : ¬l.val < cursor.val := by scalar_tac
          rw [WP.spec_ok]
          exact ⟨by simp, fun hGood => False.elim (hBad (hGood cursor.val l r hGet).1)⟩
        · have hL : l.val < cursor.val := by scalar_tac
          split
          · have hBad : ¬r.val < cursor.val := by scalar_tac
            rw [WP.spec_ok]
            exact ⟨by simp, fun hGood => False.elim (hBad (hGood cursor.val l r hGet).2)⟩
          · have hR : r.val < cursor.val := by scalar_tac
            step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
            refine ⟨nextGround h hi hGet hn ?_, by omega⟩
            intro a b hApp
            cases hApp
            exact ⟨hL, hR⟩
    · have he : cursor.val = nodes.val.length := by have := h.1; scalar_tac
      rw [WP.spec_ok]
      exact ⟨fun _ i a b hGet => h.2 i a b (he.symm ▸ (List.getElem?_eq_some_iff.mp hGet).1) hGet,
        fun _ => rfl⟩
  · exact ⟨Nat.zero_le _, by intro i a b hi; scalar_tac⟩

theorem read_ground_spec (names : Nat → Sym) (index : ranked_context.Index)
    (terms : List GTerm) (labels : List (List Sym)) (id : Usize) (term : GTerm)
    (hGround : GroundAt names index.ground.val terms) (hTerm : terms[id.val]? = some term) :
    ranked_context.read_ground index id ⦃ out => groundReadout names index terms labels term out ⦄ := by
  have hi : id.val < index.ground.val.length :=
    hGround.size.symm ▸ (List.getElem?_eq_some_iff.mp hTerm).1
  unfold ranked_context.read_ground
  dsimp only
  split
  · scalar_tac
  · step with Vec.index_usize_spec index.ground id hi as ⟨raw, hRaw⟩
    have hGet : index.ground.val[id.val]? = some raw := by
      rw [List.getElem?_eq_getElem hi, ← hRaw]
    obtain ⟨actual, hActual, hRow⟩ := hGround.row id.val raw hGet
    have he := Option.some.inj (hActual.symm.trans hTerm)
    subst actual
    cases raw with
    | Atom atom =>
      have hEq : term = .sym (names atom.val) := (Option.some.inj hRow).symm
      dsimp only
      rw [WP.spec_ok, hEq]
      change (Term.sym (names atom.val) : RwLog.Optimized.TermView.ScopedTerm) = _
      exact rfl
    | App left right =>
      simp only [groundRow] at hRow
      obtain ⟨l, hl, hRest⟩ := Option.bind_eq_some_iff.mp hRow
      obtain ⟨r, hr, hApp⟩ := Option.bind_eq_some_iff.mp hRest
      have hL : left.val < id.val := by
        have := (List.getElem?_eq_some_iff.mp hl).1
        simp only [List.length_take] at this
        omega
      have hR : right.val < id.val := by
        have := (List.getElem?_eq_some_iff.mp hr).1
        simp only [List.length_take] at this
        omega
      rw [List.getElem?_take_of_lt hL] at hl
      rw [List.getElem?_take_of_lt hR] at hr
      dsimp only
      rw [WP.spec_ok]
      exact ⟨ground l, ground r, ⟨l, hl, rfl⟩, ⟨r, hr, rfl⟩,
        by rw [← Option.some.inj hApp]; rfl⟩

end RwLogVerified.RankedContext
