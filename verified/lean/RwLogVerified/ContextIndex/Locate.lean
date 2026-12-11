import RwLogVerified.ContextIndex.Model

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog alloc.vec

namespace RwLogVerified.ContextIndex

open RwLogVerified.ContextGrammar (decodeRule Symbols)

def Located (names : Symbols) (root allowance : Usize) (expected : Sym)
    (out : core.result.Result U32 context_index.NavigationError) (remaining : Usize) : Prop :=
  remaining.val ≤ allowance.val ∧ allowance.val - remaining.val ≤ root.val + 1 ∧
    match out with
    | .Ok symbol => names symbol.val = expected ∧ remaining.val < allowance.val
    | .Err .VisitLimit => remaining.val = 0 ∧ allowance.val ≤ root.val
    | .Err _ => False

structure Locating (index : Index) (words : List (List Sym)) (root budget : Usize) (expected : Sym)
    (state : Usize × U64 × Usize) : Prop where
  row : state.1.val < index.rules.val.length
  answer : ∃ word, words[state.1.val]? = some word ∧ word[state.2.1.val]? = some expected
  remaining : state.2.2.val ≤ budget.val
  visits : budget.val - state.2.2.val + state.1.val ≤ root.val

private theorem join_word {names : Symbols} {words : List (List Sym)} {row : Nat}
    {left right : Usize} {w : List Sym}
    (h : rowWord names (.Join left right) (words.take row) = some w) :
    ∃ l r, left.val < row ∧ right.val < row ∧
      words[left.val]? = some l ∧ words[right.val]? = some r ∧ w = l ++ r := by
  simp only [rowWord, decodeRule, RwLog.Optimized.ContextGrammar.Rule.expand, List.getElem?_toArray] at h
  obtain ⟨l, hl, hrest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, hr, hword⟩ := Option.bind_eq_some_iff.mp hrest
  have hi := (List.getElem?_eq_some_iff.mp hl).1
  have hj := (List.getElem?_eq_some_iff.mp hr).1
  simp only [List.length_take] at hi hj
  have hleft : left.val < row := by omega
  have hright : right.val < row := by omega
  rw [List.getElem?_take_of_lt hleft] at hl
  rw [List.getElem?_take_of_lt hright] at hr
  exact ⟨l, r, hleft, hright, hl, hr, (Option.some.inj hword).symm⟩

/-- A successful lookup returns the exact constructor at the requested rank.
Each continuing transition descends to a strictly earlier source rule, and
the actual visited count is bounded by the starting rule index plus one. -/
theorem locate_spec (names : Symbols) (index : Index) (words : List (List Sym))
    (root : Usize) (rank : U64) (budget : Usize) (word : List Sym) (expected : Sym)
    (hindex : At names index words) (hroot : words[root.val]? = some word) (hrank : word[rank.val]? = some expected) :
    context_index.locate index root rank budget ⦃ out remaining => Located names root budget expected out remaining ⦄ := by
  unfold context_index.locate context_index.locate_loop
  apply loop.spec_decr_nat (fun (state : Usize × U64 × Usize) => state.1.val)
    (Locating index words root budget expected)
  · rintro ⟨row, offset, remaining⟩ ⟨hrow, ⟨word, hword, hread⟩, hremaining, hvisits⟩
    unfold context_index.locate_loop.body
    dsimp only at hrow hword hread hremaining hvisits ⊢
    split
    · have hz : remaining.val = 0 := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨hremaining, by omega, hz, by omega⟩
    · have hpositive : 0 < remaining.val := by scalar_tac
      step with Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac) as ⟨more, hmore, _⟩
      have hmoreRoom : more.val ≤ budget.val := by omega
      step with Vec.index_usize_spec index.rules row hrow as ⟨rule, hrule⟩
      obtain ⟨observed, hobs, hdenote⟩ := hindex.row_word hrow
      have he := Option.some.inj (hobs.symm.trans hword)
      subst observed
      rw [← hrule] at hdenote
      cases rule with
      | Hole =>
        have hn : word = [] := (Option.some.inj hdenote).symm
        rw [hn] at hread
        contradiction
      | Literal phase symbols =>
        have he : word = symbols.val.map (fun symbol => names symbol.val) := (Option.some.inj hdenote).symm
        subst word
        have ho : offset.val < symbols.val.length := by
          simpa only [List.length_map] using (List.getElem?_eq_some_iff.mp hread).1
        have hcap : offset.val ≤ UScalar.max .Usize := by
          simpa only [UScalar.max_USize_eq] using ho.le.trans symbols.property
        step with UScalar.cast_inBounds_spec .Usize offset hcap as ⟨native, hnative⟩
        have hi : native.val < symbols.val.length := by rwa [hnative]
        step with Vec.index_usize_spec symbols native hi as ⟨symbol, hsymbol⟩
        have hname : names symbol.val = expected := by
          rw [List.getElem?_map, ← hnative, List.getElem?_eq_getElem hi, ← hsymbol] at hread
          exact Option.some.inj hread
        exact ⟨by omega, by omega, hname, by omega⟩
      | Join left right =>
        obtain ⟨l, r, hleft, hright, hlet, hret, hjoin⟩ := join_word hdenote
        have hl : left.val < index.rules.val.length := hleft.trans hrow
        have hr : right.val < index.rules.val.length := hright.trans hrow
        have hleftLen : left.val < index.lengths.val.length := by rwa [hindex.lengths_count]
        step with Vec.index_usize_spec index.lengths left hleftLen as ⟨boundary, hboundary⟩
        obtain ⟨actual, hactual, hlength⟩ := hindex.word_length hleftLen
        have hsame := Option.some.inj (hactual.symm.trans hlet)
        subst actual
        have hlen : boundary.val = l.length := hboundary ▸ hlength
        rw [hjoin] at hread
        split
        · have hi : offset.val < l.length := by scalar_tac
          rw [List.getElem?_append_left hi] at hread
          rw [WP.spec_ok]
          have hleftWork : budget.val - more.val + left.val ≤ root.val := by omega
          exact ⟨⟨hl, ⟨l, hlet, hread⟩, hmoreRoom, hleftWork⟩, hleft⟩
        · have hi : l.length ≤ offset.val := by scalar_tac
          rw [List.getElem?_append_right hi] at hread
          step with U64.sub_spec (x := offset) (y := boundary) (by scalar_tac) as ⟨relative, hrelative, _⟩
          have hnew : r[relative.val]? = some expected := by rwa [hrelative, hlen]
          have hrightWork : budget.val - more.val + right.val ≤ root.val := by omega
          exact ⟨⟨hr, ⟨r, hret, hnew⟩, hmoreRoom, hrightWork⟩, hright⟩
  · have hi := (List.getElem?_eq_some_iff.mp hroot).1
    exact ⟨hindex.count.symm ▸ hi, ⟨word, hroot, hrank⟩, le_rfl, by simp⟩

end RwLogVerified.ContextIndex
