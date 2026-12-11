import RwLogVerified.RankedContext.Model

open Aeneas Aeneas.Std Result ControlFlow alloc.vec rwlog_core RwLog

namespace RwLogVerified.RankedContext

def EncodedFrame (sibling groundCount row : Usize) : Option context_grammar.Rule → Prop
  | none => groundCount.val ≤ sibling.val
  | some code => ∃ token : U32, ∃ entries : Vec U32, sibling.val < groundCount.val ∧
    token.val = row.val ∧ entries.val = [token] ∧ code = .Literal 0#u64 entries

theorem frame_rule_spec (sibling groundCount row : Usize) (hCap : row.val ≤ UScalar.max .U32) :
    ranked_context.frame_rule sibling groundCount row ⦃ out => EncodedFrame sibling groundCount row out ⦄ := by
  unfold ranked_context.frame_rule
  split
  · rw [WP.spec_ok]
    change groundCount.val ≤ sibling.val
    scalar_tac
  · have hSibling : sibling.val < groundCount.val := by scalar_tac
    step with UScalar.cast_inBounds_spec .U32 row hCap as ⟨token, hToken⟩
    have hSpace : (Vec.new U32).val.length < Usize.max := by
      change 0 < Usize.max
      scalar_tac
    step with Vec.push_spec (Vec.new U32) token hSpace as ⟨entries, hEntries⟩
    exact ⟨token, entries, hSibling, hToken, by simpa [Vec.new] using hEntries, rfl⟩

theorem Lowered.empty (groundCount : Nat) : Lowered groundCount [] [] :=
  ⟨rfl, by simp⟩

theorem Lowered.append {groundCount : Nat} {ranked : List ranked_context.Rule}
    {encoded : List context_grammar.Rule} (h : Lowered groundCount ranked encoded)
    {raw : ranked_context.Rule} {code : context_grammar.Rule}
    (hRule : RuleAt groundCount ranked.length raw code) :
    Lowered groundCount (ranked ++ [raw]) (encoded ++ [code]) := by
  refine ⟨by simp [h.size], ?_⟩
  intro i r c hr hc
  by_cases hi : i < ranked.length
  · rw [List.getElem?_append_left hi] at hr
    rw [List.getElem?_append_left (h.size ▸ hi)] at hc
    exact h.row i r c hr hc
  · have hb := (List.getElem?_eq_some_iff.mp hr).1
    simp only [List.length_append, List.length_singleton] at hb
    have he : i = ranked.length := by omega
    subst i
    rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at hr
    rw [h.size, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at hc
    cases hr
    cases hc
    exact hRule

def BadSibling (groundCount : Nat) (rules : List ranked_context.Rule) : Prop :=
  ∃ i : Nat, ∃ sibling : Usize, groundCount ≤ sibling.val ∧
    (rules[i]? = some (.KeepLeft sibling) ∨ rules[i]? = some (.KeepRight sibling))

def LoweredAt (groundCount : Nat) (rules : List ranked_context.Rule) :
    Option (Vec context_grammar.Rule) → Prop
  | none => BadSibling groundCount rules
  | some out => Lowered groundCount rules out.val

private structure Lowering (groundCount : Nat) (ranked : Slice ranked_context.Rule)
    (state : Vec context_grammar.Rule × Usize) : Prop where
  cursor : state.2.val ≤ ranked.val.length
  processed : Lowered groundCount (ranked.val.take state.2.val) state.1.val

theorem lower_spec (ranked : Slice ranked_context.Rule) (count : Usize)
    (hCap : ranked.val.length ≤ UScalar.max .U32) :
    ranked_context.lower ranked count ⦃ out => LoweredAt count.val ranked.val out ⦄ := by
  unfold ranked_context.lower ranked_context.lower_loop
  apply loop.spec_decr_nat (fun state : Vec context_grammar.Rule × Usize => ranked.val.length - state.2.val)
    (Lowering count.val ranked)
  · rintro ⟨encoded, cursor⟩ ⟨hCursor, hPrefix⟩
    unfold ranked_context.lower_loop.body
    dsimp only at hCursor hPrefix ⊢
    split
    · have hi : cursor.val < ranked.val.length := by scalar_tac
      have hSize : (ranked.val.take cursor.val).length = cursor.val := by simp [Nat.min_eq_left hCursor]
      have hSpace : encoded.val.length < Usize.max := by
        rw [← hPrefix.size, hSize]
        exact hi.trans_le ranked.property
      step with Slice.index_usize_spec ranked cursor hi as ⟨raw, hRaw⟩
      have hGet : ranked.val[cursor.val]? = some raw := by
        rw [List.getElem?_eq_getElem hi, ← hRaw]
      cases raw <;> dsimp only
      case' Hole =>
        have hRule : RuleAt count.val cursor.val .Hole .Hole := .hole
      case' Join left right =>
        have hRule : RuleAt count.val cursor.val (.Join left right) (.Join left right) := .join left right
      case' KeepLeft sibling =>
        step with frame_rule_spec sibling count cursor (hi.le.trans hCap) as ⟨out, hOut⟩
        cases out
        case none =>
          rw [WP.spec_ok]
          exact ⟨cursor.val, sibling, hOut, Or.inl hGet⟩
        case' some code =>
          dsimp only
          obtain ⟨token, entries, hSib, hToken, hEntries, rfl⟩ := hOut
          have hRule := RuleAt.keepLeft sibling token entries hSib hToken hEntries
      case' KeepRight sibling =>
        step with frame_rule_spec sibling count cursor (hi.le.trans hCap) as ⟨out, hOut⟩
        cases out
        case none =>
          rw [WP.spec_ok]
          exact ⟨cursor.val, sibling, hOut, Or.inr hGet⟩
        case' some code =>
          dsimp only
          obtain ⟨token, entries, hSib, hToken, hEntries, rfl⟩ := hOut
          have hRule := RuleAt.keepRight sibling token entries hSib hToken hEntries
      all_goals
        step with (Vec.push_spec encoded _ hSpace) as ⟨nextEncoded, hEncoded⟩
        step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hNext⟩
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · change next.val ≤ ranked.val.length
          omega
        · rw [hNext, List.take_succ_eq_append_getElem hi, ← hRaw, hEncoded]
          exact hPrefix.append (hSize.symm ▸ hRule)
        · omega
    · have he : cursor.val = ranked.val.length := by scalar_tac
      rw [WP.spec_ok]
      simpa only [LoweredAt, he, List.take_length] using hPrefix
  · exact ⟨Nat.zero_le _, Lowered.empty _⟩

end RwLogVerified.RankedContext
