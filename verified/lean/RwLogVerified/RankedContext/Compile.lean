import RwLogVerified.RankedContext.Lower
import RwLogVerified.RankedContext.Ground

open Aeneas Aeneas.Std Result alloc.vec rwlog_core RwLog

namespace RwLogVerified.RankedContext

open ContextIndex (rowWord)
open RwLogVerified.SynthesisIndex (maxCells)

theorem u32_fits_usize (value : U32) : value.val ≤ UScalar.max .Usize := by
  rw [UScalar.max_USize_eq]
  have h : value.val ≤ U32.max := by scalar_tac
  rcases Usize.bounds_eq with h32 | h64
  · exact h.trans h32.symm.le
  · exact h.trans (by rw [h64, U32.max_eq, U64.max_eq]; decide)

private theorem frames_for_row {groundTerms : List GTerm} {ranked : List ranked_context.Rule}
    {labels : List (List Sym)} {i : Nat} {raw : ranked_context.Rule} {encoded : context_grammar.Rule}
    {word : List Sym}
    (hRaw : ranked[i]? = some raw) (hRule : RuleAt groundTerms.length i raw encoded)
    (hWord : rowWord label encoded (labels.take i) = some word)
    (hPrev : ∀ j, j < i → ∀ xs, labels[j]? = some xs → ∃ fs, FramesAt groundTerms ranked xs fs) :
    ∃ fs, FramesAt groundTerms ranked word fs := by
  cases hRule with
  | hole =>
    have he : [] = word := Option.some.inj hWord
    subst word
    exact ⟨[], .nil⟩
  | keepLeft sibling token entries hs ht he =>
    have hw : [label i] = word := by
      exact Option.some.inj (by simpa [rowWord, ContextGrammar.decodeRule,
        Optimized.ContextGrammar.Rule.expand, he, ht] using hWord)
    subst word
    refine ⟨[.keepLeft groundTerms[sibling.val]], .cons ?_ .nil⟩
    exact ⟨i, _, rfl, hRaw, FrameOf.keepLeft _ _ (List.getElem?_eq_getElem hs)⟩
  | keepRight sibling token entries hs ht he =>
    have hw : [label i] = word := by
      exact Option.some.inj (by simpa [rowWord, ContextGrammar.decodeRule,
        Optimized.ContextGrammar.Rule.expand, he, ht] using hWord)
    subst word
    refine ⟨[.keepRight groundTerms[sibling.val]], .cons ?_ .nil⟩
    exact ⟨i, _, rfl, hRaw, FrameOf.keepRight _ _ (List.getElem?_eq_getElem hs)⟩
  | join left right =>
    simp only [rowWord, ContextGrammar.decodeRule, Optimized.ContextGrammar.Rule.expand,
      List.getElem?_toArray] at hWord
    obtain ⟨l, hl, hRest⟩ := Option.bind_eq_some_iff.mp hWord
    obtain ⟨r, hr, hJoin⟩ := Option.bind_eq_some_iff.mp hRest
    have hi := (List.getElem?_eq_some_iff.mp hl).1
    have hj := (List.getElem?_eq_some_iff.mp hr).1
    simp only [List.length_take] at hi hj
    have hL : left.val < i := by omega
    have hR : right.val < i := by omega
    rw [List.getElem?_take_of_lt hL] at hl
    rw [List.getElem?_take_of_lt hR] at hr
    obtain ⟨lFrames, hfL⟩ := hPrev left.val hL l hl
    obtain ⟨rFrames, hfR⟩ := hPrev right.val hR r hr
    have he := Option.some.inj hJoin
    subst word
    exact ⟨lFrames ++ rFrames, List.rel_append hfL hfR⟩

theorem lowered_frames {groundTerms : List GTerm} {ranked : List ranked_context.Rule}
    {paths : context_index.Index} {labels : List (List Sym)}
    (hLowered : Lowered groundTerms.length ranked paths.rules.val)
    (hPaths : ContextIndex.At label paths labels) :
    ∀ (i : Nat) (word : List Sym), labels[i]? = some word →
      ∃ frames, FramesAt groundTerms ranked word frames := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro word hw
    have hPath : i < paths.rules.val.length :=
      hPaths.count.symm ▸ (List.getElem?_eq_some_iff.mp hw).1
    have hRaw : i < ranked.length := hLowered.size.symm ▸ hPath
    obtain ⟨observed, hObserved, hWord⟩ := hPaths.row_word hPath
    have he := Option.some.inj (hObserved.symm.trans hw)
    subst observed
    have hRanked := List.getElem?_eq_getElem hRaw
    exact frames_for_row hRanked
      (hLowered.row i _ _ hRanked (List.getElem?_eq_getElem hPath)) hWord ih

def LimitsOK (ground rules limit : Nat) : Prop :=
  limit ≤ maxCells ∧ ground ≤ limit ∧ rules ≤ limit ∧ rules ≤ UScalar.max .U32

def BuiltAt (names : Nat → Sym) (ground : Vec ranked_context.GroundNode)
    (rules : Vec ranked_context.Rule) (limit : Usize) :
    core.result.Result ranked_context.Index ranked_context.BuildError → Prop
  | .Ok index =>
      index.ground = ground ∧ index.rules = rules ∧
      ∃ groundTerms labels, At names index groundTerms labels
  | .Err .RecordLimit => ¬ LimitsOK ground.val.length rules.val.length limit.val
  | .Err .BadGroundReference => ¬ GroundChecked ground.val
  | .Err .BadSibling => BadSibling ground.val.length rules.val
  | .Err .BadJoin => ∃ lowered : Vec context_grammar.Rule,
      Lowered ground.val.length rules.val lowered.val ∧
      ContextIndex.FailedAt label lowered .InvalidReference
  | .Err .LengthOverflow => ∃ lowered : Vec context_grammar.Rule,
      Lowered ground.val.length rules.val lowered.val ∧
      ContextIndex.FailedAt label lowered .LengthOverflow

theorem compile_spec (names : Nat → Sym) (ground : Vec ranked_context.GroundNode)
    (rules : Vec ranked_context.Rule) (limit : Usize) :
    ranked_context.compile ground rules limit ⦃ out => BuiltAt names ground rules limit out ⦄ := by
  unfold ranked_context.compile
  step with ContextIndex.max_records_spec as ⟨max, hMax⟩
  split
  · have hBad : ¬limit.val ≤ maxCells := by scalar_tac
    rw [WP.spec_ok]
    exact fun h => hBad h.1
  · have hCap : limit.val ≤ maxCells := by scalar_tac
    split
    · have hBad : ¬ground.val.length ≤ limit.val := by scalar_tac
      rw [WP.spec_ok]
      exact fun h => hBad h.2.1
    · split
      · have hBad : ¬rules.val.length ≤ limit.val := by scalar_tac
        rw [WP.spec_ok]
        exact fun h => hBad h.2.2.1
      · have hRecord : rules.val.length ≤ limit.val := by scalar_tac
        step with UScalar.cast_inBounds_spec .Usize core.num.U32.MAX (u32_fits_usize _) as ⟨maxLabel, hLabel⟩
        have hMaxLabel : maxLabel.val = UScalar.max .U32 := by simpa [U32.rMax, U32.max_eq] using hLabel
        split
        · have hBad : ¬rules.val.length ≤ UScalar.max .U32 := by scalar_tac
          rw [WP.spec_ok]
          exact fun h => hBad h.2.2.2
        · have hLimit : rules.val.length ≤ UScalar.max .U32 := by scalar_tac
          step with check_ground_spec ground.deref as ⟨checked, hChecked⟩
          split
          · rename_i hOK
            have hGood : GroundChecked ground.val := by
              simpa only [Vec.deref, Slice.from_val] using hChecked.mp hOK
            have hLowerLimit : rules.deref.val.length ≤ UScalar.max .U32 := by
              simpa only [Vec.deref, Slice.from_val] using hLimit
            step with lower_spec rules.deref ground.len hLowerLimit as ⟨out, hOut⟩
            cases out with
            | none =>
              rw [WP.spec_ok]
              change BadSibling ground.val.length rules.val
              simpa only [LoweredAt, Vec.deref, Slice.from_val, Vec.len, Usize.ofNatCore_val_eq] using hOut
            | some lowered =>
              dsimp only
              step with ContextIndex.compile_spec label lowered limit as ⟨compiled, hCompiled⟩
              have hLowered : Lowered ground.val.length rules.val lowered.val := by
                simpa only [LoweredAt, Vec.deref, Slice.from_val, Vec.len, Usize.ofNatCore_val_eq] using hOut
              cases compiled with
              | Err error =>
                cases error with
                | RecordLimit =>
                  exact False.elim (hCompiled ⟨hLowered.size ▸ hRecord, hCap⟩)
                | InvalidReference =>
                  dsimp only
                  rw [WP.spec_ok]
                  exact ⟨lowered, hLowered, hCompiled⟩
                | LengthOverflow =>
                  dsimp only
                  rw [WP.spec_ok]
                  exact ⟨lowered, hLowered, hCompiled⟩
              | Ok paths =>
                obtain ⟨hRules, labels, hPaths⟩ := hCompiled
                obtain ⟨terms, hGround⟩ := groundAt_of_checked names ground.val hGood
                have hSource : Lowered terms.length rules.val paths.rules.val :=
                  hRules.symm ▸ (hGround.size ▸ hLowered)
                dsimp only
                rw [WP.spec_ok]
                exact ⟨rfl, rfl, terms, labels, hGround, hPaths, lowered_frames hSource hPaths,
                  hSource.size.trans hPaths.count⟩
          · rename_i hBad
            rw [WP.spec_ok]
            intro hGood
            exact hBad (hChecked.mpr (by simpa only [Vec.deref, Slice.from_val] using hGood))

end RwLogVerified.RankedContext
