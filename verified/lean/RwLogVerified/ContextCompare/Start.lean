import RwLogVerified.ContextCompare.Model

open Aeneas Aeneas.Std Result rwlog_core RwLog

namespace RwLogVerified.ContextCompare

open RwLogVerified.ContextGrammar (Symbols decodeLeaf)
open RwLog.Optimized.ContextGrammar (plug)
open ContextIndex (At Index View Segment WordAt wordAt_parts wordAt_length denote)

theorem same_leaf_spec (names : Symbols) (hNames : Function.Injective names)
    (left right : context_grammar.Leaf) :
    context_compare.same_leaf left right
      ⦃ out => out = true ↔ decodeLeaf names left = decodeLeaf names right ⦄ := by
  unfold context_compare.same_leaf
  cases left <;> cases right <;> dsimp only
  · rw [WP.spec_ok]
    simp only [decide_eq_true_eq, decodeLeaf, Optimized.ContextGrammar.Leaf.atom.injEq]
    exact ⟨fun h => congrArg (fun x : U32 => names x.val) h, fun h => by
      have he := hNames h
      scalar_tac⟩
  · simp [WP.spec_ok, decodeLeaf]
  · simp [WP.spec_ok, decodeLeaf]
  · split <;> rename_i h <;> rw [WP.spec_ok]
    · simp only [decide_eq_true_eq, decodeLeaf, Optimized.ContextGrammar.Leaf.variable.injEq,
        Optimized.TermView.ScopedVar.mk.injEq]
      exact ⟨fun he => ⟨congrArg UScalar.val h, congrArg UScalar.val he⟩, fun ⟨_, he⟩ => by scalar_tac⟩
    · simp only [Bool.false_eq_true, false_iff, decodeLeaf, Optimized.ContextGrammar.Leaf.variable.injEq,
        Optimized.TermView.ScopedVar.mk.injEq]
      exact fun ⟨he, _⟩ => h (by scalar_tac)

private theorem none_of_invalid {words : List (List Sym)} {path : Segment}
    {out : Bool} (hvalid : out = true ↔ ∃ w, WordAt words path = some w) (h : ¬out = true) :
    WordAt words path = none := by
  cases hw : WordAt words path with
  | none => rfl
  | some w => exact False.elim (h (hvalid.mpr ⟨w, hw⟩))

private theorem initAt {names : Symbols} {index : Index} {words : List (List Sym)}
    {left right : View} {l r : List Sym} (hIndex : At names index words)
    (hL : WordAt words left.path = some l) (hR : WordAt words right.path = some r)
    (hLength : left.path.length = right.path.length)
    (hLeaf : decodeLeaf names left.leaf = decodeLeaf names right.leaf) :
    StateAt names words
      { index, left, right, left_front := left.path, right_front := right.path } l r :=
  ⟨hIndex, hL, hR, by rw [wordAt_length hL, wordAt_length hR, hLength], hLeaf,
    Leading.full hL, Leading.full hR⟩

def OpeningAt (names : Symbols) (words : List (List Sym)) (index : Index) (left right : View) :
    context_compare.Opening → Prop
  | .InvalidView stored => stored = index ∧
      (WordAt words left.path = none ∨ WordAt words right.path = none)
  | .Different stored => stored = index ∧ denote names words left ≠ denote names words right
  | .Ready state => state.index = index ∧ state.left = left ∧ state.right = right ∧
      ∃ l r, StateAt names words state l r

theorem start_spec (names : Symbols) (hNames : Function.Injective names)
    (index : Index) (words : List (List Sym)) (left right : View) (hIndex : At names index words) :
    context_compare.start index left right ⦃ out => OpeningAt names words index left right out ⦄ := by
  unfold context_compare.start
  step with ContextIndex.valid_spec names index left.path words hIndex as ⟨b, hb⟩
  split
  · rename_i hL
    obtain ⟨l, hl⟩ := hb.mp hL
    step with ContextIndex.valid_spec names index right.path words hIndex as ⟨c, hc⟩
    split
    · rename_i hR
      obtain ⟨r, hr⟩ := hc.mp hR
      have hdenote : denote names words left = denote names words right ↔
          l = r ∧ decodeLeaf names left.leaf = decodeLeaf names right.leaf := by
        simpa only [denote, hl, hr, Option.map_some, Option.some.injEq] using
          plug_leaf_iff l r (decodeLeaf names left.leaf) (decodeLeaf names right.leaf)
      split
      · have hne : l.length ≠ r.length := by
          rw [wordAt_length hl, wordAt_length hr]
          scalar_tac
        rw [WP.spec_ok]
        exact ⟨rfl, fun he => hne (congrArg List.length (hdenote.mp he).1)⟩
      · have he : left.path.length = right.path.length := by scalar_tac
        step with same_leaf_spec names hNames left.leaf right.leaf as ⟨leaf, hleaf⟩
        split
        · rename_i hv
          unfold context_compare.init
          simp only [bind_ok, WP.spec_ok]
          exact ⟨rfl, rfl, rfl, l, r, initAt hIndex hl hr he (hleaf.mp hv)⟩
        · rename_i hv
          rw [WP.spec_ok]
          exact ⟨rfl, fun hs => hv (hleaf.mpr (hdenote.mp hs).2)⟩
    · rename_i hR
      rw [WP.spec_ok]
      exact ⟨rfl, Or.inr (none_of_invalid hc hR)⟩
  · rename_i hL
    rw [WP.spec_ok]
    exact ⟨rfl, Or.inl (none_of_invalid hb hL)⟩

def PrefixAt (names : Symbols) (words : List (List Sym)) (index : Index) (front : Segment)
    (target : View) : context_compare.Opening → Prop
  | .InvalidView stored => stored = index ∧
      (WordAt words front = none ∨ WordAt words target.path = none)
  | .Different stored => stored = index ∧ ∃ l r, WordAt words front = some l ∧
      WordAt words target.path = some r ∧ r.length < l.length
  | .Ready state => state.index = index ∧ state.left = { target with path := front } ∧
      state.right = { target with path := { target.path with length := front.length } } ∧
      ∃ l r, WordAt words front = some l ∧ WordAt words target.path = some r ∧
        StateAt names words state l (r.take l.length)

theorem wordAt_take {words : List (List Sym)} {path : Segment} {word : List Sym} {count : U64}
    (h : WordAt words path = some word) (hn : count.val ≤ path.length.val) :
    WordAt words { path with length := count } = some (word.take count.val) := by
  obtain ⟨whole, hw, hfit, he⟩ := wordAt_parts h
  have hs : path.start.val + count.val ≤ whole.length := by omega
  simp [WordAt, hw, hs, he, List.take_take, Nat.min_eq_left hn]

theorem start_prefix_spec (names : Symbols) (index : Index) (words : List (List Sym))
    (front : Segment) (target : View) (hIndex : At names index words) :
    context_compare.start_prefix index front target
      ⦃ out => PrefixAt names words index front target out ⦄ := by
  unfold context_compare.start_prefix
  step with ContextIndex.valid_spec names index front words hIndex as ⟨b, hb⟩
  split
  · rename_i hL
    obtain ⟨l, hl⟩ := hb.mp hL
    step with ContextIndex.valid_spec names index target.path words hIndex as ⟨c, hc⟩
    split
    · rename_i hR
      obtain ⟨r, hr⟩ := hc.mp hR
      have hLengthL := wordAt_length hl
      have hLengthR := wordAt_length hr
      split
      · rw [WP.spec_ok]
        exact ⟨rfl, l, r, hl, hr, by scalar_tac⟩
      · have he : front.length.val ≤ target.path.length.val := by scalar_tac
        have hTake := wordAt_take hr he
        rw [← hLengthL] at hTake
        unfold context_compare.init
        simp only [bind_ok, WP.spec_ok]
        exact ⟨rfl, rfl, rfl, l, r, hl, hr, initAt hIndex hl hTake rfl rfl⟩
    · rename_i hR
      rw [WP.spec_ok]
      exact ⟨rfl, Or.inr (none_of_invalid hc hR)⟩
  · rename_i hL
    rw [WP.spec_ok]
    exact ⟨rfl, Or.inl (none_of_invalid hb hL)⟩

theorem remaining_spec (state : State) :
    context_compare.remaining state ⦃ views => views = (state.left, state.right) ⦄ := by
  simp [context_compare.remaining, WP.spec_ok]

theorem release_spec (state : State) :
    context_compare.release state
      ⦃ out => out = (state.index, state.left, state.right) ⦄ := by
  simp [context_compare.release, WP.spec_ok]

end RwLogVerified.ContextCompare
