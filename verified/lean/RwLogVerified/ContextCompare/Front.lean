import RwLogVerified.ContextCompare.Model

open Aeneas Aeneas.Std Result rwlog_core RwLog alloc.vec

namespace RwLogVerified.ContextCompare

open RwLogVerified.ContextGrammar (Symbols decodeRule)
open ContextIndex (At Index Segment WordAt rowWord wordAt_parts wordAt_length)

def FrontAt (names : Symbols) (words : List (List Sym)) (path : Segment) (word : List Sym) :
    context_compare.Front → Prop
  | .Symbol s => word[0]? = some (names s.val)
  | .Branch child => child.root.val < path.root.val ∧ Leading words child word
  | .Empty => False

private theorem joinWord {names : Symbols} {words : List (List Sym)} {row : Nat}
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

private theorem leftLeading {words : List (List Sym)} (path : Segment)
    (child : Usize) (len : U64) (word l r : List Sym)
    (hget : words[child.val]? = some l)
    (hword : word = ((l ++ r).drop path.start.val).take path.length.val)
    (hfit : path.start.val + len.val ≤ l.length)
    (hs : len.val ≤ path.length.val) (hp : 0 < len.val)
    (hw : word.length = path.length.val) :
    Leading words { path with root := child, length := len } word := by
  refine ⟨?_, hw.symm ▸ hs, fun _ => hp⟩
  have hdrop : len.val ≤ (l.drop path.start.val).length := by
    rw [List.length_drop]
    omega
  rw [hword, List.take_take, Nat.min_eq_left hs, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length hdrop]
  simp [WordAt, hget, hfit]

private theorem rightLeading {words : List (List Sym)} (path : Segment)
    (child : Usize) (offset : U64) (word l r : List Sym)
    (hget : words[child.val]? = some r)
    (hword : word = ((l ++ r).drop path.start.val).take path.length.val)
    (ho : offset.val = path.start.val - l.length)
    (hle : l.length ≤ path.start.val)
    (hfit : path.start.val + path.length.val ≤ (l ++ r).length)
    (hw : word.length = path.length.val) :
    Leading words { path with root := child, start := offset } word := by
  refine ⟨?_, hw.ge, fun hp => hw ▸ hp⟩
  have hi : offset.val + path.length.val ≤ r.length := by
    simp only [List.length_append] at hfit
    omega
  have hdrop : l.drop path.start.val = [] := List.drop_eq_nil_of_le hle
  have he : word = (r.drop offset.val).take path.length.val := by
    rwa [List.drop_append, hdrop, List.nil_append, ← ho] at hword
  rw [← hw, List.take_length]
  simp [WordAt, hget, hi, ← he]

theorem front_spec (names : Symbols) (index : Index) (words : List (List Sym))
    (path : Segment) (word : List Sym) (hIndex : At names index words)
    (hWord : WordAt words path = some word) (hPositive : 0 < path.length.val) :
    context_compare.front index path ⦃ out => FrontAt names words path word out ⦄ := by
  obtain ⟨whole, hWhole, hfit, hwordDef⟩ := wordAt_parts hWord
  have hRoot : path.root.val < index.rules.val.length :=
    hIndex.count.symm ▸ (List.getElem?_eq_some_iff.mp hWhole).1
  unfold context_compare.front
  step with Vec.index_usize_spec index.rules path.root hRoot as ⟨rule, hRead⟩
  obtain ⟨observed, hObserved, hRow⟩ := hIndex.row_word hRoot
  have he := Option.some.inj (hObserved.symm.trans hWhole)
  subst observed
  rw [← hRead] at hRow
  cases rule with
  | Hole =>
    have hz : whole = [] := (Option.some.inj hRow).symm
    rw [hz, List.length_nil] at hfit
    omega
  | Literal phase symbols =>
    have he : whole = symbols.val.map (fun symbol => names symbol.val) := (Option.some.inj hRow).symm
    rw [he, List.length_map] at hfit
    have hoffset : path.start.val < symbols.val.length := by omega
    have hcap : path.start.val ≤ UScalar.max .Usize := by
      simpa only [UScalar.max_USize_eq] using hoffset.le.trans symbols.property
    dsimp only
    step with UScalar.cast_inBounds_spec .Usize path.start hcap as ⟨offset, hoff⟩
    have hi : offset.val < symbols.val.length := by rwa [hoff]
    step with Vec.index_usize_spec symbols offset hi as ⟨symbol, hsymbol⟩
    change word[0]? = _
    rw [hwordDef, List.getElem?_take_of_lt hPositive, List.getElem?_drop, Nat.add_zero,
      he, List.getElem?_map, ← hoff, List.getElem?_eq_getElem hi, ← hsymbol]
    rfl
  | Join left right =>
    obtain ⟨l, r, hl, hr, hLeft, hRight, hjoin⟩ := joinWord hRow
    have hi : left.val < index.lengths.val.length := by
      rw [hIndex.lengths_count]
      exact hl.trans hRoot
    dsimp only
    step with Vec.index_usize_spec index.lengths left hi as ⟨boundary, hBoundary⟩
    obtain ⟨actual, hActual, hLength⟩ := hIndex.word_length hi
    have he := Option.some.inj (hActual.symm.trans hLeft)
    subst actual
    have hLen : boundary.val = l.length := hBoundary ▸ hLength
    rw [hjoin] at hwordDef hfit
    split
    · have hstart : path.start.val < l.length := by scalar_tac
      step with U64.sub_spec (x := boundary) (y := path.start) (by scalar_tac) as ⟨available, hav, _⟩
      split
      · have hfits : path.start.val + path.length.val ≤ l.length := by scalar_tac
        rw [WP.spec_ok]
        exact ⟨hl, leftLeading path left path.length word l r hLeft hwordDef hfits le_rfl hPositive
          (wordAt_length hWord)⟩
      · have hfits : path.start.val + available.val ≤ l.length := by omega
        have hshort : available.val ≤ path.length.val := by scalar_tac
        rw [WP.spec_ok]
        exact ⟨hl, leftLeading path left available word l r hLeft hwordDef hfits hshort (by omega)
          (wordAt_length hWord)⟩
    · have hstart : l.length ≤ path.start.val := by scalar_tac
      step with U64.sub_spec (x := path.start) (y := boundary) (by scalar_tac) as ⟨offset, hoff, _⟩
      exact ⟨hr, rightLeading path right offset word l r hRight hwordDef (hLen ▸ hoff) hstart hfit
        (wordAt_length hWord)⟩

end RwLogVerified.ContextCompare
