import RwLogVerified.ContextIndex.Model

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog alloc.vec

namespace RwLogVerified.ContextIndex

open RwLogVerified.ContextGrammar (Symbols)

theorem wordAt_parts {words : List (List Sym)} {path : Segment} {atom : List Sym}
    (h : WordAt words path = some atom) :
    ∃ whole, words[path.root.val]? = some whole ∧ path.start.val + path.length.val ≤ whole.length ∧
      atom = (whole.drop path.start.val).take path.length.val := by
  unfold WordAt at h
  obtain ⟨whole, hget, hword⟩ := Option.bind_eq_some_iff.mp h
  split at hword
  · rename_i hfit
    exact ⟨whole, hget, hfit, (Option.some.inj hword).symm⟩
  · contradiction

theorem wordAt_end_bound (names : Symbols) (index : Index) (words : List (List Sym))
    (path : Segment) (word : List Sym) (h : At names index words) (hw : WordAt words path = some word) :
    path.start.val + path.length.val ≤ U64.max := by
  obtain ⟨whole, hget, hfit, _⟩ := wordAt_parts hw
  have hi := (List.getElem?_eq_some_iff.mp hget).1
  have hj : path.root.val < index.lengths.val.length := h.sizes.length_eq.symm ▸ hi
  obtain ⟨actual, hactual, hlen⟩ := h.word_length hj
  have he := Option.some.inj (hactual.symm.trans hget)
  subst actual
  have hmax : index.lengths.val[path.root.val].val ≤ U64.max := by scalar_tac
  exact hfit.trans (hlen ▸ hmax)

theorem valid_spec (names : Symbols) (index : Index) (path : Segment)
    (words : List (List Sym)) (h : At names index words) :
    context_index.valid index path ⦃ out => out = true ↔ (∃ w, WordAt words path = some w) ⦄ := by
  unfold context_index.valid
  dsimp only
  split
  · have hr : index.lengths.val.length ≤ path.root.val := by scalar_tac
    have hw := List.getElem?_eq_none (h.sizes.length_eq ▸ hr)
    rw [WP.spec_ok]
    simp [WordAt, hw]
  · have hr : path.root.val < index.lengths.val.length := by scalar_tac
    step with Vec.index_usize_spec index.lengths path.root hr as ⟨full, hfull⟩
    obtain ⟨whole, hwhole, hlen⟩ := h.word_length hr
    have he : full.val = whole.length := hfull ▸ hlen
    have hiff : (∃ w, WordAt words path = some w) ↔ path.start.val + path.length.val ≤ whole.length := by
      unfold WordAt
      rw [hwhole]
      by_cases hh : path.start.val + path.length.val ≤ whole.length <;> simp [hh]
    split
    · have hbad : ¬path.start.val + path.length.val ≤ whole.length := by scalar_tac
      rw [WP.spec_ok, hiff]
      simp only [Bool.false_eq_true, false_iff]
      exact hbad
    · step with U64.sub_spec (x := full) (y := path.start) (by scalar_tac) as ⟨available, hav, _⟩
      rw [hiff]
      scalar_tac

def SpanAt (words : List (List Sym)) (root : Usize) (leaf : context_grammar.Leaf) :
    core.result.Result View context_index.NavigationError → Prop
  | .Err .InvalidView => words[root.val]? = none
  | .Err _ => False
  | .Ok view => view.path.root = root ∧ view.path.start.val = 0 ∧ view.leaf = leaf ∧
      ∃ word, words[root.val]? = some word ∧ WordAt words view.path = some word

theorem span_spec (names : Symbols) (index : Index) (words : List (List Sym))
    (root : Usize) (leaf : context_grammar.Leaf) (h : At names index words) :
    context_index.span index root leaf ⦃ out => SpanAt words root leaf out ⦄ := by
  unfold context_index.span
  dsimp only
  split
  · have hi : index.lengths.val.length ≤ root.val := by scalar_tac
    rw [WP.spec_ok]
    exact List.getElem?_eq_none (h.sizes.length_eq ▸ hi)
  · have hi : root.val < index.lengths.val.length := by scalar_tac
    step with Vec.index_usize_spec index.lengths root hi as ⟨full, hfull⟩
    obtain ⟨word, hword, hlen⟩ := h.word_length hi
    have he : full.val = word.length := hfull ▸ hlen
    exact ⟨rfl, rfl, rfl, word, hword, by simp [WordAt, hword, he]⟩

def SplitAt (words : List (List Sym)) (view : View) (count : U64) :
    core.result.Result context_index.Split context_index.NavigationError → Prop
  | .Err .InvalidView => WordAt words view.path = none
  | .Err .OutsideView => ∃ word, WordAt words view.path = some word ∧ word.length < count.val
  | .Err .VisitLimit => False
  | .Ok parts => ∃ word, WordAt words view.path = some word ∧ count.val ≤ word.length ∧
      parts.prefix.root = view.path.root ∧ parts.suffix.path.root = view.path.root ∧
      parts.suffix.leaf = view.leaf ∧ WordAt words parts.prefix = some (word.take count.val) ∧
      WordAt words parts.suffix.path = some (word.drop count.val)

theorem split_spec (names : Symbols) (index : Index) (words : List (List Sym))
    (view : View) (count : U64) (h : At names index words) :
    context_index.split index view count ⦃ out => SplitAt words view count out ⦄ := by
  unfold context_index.split
  step with valid_spec names index view.path words h as ⟨valid, hvalid⟩
  split
  · rename_i hv
    obtain ⟨word, hword⟩ := hvalid.mp hv
    have hlength := wordAt_length hword
    split
    · have hout : word.length < count.val := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨word, hword, hout⟩
    · have hcount : count.val ≤ view.path.length.val := by scalar_tac
      have hmax := wordAt_end_bound names index words view.path word h hword
      step with U64.add_spec (x := view.path.start) (y := count) (by omega) as ⟨start, hstart⟩
      step with U64.sub_spec (x := view.path.length) (y := count) hcount as ⟨length, hlength', _⟩
      have ⟨hprefix, hsuffix⟩ := wordAt_split hword hcount
        { view.path with length := count } { view.path with start, length } rfl rfl rfl rfl hstart hlength'
      exact ⟨word, hword, hlength.symm ▸ hcount, rfl, rfl, rfl, hprefix, hsuffix⟩
  · rename_i hv
    rw [WP.spec_ok]
    cases hw : WordAt words view.path with
    | none => exact hw
    | some w => exact False.elim (hv (hvalid.mpr ⟨w, hw⟩))

def ChildAt (words : List (List Sym)) (view : View) :
    core.result.Result (Option View) context_index.NavigationError → Prop
  | .Err .InvalidView => WordAt words view.path = none
  | .Err _ => False
  | .Ok none => WordAt words view.path = some []
  | .Ok (some child) => ∃ word, WordAt words view.path = some word ∧ 0 < word.length ∧
      child.leaf = view.leaf ∧ child.path.root = view.path.root ∧
      WordAt words child.path = some (word.drop 1)

theorem child_spec (names : Symbols) (index : Index) (words : List (List Sym))
    (view : View) (h : At names index words) :
    context_index.child index view ⦃ out => ChildAt words view out ⦄ := by
  unfold context_index.child
  split
  · have he : view.path.length.val = 0 := by scalar_tac
    step with valid_spec names index view.path words h as ⟨valid, hvalid⟩
    split
    · rename_i hv
      obtain ⟨word, hword⟩ := hvalid.mp hv
      have hn : word = [] := List.length_eq_zero_iff.mp ((wordAt_length hword).trans he)
      rw [WP.spec_ok]
      rwa [hn] at hword
    · rename_i hv
      rw [WP.spec_ok]
      cases hw : WordAt words view.path with
      | none => exact hw
      | some w => exact False.elim (hv (hvalid.mpr ⟨w, hw⟩))
  · have he : 0 < view.path.length.val := by scalar_tac
    step with split_spec names index words view 1#u64 h as ⟨out, hout⟩
    cases out with
    | Ok parts =>
      obtain ⟨word, hword, _, _, hr, hl, _, hs⟩ := hout
      have hp : 0 < word.length := by rwa [wordAt_length hword]
      rw [WP.spec_ok]
      exact ⟨word, hword, hp, hl, hr, hs⟩
    | Err error =>
      cases error with
      | InvalidView =>
        rw [WP.spec_ok]
        exact hout
      | VisitLimit => exact False.elim hout
      | OutsideView =>
        obtain ⟨word, hw, hn⟩ := hout
        have hz := wordAt_length hw
        exact False.elim (by scalar_tac)

def denote (names : Symbols) (words : List (List Sym)) (view : View) :
    Option RwLog.Optimized.TermView.ScopedTerm :=
  (WordAt words view.path).map (fun word =>
    RwLog.Optimized.ContextGrammar.plug word (ContextGrammar.decodeLeaf names view.leaf).denote)

/-- Splitting a compressed path is composition of linear source contexts.
The suffix keeps the same scoped leaf. -/
theorem split_denote (names : Symbols) {words : List (List Sym)} {view : View}
    {count : U64} {parts : context_index.Split} (h : SplitAt words view count (.Ok parts)) :
    ∃ front suffix, WordAt words parts.prefix = some front ∧ denote names words parts.suffix = some suffix ∧
      denote names words view = some (RwLog.Optimized.ContextGrammar.plug front suffix) := by
  obtain ⟨word, hw, _, _, _, hleaf, hfront, hrest⟩ := h
  let tail := (ContextGrammar.decodeLeaf names view.leaf).denote
  refine ⟨word.take count.val, RwLog.Optimized.ContextGrammar.plug (word.drop count.val) tail,
    hfront, ?_, ?_⟩
  · simp [denote, hrest, hleaf, tail]
  · simp [denote, hw, ← RwLog.Optimized.ContextGrammar.plug_append, List.take_append_drop, tail]

end RwLogVerified.ContextIndex
