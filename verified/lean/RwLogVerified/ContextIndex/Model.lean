import RwLogVerified.ContextGrammar
import RwLogVerified.SynthesisIndex.Entry

open Aeneas Aeneas.Std Result rwlog_core RwLog alloc.vec

namespace RwLogVerified.ContextIndex

open RwLog.Optimized.ContextGrammar (runRows expand)
open RwLogVerified.ContextGrammar (decodeRule decodeHead Symbols)
open RwLog.Optimized.TermView (ScopedTerm)

abbrev Rule := context_grammar.Rule
abbrev Index := context_index.Index
abbrev Segment := context_index.Segment
abbrev View := context_index.View

def rowWord (names : Symbols) (row : Rule) (previous : List (List Sym)) : Option (List Sym) :=
  (decodeRule names row).expand previous.toArray

structure RowsAt (names : Symbols) (rules : List Rule) (lengths : List U64) (words : List (List Sym)) : Prop where
  count : rules.length = words.length
  sizes : List.Forall₂ (fun encoded word => encoded.val = word.length) lengths words
  row : ∀ i raw, rules[i]? = some raw → ∃ word, words[i]? = some word ∧ rowWord names raw (words.take i) = some word
  expanded : expand (rules.map (decodeRule names)) = some words.toArray

abbrev At (names : Symbols) (index : Index) (words : List (List Sym)) : Prop :=
  RowsAt names index.rules.val index.lengths.val words

private theorem run_snoc (step : RwLog.Optimized.ContextGrammar.Rule → Array (List Sym) → Option (List Sym))
    (rows : List RwLog.Optimized.ContextGrammar.Rule) (prior output : Array (List Sym))
    (row : RwLog.Optimized.ContextGrammar.Rule) (item : List Sym)
    (hd : runRows step rows prior = some output) (he : step row output = some item) :
    runRows step (rows ++ [row]) prior = some (output.push item) := by
  induction rows generalizing prior with
  | nil =>
    simp only [runRows, Option.some.injEq] at hd
    subst output
    simp [runRows, he]
  | cons first rest ih =>
    cases hs : step first prior with
    | none => simp [runRows, hs] at hd
    | some word =>
      have hd' : runRows step rest (prior.push word) = some output := by
        simpa [runRows, hs] using hd
      simpa [runRows, hs] using ih (prior.push word) hd'

theorem RowsAt.empty (names : Symbols) : RowsAt names [] [] [] :=
  ⟨rfl, .nil, by simp, rfl⟩

theorem RowsAt.lengths_count {names : Symbols} {rules : List Rule} {lengths : List U64} {words : List (List Sym)}
    (h : RowsAt names rules lengths words) : lengths.length = rules.length :=
  h.sizes.length_eq.trans h.count.symm

theorem RowsAt.word_length {names : Symbols} {rules : List Rule} {lengths : List U64} {words : List (List Sym)}
    (h : RowsAt names rules lengths words) {i : Nat} (hi : i < lengths.length) :
    ∃ word, words[i]? = some word ∧ lengths[i].val = word.length := by
  have hj : i < words.length := h.sizes.length_eq ▸ hi
  refine ⟨words[i], List.getElem?_eq_getElem hj, ?_⟩
  simpa only [List.get_eq_getElem] using h.sizes.get hi hj

theorem RowsAt.row_word {names : Symbols} {rules : List Rule} {lengths : List U64} {words : List (List Sym)}
    (h : RowsAt names rules lengths words) {i : Nat} (hi : i < rules.length) :
    ∃ word, words[i]? = some word ∧ rowWord names rules[i] (words.take i) = some word :=
  h.row i _ (List.getElem?_eq_getElem hi)

theorem RowsAt.push {names : Symbols} {rules : List Rule} {lengths : List U64} {words : List (List Sym)}
    (h : RowsAt names rules lengths words) (raw : Rule) (len : U64) (word : List Sym)
    (hr : rowWord names raw words = some word) (hl : len.val = word.length) :
    RowsAt names (rules ++ [raw]) (lengths ++ [len]) (words ++ [word]) := by
  refine ⟨by simp [h.count], List.rel_append h.sizes (.cons hl .nil), ?_, ?_⟩
  · intro i row hi
    by_cases below : i < rules.length
    · rw [List.getElem?_append_left below] at hi
      obtain ⟨w, hw, hrow⟩ := h.row i row hi
      have hj : i < words.length := h.count ▸ below
      exact ⟨w, by rwa [List.getElem?_append_left hj],
        by rwa [List.take_append_of_le_length hj.le]⟩
    · have hwithin := (List.getElem?_eq_some_iff.mp hi).1
      have he : i = rules.length := by simp only [List.length_append, List.length_singleton] at hwithin; omega
      subst i
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hi
      cases hi
      refine ⟨word, ?_, ?_⟩
      · rw [h.count, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
      · rwa [h.count, List.take_append_length]
  · unfold expand
    rw [List.map_append, List.map_singleton]
    simpa only [List.push_toArray] using run_snoc _ _ _ _ _ _ h.expanded hr

def WordAt (words : List (List Sym)) (path : Segment) : Option (List Sym) := do
  let word ← words[path.root.val]?
  if path.start.val + path.length.val ≤ word.length then
    some ((word.drop path.start.val).take path.length.val)
  else none

theorem wordAt_length {words : List (List Sym)} {path : Segment} {word : List Sym}
    (h : WordAt words path = some word) : word.length = path.length.val := by
  unfold WordAt at h
  obtain ⟨whole, _, hword⟩ := Option.bind_eq_some_iff.mp h
  split at hword
  · rename_i hlen
    have he := Option.some.inj hword
    subst word
    simp only [List.length_take, List.length_drop, Nat.min_eq_left (by omega : path.length.val ≤ whole.length - path.start.val)]
  · contradiction

theorem wordAt_split {words : List (List Sym)} {path : Segment} {word : List Sym} {count : Nat}
    (h : WordAt words path = some word) (hcount : count ≤ path.length.val)
    (front rest : Segment)
    (hf : front.root = path.root) (hfs : front.start = path.start) (hfl : front.length.val = count)
    (hr : rest.root = path.root) (hrs : rest.start.val = path.start.val + count)
    (hrl : rest.length.val = path.length.val - count) :
    WordAt words front = some (word.take count) ∧ WordAt words rest = some (word.drop count) := by
  unfold WordAt at h
  obtain ⟨whole, hget, hword⟩ := Option.bind_eq_some_iff.mp h
  split at hword
  · rename_i hlen
    have he := Option.some.inj hword
    subst word
    unfold WordAt
    rw [hf, hr, hget, hfs, hfl, hrs, hrl]
    have hp : path.start.val + count ≤ whole.length := by omega
    have hrest : path.start.val + count + (path.length.val - count) ≤ whole.length := by omega
    simp [hp, hrest, List.take_take, Nat.min_eq_left hcount, List.drop_take]
  · contradiction

end RwLogVerified.ContextIndex
