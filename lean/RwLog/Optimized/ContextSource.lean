import RwLog.Optimized.ContextGrammar
import RwLog.Trusted.Semantics

/-!
# Finite unary source definitions

An unconstrained source span may give the identity or add one constructor
around its input variable. Earlier definitions may be composed. The graph
of each resulting context and the intersection of two such graphs are
interpreted under the ordinary source program semantics.
-/

namespace RwLog.Optimized.ContextSource

open ContextGrammar (plug plug_append plug_size)

def graph (word : List Sym) : PRel :=
  {pair | pair.2 = plug word pair.1}

def identitySpan : Span :=
  ⟨.var 0, .var 0, []⟩

def wrapperSpan (symbol : Sym) : Span :=
  ⟨.var 0, .app (.sym symbol) (.var 0), []⟩

theorem identity_denote (M : Interp) : identitySpan.denAt M = graph [] := by
  ext pair
  change (∃ σ : Nat → GTerm, pair.1 = σ 0 ∧ pair.2 = σ 0 ∧
    ∀ c ∈ ([] : List Pat), c.bind σ ∈ M) ↔ pair.2 = pair.1
  constructor
  · rintro ⟨_, hl, hr, _⟩
    exact hr.trans hl.symm
  · intro he
    exact ⟨fun _ => pair.1, rfl, he, by simp⟩

theorem wrapper_denote (M : Interp) (symbol : Sym) : (wrapperSpan symbol).denAt M = graph [symbol] := by
  ext pair
  change (∃ σ : Nat → GTerm, pair.1 = σ 0 ∧ pair.2 = .app (.sym symbol) (σ 0) ∧
    ∀ c ∈ ([] : List Pat), c.bind σ ∈ M) ↔ pair.2 = .app (.sym symbol) pair.1
  constructor
  · rintro ⟨_, hl, hr, _⟩
    rwa [hl]
  · intro he
    exact ⟨fun _ => pair.1, rfl, he, by simp⟩

theorem graph_comp (first second : List Sym) :
    (graph first).comp (graph second) = graph (second ++ first) := by
  ext pair
  change (∃ mid : GTerm, mid = plug first pair.1 ∧ pair.2 = plug second mid) ↔
    pair.2 = plug (second ++ first) pair.1
  rw [plug_append]
  constructor
  · rintro ⟨_, rfl, h⟩
    exact h
  · intro h
    exact ⟨_, rfl, h⟩

inductive DefinitionAt (names : Nat → Name) (earlier : List (List Sym)) : Rel → List Sym → Prop where
  | identity : DefinitionAt names earlier (.span identitySpan) []
  | wrapper (symbol : Sym) : DefinitionAt names earlier (.span (wrapperSpan symbol)) [symbol]
  | compose {left right : Nat} {l r : List Sym} (hl : earlier[left]? = some l)
      (hr : earlier[right]? = some r) :
      DefinitionAt names earlier (.seq (.call (names left)) (.call (names right))) (r ++ l)

def Compiled (names : Nat → Name) (P : Program) (words : List (List Sym)) : Prop :=
  ∀ i word, words[i]? = some word → DefinitionAt names (words.take i) (P.body (names i)) word

theorem Compiled.empty (names : Nat → Name) (P : Program) : Compiled names P [] := by
  intro i word h
  simp at h

theorem Compiled.append {names : Nat → Name} {P : Program} {words : List (List Sym)}
    (h : Compiled names P words) {word : List Sym}
    (hLast : DefinitionAt names words (P.body (names words.length)) word) :
    Compiled names P (words ++ [word]) := by
  intro i item hi
  by_cases hlt : i < words.length
  · rw [List.getElem?_append_left hlt] at hi
    rw [List.take_append_of_le_length hlt.le]
    exact h i item hi
  · have hUpper := (List.getElem?_eq_some_iff.mp hi).1
    simp only [List.length_append, List.length_singleton] at hUpper
    have he : i = words.length := by omega
    subst i
    rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at hi
    cases hi
    rwa [List.take_append_length]

theorem DefinitionAt.denote {names : Nat → Name} {M : Interp} {earlier : List (List Sym)}
    {env : Name → PRel} {rel : Rel} {word : List Sym}
    (h : DefinitionAt names earlier rel word)
    (hPrior : ∀ i w, earlier[i]? = some w → env (names i) = graph w) :
    denoteAt M env rel = graph word := by
  cases h with
  | identity => exact identity_denote M
  | wrapper symbol => exact wrapper_denote M symbol
  | @compose l r a b hl hr =>
    change (env (names l)).comp (env (names r)) = _
    rw [hPrior l a hl, hPrior r b hr, graph_comp]

theorem Compiled.pairs {names : Nat → Name} {P : Program} {words : List (List Sym)}
    (h : Compiled names P words) {i : Nat} {word : List Sym} (hw : words[i]? = some word) :
    P.pairs (.call (names i)) = graph word := by
  revert word
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro word hw
    let M := P.sorts.interp
    change P.meaningAt M (names i) = _
    rw [P.meaningAt_eq]
    refine (h i word hw).denote ?_
    intro j w hj
    have ht := (List.getElem?_eq_some_iff.mp hj).1
    simp only [List.length_take] at ht
    have hEarlier : j < i := by omega
    rw [List.getElem?_take_of_lt hEarlier] at hj
    exact ih j hEarlier hj

theorem plug_same_tail {left right : List Sym} {x : GTerm}
    (h : plug left x = plug right x) : left = right := by
  have hSize := congrArg Term.size h
  simp only [plug_size] at hSize
  have hLen : left.length = right.length := by omega
  clear hSize
  induction left generalizing right with
  | nil => exact (List.length_eq_zero_iff.mp hLen.symm).symm
  | cons a rest ih =>
    cases right with
    | nil => simp at hLen
    | cons b tail =>
      change Term.app (.sym a) (plug rest x) = Term.app (.sym b) (plug tail x) at h
      obtain ⟨hHead, hTail⟩ := Term.app.inj h
      exact congrArg₂ List.cons (Term.sym.inj hHead) (ih hTail (by simpa using hLen))

theorem graph_meet_equal (word : List Sym) :
    graph word ∩ graph word = graph word := by ext pair; simp

theorem graph_meet_different {left right : List Sym} (h : left ≠ right) :
    graph left ∩ graph right = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro pair ⟨hl, hr⟩
  change pair.2 = plug left pair.1 at hl
  change pair.2 = plug right pair.1 at hr
  exact h (plug_same_tail (hl.symm.trans hr))

end RwLog.Optimized.ContextSource
