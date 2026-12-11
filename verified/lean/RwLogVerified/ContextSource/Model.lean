import RwLogVerified.ContextCompare
import RwLogVerified.ContextIndex
import RwLogVerified.FiniteSource
import RwLog.Optimized.ContextSource

open Aeneas Aeneas.Std Result alloc.vec rwlog_core RwLog

namespace RwLogVerified.ContextSource

open RwLog.Optimized.ContextSource (DefinitionAt Compiled)
open ContextIndex (At rowWord)

def symbols (nm : Option Nat → Sym) : Nat → Sym := fun n => nm (some n)

theorem symbols_injective {nm : Option Nat → Sym} (hn : Function.Injective nm) :
    Function.Injective (symbols nm) := fun _ _ he => Option.some.inj (hn he)

inductive SourceRow (nm : Option Nat → Sym) (names : Nat → Name) : context_grammar.Rule → Rel → Prop
  | identity : SourceRow nm names .Hole (.span Optimized.ContextSource.identitySpan)
  | wrapper (symbol : U32) (raw : Vec U32) (h : raw.val = [symbol]) :
      SourceRow nm names (.Literal 0#u64 raw)
        (.span (Optimized.ContextSource.wrapperSpan (nm (some symbol.val))))
  | compose (inner outer : Usize) :
      SourceRow nm names (.Join outer inner) (.seq (.call (names inner.val)) (.call (names outer.val)))

theorem SourceRow.decode {nm : Option Nat → Sym} {names : Nat → Name} {raw : context_grammar.Rule}
    {rel : Rel} {earlier : List (List Sym)} {word : List Sym}
    (h : SourceRow nm names raw rel) (hWord : rowWord (symbols nm) raw earlier = some word) :
    DefinitionAt names earlier rel word := by
  cases h with
  | identity =>
    have he : [] = word := Option.some.inj hWord
    subst word
    exact .identity
  | wrapper symbol raw hr =>
    have he : [nm (some symbol.val)] = word := by
      exact Option.some.inj (by simpa [rowWord, ContextGrammar.decodeRule, symbols,
        Optimized.ContextGrammar.Rule.expand, hr] using hWord)
    subst word
    exact .wrapper _
  | compose inner outer =>
    simp only [rowWord, ContextGrammar.decodeRule, Optimized.ContextGrammar.Rule.expand,
      List.getElem?_toArray] at hWord
    obtain ⟨a, ha, hnext⟩ := Option.bind_eq_some_iff.mp hWord
    obtain ⟨b, hb, hEnd⟩ := Option.bind_eq_some_iff.mp hnext
    have he := Option.some.inj hEnd
    subst word
    exact .compose hb ha

def RowsSource (nm : Option Nat → Sym) (names : Nat → Name) (P : Program)
    (rules : List context_grammar.Rule) : Prop :=
  ∀ i row, rules[i]? = some row → SourceRow nm names row (P.body (names i))

theorem RowsSource.empty (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) :
    RowsSource nm names P [] := by
  intro i row h
  simp at h

theorem RowsSource.append {nm : Option Nat → Sym} {names : Nat → Name} {P : Program}
    {rows : List context_grammar.Rule} (h : RowsSource nm names P rows)
    {raw : context_grammar.Rule} (hRow : SourceRow nm names raw (P.body (names rows.length))) :
    RowsSource nm names P (rows ++ [raw]) := by
  intro i item hi
  by_cases hlt : i < rows.length
  · rw [List.getElem?_append_left hlt] at hi
    exact h i item hi
  · have hUpper := (List.getElem?_eq_some_iff.mp hi).1
    simp only [List.length_append, List.length_singleton] at hUpper
    have he : i = rows.length := by omega
    subst i
    rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at hi
    cases hi
    exact hRow

theorem RowsSource.compiled {nm : Option Nat → Sym} {names : Nat → Name} {P : Program}
    {index : context_index.Index} {words : List (List Sym)}
    (h : RowsSource nm names P index.rules.val) (hIndex : At (symbols nm) index words) :
    Compiled names P words := by
  intro i word hw
  have hr : i < index.rules.val.length := hIndex.count.symm ▸ (List.getElem?_eq_some_iff.mp hw).1
  obtain ⟨actual, ha, hRow⟩ := hIndex.row_word hr
  have he := Option.some.inj (ha.symm.trans hw)
  subst actual
  exact (h i index.rules.val[i] (List.getElem?_eq_getElem hr)).decode hRow

/-- Source recognition changes the existing tick count alone. -/
structure ReadFrame (before after : store.Store) (budget : Nat) : Prop where
  inv : Inv after
  nodes : after.nodes = before.nodes
  slots : after.slots = before.slots
  trie : after.trie = before.trie
  ea : after.ea = before.ea
  eb : after.eb = before.eb
  cost : after.ticks.val ≤ before.ticks.val + budget

theorem ReadFrame.refl {s : store.Store} (h : Inv s) (budget : Nat) : ReadFrame s s budget :=
  ⟨h, rfl, rfl, rfl, rfl, rfl, Nat.le_add_right _ _⟩

theorem ReadFrame.weaken {s t : store.Store} {a b : Nat} (h : ReadFrame s t a) (hCap : a ≤ b) :
    ReadFrame s t b :=
  { h with cost := h.cost.trans (Nat.add_le_add_left hCap _) }

theorem ReadFrame.trans {s t u : store.Store} {a b : Nat} (h : ReadFrame s t a) (hNext : ReadFrame t u b) :
    ReadFrame s u (a + b) :=
  ⟨hNext.inv, hNext.nodes.trans h.nodes, hNext.slots.trans h.slots, hNext.trie.trans h.trie,
    hNext.ea.trans h.ea, hNext.eb.trans h.eb, by have := h.cost; have := hNext.cost; omega⟩

theorem ReadFrame.room {s t : store.Store} {a b : Nat} (h : ReadFrame s t a)
    (hr : Room s (a + b)) : Room t b := by
  simpa using hr.next h.cost (Nat.le_add_right a b)

theorem inspect_spec (s : store.Store) (term : store.TermId) (hInv : Inv s) (hRoom : Room s 1) :
    store.Store.inspect s term ⦃ out t =>
      out = s.nodes.val[term.val]? ∧ ReadFrame s t 1 ⦄ := by
  unfold store.Store.inspect
  dsimp only
  split
  · have hTerm : term.val < s.nodes.val.length := by scalar_tac
    unfold store.Store.read
    step with tick_spec s (hRoom.tick_lt le_rfl) as ⟨next, hn, hs, ht, ha, hb, hk⟩
    have hi : term.val < next.nodes.val.length := hn.symm ▸ hTerm
    step with Vec.index_usize_spec next.nodes term hi as ⟨node, hnode⟩
    have hGet : s.nodes.val[term.val]? = some node := by
      rw [← hn, List.getElem?_eq_getElem hi, ← hnode]
    exact ⟨hGet.symm, (hInv.kept hn hs ht ha hb 1 hk).inv, hn, hs, ht, ha, hb, hk.le⟩
  · have hTerm : s.nodes.val.length ≤ term.val := by scalar_tac
    rw [WP.spec_ok]
    exact ⟨(List.getElem?_eq_none hTerm).symm, ReadFrame.refl hInv 1⟩

end RwLogVerified.ContextSource
