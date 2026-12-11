import RwLogVerified.Runtime.Term.Views

/-! Canonical interning connects a ground term equality to an indexed handle equality. -/

namespace RwLogVerified.Runtime.Term

open Aeneas Aeneas.Std rwlog_term RwLog

/-- A duplicate-free term index and an injective symbol index on symbols present in the arena. -/
structure CanonicalArena (nodes : Slice Node) (symbol : Nat → Sym) : Prop where
  uniqueNode : ∀ {i j : Usize} {node : Node}, nodes.val[i.val]? = some node →
    nodes.val[j.val]? = some node → i = j
  uniqueSymbol : ∀ {i j x y : Usize}, nodes.val[i.val]? = some (.Sym x) →
    nodes.val[j.val]? = some (.Sym y) → symbol x.val = symbol y.val → x = y

/-- The lookup side of hash-consing is enough for uniqueness. Any two positive lookups of one
key agree, and the same argument applies to the names stored in the symbol interner. -/
theorem CanonicalArena.of_indexes {nodes : Slice Node} {symbol : Nat → Sym}
    (termIndex : Node → Option Usize) (symbolIndex : Sym → Option Usize)
    (termAt : ∀ (i : Usize) node, nodes.val[i.val]? = some node → termIndex node = some i)
    (symbolAt : ∀ (i code : Usize), nodes.val[i.val]? = some (.Sym code) →
      symbolIndex (symbol code.val) = some code) : CanonicalArena nodes symbol := by
  constructor
  · intro i j node a b
    exact Option.some.inj ((termAt i node a).symm.trans (termAt j node b))
  · intro i j x y a b same
    have first := symbolAt i x a
    rw [same] at first
    exact Option.some.inj (first.symm.trans (symbolAt j y b))

private theorem raw_var {nodes : Slice Node} {symbol : Nat → Sym} {width : Nat}
    {view : View} {slot : Nat} (term : TermAt nodes symbol width view (.var slot)) :
    ∃ code : Usize, nodes.val[view.term.val]? = some (.Var code) ∧
      slot = view.offset.val + code.val := by
  cases term with
  | var root =>
    obtain ⟨code, read, offset, _⟩ := root
    exact ⟨code, read, offset⟩

private theorem raw_sym {nodes : Slice Node} {symbol : Nat → Sym} {width : Nat}
    {view : View} {spelling : Sym} (term : TermAt nodes symbol width view (.sym spelling)) :
    ∃ code : Usize, nodes.val[view.term.val]? = some (.Sym code) ∧ symbol code.val = spelling := by
  cases term with
  | sym root => exact ⟨_, root, rfl⟩

private theorem raw_app {nodes : Slice Node} {symbol : Nat → Sym} {width : Nat}
    {view : View} {a b : Pat} (term : TermAt nodes symbol width view (.app a b)) :
    ∃ l r, HeadAt nodes width view (.App l r) ∧ TermAt nodes symbol width l a ∧
      TermAt nodes symbol width r b := by
  cases term with
  | app root left right => exact ⟨_, _, root, left, right⟩

/-- Shared symbol and term indexes make the representation injective at a fixed offset. -/
theorem CanonicalArena.same_term_id {nodes : Slice Node} {symbol : Nat → Sym}
    (canonical : CanonicalArena nodes symbol) {width : Nat} {a b : View} (offset : a.offset = b.offset)
    {pattern : Pat} (first : TermAt nodes symbol width a pattern)
    (second : TermAt nodes symbol width b pattern) : a.term = b.term := by
  induction pattern generalizing a b with
  | var slot =>
    obtain ⟨x, readA, offsetA⟩ := raw_var first
    obtain ⟨y, readB, offsetB⟩ := raw_var second
    have sameCode : x.val = y.val := by
      rw [offset] at offsetA
      omega
    have same : x = y := UScalar.eq_of_val_eq sameCode
    subst y
    exact canonical.uniqueNode readA readB
  | sym spelling =>
    obtain ⟨x, readA, codeA⟩ := raw_sym first
    obtain ⟨y, readB, codeB⟩ := raw_sym second
    have same := canonical.uniqueSymbol readA readB (codeA.trans codeB.symm)
    subst y
    exact canonical.uniqueNode readA readB
  | app x y ihX ihY =>
    obtain ⟨la, ra, ⟨readA, leftA, rightA, _, _⟩, exactLa, exactRa⟩ := raw_app first
    obtain ⟨lb, rb, ⟨readB, leftB, rightB, _, _⟩, exactLb, exactRb⟩ := raw_app second
    have sameLeft := ihX (leftA.trans (offset.trans leftB.symm)) exactLa exactLb
    have sameRight := ihY (rightA.trans (offset.trans rightB.symm)) exactRa exactRb
    rw [sameLeft, sameRight] at readA
    exact canonical.uniqueNode readA readB

end RwLogVerified.Runtime.Term
