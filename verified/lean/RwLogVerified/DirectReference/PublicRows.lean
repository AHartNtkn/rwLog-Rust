import RwLogVerified.DirectReference.PublicRun
import RwLogVerified.DirectReference.ProtectedTrace

/-! Denotation of immutable row handles authorized by the extracted gate. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result rwlog_certificate RwLog
open Runtime.Term (term_unique)

theorem RowSpanAt.unique {state : machine.Reference} {spell : Nat → Sym}
    {payload : machine.Row} {left right : Span}
    (lhs : RowSpanAt state.nodes.deref spell state.guards.val payload left)
    (rhs : RowSpanAt state.nodes.deref spell state.guards.val payload right) :
    left = right := by
  have sameLeft := term_unique lhs.left rhs.left
  have sameRight := term_unique lhs.right rhs.right
  have lengths : left.c.length = right.c.length := by
    have one := lhs.guardCount
    have two := rhs.guardCount
    omega
  have sameGuards : left.c = right.c := by
    apply List.ext_getElem lengths
    intro i l r
    obtain ⟨a, atA, first⟩ := lhs.guardAt i left.c[i] (List.getElem?_eq_getElem l)
    obtain ⟨b, atB, second⟩ := rhs.guardAt i right.c[i] (List.getElem?_eq_getElem r)
    obtain rfl := Option.some.inj (atA.symm.trans atB)
    exact term_unique first second
  cases left
  cases right
  congr

def rowDenotation (spell : Nat → Sym) (state : machine.Reference) (id : Usize) (M : Interp) : PRel :=
  {pair | ∃ payload dense, state.rows.val[id.val]? = some payload ∧
    RowSpanAt state.nodes.deref spell state.guards.val payload dense ∧ pair ∈ dense.denAt M}

theorem ConcreteRowAt.denotation {spell : Nat → Sym} {state : machine.Reference}
    {id : Usize} {original : Span} (known : ConcreteRowAt spell state id original) (M : Interp) :
    rowDenotation spell state id M = original.denAt M := by
  obtain ⟨payload, addressed, dense, shape, exactSpan⟩ := known
  ext pair
  constructor
  · rintro ⟨other, parsed, written, received, denoted⟩
    obtain rfl := Option.some.inj (addressed.symm.trans written)
    have same := shape.unique received
    rwa [← exactSpan M, same]
  · intro denoted
    exact ⟨payload, dense, addressed, shape, by rwa [exactSpan M]⟩

def publishedPairs (spell : Nat → Sym) (state : gate.Query) (M : Interp) : PRel :=
  ⋃ id ∈ state.published.val, rowDenotation spell state.reference id M

theorem read_published_span {spell : Nat → Sym} {state : gate.Query} {id index : Usize}
    {original : Span} (selected : state.published.val[index.val]? = some id)
    (known : ConcreteRowAt spell state.reference id original) :
    ∃ payload dense, state.answer index = .ok (some payload) ∧
      RowSpanAt state.reference.nodes.deref spell state.reference.guards.val payload dense ∧
      ∀ M, dense.denAt M = original.denAt M := by
  obtain ⟨payload, addressed, dense, decoded, exactSpan⟩ := known
  exact ⟨payload, dense, by rw [Gate.answer_readback, selected, Option.bind_some, addressed], decoded, exactSpan⟩

theorem publishedPairs_kept {spell : Nat → Sym} {before after : gate.Query} {M : Interp}
    (handles : before.published.val <+: after.published.val)
    (heap : LeafHeapExtends before.reference after.reference) :
    publishedPairs spell before M ⊆ publishedPairs spell after M := by
  intro point present
  simp only [publishedPairs, Set.mem_iUnion, exists_prop] at present ⊢
  obtain ⟨id, published, payload, dense, addressed, decoded, belongs⟩ := present
  exact ⟨id, handles.subset published, payload, dense, heap.rows.keeps addressed,
    decoded.kept heap.node_reads heap.guards.to_prefix, belongs⟩

private theorem union_cons {α β : Type} (f : α → Set β) (a : α) (tail : List α) :
    (⋃ id ∈ a :: tail, f id) = f a ∪ ⋃ id ∈ tail, f id := by
  ext point
  simp only [Set.mem_iUnion, List.mem_cons, Set.mem_union, exists_prop]
  constructor
  · rintro ⟨id, rfl | found, meaning⟩
    · exact Or.inl meaning
    · exact Or.inr ⟨id, found, meaning⟩
  · rintro (meaning | ⟨id, found, meaning⟩)
    · exact ⟨a, Or.inl rfl, meaning⟩
    · exact ⟨id, Or.inr found, meaning⟩

theorem publishedPairs_match {spell : Nat → Sym} {state : gate.Query} {spans : List Span}
    (matched : List.Forall₂ (ConcreteRowAt spell state.reference) state.published.val spans) (M : Interp) :
    publishedPairs spell state M = Answer.pairs M spans := by
  unfold publishedPairs Answer.pairs
  generalize physical : state.published.val = handles at matched ⊢
  clear physical
  induction matched with
  | nil => simp
  | cons current _ ih =>
    rw [union_cons, union_cons, current.denotation M, ih]
    rfl

end RwLogVerified.DirectReference
