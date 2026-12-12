import RwLogVerified.DirectReference.LeafStore
import RwLogVerified.DirectReference.LeafHeap

/-! Concrete row meaning and persistent directional leaf-cache evidence. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open Runtime.Term (Node View TermAt)
open SourceCertificate (RawSpan ExprAt)

def orientedSpan (reverse : Bool) (raw : RawSpan) : Span :=
  if reverse then (sourceSpan raw).swap else sourceSpan raw

def RowPayloadAt (spell : Nat → Sym) (nodes : Slice Node) (guards : List Usize)
    (payload : machine.Row) (original : Span) : Prop :=
  ∃ dense, RowSpanAt nodes spell guards payload dense ∧ ∀ M, dense.denAt M = original.denAt M

def ConcreteRowAt (spell : Nat → Sym) (state : machine.Reference)
    (id : Usize) (original : Span) : Prop :=
  ∃ payload, state.rows.val[id.val]? = some payload ∧
    RowPayloadAt spell state.nodes.deref state.guards.val payload original

theorem ConcreteRowAt.kept {spell : Nat → Sym} {before after : machine.Reference}
    {id : Usize} {span : Span} (known : ConcreteRowAt spell before id span) (expands : LeafHeapExtends before after) :
    ConcreteRowAt spell after id span := by
  obtain ⟨payload, reads, dense, decoded, exactSpan⟩ := known
  exact ⟨payload, expands.rows.keeps reads, dense, decoded.kept expands.node_reads expands.guards.to_prefix, exactSpan⟩

structure LeafInputAt (spell : Nat → Sym) (tape : source.SourceTape) (input : machine.Input) : Prop where
  instructions : input.instructions.val = tape.expressions.val
  terms : input.terms.deref = tape.terms
  guards : input.guards.val = tape.guards.val
  spells : ∀ id : Usize, ∀ raw, tape.symbols.val[id.val]? = some raw → spell id.val = raw

def leafReadContext (spell : Nat → Sym) (tape : source.SourceTape) (nodes : Slice Node) : ReadContext :=
  ⟨tape.symbols, tape.terms, nodes, spell, .Source, Term.var⟩

theorem leaf_ports_at (spell : Nat → Sym) (tape : source.SourceTape) (nodes : Slice Node)
    (raw : RawSpan) (left right : Usize) (guards : source.Window) (reverse : Bool)
    (checked : SourceCertificate.SpanAt tape raw left right guards) :
    (leafReadContext spell tape nodes).Input (leafLeft reverse left right) (orientedSpan reverse raw).l ∧
    (leafReadContext spell tape nodes).Input (leafRight reverse left right) (orientedSpan reverse raw).r := by
  cases reverse
  · exact ⟨⟨_, checked.lhs, rfl⟩, ⟨_, checked.rhs, rfl⟩⟩
  · exact ⟨⟨_, checked.rhs, rfl⟩, ⟨_, checked.lhs, rfl⟩⟩

private theorem raw_same_pattern (spell : Nat → Sym) (tape : source.SourceTape) (nodes : Slice Node)
    {id : Usize} {left right : SourceCertificate.RawTerm}
    (l : SourceCertificate.TermAt tape.symbols tape.terms id left)
    (r : SourceCertificate.TermAt tape.symbols tape.terms id right) :
    SourceCertificate.rawPattern left = SourceCertificate.rawPattern right := by
  let ctx := leafReadContext spell tape nodes
  have lhs : ctx.Input ⟨id, 0#usize⟩ (SourceCertificate.rawPattern left) := ⟨left, l, rfl⟩
  have rhs : ctx.Input ⟨id, 0#usize⟩ (SourceCertificate.rawPattern right) := ⟨right, r, rfl⟩
  exact ctx.input_unique lhs rhs

/-- Two typed source observations of one physical span instruction agree
on its symbolic endpoints and every ordered raw guard. -/
theorem source_leaf_unique (spell : Nat → Sym) (tape : source.SourceTape) (nodes : Slice Node)
    {pc : Usize} {a b : RawSpan} (first : ExprAt tape pc (.Span a)) (second : ExprAt tape pc (.Span b)) :
    sourceSpan a = sourceSpan b := by
  cases first with
  | span aRecord aSpan =>
    cases second with
    | span bRecord bSpan =>
      have aligned := Option.some.inj (aRecord.symm.trans bRecord)
      cases aligned
      have left := raw_same_pattern spell tape nodes aSpan.lhs bSpan.lhs
      have right := raw_same_pattern spell tape nodes aSpan.rhs bSpan.rhs
      have guardLen : a.c.val.length = b.c.val.length := aSpan.window.2.2.symm.trans bSpan.window.2.2
      have guards : a.c.val.map SourceCertificate.rawPattern = b.c.val.map SourceCertificate.rawPattern := by
        apply List.ext_getElem (by simpa using guardLen)
        intro i firstIn secondIn
        have ai : i < a.c.val.length := by simpa using firstIn
        have bi : i < b.c.val.length := by simpa using secondIn
        obtain ⟨aId, aAt, aTerm⟩ := aSpan.terms i a.c.val[i] (Nat.zero_le _) (List.getElem?_eq_getElem ai)
        obtain ⟨bId, bAt, bTerm⟩ := bSpan.terms i b.c.val[i] (Nat.zero_le _) (List.getElem?_eq_getElem bi)
        obtain rfl := Option.some.inj (aAt.symm.trans bAt)
        simp only [List.getElem_map]
        exact raw_same_pattern spell tape nodes aTerm bTerm
      unfold sourceSpan
      rw [left, right, guards]

/-- Every occupied orientation refers to a concrete row of the exact raw
span at that instruction. Empty slots impose no row obligation. -/
def LeafCacheAt (spell : Nat → Sym) (tape : source.SourceTape)
    (state : machine.Reference) : Prop :=
  ∀ (pc : Usize) (raw : RawSpan), ExprAt tape pc (.Span raw) →
    ∀ slots : LeafSlots, state.cached_leaves.val[pc.val]? = some slots →
      ∀ reverse id, selectedLeaf reverse slots = some id →
        ConcreteRowAt spell state id (orientedSpan reverse raw)

/-- A fresh reference has no directional cache obligations. -/
theorem LeafCacheAt.empty (spell : Nat → Sym) (tape : source.SourceTape) (state : machine.Reference)
    (bound : Nat) (fresh : state.cached_leaves.val = List.replicate bound (none, none)) :
    LeafCacheAt spell tape state := by
  intro pc raw typed slots occupied reverse id selected
  rw [fresh, List.getElem?_replicate] at occupied
  split at occupied
  · cases Option.some.inj occupied
    cases reverse <;> cases selected
  · simp at occupied

theorem LeafCacheAt.unchanged {spell : Nat → Sym} {tape : source.SourceTape}
    {before after : machine.Reference} (old : LeafCacheAt spell tape before)
    (heap : LeafHeapExtends before after) (cache : after.cached_leaves = before.cached_leaves) :
    LeafCacheAt spell tape after := by
  intro pc raw typed slots read reverse id selected
  rw [cache] at read
  exact ConcreteRowAt.kept (old pc raw typed slots read reverse id selected) heap

theorem selected_recorded_leaf (reverse : Bool) (old : LeafSlots) (id : Usize) :
    selectedLeaf reverse (recordedLeaf reverse old id) = some id := by
  cases reverse <;> rfl

theorem selected_recorded_opposite (reverse update : Bool) (old : LeafSlots) (id : Usize)
    (different : reverse ≠ update) :
    selectedLeaf reverse (recordedLeaf update old id) = selectedLeaf reverse old := by
  cases reverse <;> cases update <;> simp_all [selectedLeaf, recordedLeaf]

/-- Installing one concrete leaf preserves every unrelated cached row,
including the opposite direction at the same instruction. -/
theorem LeafCacheAt.store {spell : Nat → Sym} {tape : source.SourceTape}
    {before callback after : machine.Reference} {visit : machine.Visit} {outer : List machine.Frame}
    {raw : RawSpan} {oldSlots : LeafSlots} {payload : machine.Row}
    (old : LeafCacheAt spell tape before)
    (typed : ExprAt tape visit.instruction (.Span raw))
    (sameCache : callback.cached_leaves = before.cached_leaves)
    (selectedSlots : before.cached_leaves.val[visit.instruction.val]? = some oldSlots)
    (stored : LeafStored callback visit outer oldSlots payload after)
    (heap : LeafHeapExtends before after)
    (new : ConcreteRowAt spell after callback.rows.len (orientedSpan visit.converse raw)) :
    LeafCacheAt spell tape after := by
  intro pc target inputAt slots read reverse id chosen
  by_cases same : pc = visit.instruction
  · subst pc
    have startRead : callback.cached_leaves.val[visit.instruction.val]? = some oldSlots := by
      rw [sameCache]
      exact selectedSlots
    have slotsEq := Option.some.inj ((stored.selected startRead).symm.trans read)
    subst slots
    by_cases sameFacing : reverse = visit.converse
    · subst reverse
      rw [selected_recorded_leaf] at chosen
      obtain rfl := Option.some.inj chosen
      have oriented : orientedSpan visit.converse raw = orientedSpan visit.converse target := by
        have one := source_leaf_unique spell tape before.nodes.deref typed inputAt
        simp only [orientedSpan, one]
      exact oriented ▸ new
    · rw [selected_recorded_opposite reverse visit.converse oldSlots callback.rows.len sameFacing] at chosen
      exact (old _ _ inputAt _ selectedSlots _ _ chosen).kept heap
  · have apart : pc.val ≠ visit.instruction.val := fun equal => same (UScalar.eq_of_val_eq equal)
    rw [stored.unselected _ apart, sameCache] at read
    exact (old _ _ inputAt _ read _ _ chosen).kept heap

end RwLogVerified.DirectReference
