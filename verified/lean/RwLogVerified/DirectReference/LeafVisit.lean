import RwLogVerified.DirectReference.LeafNormalize
import RwLogVerified.Gate

/-! One checked span visit, independent of the caller's saved value stack.
The arena invariant links every occupied directional cache slot to a live row. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open Gate (ReferenceRun)
open SourceCertificate (RawSpan ExprAt)

/-- Cache addresses stay aligned with the immutable instruction tape,
and earlier node handles always point backwards at their children. -/
structure LeafArenaAt (spell : Nat → Sym) (tape : source.SourceTape) (state : machine.Reference) : Prop where
  cache : LeafCacheAt spell tape state
  topological : Topological state.nodes.deref
  cacheLength : state.cached_leaves.val.length = state.input.instructions.val.length

/-- The empty native node arena and empty directional cache satisfy the
arena invariant immediately. -/
theorem LeafArenaAt.of_init (spell : Nat → Sym) (tape : source.SourceTape) (state : machine.Reference)
    (nodes : state.nodes.val = [])
    (cache : state.cached_leaves.val = List.replicate state.input.instructions.val.length (none, none)) :
    LeafArenaAt spell tape state := by
  refine ⟨LeafCacheAt.empty spell tape state _ cache, ?_, ?_⟩
  · intro id left right read
    rw [Runtime.Term.deref_list, nodes] at read
    cases read
  · rw [cache, List.length_replicate]

theorem new_leaf_arena_spec (spell : Nat → Sym) (tape : source.SourceTape) (input : machine.Input) :
    machine.Reference.new input ⦃ state => state.input = input ∧ LeafArenaAt spell tape state ⦄ := by
  apply WP.spec_mono (new_spec input)
  intro state physical
  obtain ⟨same, nodes, _, _, cache, _, _, _, _, _⟩ := physical
  exact ⟨same, LeafArenaAt.of_init spell tape state nodes (by rw [same]; exact cache)⟩

/-- Traversal credits that leave the input and cache unchanged may append
arena data while retaining the meaning of every old cache entry. -/
theorem LeafArenaAt.kept {spell : Nat → Sym} {tape : source.SourceTape} {before after : machine.Reference}
    (old : LeafArenaAt spell tape before) (input : after.input = before.input)
    (cache : after.cached_leaves = before.cached_leaves) (heap : LeafHeapExtends before after)
    (topological : Topological after.nodes.deref) : LeafArenaAt spell tape after :=
  ⟨old.cache.unchanged heap cache, topological, by rw [input, cache]; exact old.cacheLength⟩

theorem ClosedLeafReturn.arena {spell : Nat → Sym} {tape : source.SourceTape}
    {before after : machine.Reference} {outer : List machine.Frame} {id : Usize}
    (stored : ClosedLeafReturn before after outer id) (old : LeafArenaAt spell tape before)
    (cache : LeafCacheAt spell tape after) : LeafArenaAt spell tape after :=
  ⟨cache, stored.topology old.topological,
    by rw [stored.cacheLength, stored.input]; exact old.cacheLength⟩

/-- A finite sequence of actual Pending reader steps is an actual reference
run with no emissions. -/
theorem ReadingRun.reference_run {before after : machine.Reference} {steps : Nat}
    (run : ReadingRun before steps after) : ReferenceRun before steps [] .Pending after := by
  induction run with
  | root => exact .pause _
  | step _ executed prior =>
    exact prior.append_pending (.pending executed (.pause _))

structure LeafVisitRoom (before : machine.Reference) (visit : machine.Visit) : Prop where
  rows : before.rows.val.length < Usize.max
  products : before.products.val.length < Usize.max
  values : before.values.val.length < Usize.max
  reader : ∀ n current held, ReferenceRun before n [] .Pending current →
    current.phase = .Reading held (.Leaf visit) → ReaderRoom held current.nodes current.guards

/-- A checked span visit completes through the real native cache hit or
readback path. Its one closed product leaves exactly one value window above
the untouched caller stack. -/
theorem leaf_visit_finishes {tape : source.SourceTape} {spell : Nat → Sym}
    {before : machine.Reference} {visit : machine.Visit} {raw : RawSpan} {outer : List machine.Frame}
    (input : LeafInputAt spell tape before.input) (typed : ExprAt tape visit.instruction (.Span raw))
    (phase : before.phase = .Normalize) (top : before.frames.val = outer ++ [.Visit visit])
    (arena : LeafArenaAt spell tape before) (room : LeafVisitRoom before visit) :
    ∃ after steps id, ReferenceRun before steps [] .Pending after ∧ ClosedLeafReturn before after outer id ∧
      RangeAt (ConcreteRowAt spell after) after ⟨before.products.len, after.products.len⟩
        [[.span (orientedSpan visit.converse raw)]] ∧
      ConcreteRowAt spell after id (orientedSpan visit.converse raw) ∧ LeafArenaAt spell tape after := by
  have inside : visit.instruction.val < before.cached_leaves.val.length := by
    rw [arena.cacheLength, input.instructions]
    cases typed with
    | span encoded _ => exact (List.getElem?_eq_some_iff.mp encoded).1
  let slots := before.cached_leaves.val[visit.instruction.val]
  have cacheRead : before.cached_leaves.val[visit.instruction.val]? = some slots :=
    List.getElem?_eq_getElem inside
  cases selected : selectedLeaf visit.converse slots with
  | none =>
    have readerRoom : ∀ reader, ReadingRun before 1 (readingState before (.Leaf visit) reader before.nodes before.guards) →
        ∀ n current nodes guards, ReadRun before.input reader before.nodes before.guards n current nodes guards →
          ReaderRoom current nodes guards := by
      intro reader first n current nodes guards path
      have run := first.append (path.reference (before := before) (how := .Leaf visit))
      exact room.reader _ _ _ run.reference_run rfl
    obtain ⟨steps, after, run, fresh, decoded, kept⟩ :=
      leaf_fresh_finishes input typed phase top slots cacheRead selected arena.cache arena.topological
        readerRoom room.rows room.products room.values
    exact ⟨after, steps, before.rows.len, run.reference_run, fresh.closed,
      singleton_leaf_range decoded fresh.closed.products, decoded, fresh.closed.arena arena kept⟩
  | some id =>
    obtain ⟨⟨event, after⟩, executed, pending, hits, decoded, kept⟩ :=
      read_result (leaf_cached_spec input typed phase top slots cacheRead selected arena.cache room.products room.values)
    subst event
    exact ⟨after, 1, id, .pending executed (.pause _), hits, singleton_leaf_range decoded hits.products,
      decoded, hits.arena arena kept⟩

end RwLogVerified.DirectReference
