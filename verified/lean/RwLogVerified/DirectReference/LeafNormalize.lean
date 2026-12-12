import RwLogVerified.DirectReference.LeafRows
import RwLogVerified.DirectReference.ReadExecution

/-! Fresh and cached source leaves discharge the same checked normalization
continuation through actual protected reference credits. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open RwLog.Optimized.EpochNormalize
open Runtime.Term (Node View)
open SourceCertificate (RawSpan ExprAt)

theorem leaf_normalize (P : Program) (visit : machine.Visit) (raw : RawSpan) :
    normalize P visit.depth.val visit.converse (sourceRel (.Span raw)) = [[.span (orientedSpan visit.converse raw)]] := by
  rw [SourceCertificate.sourceRel, normalize_eq, unfoldN_span]
  rfl

/-- The fields changed by one completed leaf visit. The chosen closed row
and its singleton value range occupy their exact append addresses. -/
structure ClosedLeafReturn (before after : machine.Reference) (outer : List machine.Frame)
    (id : Usize) : Prop where
  input : after.input = before.input
  depth : after.depth = before.depth
  phase : after.phase = .Normalize
  frames : after.frames.val = outer
  products : after.products.val = before.products.val ++ [.Closed id]
  values : after.values.val = before.values.val ++ [⟨before.products.len, after.products.len⟩]
  heap : LeafHeapExtends before after
  topology : Topological before.nodes.deref → Topological after.nodes.deref
  cacheLength : after.cached_leaves.val.length = before.cached_leaves.val.length

/-- A hit uses the actual orientation's retained native row and contributes
the corresponding typed leaf to the pinned worklist in one credit. -/
theorem leaf_cached_spec {tape : source.SourceTape} {spell : Nat → Sym}
    {before : machine.Reference} {visit : machine.Visit} {raw : RawSpan} {outer : List machine.Frame}
    {id : Usize}
    (source : LeafInputAt spell tape before.input) (typed : ExprAt tape visit.instruction (.Span raw))
    (phase : before.phase = .Normalize) (top : before.frames.val = outer ++ [.Visit visit])
    (slots : LeafSlots) (cacheRead : before.cached_leaves.val[visit.instruction.val]? = some slots)
    (selected : selectedLeaf visit.converse slots = some id)
    (cache : LeafCacheAt spell tape before)
    (productRoom : before.products.val.length < Usize.max) (valueRoom : before.values.val.length < Usize.max) :
    before.step ⦃ event after => event = .Pending ∧ ClosedLeafReturn before after outer id ∧
      ConcreteRowAt spell after id (orientedSpan visit.converse raw) ∧ LeafCacheAt spell tape after ⦄ := by
  have observed := cache visit.instruction raw typed slots cacheRead visit.converse id selected
  cases typed with
  | span read checked =>
    rename_i left right guards
    have found : before.input.instructions.val[visit.instruction.val]? = some (.Span left right guards) := by
      rw [source.instructions]
      exact read
    apply WP.spec_mono (step_leaf_cached before visit outer top phase left right guards found slots cacheRead id selected productRoom valueRoom)
    rintro ⟨event, after⟩ ⟨pending, frames, products, next, fields⟩
    have heap : LeafHeapExtends before after := by
      rw [fields]
      exact ⟨.refl _, .refl _, .refl _⟩
    have phaseAt : after.phase = .Normalize := by rw [fields]; exact phase
    have returned : ClosedLeafReturn before after outer id :=
      ⟨by rw [fields], by rw [fields], phaseAt, frames, products, next, heap,
        by intro known; rw [fields]; exact known, by rw [fields]⟩
    exact ⟨pending, returned, observed.kept heap, cache.unchanged heap (by rw [fields])⟩

theorem ReadingRun.append {start middle final : machine.Reference} {n m : Nat}
    (prior : ReadingRun start n middle) (later : ReadingRun middle m final) :
    ReadingRun start (n + m) final := by
  induction later with
  | root => simpa using prior
  | step _ taken ih => exact ih.step taken

structure FreshLeafReturn (spell : Nat → Sym) (before after : machine.Reference) (visit : machine.Visit)
    (outer : List machine.Frame) (slots : LeafSlots) (original : Span) : Prop where
  closed : ClosedLeafReturn before after outer before.rows.len
  cache : after.cached_leaves.val = before.cached_leaves.val.set visit.instruction.val
    (recordedLeaf visit.converse slots before.rows.len)
  stored : ∃ (payload : machine.Row) (dense : Span) (names : List Usize),
    after.rows.val = before.rows.val ++ [payload] ∧
    RowSpanAt after.nodes.deref spell after.guards.val payload dense ∧ SpanScopeAt names dense original

/-- A fresh source leaf performs the actual native begin, finite reader,
and append-and-cache transitions in that order. -/
theorem leaf_fresh_finishes {tape : source.SourceTape} {spell : Nat → Sym}
    {before : machine.Reference} {visit : machine.Visit} {raw : RawSpan} {outer : List machine.Frame}
    (source : LeafInputAt spell tape before.input) (typed : ExprAt tape visit.instruction (.Span raw))
    (phase : before.phase = .Normalize) (top : before.frames.val = outer ++ [.Visit visit])
    (slots : LeafSlots) (cacheRead : before.cached_leaves.val[visit.instruction.val]? = some slots)
    (empty : selectedLeaf visit.converse slots = none)
    (cache : LeafCacheAt spell tape before)
    (topological : Topological before.nodes.deref)
    (readerRoom : ∀ (reader : readback.Readback), ReadingRun before 1
      (readingState before (.Leaf visit) reader before.nodes before.guards) →
      ∀ n current nodes guards, ReadRun before.input reader before.nodes before.guards n current nodes guards →
        ReaderRoom current nodes guards)
    (rowRoom : before.rows.val.length < Usize.max) (productRoom : before.products.val.length < Usize.max)
    (valueRoom : before.values.val.length < Usize.max) :
    ∃ n after, ReadingRun before n after ∧ FreshLeafReturn spell before after visit outer slots (orientedSpan visit.converse raw) ∧
      ConcreteRowAt spell after before.rows.len (orientedSpan visit.converse raw) ∧
      LeafCacheAt spell tape after := by
  have typedLeaf := typed
  cases typed with
  | span read checked =>
    rename_i left right guards
    have instruction : before.input.instructions.val[visit.instruction.val]? = some (.Span left right guards) := by
      rw [source.instructions]
      exact read
    have bounded : guards.end.val ≤ before.input.guards.val.length := by
      rw [source.guards]
      exact checked.window.2.1
    obtain ⟨⟨event, booted⟩, boot, report, reader, created, bootShape⟩ :=
      read_result (step_leaf_boot before visit outer top phase left right guards instruction slots cacheRead empty
        checked.window.1 bounded)
    subst event
    subst booted
    have firstCredit : ReadingRun before 1 (readingState before (.Leaf visit) reader before.nodes before.guards) :=
      ReadingRun.root.step boot
    let ctx := leafReadContext spell tape before.nodes.deref
    let original := orientedSpan visit.converse raw
    let first := raw.c.val.map SourceCertificate.rawPattern
    let window1 : readback.GuardRange := ⟨guards.first, guards.end, 0#usize⟩
    let window2 : readback.GuardRange := ⟨0#usize, 0#usize, 0#usize⟩
    have initialized := readback_new_spec readback.Scope.Source (leafLeft visit.converse left right)
      (leafRight visit.converse left right) window1 window2 before.guards.len
    rw [created, WP.spec_ok] at initialized
    have goodCtx : ctx.Well := source.spells
    obtain ⟨lhs, rhs⟩ := leaf_ports_at spell tape before.nodes.deref raw left right guards visit.converse checked
    have firstAt : GuardRangeAt ctx before.input before.guards.val window1 first :=
      source_guard_range ctx before.input before.guards.val tape raw left right guards checked rfl rfl rfl source.guards
    have secondAt : GuardRangeAt ctx before.input before.guards.val window2 [] :=
      ⟨by simp [window2], by simp⟩
    have guardMeaning : original.c = first ++ [] := by cases facing : visit.converse <;> simp [original, orientedSpan, facing, sourceSpan, Span.swap, first]
    obtain ⟨n, settled, built, output, payload, dense, ready, readerRun, returned, decoded, exactScope, oldNodes, topology, oldGuards⟩ :=
      read_span_finishes ctx before.input reader before.nodes before.guards (leafLeft visit.converse left right)
        (leafRight visit.converse left right) window1 window2 original first [] _ (.source rfl)
        goodCtx source.terms initialized (.refl _) topological lhs rhs firstAt secondAt guardMeaning (readerRoom reader firstCredit)
    let callback : machine.Reference := { before with phase := .Normalize, nodes := built, guards := output }
    obtain ⟨⟨assemblyEvent, after⟩, assembly, pending, installed⟩ :=
      read_result (append_leaf_spec callback visit outer slots payload top cacheRead rowRoom productRoom valueRoom)
    subst assemblyEvent
    have pendingRun := readerRun.reference (before := before) (how := .Leaf visit)
    have stepReady := step_reading_ready before (.Leaf visit) settled ready built built output output payload after returned
      assembly
    have assembled := (firstCredit.append pendingRun).step stepReady
    have payloadAt : RowPayloadAt spell built.deref output.val payload original :=
      ⟨dense, decoded, span_scope_denotation exactScope⟩
    have keptNodes : after.nodes = built := by rw [installed.stable]
    have keptGuards : after.guards = output := by rw [installed.stable]
    have rowAt : ConcreteRowAt spell after before.rows.len original := by
      refine ⟨payload, ?_, ?_⟩
      · simp [installed.rows, callback]
      · rw [keptNodes, keptGuards]
        exact payloadAt
    have nodesKept : Keeps before.nodes.deref built.deref := oldNodes
    have heap : LeafHeapExtends before after :=
      ⟨by rw [keptNodes]; simpa only [Runtime.Term.deref_list] using Appends.of_keeps nodesKept,
        by rw [keptGuards]; exact Appends.of_prefix oldGuards, ⟨[payload], installed.rows⟩⟩
    have atEnd : after.phase = .Normalize := by rw [installed.stable]
    have frameReturn : ClosedLeafReturn before after outer before.rows.len :=
      ⟨by rw [installed.stable], by rw [installed.stable], atEnd, installed.frames, installed.products, installed.values, heap,
        fun _ => keptNodes.symm ▸ topology, by rw [installed.cache]; exact List.length_set⟩
    have returnedLeaf : FreshLeafReturn spell before after visit outer slots original :=
      ⟨frameReturn, installed.cache, payload, dense, settled.reifier.names.val, installed.rows,
        keptNodes.symm ▸ keptGuards.symm ▸ decoded, exactScope⟩
    have cacheAt := cache.store (callback := callback) typedLeaf rfl cacheRead installed heap rowAt
    exact ⟨_, after, assembled, returnedLeaf, rowAt, cacheAt⟩

end RwLogVerified.DirectReference
