import RwLogVerified.GraphAdapterState
import RwLogVerified.GraphProgramDriver

/-! The extracted wrapper composes exact standard collection operations into the graph driver. -/

open Aeneas Aeneas.Std Result rwlog_graph RwLog

namespace RwLogVerified.GraphNativeAdapter

open GraphAdapterState GraphSpanDriver GraphTermLowering GraphProgramDriver GraphExprDriver ArenaInterning

abbrev Wrapped := adapter.Adapter
abbrev native := @adapter.Adapter.Insts.Rwlog_graphDriverPlanAdapter
abbrev terms := @adapter.Adapter.Insts.Rwlog_graphLoweringTermSink

end RwLogVerified.GraphNativeAdapter

namespace RwLogVerified.GraphAdapterState.StorageModel

open GraphNativeAdapter GraphSpanDriver GraphTermLowering ArenaInterning

variable {S : Type} (m : StorageModel S)

abbrev WrappedValid (roots : Roots) (state : Wrapped S) : Prop := m.Valid roots state.store
abbrev WrappedScope (roots : Roots) (span : source.Span) (state : Wrapped S) (keys : List Usize) : Prop :=
  m.Scope roots span state.store keys
abbrev WrappedRep (state : Wrapped S) (code : Usize) (pat : Pat) : Prop := m.Rep state.store code pat
abbrev wrappedFootprint (state : Wrapped S) : Nat := m.footprint state.store

private theorem within_nodes {state : S} (available : m.footprint state < Usize.max) :
    (m.nodes state).length < Usize.max := (Nat.le_max_left _ _).trans_lt available

private theorem within_names {state : S} (available : m.footprint state < Usize.max) :
    (m.spellings state).length < Usize.max := (Nat.le_max_right _ _).trans_lt available

private theorem growth {old next : S} (nodes : (m.nodes next).length ≤ (m.nodes old).length + 1)
    (names : (m.spellings next).length ≤ (m.spellings old).length + 1) : m.footprint next ≤ m.footprint old + 1 := by
  unfold GraphAdapterState.StorageModel.footprint
  apply Nat.max_le.mpr
  exact ⟨nodes.trans (Nat.add_le_add_right (Nat.le_max_left _ _) 1),
    names.trans (Nat.add_le_add_right (Nat.le_max_right _ _) 1)⟩

private theorem with_added_nodes {old next : S} (nodes : m.nodes old <+: m.nodes next)
    (names : m.spellings next = m.spellings old) : m.ArenaExtends old next :=
  ⟨nodes, ⟨[], by simp [names]⟩⟩

private theorem with_added_names {old next : S} (nodes : m.nodes next = m.nodes old)
    (names : m.spellings old <+: m.spellings next) : m.ArenaExtends old next :=
  ⟨⟨[], by simp [nodes]⟩, names⟩

private theorem variable_spec (ops : adapter.Storage S) (exactOps : CorrectStorage ops m) (roots : Roots)
    (raw : source.Span) (st : Wrapped S) (key : Usize) (later : List Usize)
    (scope : m.WrappedScope roots raw st (key :: later)) (room : m.wrappedFootprint st < Usize.max) :
    (terms ops).«variable» st key ⦃ out =>
      m.WrappedScope roots raw out.2 later ∧ m.WrappedRep out.2 out.1 (.var ((spanSlots raw).idxOf key.val)) ∧
      Preserves m.WrappedRep st out.2 ∧ m.wrappedFootprint out.2 ≤ m.wrappedFootprint st + 1 ⦄ := by
  obtain ⟨⟨arena, directory⟩, seen, order, slots⟩ := scope
  unfold terms adapter.Adapter.Insts.Rwlog_graphLoweringTermSink adapter.Adapter.Insts.Rwlog_graphLoweringTermSink.variable
  dsimp only
  step with exactOps.size st.store as ⟨count, countEq⟩
  step with exactOps.entry st.store key count as ⟨slot, locals, slotAt, write, grew, frame, sameDir⟩
  have prior : LocalsAt (seen.map (fun k => k.val)) count.val (m.localIndex st.store) := by
    rw [countEq]
    exact slots
  have nextScope : LocalsAt ((seen ++ [key]).map (fun k => k.val)) (m.localSize locals) (m.localIndex locals) := by
    rw [List.map_append, List.map_cons, List.map_nil]
    exact prior.advance write (by rw [countEq]; exact grew)
  have code : slot.val = (spanSlots raw).idxOf key.val := by
    rw [slotAt, prior.slot_full (later := later.map (fun k => k.val))]
    simp [spanSlots, order]
  have fits : (m.nodes locals).length < Usize.max := by
    rw [frame.1]
    exact m.within_nodes room
  step with exactOps.node locals (.Var slot) (frame.valid m arena) trivial fits
    as ⟨id, after, afterArena, descriptor, extended, added, sameNames, keepLocals, keepDir⟩
  have kept : m.ArenaExtends st.store after := (frame.extends m).trans m (m.with_added_nodes extended sameNames)
  have nextValid : m.Valid roots after := ⟨afterArena, by rw [keepDir, sameDir]; exact directory⟩
  refine ⟨⟨nextValid, seen ++ [key], by simpa [List.append_assoc] using order,
    StorageModel.LocalsAt.frame m nextScope keepLocals⟩, ?_, kept.preserves m, ?_⟩
  · rw [← code]
    exact PatternAt.var descriptor
  · apply m.growth
    · simpa [frame.1] using added
    · rw [sameNames, frame.2.1]
      omega

private theorem symbol_spec (ops : adapter.Storage S) (exactOps : CorrectStorage ops m) (roots : Roots)
    (raw : source.Span) (st : Wrapped S) (spelling : Sym) (later : List Usize)
    (scopedAt : m.WrappedScope roots raw st later) (room : m.wrappedFootprint st < Usize.max) :
    (terms ops).symbol st spelling ⦃ out =>
      m.WrappedScope roots raw out.2 later ∧ m.WrappedRep out.2 out.1 (.sym spelling) ∧
      Preserves m.WrappedRep st out.2 ∧ m.wrappedFootprint out.2 ≤ m.wrappedFootprint st + 1 ⦄ := by
  unfold terms adapter.Adapter.Insts.Rwlog_graphLoweringTermSink adapter.Adapter.Insts.Rwlog_graphLoweringTermSink.symbol
  dsimp only
  step with exactOps.symbol st.store spelling scopedAt.1.1 (m.within_names room)
    as ⟨code, namesState, namesArena, spelled, namePrefix, nameGrowth, nodesSame, sameLocals, sameDir⟩
  have fits : (m.nodes namesState).length < Usize.max := by rw [nodesSame]; exact m.within_nodes room
  step with exactOps.node namesState (.Sym code) namesArena trivial fits
    as ⟨id, after, afterArena, descriptor, nodePrefix, nodeGrowth, namesSame, keepsLocals, keepsDir⟩
  have ext := (m.with_added_names nodesSame namePrefix).trans m (m.with_added_nodes nodePrefix namesSame)
  have afterNames := StorageModel.Scope.frame m scopedAt namesArena sameLocals sameDir
  refine ⟨StorageModel.Scope.frame m afterNames afterArena keepsLocals keepsDir,
    .sym descriptor (by rw [namesSame]; exact spelled), ext.preserves m, ?_⟩
  apply m.growth
  · simpa only [nodesSame] using nodeGrowth
  · simpa only [namesSame] using nameGrowth

private theorem app_spec (ops : adapter.Storage S) (exactOps : CorrectStorage ops m) (roots : Roots)
    (raw : source.Span) (st : Wrapped S) (left right : Usize) (a b : Pat) (later : List Usize)
    (scopedAt : m.WrappedScope roots raw st later) (first : m.WrappedRep st left a)
    (second : m.WrappedRep st right b) (room : m.wrappedFootprint st < Usize.max) :
    (terms ops).application st left right ⦃ out =>
      m.WrappedScope roots raw out.2 later ∧ m.WrappedRep out.2 out.1 (.app a b) ∧
      Preserves m.WrappedRep st out.2 ∧ m.wrappedFootprint out.2 ≤ m.wrappedFootprint st + 1 ⦄ := by
  unfold terms adapter.Adapter.Insts.Rwlog_graphLoweringTermSink adapter.Adapter.Insts.Rwlog_graphLoweringTermSink.application
  dsimp only
  have children : ChildrenBefore (.App left right) (m.nodes st.store).length := ⟨first.in_bounds, second.in_bounds⟩
  step with exactOps.node st.store (.App left right) scopedAt.1.1 children (m.within_nodes room)
    as ⟨id, after, afterArena, descriptor, nodePrefix, nodeGrowth, namesSame, keepsLocals, keepsDir⟩
  have ext := m.with_added_nodes nodePrefix namesSame
  have bounds := afterArena.2.2 id.val (.App left right) descriptor
  refine ⟨StorageModel.Scope.frame m scopedAt afterArena keepsLocals keepsDir,
    .app descriptor bounds.1 bounds.2 (ext.preserves m _ _ first) (ext.preserves m _ _ second),
    ext.preserves m, m.growth nodeGrowth (by rw [namesSame]; omega)⟩

private theorem endpoint_spec (ops : adapter.Storage S) (exactOps : CorrectStorage ops m) (roots : Roots)
    (st : Wrapped S) (slot : Usize) (valid : m.WrappedValid roots st)
    (room : m.wrappedFootprint st < Usize.max) :
    (native ops).endpoint st slot ⦃ out =>
      m.WrappedValid roots out.2 ∧ m.WrappedRep out.2 out.1 (.var slot.val) ∧
      Preserves m.WrappedRep st out.2 ∧ m.wrappedFootprint out.2 ≤ m.wrappedFootprint st + 1 ⦄ := by
  unfold native adapter.Adapter.Insts.Rwlog_graphDriverPlanAdapter adapter.Adapter.Insts.Rwlog_graphDriverPlanAdapter.endpoint
  dsimp only
  step with exactOps.node st.store (.Var slot) valid.1 trivial (m.within_nodes room)
    as ⟨id, after, afterArena, descriptor, nodePrefix, nodeGrowth, namesSame, _, keepsDir⟩
  exact ⟨⟨afterArena, by rw [keepsDir]; exact valid.2⟩, .var descriptor,
    (m.with_added_nodes nodePrefix namesSame).preserves m, m.growth nodeGrowth (by rw [namesSame]; omega)⟩

/-- The extracted native wrapper refines local allocation, named lookups and arena writes
under the exact standard collection laws. Each term allocation needs only one reserved slot. -/
theorem adapter_correct (ops : adapter.Storage S) (exactOps : CorrectStorage ops m) :
    CorrectAdapter (native ops) m.WrappedValid m.WrappedRep m.WrappedScope m.wrappedFootprint := by
  constructor
  · intro roots st raw valid
    unfold native adapter.Adapter.Insts.Rwlog_graphDriverPlanAdapter adapter.Adapter.Insts.Rwlog_graphDriverPlanAdapter.begin_span
    dsimp only
    step with exactOps.reset st.store as ⟨after, emptySize, emptyTable, frame, sameDir⟩
    have validAfter : m.Valid roots after := ⟨frame.valid m valid.1, by rw [sameDir]; exact valid.2⟩
    have noLocals : LocalsAt [] (m.localSize after) (m.localIndex after) := by
      rw [emptySize, emptyTable]
      exact LocalsAt.empty
    exact ⟨⟨validAfter, [], rfl, noLocals⟩, (frame.extends m).preserves m, (frame.footprint m).le⟩
  · exact fun _ _ _ _ h => h.1
  · intro roots raw
    exact ⟨m.variable_spec ops exactOps roots raw, m.symbol_spec ops exactOps roots raw,
      m.app_spec ops exactOps roots raw⟩
  · intro roots st raw scopedAt
    unfold native adapter.Adapter.Insts.Rwlog_graphDriverPlanAdapter adapter.Adapter.Insts.Rwlog_graphDriverPlanAdapter.local_count
    dsimp only
    step with exactOps.size st.store as ⟨count, countEq⟩
    obtain ⟨_, seen, order, locals⟩ := scopedAt
    simp only [List.append_nil] at order
    simpa only [spanSlots, order, locals.1] using countEq
  · exact m.endpoint_spec ops exactOps
  · intro roots st address left right valid
    unfold native adapter.Adapter.Insts.Rwlog_graphDriverPlanAdapter adapter.Adapter.Insts.Rwlog_graphDriverPlanAdapter.note_span
    dsimp only
    step with exactOps.ports st.store address left right as ⟨after, frame, sameDir⟩
    exact ⟨⟨frame.valid m valid.1, by rw [sameDir]; exact valid.2⟩,
      (frame.extends m).preserves m, (frame.footprint m).le⟩
  · intro roots st address slot valid
    unfold native adapter.Adapter.Insts.Rwlog_graphDriverPlanAdapter adapter.Adapter.Insts.Rwlog_graphDriverPlanAdapter.note_join
    dsimp only
    step with exactOps.boundary st.store address slot as ⟨after, frame, sameDir⟩
    exact ⟨⟨frame.valid m valid.1, by rw [sameDir]; exact valid.2⟩,
      (frame.extends m).preserves m, (frame.footprint m).le⟩
  · intro roots st decl addr valid
    unfold native adapter.Adapter.Insts.Rwlog_graphDriverPlanAdapter
      adapter.Adapter.Insts.Rwlog_graphDriverPlanAdapter.insert_definition
    dsimp only
    step with exactOps.remember st.store decl addr as ⟨after, written, frame⟩
    exact ⟨⟨frame.valid m valid.1, valid.2.remember written⟩,
      (frame.extends m).preserves m, (frame.footprint m).le⟩
  · intro roots st decl valid
    unfold native adapter.Adapter.Insts.Rwlog_graphDriverPlanAdapter adapter.Adapter.Insts.Rwlog_graphLoweringDefinitionLookup
      adapter.Adapter.Insts.Rwlog_graphLoweringDefinitionLookup.definition
    dsimp only
    step with exactOps.lookup st.store decl as ⟨result, lookup⟩
    exact lookup.trans (valid.2 decl)

end RwLogVerified.GraphAdapterState.StorageModel

namespace RwLogVerified.GraphNativeAdapter

open GraphAdapterState GraphSpanDriver GraphProgramDriver GraphExprDriver GraphCallFixups

/-- The live wrapper and driver together produce exact source graph evidence. -/
theorem compile_with_storage_spec {S : Type} (ops : adapter.Storage S) (m : StorageModel S)
    (exactOps : CorrectStorage ops m) (state : Wrapped S) (definitions : Slice (Option (Name × source.Expr)))
    (defs : RawDefs) (query : source.Expr) (read : definitions.val = defs.map some) (valid : m.WrappedValid [] state)
    (definitionFits : ∀ pair ∈ defs, ExprFits pair.2) (queryFits : ExprFits query)
    (room : 1 + nodesOf defs + requiredNodes query ≤ Usize.max)
    (arenaRoom : m.wrappedFootprint state + arenaOf defs + arenaNeeded query ≤ Usize.max) :
    adapter.compile_with_storage ops state definitions query ⦃ out =>
      ∃ roots, m.WrappedValid roots out.2.1 ∧ Preserves m.WrappedRep state out.2.1 ∧
        m.wrappedFootprint out.2.1 ≤ m.wrappedFootprint state + arenaOf defs + arenaNeeded query ∧
        GraphLowering.Postorder out.1.1.val ∧ out.1.1.val[0]? = some .Empty ∧ GraphLowering.CallTargetsAt out.1.1.val ∧
        CallOffsetsFit out.1.1.val ∧
        ∀ term, DecodesTerms m.WrappedRep out.2.1 term → ∀ sorts,
          (decodePlan out.1.1 out.1.2 roots term sorts).SourceAt ⟨decodeDefs defs, sorts⟩ (decodeExpr query) ⦄ := by
  exact compile_program_spec (native ops) m.WrappedValid m.WrappedRep m.WrappedScope m.wrappedFootprint
    (m.adapter_correct ops exactOps) state definitions defs query read valid definitionFits queryFits room arenaRoom

/-- The registered handles themselves provide the decoding used by the compiled-source theorem. -/
theorem compile_with_storage_decoded_spec {S : Type} (ops : adapter.Storage S) (m : StorageModel S)
    (exactOps : CorrectStorage ops m) (state : Wrapped S) (definitions : Slice (Option (Name × source.Expr)))
    (defs : RawDefs) (query : source.Expr) (read : definitions.val = defs.map some) (valid : m.WrappedValid [] state)
    (definitionFits : ∀ pair ∈ defs, ExprFits pair.2) (queryFits : ExprFits query)
    (room : 1 + nodesOf defs + requiredNodes query ≤ Usize.max)
    (arenaRoom : m.wrappedFootprint state + arenaOf defs + arenaNeeded query ≤ Usize.max) :
    adapter.compile_with_storage ops state definitions query ⦃ out =>
      ∃ roots term, m.WrappedValid roots out.2.1 ∧ DecodesTerms m.WrappedRep out.2.1 term ∧
        GraphLowering.Postorder out.1.1.val ∧ out.1.1.val[0]? = some .Empty ∧ GraphLowering.CallTargetsAt out.1.1.val ∧
        CallOffsetsFit out.1.1.val ∧
        ∀ sorts, (decodePlan out.1.1 out.1.2 roots term sorts).SourceAt ⟨decodeDefs defs, sorts⟩ (decodeExpr query) ⦄ := by
  apply WP.spec_mono (compile_with_storage_spec ops m exactOps state definitions defs query read valid definitionFits
    queryFits room arenaRoom)
  rintro out ⟨roots, stateValid, _, _, ordered, empty, inBounds, offsets, correctness⟩
  obtain ⟨term, decoded⟩ := m.decoder_exists out.2.1.store
  exact ⟨roots, term, stateValid, decoded, ordered, empty, inBounds, offsets, correctness term decoded⟩

end RwLogVerified.GraphNativeAdapter
