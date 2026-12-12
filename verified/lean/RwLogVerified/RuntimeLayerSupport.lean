import RwLogVerified.RuntimeLayerFinite

/-! The guard reducer preserves the columns on every surviving row.
Under the universal guard interpretation this gives the same source
receipt before and after guard filtering or scope projection. -/

namespace RwLogVerified.RuntimeLayerSupport

open Aeneas Aeneas.Std
open RwLog RwLog.Optimized RwLog.Runtime ScopedEngineCorrect
open RwLogAnswers (ColumnsAt Row)
open RwLogAnswers.JoinAssembly (NativeAnswer)
open RwLogAnswers.ScopeAssembly (inputRow localView)
open RwLogAnswers.RowReadback (ColumnsScoped nativeRecorded)
open Runtime.Term (Node)
open RuntimeLayerFinite (rowAt)
open RuntimeRowArena (Captured decode)
open RuntimePublication (ProductionAt nativeRowKey)
open RuntimePublicationKey (RowKey row_key_injective)

theorem row_top_iff_columns (arena : Slice Node) (names : Nat → Sym)
    (row : NativeAnswer) (σ : Assignment) :
    rowAt ⊤ arena names row σ ↔
      ∃ witness, ColumnsAt (inputRow row (decode arena names row.width.val)).columns witness σ :=
  ⟨fun ⟨witness, columns, _⟩ => ⟨witness, columns⟩,
    fun ⟨witness, columns⟩ => ⟨witness, columns, fun _ _ => Set.mem_univ _⟩⟩

private theorem top_frame {arena : Slice Node} {names : Nat → Sym} {before after : NativeAnswer}
    (same : (inputRow after (decode arena names after.width.val)).columns =
      (inputRow before (decode arena names before.width.val)).columns) (σ : Assignment) :
    rowAt ⊤ arena names after σ ↔ rowAt ⊤ arena names before σ := by
  rw [row_top_iff_columns, row_top_iff_columns, same]

/-- The filter only replaces the row's retained guard buffer. -/
theorem filtered_top (arena : Slice Node) (names : Nat → Sym)
    (row : NativeAnswer) (guards : alloc.vec.Vec Usize) (σ : Assignment) :
    rowAt ⊤ arena names {row with constraints := guards} σ ↔ rowAt ⊤ arena names row σ :=
  top_frame (before := row) (after := {row with constraints := guards}) rfl σ

/-- Moving a row to its visible width preserves its Top meaning. The
native projection keeps the same columns and the scope proof preserves
their decoding at the new width. -/
theorem projected_top {arena : Slice Node} {names : Nat → Sym} {row : NativeAnswer}
    (covered : ColumnsScoped arena names (nativeRecorded row))
    (fits : row.visible_width.val ≤ row.width.val) (captured : Captured arena names row)
    (guards : alloc.vec.Vec Usize)
    (confined : ∀ handle ∈ guards.val, handle ∈ row.constraints.val ∧
      ∀ slot ∈ (decode arena names row.width.val (localView handle)).vars, slot < row.visible_width.val) :
    rwlog_answers.Answer.project_visible row guards ⦃ result =>
      Captured arena names result ∧ result.width = row.visible_width ∧ result.columns = row.columns ∧
      ∀ σ, rowAt ⊤ arena names result σ ↔ rowAt ⊤ arena names row σ ⦄ := by
  have rawColumns : rwlog_answers.Answer.project_visible row guards ⦃ result => result.columns = row.columns ⦄ :=
    (WP.spec_ok _).mpr rfl
  apply WP.spec_mono (WP.spec_and (RuntimeRowArena.project_visible covered fits captured guards confined) rawColumns)
  intro result ⟨⟨valid, width, contents⟩, raw⟩
  have columns := congrArg Row.columns contents
  exact ⟨valid, width, raw, top_frame columns⟩

/-- Appending terms during another ticket preserves a captured row's
Top observation, using the same immutable arena prefix as readback. -/
theorem captured_top_stable {before after : Slice Node} {names : Nat → Sym} {row : NativeAnswer}
    (captured : Captured before names row) (extension : RwLogAnswers.PrefixAt before after) (σ : Assignment) :
    rowAt ⊤ before names row σ ↔ rowAt ⊤ after names row σ := by
  have fits : row.width.val ≤ 2 ^ UScalarTy.Usize.numBits := by scalar_tac
  have same := congrArg Row.columns (captured.decode_stable extension _ _ le_rfl le_rfl fits fits)
  rw [row_top_iff_columns, row_top_iff_columns, same]

/-- The same structural key can reuse the retained row for Top
observations when publication removes a duplicate. -/
theorem key_preserves_top (arena : Slice Node) (names : Nat → Sym)
    {first second : NativeAnswer} (same : nativeRowKey first = nativeRowKey second) (σ : Assignment) :
    rowAt ⊤ arena names first σ ↔ rowAt ⊤ arena names second σ := by
  have exactKey : RowKey.mk first.width first.columns.val first.constraints.val =
      RowKey.mk second.width second.columns.val second.constraints.val := row_key_injective same
  have width : first.width = second.width := congrArg RowKey.width exactKey
  have columns : first.columns.val = second.columns.val := congrArg RowKey.columns exactKey
  apply top_frame
  simp only [inputRow, width, columns]

/-- A row that survives reduction supplies the same Top production
premise as the raw answer job. The real activation supplies its source
receipt for the common publication path. -/
theorem reduced_candidate_publication {arena : Slice Node} {names : Nat → Sym}
    {plan : DecodedPlan} {pattern : Nat → Pat} {identify : Usize → GTerm}
    {pc : Usize} {key : RuntimeDemand.Key} {valid : Usize → Prop}
    {event : rwlog_graph.activation.Activation} {before : Demand → Assignment → Prop}
    {raw candidate : NativeAnswer}
    (active : RuntimeActivation.ActivationAt plan ⊤ pattern identify valid pc key (.Ok event))
    (produced : ∀ σ, rowAt ⊤ arena names raw σ → ProductionAt ⊤ pattern identify before key event σ)
    (reduced : ∀ σ, rowAt ⊤ arena names candidate σ ↔ rowAt ⊤ arena names raw σ)
    {σ : Assignment} (observed : rowAt ⊤ arena names candidate σ) :
    Publication plan ⊤ before ⟨pc.val, RuntimeDemand.decodeBindings identify key⟩ σ :=
  RuntimePublication.activated_production active (produced σ ((reduced σ).mp observed))

/-- A local cut's clean producer uses derivations of its original demand
at call stage zero. The same proof applies under universal guards. -/
theorem direct_backing {plan : DecodedPlan} {P : Program} {M : Interp}
    {term : Usize → Pat} {nodes : List GraphOpenCalls.Instruction} {source : Usize}
    {demand : Demand} {g : Graph} {σ : Assignment}
    (bodies : ∀ decl, plan.Encoded (plan.body decl) (compileGraph (P.body decl)))
    (original : plan.Encoded demand.pc g)
    (reads : GraphLowering.DecodesTape plan term nodes)
    (retained : GraphOpenCalls.At term M nodes source (g.holds M ⊥)) :
    BackingAt plan M demand source.val σ := by
  intro depth supported
  have held := (retained plan reads depth σ).mp supported.2
  exact ⟨0, (plan.derives_exact bodies M 0 original σ).mpr held⟩

/-- The finite retained part gives only source-supported assignments, even
in a guard interpretation larger than the one used to select the layer. -/
theorem layer_backing
    (source : alloc.vec.Vec GraphOpenCalls.Instruction) (root retained : Usize)
    (roots : GraphSpanDriver.Roots) (term : Usize → Pat) (raw : Nat → Graph)
    (P : Program) (q : Rel) (compiled : (GraphProgramDriver.decodePlan source root roots term P.sorts).SourceAt P q)
    (order : GraphLowering.Postorder source.val) (sourceAt : GraphOpenCalls.SourceTape term raw source.val)
    (M : Interp) (depth : Nat) (key : DemandSemantics.Bindings) {σ : Assignment}
    (extended : alloc.vec.Vec GraphOpenCalls.Instruction) (kept : source.val <+: extended.val)
    (producer : GraphOpenCalls.At term M extended.val retained
      ((GraphCompletionLayers.describedLayers source.val order term raw depth root.val).holds M ⊥)) :
    BackingAt (GraphProgramDriver.decodePlan extended root roots term P.sorts)
      M ⟨root.val, key⟩ retained.val σ := by
  intro stage supported
  let live := GraphProgramDriver.decodePlan extended root roots term P.sorts
  have liveSource := GraphProgramDriver.decodePlan_extend source extended root roots term P.sorts kept compiled
  have reads : GraphLowering.DecodesTape live term extended.val := by
    intro pc instruction stored
    rw [GraphProgramDriver.decodePlan_read, stored]
    rfl
  have held := (producer live reads stage σ).mp supported.2
  have aligned := GraphCompletionLayers.compiled_layer_matches source root roots term raw P q compiled
    order sourceAt M depth
  have clean := (aligned.ordinary ⊥ σ).mp held
  let expanded := EpochNormalize.unfoldN P depth q
  have witnessed : (σ 0, σ 1) ∈ P.semAt M expanded :=
    (compileWith_holds M (P.meaningAt M) expanded 0 1 σ).mp
      ((compileGraph expanded).holds_mono M bot_le σ clean)
  have same : P.semAt M expanded = P.semAt M q := by
    rw [P.semAt_eq, P.semAt_eq, EpochNormalize.sem_unfoldN]
  rw [same] at witnessed
  exact live.derives_of_source_holds liveSource.bodies liveSource.root M
    ((compileWith_holds M (P.meaningAt M) q 0 1 σ).mpr witnessed)

end RwLogVerified.RuntimeLayerSupport
