import RwLogVerified.RuntimeLayerFinite
import RwLogVerified.RuntimeLayerService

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
open RuntimeSnapshot (TableRead demandOf meaning Observes)
open RuntimeRowArena (Captured decode)
open RuntimePublication (ProductionAt)

open rwlog_agenda.delivery (Consumer)
open RuntimeRelay (SealAt)

/-- The physical seal schedules a check for each waiter already in the
registered prefix. The shared scheduler services that exact notice. -/
theorem sealed_table_checks_reader {Work : Type}
    {readers : Nat → Slice (RuntimeDelivery.Reader Consumer)} {closed : Nat → Bool}
    {waiting : Nat → List Work} {offered : Nat → Option Work}
    {notice : Usize → Usize → Work} {checked : Nat → Usize → Prop}
    (run : RuntimeLayerService.NoticeRun readers closed waiting offered notice checked)
    {source count : Usize} {start position : Nat} {route : Consumer}
    {before after : List (rwlog_agenda.queue.Ticketed Work)} {ticket next : U64}
    (sealed : SealAt (fun _ => notice) source count false before after ticket next (.Ok ()) (closed start))
    (queue : after.map (·.work) = waiting start)
    (captured : count.val = (readers start).val.length) (inside : position < count.val)
    (registered : ((readers start).val.map (·.route))[position]? = some route) :
    ∃ tick, start ≤ tick ∧ checked tick (RuntimeRelay.target route) := by
  have nonempty : count ≠ 0#usize := by
    intro same
    simp [same] at inside
  obtain ⟨closedAt, noticeAt⟩ := sealed.queued_notice nonempty
  exact run.checks_retained_reader closedAt (queue ▸ noticeAt)
    ⟨by simp, inside, captured.le⟩ registered

theorem row_top_iff_columns (arena : Slice Node) (names : Nat → Sym)
    (row : NativeAnswer) (σ : Assignment) :
    meaning ⊤ arena names row σ ↔
      ∃ witness, ColumnsAt (inputRow row (decode arena names row.width.val)).columns witness σ :=
  ⟨fun ⟨witness, columns, _⟩ => ⟨witness, columns⟩,
    fun ⟨witness, columns⟩ => ⟨witness, columns, fun _ _ => Set.mem_univ _⟩⟩

private theorem top_frame {arena : Slice Node} {names : Nat → Sym} {before after : NativeAnswer}
    (same : (inputRow after (decode arena names after.width.val)).columns =
      (inputRow before (decode arena names before.width.val)).columns) (σ : Assignment) :
    meaning ⊤ arena names after σ ↔ meaning ⊤ arena names before σ := by
  rw [row_top_iff_columns, row_top_iff_columns, same]

/-- The filter only replaces the row's retained guard buffer. -/
theorem filtered_top (arena : Slice Node) (names : Nat → Sym)
    (row : NativeAnswer) (guards : alloc.vec.Vec Usize) (σ : Assignment) :
    meaning ⊤ arena names {row with constraints := guards} σ ↔ meaning ⊤ arena names row σ :=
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
      ∀ σ, meaning ⊤ arena names result σ ↔ meaning ⊤ arena names row σ ⦄ := by
  have rawColumns : rwlog_answers.Answer.project_visible row guards ⦃ result => result.columns = row.columns ⦄ :=
    (WP.spec_ok _).mpr rfl
  apply WP.spec_mono (WP.spec_and (RuntimeRowArena.project_visible covered fits captured guards confined) rawColumns)
  intro result ⟨⟨valid, width, contents⟩, raw⟩
  have columns := congrArg Row.columns contents
  exact ⟨valid, width, raw, top_frame columns⟩

/-- A row that survives reduction supplies the same Top production
premise as the raw answer job. The real activation supplies its source
receipt for the common publication path. -/
theorem reduced_candidate_publication {arena : Slice Node} {names : Nat → Sym}
    {plan : DecodedPlan} {pattern : Nat → Pat} {identify : Usize → GTerm}
    {pc : Usize} {key : RuntimeDemand.Key} {valid : Usize → Prop}
    {event : rwlog_graph.activation.Activation} {before : Demand → Assignment → Prop}
    {raw candidate : NativeAnswer}
    (active : RuntimeActivation.ActivationAt plan ⊤ pattern identify valid pc key (.Ok event))
    (produced : ∀ σ, meaning ⊤ arena names raw σ → ProductionAt ⊤ pattern identify before key event σ)
    (reduced : ∀ σ, meaning ⊤ arena names candidate σ ↔ meaning ⊤ arena names raw σ)
    {σ : Assignment} (observed : meaning ⊤ arena names candidate σ) :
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

/-- Copying an issued row index from the retained producer accounts for
its publication to the original demand, with the same ground key. -/
theorem copy_publication {plan : DecodedPlan} {M : Interp} {arena : Slice Node}
    {names : Nat → Sym} {identify : Usize → GTerm} {tables : List TableRead}
    {target : Demand} {source : TableRead} {id index : Nat} {row : NativeAnswer} {σ : Assignment}
    (registered : tables[id]? = some source) (stored : source.rows[index]? = some row)
    (key : (demandOf identify source).key = target.key)
    (backing : BackingAt plan M target source.demand.instruction.val σ)
    (observed : meaning M arena names row σ) :
    Publication plan M (Observes M names identify arena tables) target σ := by
  apply Publication.replay backing
  refine ⟨id, source, registered, ?_, row, List.mem_of_getElem? stored, observed⟩
  exact congrArg (Demand.mk source.demand.instruction.val) key

/-- A copied member is visible once the root's publication work drains.
The dispatcher supplies the queued initial cursor for that exact member. -/
theorem copy_observed_at_drain {State Work : Type} {view : RuntimeRootCompletion.Effects State}
    {state : Nat → State} {root source index : Usize} {published : State} {row : NativeAnswer}
    {tick final : Nat}
    (ticket : Usize → rwlog_agenda.publication.PublishPhase → Work) (pending : Nat → List Work)
    (offered : Nat → Option Work) (M : Interp) (arena : Slice Node) (names : Nat → Sym)
    (observed : Nat → Set Assignment)
    (beforeDrain : tick < final) (retained : List NativeAnswer) (stored : retained[index.val]? = some row)
    (copied : view.publish (state tick) root source index published)
    (queued : retained[index.val]? = some row → view.publish (state tick) root source index published →
      ticket 0#usize .Width ∈ pending (tick + 1))
    (fifo : ∀ time, time < final → ∀ head rest, pending time = head :: rest →
      offered time = some head ∧
        SchedulerInvariant.FifoStep (pending time) head (pending (time + 1)))
    (service : ∀ time path phase, time < final → offered time = some (ticket path phase) →
      RuntimePublication.PublicationServiceAt ⟨row.width, row.columns.val, row.constraints.val⟩
        ticket pending {σ | meaning M arena names row σ} observed time path phase)
    (grows : ∀ time, time < final → observed time ⊆ observed (time + 1))
    (drained : ∀ path phase, ticket path phase ∉ pending final) :
    {σ | meaning M arena names row σ} ⊆ observed final :=
  RuntimePublication.publication_retained_at_drain (by omega) (queued stored copied) fifo service grows drained

/-- Submitting the whole captured prefix and settling its publications
supplies the exact retained root observation used by the status check. -/
theorem copied_layer_saved {State : Type} {view : RuntimeRootCompletion.Effects State}
    {state : Nat → State} {start drained : Nat} {root source limit : Usize}
    {plan : DecodedPlan} {P : Program} {query : Rel}
    (compiled : plan.SourceAt P query) (observed : Demand → Assignment → Prop)
    (arena : Slice Node) (names : Nat → Sym) (retained : List NativeAnswer)
    (captured : retained.length = limit.val)
    (exactSource : ∀ σ, (compileGraph query).holds P.sorts.interp (P.meaningAt P.sorts.interp) σ →
      RuntimePublication.ObservesRows (meaning P.sorts.interp arena names) retained σ)
    (submitted : RuntimeLayerService.PrefixSubmitted view state root source 0#usize limit start drained)
    (settled : ∀ tick published index row, start ≤ tick → tick < drained →
      view.publish (state tick) root source index published → retained[index.val]? = some row →
      ∀ σ, meaning P.sorts.interp arena names row σ → observed ⟨plan.root, []⟩ σ) :
    Saved (plan := plan) (M := plan.sorts.interp) ⟨plan.root, []⟩ (fun _ => observed) := by
  refine ⟨0, fun depth σ needed => ?_⟩
  let fact : Demand → Assignment → Prop := fun demand atRow => demand = ⟨plan.root, []⟩ ∧ atRow = σ
  have supported : Supported plan plan.sorts.interp (fun _ => fact) := by
    rintro _ _ _ ⟨rfl, rfl⟩
    exact ⟨depth, needed⟩
  have point := root_report_sound compiled supported 0
    (show (σ 0, σ 1) ∈ rootReport plan (fun _ => fact) 0 from ⟨σ, rfl, rfl, rfl, rfl⟩)
  have held := (compileWith_holds P.sorts.interp (P.meaningAt P.sorts.interp) query 0 1 σ).mpr point
  obtain ⟨row, member, valid⟩ := exactSource σ held
  obtain ⟨offset, read⟩ := List.getElem?_of_mem member
  have bound := (List.getElem?_eq_some_iff.mp read).1
  have fits : offset < 2 ^ UScalarTy.Usize.numBits := by
    rw [captured] at bound
    have capacity : limit.val < 2 ^ UScalarTy.Usize.numBits := by
      simpa [UScalarTy.Usize_numBits_eq] using limit.bv.isLt
    exact bound.trans capacity
  let index := Usize.ofNatCore offset fits
  have located : index.val = offset := Usize.ofNatCore_val_eq _
  obtain ⟨tick, since, beforeDrain, published, wrote⟩ :=
    submitted index (by scalar_tac) (by simpa only [located, ← captured] using bound)
  exact settled tick published index row since beforeDrain wrote (located.symm ▸ read) σ valid

/-- A source-final layer has an empty physical upper table in a snapshot
supported by the same native publication trace under universal guards. -/
theorem final_upper_buffer_empty
    (source : alloc.vec.Vec GraphOpenCalls.Instruction) (root : Usize)
    (roots : GraphSpanDriver.Roots) (term : Usize → Pat) (raw : Nat → Graph)
    (P : Program) (q : Rel) (compiled : (GraphProgramDriver.decodePlan source root roots term P.sorts).SourceAt P q)
    (order : GraphLowering.Postorder source.val) (sourceAt : GraphOpenCalls.SourceTape term raw source.val)
    (depth : Nat)
    (final : Epoch1.Reference.roundFinal (Epoch1.ofProgram P) (Epoch1.ofRel q) depth = true)
    {nodes : List GraphOpenCalls.Instruction} {index : Usize} {count : Nat}
    {before after : rwlog_graph.open_calls.CompletionLayers} {probe : rwlog_graph.open_calls.CompletionProbe}
    (ready : GraphCompletionLayers.RecordedLayer term ⊤
      (GraphCompletionLayers.describedLayers source.val order term raw depth) nodes index root count
      before after (.Ready probe))
    {live : DecodedPlan} (reads : GraphLowering.DecodesTape live term nodes)
    (arena : Slice Node) (names : Nat → Sym) (identify : Usize → GTerm)
    {tables : List TableRead} {upper : TableRead} {id : Nat} (registered : tables[id]? = some upper)
    (address : upper.demand.instruction = probe.with_call)
    (ordered : ∀ row ∈ upper.rows, row.columns.val.Pairwise (fun a b => a.1.val < b.1.val))
    (supported : SnapshotSupported (plan := live) (M := ⊤) (Observes ⊤ names identify arena tables)) :
    upper.rows = [] := by
  apply RuntimeLayerFinite.reference_final_upper_empty source root roots term raw P q compiled order sourceAt
    depth final ready live reads arena names upper.rows ordered
  intro σ member
  obtain ⟨stage, _, derived⟩ := supported (demandOf identify upper) σ ⟨id, upper, registered, rfl, member⟩
  exact ⟨stage, by simpa [demandOf, address] using derived⟩

end RwLogVerified.RuntimeLayerSupport
