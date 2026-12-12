import RwLogVerified.RuntimeLayerFinite
import RwLogVerified.RuntimeLayerService
import RwLogVerified.RuntimeRootDrain
import RwLogVerified.RuntimeControllerFrame
import RwLogVerified.RuntimeCopyPublication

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
open RuntimeSnapshot (TableRead demandOf Observes)
open RuntimeRowArena (meaning)
open RuntimeRowArena (Captured decode)
open RuntimePublication (ProductionAt ObservesRows)
open RuntimeCopyPublication (PublishWork CopyReadout CopyQueueFrames CopyHandlerAt publication_work)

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

/-- Retaining a subset of the guards preserves every existing row
witness when the guard interpretation grows. The columns and width are
unchanged by the buffer replacement. -/
theorem filtered_interp_mono {M N : Interp} (included : M ≤ N)
    (arena : Slice Node) (names : Nat → Sym) (row : NativeAnswer) (guards : alloc.vec.Vec Usize)
    (kept : ∀ term ∈ guards.val, term ∈ row.constraints.val)
    {σ : Assignment} (observed : meaning M arena names row σ) :
    meaning N arena names {row with constraints := guards} σ := by
  obtain ⟨witness, columns, valid⟩ := observed
  refine ⟨witness, columns, fun guard present => included (valid guard ?_)⟩
  obtain ⟨term, member, rfl⟩ := List.mem_map.mp present
  exact List.mem_map.mpr ⟨term, kept term member, rfl⟩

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

/-- An exact empty upper table rules out open-call branches for its
ground key under the source interpretation. -/
theorem complete_empty_upper_refutes {plan : DecodedPlan} {M : Interp}
    {term : Usize → Pat} {nodes : List GraphOpenCalls.Instruction} {graph : Graph}
    {arena : Slice Node} {names : Nat → Sym} {identify : Usize → GTerm}
    {tables : List TableRead} {upper : TableRead} {id : Nat}
    (reads : GraphLowering.DecodesTape plan term nodes)
    (upperAt : GraphOpenCalls.At term M nodes upper.demand.instruction (OpenCalls.Possible M graph))
    (stored : tables[id]? = some upper)
    (owns : RuntimeSnapshot.Owns identify tables id (demandOf identify upper))
    (complete : Saved (plan := plan) (M := M) (demandOf identify upper)
      (fun _ => Observes M names identify arena tables))
    (empty : upper.rows = []) {σ : Assignment} (requested : DemandSemantics.Holds (demandOf identify upper).key σ) :
    ¬ OpenCalls.Possible M graph σ := by
  intro possible
  obtain ⟨_, saved⟩ := complete
  have derivation := (upperAt plan reads 0 σ).mpr possible
  have captured := (RuntimeSnapshot.observe_selected stored owns σ).mpr
    (saved 0 σ ⟨requested, derivation⟩)
  simp [RuntimePublication.ObservesRows, empty] at captured

/-- A surviving marked branch under the source interpretation requires
a nonzero upper count at a complete sealed readout. -/
theorem marked_upper_count_positive {plan : DecodedPlan} {M : Interp}
    {term : Usize → Pat} {nodes : List GraphOpenCalls.Instruction} {graph : Graph}
    {arena : Slice Node} {names : Nat → Sym} {identify : Usize → GTerm}
    {tables : List TableRead} {upper : TableRead} {id : Nat}
    (reads : GraphLowering.DecodesTape plan term nodes)
    (upperAt : GraphOpenCalls.At term M nodes upper.demand.instruction (OpenCalls.Possible M graph))
    (stored : tables[id]? = some upper) (owns : RuntimeSnapshot.Owns identify tables id (demandOf identify upper))
    (complete : Saved (plan := plan) (M := M) (demandOf identify upper)
      (fun _ => Observes M names identify arena tables))
    (count : Usize) (exactCount : count.val = upper.rows.length) {σ : Assignment}
    (requested : DemandSemantics.Holds (demandOf identify upper).key σ) (branch : OpenCalls.Possible M graph σ) :
    0 < count.val := by
  by_contra notPositive
  have empty : upper.rows = [] := List.length_eq_zero_iff.mp (by omega)
  exact complete_empty_upper_refutes reads upperAt stored owns complete empty requested branch

/-- The retained producer of an accepted layer has the original query's
meaning on the watched key. Both producer readouts select their exact
registered tables, even when other restricted instances exist. -/
theorem retained_buffer_exact
    (source : alloc.vec.Vec GraphOpenCalls.Instruction) (root : Usize)
    (roots : GraphSpanDriver.Roots) (term : Usize → Pat) (raw : Nat → Graph)
    (P : Program) (q : Rel) (compiled : (GraphProgramDriver.decodePlan source root roots term P.sorts).SourceAt P q)
    (order : GraphLowering.Postorder source.val) (sourceAt : GraphOpenCalls.SourceTape term raw source.val)
    (depth : Nat) {nodes : List GraphOpenCalls.Instruction} {live : DecodedPlan}
    (reads : GraphLowering.DecodesTape live term nodes)
    {upperArena retainedArena : Slice Node} {names : Nat → Sym} {identify : Usize → GTerm}
    {upperTables retainedTables : List TableRead} {upper retained : TableRead} {upperId retainedId : Nat}
    (upperAt : GraphOpenCalls.At term P.sorts.interp nodes upper.demand.instruction
      (OpenCalls.Possible P.sorts.interp (GraphCompletionLayers.describedLayers source.val order term raw depth root.val)))
    (retainedAt : GraphOpenCalls.At term P.sorts.interp nodes retained.demand.instruction
      ((GraphCompletionLayers.describedLayers source.val order term raw depth root.val).holds P.sorts.interp ⊥))
    (upperStored : upperTables[upperId]? = some upper)
    (retainedStored : retainedTables[retainedId]? = some retained)
    (upperOwns : RuntimeSnapshot.Owns identify upperTables upperId (demandOf identify upper))
    (retainedOwns : RuntimeSnapshot.Owns identify retainedTables retainedId (demandOf identify retained))
    (sameKey : (demandOf identify upper).key = (demandOf identify retained).key)
    (upperComplete : Saved (plan := live) (M := P.sorts.interp) (demandOf identify upper)
      (fun _ => Observes P.sorts.interp names identify upperArena upperTables)) (empty : upper.rows = [])
    (retainedSound : SnapshotSupported (plan := live) (M := P.sorts.interp)
      (Observes P.sorts.interp names identify retainedArena retainedTables))
    (retainedComplete : Saved (plan := live) (M := P.sorts.interp) (demandOf identify retained)
      (fun _ => Observes P.sorts.interp names identify retainedArena retainedTables))
    (σ : Assignment) (requested : DemandSemantics.Holds (demandOf identify retained).key σ) :
    ObservesRows (meaning P.sorts.interp retainedArena names) retained.rows σ ↔
      (compileGraph q).holds P.sorts.interp (P.meaningAt P.sorts.interp) σ := by
  have refuted := fun values (key : DemandSemantics.Holds (demandOf identify retained).key values) =>
    complete_empty_upper_refutes (M := P.sorts.interp) reads upperAt upperStored upperOwns
      upperComplete empty (sameKey.symm ▸ key)
  have exactLayer := GraphCompletionLayers.compiled_layer_refutation source root roots term raw P q compiled
    order sourceAt P.sorts.interp depth (demandOf identify retained).key refuted σ requested
  have observed := RuntimeSnapshot.observe_selected (M := P.sorts.interp) (arena := retainedArena) (names := names)
    retainedStored retainedOwns σ
  constructor
  · intro found
    obtain ⟨stage, _, derived⟩ := retainedSound (demandOf identify retained) σ (observed.mp found)
    exact exactLayer.mp ((retainedAt live reads stage σ).mp derived)
  · intro held
    obtain ⟨_, complete⟩ := retainedComplete
    exact observed.mpr (complete 0 σ ⟨requested, (retainedAt live reads 0 σ).mpr (exactLayer.mpr held)⟩)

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
  RuntimePublication.publication_retained_at_drain (by omega) (queued stored copied) fifo (fun time path phase _ => service time path phase) grows drained

/-- Submitting the whole captured prefix and settling its publications
supplies the exact retained root observation used by the status check. -/
theorem copied_layer_saved {State Work : Type} {view : RuntimeRootCompletion.Effects State}
    {state running : Nat → State} {phase : State → rwlog_agenda.completion.RootPhase}
    {offered : Nat → Option Work} {copy : Work} {start drained : Nat} {root source limit : Usize}
    {plan : DecodedPlan} {P : Program} {query : Rel}
    (compiled : plan.SourceAt P query) (observed : Demand → Assignment → Prop)
    (arena : Slice Node) (names : Nat → Sym) (retained : List NativeAnswer)
    (captured : retained.length = limit.val)
    (exactSource : ∀ σ, (compileGraph query).holds P.sorts.interp (P.meaningAt P.sorts.interp) σ →
      RuntimePublication.ObservesRows (meaning P.sorts.interp arena names) retained σ)
    (submitted : RuntimeLayerService.PrefixServiced view state running phase offered copy
      root source 0#usize limit start drained)
    (settled : ∀ tick index row, start ≤ tick → tick < drained → offered tick = some copy →
      phase (state tick) = .Copy source index limit → retained[index.val]? = some row →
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
  obtain ⟨tick, since, beforeDrain, served, atCopy, _⟩ :=
    submitted index (by scalar_tac) (by simpa only [located, ← captured] using bound)
  exact settled tick index row since beforeDrain served atCopy (located.symm ▸ read) σ valid

/-- From the first copy ticket, the retained layer's exact rows are
submitted, published, and observed at the root's native seal. -/
theorem copied_root_seals_exact {State Job Reduce Key Effect Error Rank Queue : Type}
    [Preorder Rank] [WellFoundedLT Rank]
    {view : RuntimeRootCompletion.Effects State}
    {service : RuntimeProducer.ServiceView State (PublishWork Job Reduce Key) Effect Error}
    {construct : rwlog_agenda.delivery.DeliveryWork (PublishWork Job Reduce Key)}
    {fifo : rwlog_agenda.queue.Fifo Queue (rwlog_agenda.queue.Ticketed (PublishWork Job Reduce Key))}
    {state running : Nat → State} {phase : State → rwlog_agenda.completion.RootPhase}
    {agenda : State → List (rwlog_agenda.queue.Ticketed (PublishWork Job Reduce Key))}
    {offered : Nat → Option (rwlog_agenda.queue.Ticketed (PublishWork Job Reduce Key))}
    {rank : PublishWork Job Reduce Key → Rank} {first start : Nat} {root source limit : Usize}
    (copyRun : RuntimeLayerService.CopyRun view state running phase root
      (fun tick => (agenda (state tick)).map (·.work)) (fun tick => (offered tick).map (·.work)) (.CopyCompletion root))
    (run : RuntimeRootDrain.DrainService view service state running phase root
      (fun tick => agenda (state tick)) offered rank start)
    (closing : RuntimeRootDrain.DrainClosure view service phase root)
    (owner : ∀ work, service.owner work = RuntimeProducer.workOwner work)
    (copying : phase (state start) = .Copy source 0#usize limit)
    (queued : rwlog_agenda.producer.Work.CopyCompletion root ∈ (agenda (state start)).map (·.work))
    {plan : DecodedPlan} {P : Program} {query : Rel} (compiled : plan.SourceAt P query)
    (observed : Observed) (sound : Supported plan plan.sorts.interp observed)
    (grows : ∀ tick σ, observed tick ⟨plan.root, []⟩ σ → observed (tick + 1) ⟨plan.root, []⟩ σ)
    {tables : State → List TableRead} {writePhase : State → rwlog_agenda.completion.RootPhase → State → Prop}
    (retainedRun : RuntimeSnapshot.RetainedRun service construct fifo state tables view.closed)
    (copyReadout : CopyReadout (Queue := Queue) view tables agenda)
    (copyQueue : CopyQueueFrames view service agenda writePhase)
    (copyHandler : CopyHandlerAt view service phase writePhase)
    (offerTables : ∀ tick, tables (running tick) = tables (state tick))
    (offerPhase : ∀ tick, phase (running tick) = phase (state tick))
    (arena : Slice Node) (names : Nat → Sym) (retained : TableRead)
    (retainedSince : first ≤ start) (retainedClosed : view.closed (state first) source = true)
    (retainedAt : (tables (state first))[source.val]? = some retained)
    (captured : retained.rows.length = limit.val)
    (exactSource : ∀ σ, (compileGraph query).holds P.sorts.interp (P.meaningAt P.sorts.interp) σ →
      ObservesRows (meaning P.sorts.interp arena names) retained.rows σ)
    (publicationService : ∀ copied (index : Usize) row, start ≤ copied → retained.rows[index.val]? = some row →
      ∀ tick path stage, copied < tick →
        let work := publication_work (Job := Job) (Reduce := Reduce) (Key := Key) root (copyReadout.issued (running copied)) row
        (offered tick).map (·.work) = some (work path stage) →
        RuntimePublication.PublicationServiceAt ⟨row.width, row.columns.val, row.constraints.val⟩
          work (fun time => (agenda (state time)).map (·.work))
          {σ | meaning P.sorts.interp arena names row σ} (fun time => {σ | observed time ⟨plan.root, []⟩ σ})
          tick path stage) :
    ∃ final, start < final ∧ view.closed (state final) root = true ∧ rootReport plan observed final = P.pairs query := by
  have ownedCopy : service.owner (.CopyCompletion root) = some root := (owner _).trans rfl
  obtain ⟨drained, tick, _, _, started, finished, _, _, _, _, _, _, _, _, sealed, idle, beforeSeal, submitted⟩ :=
    RuntimeRootDrain.copy_drains_to_seal copyRun run closing ownedCopy copying queued
  let final := tick + 1
  have noOwned : ∀ job ∈ agenda (state final), service.owner job.work ≠ some root := by
    apply (RuntimeProducer.zero_owed service.owner root (agenda (state final))).mp
    rw [← run.accounted final (by omega), idle]
    rfl
  have complete := copied_layer_saved compiled (observed final) arena names retained.rows captured exactSource submitted (by
    intro when index row since beforeDrain served atCopy stored σ valid
    obtain ⟨job, offeredAt, actual⟩ := Option.map_eq_some_iff.mp served
    obtain ⟨invalid, event, serviced⟩ := run.dispatched when job since offeredAt
    rw [actual] at serviced
    have inside := (List.getElem?_eq_some_iff.mp stored).1
    rw [captured] at inside
    obtain ⟨_, _, _, initial, owned⟩ := copyReadout.queued_when_serviced retainedRun copyQueue copyHandler
      (retainedSince.trans since) retainedClosed retainedAt stored (offerTables when) ownedCopy serviced
      ((offerPhase when).trans atCopy) inside
    have covered := RuntimePublication.publication_retained_at_drain (final := final)
      (by omega) initial (fun atTime prior => run.work_fifo atTime (beforeSeal atTime prior))
      (fun atTime path stage later _ => publicationService when index row since stored atTime path stage (by omega))
      (fun atTime _ _ holds => grows atTime _ holds) (by
        intro path stage pendingAt
        obtain ⟨job, present, work⟩ := List.mem_map.mp pendingAt
        exact noOwned job present ((owner job.work).trans (work.symm ▸ owned path stage)))
    exact covered valid)
  refine ⟨final, by omega, sealed, ?_⟩
  exact RuntimeCompletion.saved_report_exact compiled (observed final) (fun _ => sound final) complete

open RuntimeLayerFinite (RegistrationReadout)
open RuntimeLayerService (InstalledWatch)

/-- An accepted native layer supplies the exact retained buffer which
its copy tickets publish. The two reads use the recorded table IDs from
the same layer, at the upper test and retained copy handoffs. -/
theorem accepted_copy_seals_exact {State Job Reduce Key Registration Effect Error Rank Queue : Type}
    [Preorder Rank] [WellFoundedLT Rank]
    {view : RuntimeRootCompletion.Effects State} {readout : RegistrationReadout State Registration}
    {service : RuntimeProducer.ServiceView State (PublishWork Job Reduce Key) Effect Error}
    {construct : rwlog_agenda.delivery.DeliveryWork (PublishWork Job Reduce Key)}
    {fifo : rwlog_agenda.queue.Fifo Queue (rwlog_agenda.queue.Ticketed (PublishWork Job Reduce Key))}
    {state running controllerIn controllerOut : Nat → State} {phase : State → rwlog_agenda.completion.RootPhase}
    {tape : State → List GraphOpenCalls.Instruction}
    {agenda : State → List (rwlog_agenda.queue.Ticketed (PublishWork Job Reduce Key))}
    {offered : Nat → Option (rwlog_agenda.queue.Ticketed (PublishWork Job Reduce Key))}
    {rank : PublishWork Job Reduce Key → Rank} {start finalDepth : Nat} {root rootInstruction : Usize}
    {writePhase : State → rwlog_agenda.completion.RootPhase → State → Prop}
    (source : alloc.vec.Vec GraphOpenCalls.Instruction) (roots : GraphSpanDriver.Roots)
    (term : Usize → Pat) (raw : Nat → Graph) (P : Program) (q : Rel)
    (compiled : (GraphProgramDriver.decodePlan source rootInstruction roots term P.sorts).SourceAt P q)
    (order : GraphLowering.Postorder source.val) (sourceAt : GraphOpenCalls.SourceTape term raw source.val)
    (accepted : RuntimeLayerService.CopyStartsBy view readout state controllerIn controllerOut phase tape
      root rootInstruction source.val order term raw (fun tick => (agenda (state tick)).map (·.work)) (.CopyCompletion root) start finalDepth)
    (live : DecodedPlan) (liveSource : live.SourceAt P q)
    (reads : ∀ tick producer limit, phase (state tick) = .Copy producer 0#usize limit →
      GraphLowering.DecodesTape live term (tape (state tick)))
    (arena : State → Slice Node) (tables : State → List TableRead) (names : Nat → Sym) (identify : Usize → GTerm)
    (rootUnkeyed : ∀ before instruction id after demand, view.watch before root instruction id after →
      readout.demand before root = some demand → demand.key = rwlog_graph.demand.GroundKey.EMPTY)
    (readSealed : ∀ registered tick before dispatched instruction id demand, registered ≤ tick →
      InstalledWatch readout before dispatched (state registered) root instruction id →
      readout.demand (state registered) id = some demand → view.closed (controllerIn tick) id = true →
      ∃ table, (tables (controllerIn tick))[id.val]? = some table ∧ table.demand = demand ∧
        (view.count (controllerIn tick) id).val = table.rows.length ∧
        RuntimeSnapshot.Owns identify (tables (controllerIn tick)) id.val (demandOf identify table))
    (sealedRun : RuntimeSnapshot.SealedRun (plan := live) (M := P.sorts.interp)
      service construct fifo state names identify arena tables view.closed)
    (controllerEntries : ∀ tick, RuntimeControllerFrame.Entry service arena tables view.closed root
      (state tick) (controllerIn tick) (state (tick + 1)))
    (soundRead : ∀ tick id, view.closed (controllerIn tick) id = true →
      SnapshotSupported (plan := live) (M := P.sorts.interp)
        (Observes P.sorts.interp names identify (arena (controllerIn tick)) (tables (controllerIn tick))))
    (copyRun : RuntimeLayerService.CopyRun view state running phase root
      (fun tick => (agenda (state tick)).map (·.work)) (fun tick => (offered tick).map (·.work)) (.CopyCompletion root))
    (drain : ∀ first producer limit, phase (state first) = .Copy producer 0#usize limit →
      rwlog_agenda.producer.Work.CopyCompletion root ∈ (agenda (state first)).map (·.work) →
      RuntimeRootDrain.DrainService view service state running phase root
        (fun tick => agenda (state tick)) offered rank first)
    (closing : RuntimeRootDrain.DrainClosure view service phase root)
    (owner : ∀ work, service.owner work = RuntimeProducer.workOwner work)
    (copyReadout : CopyReadout (Queue := Queue) view tables agenda)
    (copyQueue : CopyQueueFrames view service agenda writePhase)
    (copyHandler : CopyHandlerAt view service phase writePhase)
    (publicationReadout : RuntimePublication.PublicationReadout service agenda construct fifo)
    (rootRows : ∀ tick, ∃ table, (tables (state tick))[root.val]? = some table ∧
      demandOf identify table = ⟨live.root, []⟩ ∧ table.rows = (publicationReadout.rows (state tick) root).val)
    (sound : Supported live live.sorts.interp
      (fun tick => Observes P.sorts.interp names identify (arena (state tick)) (tables (state tick))))
    (offerTables : ∀ tick, tables (running tick) = tables (state tick))
    (offerPhase : ∀ tick, phase (running tick) = phase (state tick))
    (grows : ∀ tick σ, Observes P.sorts.interp names identify (arena (state tick)) (tables (state tick))
        ⟨live.root, []⟩ σ →
      Observes P.sorts.interp names identify (arena (state (tick + 1))) (tables (state (tick + 1))) ⟨live.root, []⟩ σ) :
    ∃ final, start < final ∧ view.closed (state final) root = true ∧
      rootReport live (fun tick => Observes P.sorts.interp names identify (arena (state tick)) (tables (state tick)))
        final = P.pairs q := by
  obtain ⟨depth, _, built, tested, copied, extended, dispatched, probe, partition, upper, producer, limit,
    began, builtBefore, testedBefore, _, upperWatch, upperRegistered, _, upperClosed, zeroUpper, _, retainedWatch,
    retainedRegistered, retainedAddress, upperAddress, _, _, split, _, retainedClosed, retainedCount,
    copying, _, queued⟩ := accepted
  have upperFrame := upperRegistered
  have retainedFrame := retainedRegistered
  obtain ⟨_, upperDemand, upperRoot, upperId, upperRootAt, upperInstruction, upperGround, _, upperRead⟩ :=
    upperFrame
  obtain ⟨_, retainedDemand, retainedRoot, retainedId, retainedRootAt, retainedInstruction, retainedGround, _,
    retainedRead⟩ := retainedFrame
  have exactUpper := upperId ▸ upperRead.1
  have exactRetained := retainedId ▸ retainedRead.1
  obtain ⟨upperBuffer, upperStored, upperKeyed, upperCount, upperOwns⟩ :=
    readSealed (built + 1) tested extended dispatched probe.with_call upper upperDemand (by omega)
      upperRegistered exactUpper upperClosed
  obtain ⟨retainedBuffer, retainedStored, retainedKeyed, count, retainedOwns⟩ :=
    readSealed (tested + 1) copied (controllerIn tested) (controllerOut tested) probe.without_calls producer
      retainedDemand (by omega) retainedRegistered exactRetained retainedClosed
  have controllerFrame := RuntimeControllerFrame.controller_frame sealedRun.retained controllerEntries
  obtain ⟨upperWasClosed, upperAtBoundary, upperArena⟩ := controllerFrame tested upper upperBuffer upperClosed upperStored
  obtain ⟨retainedWasClosed, retainedAtBoundary, retainedArena⟩ :=
    controllerFrame copied producer retainedBuffer retainedClosed retainedStored
  have upperComplete := sealedRun.saved_at_read upperWasClosed upperAtBoundary upperStored upperArena
  have retainedComplete := sealedRun.saved_at_read retainedWasClosed retainedAtBoundary retainedStored retainedArena
  have upperKey : upperBuffer.demand.key = rwlog_graph.demand.GroundKey.EMPTY :=
    (congrArg (·.key) upperKeyed).trans (upperGround.trans (rootUnkeyed _ _ _ _ _ upperWatch upperRootAt))
  have retainedKey : retainedBuffer.demand.key = rwlog_graph.demand.GroundKey.EMPTY :=
    (congrArg (·.key) retainedKeyed).trans (retainedGround.trans (rootUnkeyed _ _ _ _ _ retainedWatch retainedRootAt))
  have upperAt := (split P.sorts.interp).withCall
  rw [← upperAddress, ← upperInstruction, ← upperKeyed] at upperAt
  have retainedAt := (split P.sorts.interp).withoutCalls
  rw [← retainedAddress, ← retainedInstruction, ← retainedKeyed] at retainedAt
  have empty : upperBuffer.rows = [] := by
    rw [zeroUpper] at upperCount
    exact List.length_eq_zero_iff.mp (by simpa using upperCount.symm)
  have captured : retainedBuffer.rows.length = limit.val :=
    count.symm.trans (congrArg UScalar.val retainedCount)
  have exactSource σ (holds : (compileGraph q).holds P.sorts.interp (P.meaningAt P.sorts.interp) σ) :
      ObservesRows (meaning P.sorts.interp (arena (state copied)) names) retainedBuffer.rows σ := by
    have together : (demandOf identify upperBuffer).key = (demandOf identify retainedBuffer).key := by
      simp [demandOf, upperKey, retainedKey]
    have requested : DemandSemantics.Holds (demandOf identify retainedBuffer).key σ := by
      simp [demandOf, retainedKey, DemandSemantics.Holds, RuntimeDemand.decodeBindings,
        RuntimeDemand.cells, rwlog_graph.demand.GroundKey.EMPTY]
    obtain ⟨row, stored, valid⟩ := (retained_buffer_exact source rootInstruction roots term raw P q compiled order sourceAt depth
      (reads _ _ _ copying) upperAt retainedAt upperStored retainedStored upperOwns retainedOwns together
      upperComplete empty (soundRead _ _ retainedClosed) retainedComplete σ requested).mpr holds
    have saved := sealedRun.captured copied producer retainedBuffer retainedAtBoundary retainedWasClosed row stored
    exact ⟨row, stored, (RuntimeSnapshot.meaning_stable retainedArena saved σ).mpr valid⟩
  have arenaPrefix (later : Nat) (since : copied ≤ later) :
      RwLogAnswers.PrefixAt (arena (state copied)) (arena (state later)) := by
    induction since with
    | refl => exact RwLogAnswers.PrefixAt.refl _
    | step _ prior => exact prior.trans (sealedRun.arenaAppends _)
  let layerDrain := drain _ _ _ copying queued
  obtain ⟨final, afterCopy, sealed, report⟩ := copied_root_seals_exact copyRun layerDrain
    closing owner copying queued liveSource _ sound grows sealedRun.retained copyReadout copyQueue copyHandler
    offerTables offerPhase (arena (state copied)) names retainedBuffer (by omega) retainedWasClosed
    retainedAtBoundary captured exactSource (by
      intro submitted index row since stored tick path stage later work served
      obtain ⟨job, offeredAt, same⟩ := Option.map_eq_some_iff.mp served
      obtain ⟨invalid, event, serviced⟩ := layerDrain.dispatched tick job (by omega) offeredAt
      rw [same] at serviced
      let held : rwlog_agenda.publication.RowPublication NativeAnswer :=
        ⟨copyReadout.issued (running submitted), row, path, stage⟩
      have owns : service.owner (.Publish root held) = some root := (owner _).trans rfl
      have saved := sealedRun.captured copied producer retainedBuffer retainedAtBoundary retainedWasClosed
        row (List.mem_of_getElem? stored)
      let latest := arena (state (tick + 1))
      have valid : meaning P.sorts.interp (arena (state copied)) names row ⊆ meaning P.sorts.interp latest names row :=
        fun {_} accepted => (RuntimeSnapshot.meaning_stable (arenaPrefix _ (by omega)) saved _).mp accepted
      obtain ⟨table, selected, rootDemand, storedRows⟩ := rootRows (tick + 1)
      exact publicationReadout.serviced (held := held) owns serviced (meaning P.sorts.interp latest names) _ _ valid
        (fun _ _ => RuntimePublication.native_key_denotation P.sorts.interp (fun width => decode latest names width.val))
        (fun σ seen => ⟨root.val, table, selected, rootDemand, storedRows.symm ▸ seen⟩))
  exact ⟨final, by omega, sealed, report⟩

end RwLogVerified.RuntimeLayerSupport
