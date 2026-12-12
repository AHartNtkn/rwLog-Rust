import RwLogVerified.RuntimeSnapshot
import RwLogVerified.RuntimeLayerSupport
import RwLogVerified.RuntimeOrdinarySeal
import RwLogVerified.RuntimeSealedBuffers
import RwLogVerified.GraphReferenceClosure
import RwLogVerified.RuntimeComponentSettlement
import RwLogVerified.RuntimeSealDispatch
import RwLogVerified.RuntimeBirthDispatch
import RwLogVerified.RuntimePrimitiveSettlement

/-! The public report uses the root table selected by the live query
and follows its native scheduler trace. -/

namespace RwLogVerified.RuntimeSnapshot

open Aeneas Aeneas.Std RwLog RwLog.Optimized RwLog.Runtime ScopedEngineCorrect
open RuntimePublication (ObservesRows)
open RuntimeProducer (ServiceView)
open RuntimePrimitiveSettlement (SlotsAt)
open RuntimeRowArena (Captured meaning)
open RwLogAnswers.JoinAssembly (NativeAnswer)
open Runtime.Term (Node)
open RuntimeDemand (decodeBindings)

section Completion

variable {S Job ReductionState Key Effect Error Status : Type}
variable {service : rwlog_agenda.advance.Service S Status}
  {pump : rwlog_agenda.queue.Pump S
    (RuntimeConsume.Work Job NativeAnswer (rwlog_agenda.reduction.ReductionJob ReductionState) Key) Effect Error} {physical : ServiceView S
    (RuntimeConsume.Work Job NativeAnswer (rwlog_agenda.reduction.ReductionJob ReductionState) Key) Effect Error}
  {pending : S → List (rwlog_agenda.queue.Ticketed
    (RuntimeConsume.Work Job NativeAnswer (rwlog_agenda.reduction.ReductionJob ReductionState) Key))}
  {first allocated : S → U64} {rows : S → List NativeAnswer}
  {wellFormed failed closed : S → Prop} {invalid : Error}
  (readout : RuntimeAdvance.PumpReadout pump physical pending first allocated rows wellFormed failed closed invalid)
  (queryReadout : RuntimeQuery.Readout service readout.rootDispatch wellFormed failed closed)

/-- The seal site belongs to the successful credit that changed the
selected bit. Readouts can use both its local and report snapshots. -/
structure SealCredit (before after : S) (slot : Usize)
    (site : RuntimeSealDispatch.Site S) : Prop where
  step : RuntimeAdvance.NativeStep pump physical invalid
    (fun state => failed state ∨ closed state) pending rows before after
  openBefore : RuntimeSealReadout.bit readout.rootDispatch before slot = false
  closedAfter : RuntimeSealReadout.bit readout.rootDispatch after slot = true
  serviceAt : ∃ work running event,
    pump.offer before = .ok (.Ready work, running) ∧
    RuntimeProducer.ServiceStep physical running work invalid (.Ok event) after ∧
    RuntimeSealDispatch.Located readout before after slot site

/-- The native seal paths expose local operator and source history
evidence. Previously closed input coverage is carried by the trace. -/
structure TableSettlement (P : Program) (query : Rel) (plan : S → DecodedPlan)
    (arena : S → Slice Node) (names : Nat → Sym) (identify : Usize → GTerm) : Prop where
  writes : RuntimeSealTrace.PumpWrites readout
  componentWrites : RuntimeComponentSealTrace.Physical readout
  componentTables : RuntimeComponentPrefix.RegistryWrites readout
  leafWrites : RuntimeSealedBuffers.LeafWrites readout
  observerTables : RuntimeSealPrefix.ObserverTables readout
  nestedWrites : RuntimeNestedSeal.Writes readout
  nativeInputs : Nonempty (RuntimeOrdinarySeal.NativeInputs readout)
  latchBits : ∀ before error effect after, pump.fail before error = .ok (effect, after) →
    RuntimeSealReadout.bit readout.rootDispatch after = RuntimeSealReadout.bit readout.rootDispatch before
  address : ∀ state, wellFormed state → ∀ (slot : Usize) entry,
    (registryTables readout.rootDispatch state)[slot.val]? = some entry →
    (demandOf identify entry).pc < (plan state).nodes.size
  keys : ∀ state, wellFormed state → ∃ valid : Usize → Prop,
    (∀ (place : Nat) (entry : TableRead), (registryTables readout.rootDispatch state)[place]? = some entry →
      RuntimeDemand.Normal entry.demand.key ∧ RuntimeMetadata.Grounds valid entry.demand.key) ∧
    ∀ a b, valid a → valid b → identify a = identify b → a = b
  closedIdle : ∀ state slot, wellFormed state → RuntimeSealReadout.bit readout.rootDispatch state slot = true →
    RuntimeConsume.rowWork physical state slot = 0
  copyClosed : ∀ state slot entry, (registryTables readout.rootDispatch state)[slot.val]? = some entry →
    readout.rootDispatch.view.closed state slot = RuntimeSealReadout.bit readout.rootDispatch state slot
  ordinary : ∀ start before opened settled final slot entry join left right,
    wellFormed final → (registryTables readout.rootDispatch final)[slot.val]? = some entry →
    (∃ ticket, RuntimeActivationHistory.Serviced readout final slot entry.demand ticket) →
    SealCredit readout start final slot (.checked (.ordinary before opened settled)) →
    RuntimeSealTrace.OrdinaryAt readout before opened settled slot →
    physical.closure.inputs opened slot = .Ok (join, left, right) →
    RuntimeOrdinarySeal.OperatorsAt (plan final) P.sorts.interp
      (Observes P.sorts.interp names identify (arena final) (registryTables readout.rootDispatch final))
      (slotDemand identify (registryTables readout.rootDispatch final)) slot (demandOf identify entry)
      (RuntimeOrdinarySeal.inputLayout (readout.activation.inputs opened slot))
      (physical.closure.pending opened slot).val left right
  copy : ∀ start before observed final slot reply,
    wellFormed final →
    SealCredit readout start final slot (.checked (.drain before observed)) →
    RuntimeSealReadout.DrainAt readout.rootDispatch before slot reply observed →
    readout.rootDispatch.root final = some slot ∧
    ∃ receipt : RuntimeLayerSupport.CopySealReceipt
      (service := physical) (construct := readout.deliveryWork) (fifo := readout.consume.storage.fifo)
      (pump := pump) (agenda := pending)
      readout.rootDispatch.view final slot (plan final) P query names identify arena (registryTables readout.rootDispatch),
      receipt.state (receipt.final - 1) = start
  component : ∀ start probing stamped released sealed final slot probe next result,
    wellFormed final →
    SealCredit readout start final slot (.direct probing stamped released sealed) →
    rwlog_agenda.completion.service_component readout.component.graph probing probe =
      .ok (.Ok (.Sealed slot), stamped, next) →
    readout.component.requestView.released stamped slot released →
    physical.closure.sealTable released slot result sealed →
    RuntimeSealReadout.NativeSealAt readout.rootDispatch released slot sealed →
    Nonempty (RuntimeComponentSettlement.AtReleasedSeal readout.rootDispatch readout.component.graph stamped released final
      next slot (plan final) P.sorts.interp identify
      (Observes P.sorts.interp names identify (arena final) (registryTables readout.rootDispatch final)))

theorem TableSettlement.saved {P : Program} {query : Rel} {plan : S → DecodedPlan}
    {arena : S → Slice Node} {names : Nat → Sym} {identify : Usize → GTerm}
    (settlement : TableSettlement readout P query plan arena names identify)
    (publicationWrites : PublicationWrites readout)
    {before after : S}
    (initial : RuntimeAdvance.BoundaryAt physical pending first allocated wellFormed failed before)
    (final : RuntimeAdvance.BoundaryAt physical pending first allocated wellFormed failed after)
    (step : RuntimeAdvance.NativeStep pump physical invalid (fun state => failed state ∨ closed state) pending rows before after)
    (noFault : ¬ failed after) (compiled : (plan after).SourceAt P query)
    (rootAddress : (queryReadout.instruction after).val = (plan after).root)
    (grows : RwLogAnswers.PrefixAt (arena before) (arena after))
    (captured : ∀ (slot : Usize) (entry : TableRead), (registryTables readout.rootDispatch before)[slot.val]? = some entry →
      ∀ row ∈ entry.rows, Captured (arena before) names row)
    (unique : ∀ (slot : Usize) entry, (registryTables readout.rootDispatch after)[slot.val]? = some entry →
      Owns identify (registryTables readout.rootDispatch after) slot.val (demandOf identify entry))
    (prior : SavedSlots (plan after) P.sorts.interp names identify (arena before) (registryTables readout.rootDispatch before)
      (RuntimeSealReadout.bit readout.rootDispatch before))
    (sound : Supported (plan after) P.sorts.interp
      (fun _ => Observes P.sorts.interp names identify (arena after) (registryTables readout.rootDispatch after)))
    (activations : RuntimeActivationHistory.At readout after)
    (independent : SlotsAt (readout := readout) (arena := arena) (names := names) (identify := identify)
      plan P.sorts.interp after)
    {slot : Usize} {entry : TableRead} (stored : (registryTables readout.rootDispatch after)[slot.val]? = some entry)
    (openBit : RuntimeSealReadout.bit readout.rootDispatch before slot = false)
    (closedBit : RuntimeSealReadout.bit readout.rootDispatch after slot = true) :
    Saved (plan := plan after) (M := P.sorts.interp) (demandOf identify entry)
      (fun _ => Observes P.sorts.interp names identify (arena after) (registryTables readout.rootDispatch after)) := by
  let tables := registryTables readout.rootDispatch
  let observed := Observes P.sorts.interp names identify (arena after) (tables after)
  have kept (inputSlot : Usize) (sealed : RuntimeSealReadout.bit readout.rootDispatch before inputSlot = true) :
      (tables after)[inputSlot.val]? = (tables before)[inputSlot.val]? :=
    (RuntimeSealedBuffers.step readout publicationWrites settlement.writes settlement.componentWrites
      settlement.leafWrites settlement.latchBits initial step inputSlot sealed).2
  have carried {reader : S} (frame : RuntimeSealPrefix.Prefix readout before reader)
      (slot : Usize) (entry : TableRead) (read : (tables reader)[slot.val]? = some entry)
      (sealed : RuntimeSealReadout.bit readout.rootDispatch reader slot = true) :
      Saved (plan := plan after) (M := P.sorts.interp) (demandOf identify entry) (fun _ => observed) := by
    obtain ⟨old, priorSeal⟩ := frame.reads readout slot read sealed
    have finalRead := (kept slot priorSeal).trans old
    exact ⟨0, fun depth σ allowed => ⟨slot.val, entry, finalRead, rfl,
      prior.carry old priorSeal grows (captured slot entry old) allowed⟩⟩
  have storedNative : ((readout.rootDispatch.subscription.tables after).val[slot.val]?).map
      (fun table => (⟨readout.rootDispatch.subscription.demandOf table,
        readout.rootDispatch.subscription.rowsOf table⟩ : TableRead)) = some entry := by
    simpa only [registryTables, List.getElem?_map] using stored
  obtain ⟨nativeEntry, nativeRead, entryIs⟩ := Option.map_eq_some_iff.mp storedNative
  obtain ⟨head, running, event, _, offered, ready, ran, _⟩ := readout.successful initial step noFault
  obtain ⟨site, location⟩ :=
    RuntimeSealDispatch.of_service readout publicationWrites settlement.writes settlement.leafWrites
      settlement.observerTables settlement.nestedWrites settlement.componentWrites settlement.componentTables
      ready offered ran openBit closedBit
  have credit : SealCredit readout before after slot site :=
    ⟨step, openBit, closedBit, head.work, running, event, offered, ran, location⟩
  cases location with
  | checked earlier located _ =>
    cases located with
    | drain _ drain =>
      obtain ⟨selected, receipt, boundary⟩ := settlement.copy before _ _ after slot _ final.1 credit drain
      obtain ⟨rootEntry, rootRead, unrestricted⟩ := (queryReadout.registered after final.1).selected selected
      have same := Option.some.inj (nativeRead.symm.trans rootRead)
      have target : demandOf identify entry = ⟨(plan after).root, []⟩ := by
        rw [← entryIs, same]
        simp [demandOf, unrestricted, rootAddress, decodeBindings, RuntimeDemand.cells, rwlog_graph.demand.GroundKey.EMPTY]
      have debt := ((final.2.resolve_left noFault).2 slot).symm.trans (settlement.closedIdle after slot final.1 closedBit)
      have copyPrior : SavedSlots (plan after) P.sorts.interp names identify (arena before) (tables before)
          (readout.rootDispatch.view.closed before) := by
        intro slot entry read sealed depth σ admitted
        exact prior slot entry read ((settlement.copyClosed before slot entry read).symm ▸ sealed) depth σ admitted
      exact target.symm ▸ receipt.saved compiled debt boundary copyPrior
    | @ordinary opened settled ordinary reader =>
      have frame := earlier.trans readout reader
      obtain ⟨native⟩ := settlement.nativeInputs
      obtain ⟨join, left, right, called, readyToSeal⟩ := ordinary.ready
      have idle := ((final.2.resolve_left noFault).2 slot).symm.trans
        (settlement.closedIdle after slot final.1 closedBit)
      have raw : RuntimeForwardRegistry.demand readout.rootDispatch after slot = some entry.demand := by
        simp [RuntimeForwardRegistry.demand, nativeRead, ← entryIs]
      have activated := activations.serviced_of_idle readout raw idle
      have operators := settlement.ordinary before _ opened _ after slot entry join left right
        final.1 stored activated credit ordinary called
      have registered := native.registered readout called
      have fields : RuntimeOrdinarySeal.FrontierReads (native.read opened)
          (slotDemand identify (tables after)) (RuntimeSealReadout.bit readout.rootDispatch opened) observed := by
        refine ⟨fun _ _ read => (native.stored opened _ _ read).choose_spec.2.1, ?_⟩
        intro input frontier demand read named sealed empty
        obtain ⟨current, currentAt, bitAt, rowsAt⟩ := native.stored opened input frontier read
        obtain ⟨priorAt, priorBit⟩ := frame.reads readout input.source currentAt (bitAt.symm.trans sealed)
        have finalAt := (kept input.source priorBit).trans priorAt
        have demandAt : demandOf identify current = demand := by
          change ((tables after)[input.source.val]?).map (demandOf identify) = some demand at named
          rw [finalAt] at named
          exact Option.some.inj named
        have vacant := List.length_eq_zero_iff.mp (rowsAt.symm.trans empty)
        subst demand
        ext σ
        change Observes P.sorts.interp names identify (arena after) (tables after) (demandOf identify current) σ ↔
          σ ∈ (∅ : Set Assignment)
        rw [← observe_selected finalAt (unique input.source current finalAt) σ]
        simp [ObservesRows, vacant]
      have primitive : ∀ (snapshot : RuntimeComponent.TableSnapshot) (demand : Usize → Demand),
          demand slot = demandOf identify entry → ∀ op, (plan after).nodes[(demand slot).pc]? = some op →
          (op = .unit ∨ op = .empty) →
          RuntimeComponentSettlement.OperatorAt (plan after) P.sorts.interp snapshot demand observed slot op := by
        intro snapshot demand named op code kind
        have instruction : (plan after).nodes[entry.demand.instruction.val]? = some .unit ∨
            (plan after).nodes[entry.demand.instruction.val]? = some .empty := by
          rw [named] at code
          rcases kind with rfl | rfl
          · exact .inl code
          · exact .inr code
        rw [funext readout.owns] at idle
        exact (independent slot entry stored instruction).operator_at_idle idle stored
          (publicationWrites.readRows after slot entry stored) rfl named kind
      apply (operators.production fields registered primitive).saved_at_ready readyToSeal _ sound
      intro inputSlot demand closedInput named
      obtain ⟨input, read⟩ := RuntimeSealedBuffers.registered_of_sealed readout closedInput
      obtain ⟨old, priorSeal⟩ := frame.reads readout inputSlot read closedInput
      have frameRead := (kept inputSlot priorSeal).trans old
      have same : demandOf identify input = demand := by
        change ((tables after)[inputSlot.val]?).map (demandOf identify) = some demand at named
        rw [frameRead] at named
        exact Option.some.inj named
      exact same ▸ carried frame inputSlot input read closedInput
  | @component _ _ releasedAt _ _ _ _ frame visited released sealed exactSeal _ =>
      obtain ⟨receipt⟩ := settlement.component before _ _ _ _ after slot _ _ _ final.1
        credit visited released sealed exactSeal
      rw [← entryIs]
      apply receipt.saved nativeRead _ sound
      intro slot raw read closedInput
      let input : TableRead := ⟨readout.rootDispatch.subscription.demandOf raw, readout.rootDispatch.subscription.rowsOf raw⟩
      have found : (tables releasedAt)[slot.val]? = some input := by
        simp [tables, registryTables, List.getElem?_map, input, read]
      rw [receipt.closedAt] at closedInput
      exact carried frame slot input found closedInput

end Completion

def rootPairs (sorts : Sorts) (nodes : Slice Node) (names : Nat → Sym) (rows : List NativeAnswer) : RwLog.PRel :=
  {pair | ∃ σ : Assignment, σ 0 = pair.1 ∧ σ 1 = pair.2 ∧ ObservesRows (meaning sorts.interp nodes names) rows σ}

/-- The public emission range consists of the new root rows. A completed
report observes the saved relation at the same root slot used by the pump. -/
theorem advance_root_report {State Job ReductionState Key Effect Error Status : Type}
    {service : rwlog_agenda.advance.Service State Status}
    {pump : rwlog_agenda.queue.Pump State
      (RuntimeConsume.Work Job NativeAnswer (rwlog_agenda.reduction.ReductionJob ReductionState) Key) Effect Error}
    {physical : ServiceView State
      (RuntimeConsume.Work Job NativeAnswer (rwlog_agenda.reduction.ReductionJob ReductionState) Key) Effect Error}
    {invalid : Error}
    {wellFormed failed closed : State → Prop}
    {pending : State → List (rwlog_agenda.queue.Ticketed
      (RuntimeConsume.Work Job NativeAnswer (rwlog_agenda.reduction.ReductionJob ReductionState) Key))}
    {first allocated : State → U64} {rows : State → List NativeAnswer}
    (readout : RuntimeAdvance.PumpReadout pump physical pending first allocated rows wellFormed failed closed invalid)
    (observations : RuntimeQuery.Readout service readout.rootDispatch wellFormed failed closed)
    (usesPulse : ∀ state, service.pump_one state = rwlog_agenda.queue.pulse pump state invalid)
    {P : Program} {query : Rel} (plan : State → DecodedPlan)
    (arena : State → Slice Node)
    (instruction : Usize) (roots : GraphSpanDriver.Roots) (terms : State → Usize → Pat)
    (compilerTerms : Usize → Pat)
    (compilerOperands : ∀ state, wellFormed state → readout.rootDispatch.layerInput state ≠ none →
      ∀ code ∈ (readout.rootDispatch.tape state).val,
        GraphLowering.decodeInstruction compilerTerms code = GraphLowering.decodeInstruction (terms state) code)
    (rootAddress : ∀ state, wellFormed state → observations.instruction state = instruction)
    (decoded : ∀ state, plan state = GraphProgramDriver.decodePlan (readout.rootDispatch.tape state)
      instruction roots (terms state) P.sorts)
    (tapeWrites : RuntimeAdvance.TapeWrites readout) (publicationWrites : PublicationWrites readout)
    (names : Nat → Sym) (identify : Usize → GTerm)
    (grows : ∀ before after, RuntimeAdvance.NativeStep pump physical invalid (fun state => failed state ∨ closed state) pending rows before after →
      RwLogAnswers.PrefixAt (arena before) (arena after))
    (stableOperands : ∀ before after,
      RuntimeAdvance.NativeStep pump physical invalid (fun state => failed state ∨ closed state) pending rows before after →
      ∀ code ∈ (readout.rootDispatch.tape before).val,
        GraphLowering.decodeInstruction (terms before) code = GraphLowering.decodeInstruction (terms after) code)
    (captured : ∀ state, wellFormed state → ∀ (place : Nat) (entry : TableRead),
      (registryTables readout.rootDispatch state)[place]? = some entry →
      ∀ row ∈ entry.rows, Captured (arena state) names row)
    (sources : PublicationSources readout plan P.sorts arena names identify)
    (reductionRuntime : ReductionRuntime readout P.sorts arena names)
    (probeCompiler : RuntimeProbeCompiler.Built)
    (resumeInputs : ∀ before after (ticket : U64) (target resolved : Usize),
      wellFormed before →
      RuntimeAdvance.NativeStep pump physical invalid (fun state => failed state ∨ closed state) pending rows before after →
      ∀ origin : RuntimeResumeTrace.Origin readout ticket target resolved,
        ∃ entry : TableRead, (registryTables readout.rootDispatch after)[target.val]? = some entry ∧
          RuntimeProbeCompiler.InstalledProbe probeCompiler origin.probe entry.demand.instruction)
    (pairPhysical : RuntimePairRegistry.Physical readout)
    (pairWrites : RuntimePairRegistry.PumpWrites readout)
    (cursorWrites : RuntimeLayerCursor.PumpWrites readout)
    (resumeWrites : RuntimeResumeTrace.Ordinary (service := physical) (pending := pending))
    (settlement : TableSettlement readout P query plan arena names identify)
    (birthWrites : RuntimeBirthDispatch.Writes readout)
    (unitDirect : ∀ row, row.constraints.val = [] → readout.activation.reductionState row = none)
    (state : State) (work : Usize) (initial : RuntimeAdvance.BoundaryAt physical pending first allocated wellFormed failed state)
    (initialCompiled : (plan state).SourceAt P query)
    (initialProbeReads : GraphLowering.DecodesTape (plan state) probeCompiler.term probeCompiler.tape)
    (initialSettled : ¬ failed state →
      RuntimeActivationHistory.At readout state ∧
      SlotsAt (readout := readout) (arena := arena) (names := names) (identify := identify) plan P.sorts.interp state ∧
      SavedSlots (plan state) P.sorts.interp names identify
        (arena state) (registryTables readout.rootDispatch state) (RuntimeSealReadout.bit readout.rootDispatch state))
    (initialSupport : SnapshotSupported (plan := plan state) (M := P.sorts.interp)
      (Observes P.sorts.interp names identify (arena state) (registryTables readout.rootDispatch state)))
    (initialReaders : RuntimeForwardRegistry.SupportedRoutes readout.rootDispatch (plan state) P.sorts.interp identify state)
    (initialCursor : RuntimeLayerCursor.Described readout.rootDispatch P query instruction roots compilerTerms state ∨
      RuntimeLayerCursor.Fresh readout.rootDispatch P query instruction roots compilerTerms state)
    (initialTape : RuntimeLayerCursor.TapeAt readout.rootDispatch state)
    (initialPairs : RuntimePairRegistry.Supported readout (plan state) P.sorts.interp identify state)
    (initialResume : QueuedResumesSupported (plan state) P.sorts.interp
      (registryTables readout.rootDispatch state) (pending state))
    (initialKernels : QueuedKernelSources readout (plan state) P.sorts.interp (arena state) names identify
      (registryTables readout.rootDispatch state) state)
    (initialReductions : QueuedReductionsSupported reductionRuntime (plan state) identify state)
    (initialQueued : QueuedPublicationsSupported (plan state) P.sorts.interp (arena state) names identify
      (registryTables readout.rootDispatch state) (pending state)) :
    rwlog_agenda.advance.advance service state work ⦃ (report, final) =>
      let emitted := ((rows final).take report.end.val).drop report.first.val
      RuntimeAdvance.BoundaryAt physical pending first allocated wellFormed failed final ∧
      (plan final).SourceAt P query ∧ SnapshotSupported (plan := plan final) (M := P.sorts.interp)
        (Observes P.sorts.interp names identify (arena final) (registryTables readout.rootDispatch final)) ∧
      RuntimeForwardRegistry.SupportedRoutes readout.rootDispatch (plan final) P.sorts.interp identify final ∧
      GraphLowering.DecodesTape (plan final) probeCompiler.term probeCompiler.tape ∧
      RuntimeLayerCursor.Described readout.rootDispatch P query instruction roots compilerTerms final ∧
      RuntimeLayerCursor.TapeAt readout.rootDispatch final ∧
      RuntimePairRegistry.Supported readout (plan final) P.sorts.interp identify final ∧
      QueuedResumesSupported (plan final) P.sorts.interp (registryTables readout.rootDispatch final) (pending final) ∧
      QueuedKernelSources readout (plan final) P.sorts.interp (arena final) names identify (registryTables readout.rootDispatch final) final ∧
      QueuedReductionsSupported reductionRuntime (plan final) identify final ∧
      QueuedPublicationsSupported (plan final) P.sorts.interp (arena final) names identify
        (registryTables readout.rootDispatch final) (pending final) ∧
      (¬ failed final → RuntimeActivationHistory.At readout final ∧
        SlotsAt (readout := readout) (arena := arena) (names := names) (identify := identify) plan P.sorts.interp final ∧
        SavedSlots (plan final) P.sorts.interp names identify
          (arena final) (registryTables readout.rootDispatch final) (RuntimeSealReadout.bit readout.rootDispatch final)) ∧
      (closed final → ¬ failed final →
        Saved (plan := plan final) (M := P.sorts.interp) ⟨(plan final).root, []⟩
          (fun _ => Observes P.sorts.interp names identify (arena final) (registryTables readout.rootDispatch final))) ∧
      rows final = rows state ++ emitted ∧
      rootPairs P.sorts (arena final) names (rows final) =
        rootPairs P.sorts (arena state) names (rows state) ∪ rootPairs P.sorts (arena final) names emitted ∧
      rootPairs P.sorts (arena final) names (rows final) ⊆ P.pairs query ∧
      (report.status = observations.render (.Ok true) →
        rootPairs P.sorts (arena final) names (rows final) = P.pairs query ∧
          (P.WellFormed query →
            rootPairs P.sorts (arena final) names (rows final) = EpochTrace.runtime.allEmittedPairs P query)) ⦄ := by
  let tables := registryTables readout.rootDispatch
  let settled := fun state =>
    RuntimeActivationHistory.At readout state ∧
    SlotsAt (readout := readout) (arena := arena) (names := names) (identify := identify) plan P.sorts.interp state ∧
    SavedSlots (plan state) P.sorts.interp names identify (arena state) (tables state)
      (RuntimeSealReadout.bit readout.rootDispatch state)
  have rootPc (state : State) (ready : wellFormed state) :
      (observations.instruction state).val = (plan state).root := by
    rw [rootAddress state ready, decoded state]
    rfl
  have unique (state : State) (ready : wellFormed state) (slot : Usize) (entry : TableRead)
      (stored : (tables state)[slot.val]? = some entry) :
      Owns identify (tables state) slot.val (demandOf identify entry) := by
    obtain ⟨valid, keys, canonical⟩ := settlement.keys state ready
    have fits : (tables state).length ≤ 2 ^ UScalarTy.Usize.numBits := by
      have limit := (readout.rootDispatch.subscription.tables state).property
      simp only [tables, registryTables, List.length_map]
      exact limit.trans (by simp [Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq])
    refine owns_registered
      (directory := readout.rootDispatch.subscription.mapping (readout.rootDispatch.subscription.ids state))
      ?_ fits valid keys canonical stored
    simpa [tables, registryTables, List.map_map, Function.comp_def] using (observations.registered state ready).1
  have readRoot (state : State) (ready : wellFormed state) (σ : Assignment) :
      ObservesRows (meaning P.sorts.interp (arena state) names) (rows state) σ ↔
        Observes P.sorts.interp names identify (arena state) (tables state) ⟨(plan state).root, []⟩ σ := by
    rw [← rootPc state ready]
    exact registered_root_readout observations ready σ
  have rootCaptured (atState : State) (ready : wellFormed atState) (row : NativeAnswer)
      (member : row ∈ rows atState) : Captured (arena atState) names row := by
    rw [observations.selectedRows atState] at member
    cases root : readout.rootDispatch.root atState with
    | none => simp [RuntimeQuery.rootRows, RuntimeQuery.rootEntry, root] at member
    | some slot =>
      obtain ⟨table, stored, _⟩ := (observations.registered atState ready).selected root
      have read : (tables atState)[slot.val]? = some
          ⟨readout.rootDispatch.subscription.demandOf table, readout.rootDispatch.subscription.rowsOf table⟩ := by
        simp [tables, registryTables, List.getElem?_map, stored]
      exact captured atState ready slot.val _ read row
        (by simpa [RuntimeQuery.rootRows, RuntimeQuery.rootEntry, root, stored] using member)
  let valid := RuntimeAdvance.BoundaryAt physical pending first allocated wellFormed failed
  let offered := fun before after => valid before ∧
    RuntimeAdvance.NativeStep pump physical invalid (fun state => failed state ∨ closed state) pending rows before after
  have extendsTape {before after : State} (step : offered before after) :
      (plan before).nodes.toList <+: (plan after).nodes.toList := by
    rw [decoded before, decoded after]
    exact GraphProgramDriver.decodePlan_nodes_extend _ _ instruction roots
      (terms before) (terms after) P.sorts (tapeWrites.step_prefix step.2) (stableOperands before after step.2)
  have runtime := RuntimeAdvance.service_of_pulse readout.laws invalid usesPulse
    (fun state good => observations.count state good.1) (fun state good => observations.observe state good.1)
  refine WP.spec_mono (RuntimeAdvance.advance_spec runtime state work initial) ?_
  rintro ⟨report, final⟩ ⟨healthy, _, run, _, readStatus, start, finish, added, append, _⟩
  have arena_prefix {n : Nat} {before after : State} (path : RuntimeAdvance.Runs offered n before after) :
      RwLogAnswers.PrefixAt (arena before) (arena after) := by
    induction path with
    | zero => exact RwLogAnswers.PrefixAt.refl _
    | snoc _ pulse previous => exact previous.trans (grows _ _ pulse.2)
  have extension := arena_prefix run
  have emitted : ((rows final).take report.end.val).drop report.first.val = added := by
    rw [finish, List.take_of_length_le (Nat.le_refl _), start, append, List.drop_append_length]
  have sourceAfterRun {n : Nat} {entry tail : State} (path : RuntimeAdvance.Runs offered n entry tail)
      (compiled : (plan entry).SourceAt P query) : (plan tail).SourceAt P query := by
    induction path with
    | zero => exact compiled
    | @snoc _ _ before after _ pulse previous =>
      rw [decoded after]
      exact GraphProgramDriver.decodePlan_extend_readout _ _ instruction roots (terms before) (terms after) P.sorts
        (tapeWrites.step_prefix pulse.2) (stableOperands before after pulse.2) (decoded before ▸ previous compiled)
  have probesAfterRun {n : Nat} {entry tail : State} (path : RuntimeAdvance.Runs offered n entry tail)
      (reads : GraphLowering.DecodesTape (plan entry) probeCompiler.term probeCompiler.tape) :
      GraphLowering.DecodesTape (plan tail) probeCompiler.term probeCompiler.tape := by
    induction path with
    | zero => exact reads
    | snoc _ pulse prior => exact probeCompiler.reads_extend (prior reads) (extendsTape pulse)
  have after_run {n : Nat} {prior later : State} (path : RuntimeAdvance.Runs offered n prior later)
      (boundary : valid later) (saved : ¬ failed prior → settled prior)
      (compiled : (plan prior).SourceAt P query)
      (probeReads : GraphLowering.DecodesTape (plan prior) probeCompiler.term probeCompiler.tape)
      (supported : SnapshotSupported (plan := plan prior) (M := P.sorts.interp)
        (Observes P.sorts.interp names identify (arena prior) (tables prior)))
      (readers : RuntimeForwardRegistry.SupportedRoutes readout.rootDispatch (plan prior) P.sorts.interp identify prior)
      (cursor : RuntimeLayerCursor.Described readout.rootDispatch P query instruction roots compilerTerms prior)
      (tape : RuntimeLayerCursor.TapeAt readout.rootDispatch prior)
      (pairs : RuntimePairRegistry.Supported readout (plan prior) P.sorts.interp identify prior)
      (resuming : QueuedResumesSupported (plan prior) P.sorts.interp (tables prior) (pending prior))
      (kernels : QueuedKernelSources readout (plan prior) P.sorts.interp (arena prior) names identify (tables prior) prior)
      (reductions : QueuedReductionsSupported reductionRuntime (plan prior) identify prior)
      (queued : QueuedPublicationsSupported (plan prior) P.sorts.interp (arena prior) names identify
        (tables prior) (pending prior)) :
      SnapshotSupported (plan := plan later) (M := P.sorts.interp)
        (Observes P.sorts.interp names identify (arena later) (tables later)) ∧
      RuntimeForwardRegistry.SupportedRoutes readout.rootDispatch (plan later) P.sorts.interp identify later ∧
      RuntimeLayerCursor.Described readout.rootDispatch P query instruction roots compilerTerms later ∧
      RuntimeLayerCursor.TapeAt readout.rootDispatch later ∧
      RuntimePairRegistry.Supported readout (plan later) P.sorts.interp identify later ∧
      QueuedResumesSupported (plan later) P.sorts.interp (tables later) (pending later) ∧
      QueuedKernelSources readout (plan later) P.sorts.interp (arena later) names identify (tables later) later ∧
      QueuedReductionsSupported reductionRuntime (plan later) identify later ∧
      QueuedPublicationsSupported (plan later) P.sorts.interp (arena later) names identify
        (tables later) (pending later) ∧ (¬ failed later → settled later) := by
    induction path with
    | zero => exact ⟨supported, readers, cursor, tape, pairs, resuming, kernels, reductions, queued, saved⟩
    | @snoc _ _ before after earlier pulse previous =>
      obtain ⟨priorSound, priorReaders, priorCursor, priorTape, priorPairs, priorResume, priorKernels, priorReductions,
        priorQueue, priorSettled⟩ :=
        previous pulse.1 saved compiled probeReads supported readers cursor tape pairs resuming kernels reductions queued
      have compiledBefore := sourceAfterRun earlier compiled
      obtain ⟨cursorAfter, tapeAfter⟩ := priorCursor.through_tape readout.rootDispatch priorTape
        (cursorWrites.trace readout tapeWrites pulse.2)
      have arenaGrew := grows before after pulse.2
      have tapeGrew := extendsTape pulse
      have activationAt (running : State) (target : Usize) (resolved : Option Usize)
          (offered : pump.offer before = .ok (.Ready (RuntimeKernelTrace.activationWork target resolved), running))
          (owner : rwlog_graph.activation.Demand) (event : rwlog_graph.activation.Activation)
          (ownerAt : readout.activation.demandOf running target = some owner)
          (selected : readout.activation.selected running owner resolved (.Install event)) :
          RuntimeForwardRegistry.demand readout.rootDispatch running target = some owner ∧
          (∃ pattern valid, RuntimeActivation.ActivationAt (plan before) P.sorts.interp pattern identify valid
            (resolved.getD owner.instruction) owner.key (.Ok event)) ∧
          ∀ effective, resolved = some effective →
            Nonempty (RuntimeOpenCalls.ResumeAt (plan before) P.sorts.interp owner.instruction effective) := by
        obtain ⟨fields, inside, normal, ground, ran⟩ :=
          sources.activation before running target owner resolved (.Install event) pulse.1.1 offered ownerAt selected
        have native := (fields.selected (M := P.sorts.interp) inside normal ground ran).1
        have demandAt : RuntimeForwardRegistry.demand readout.rootDispatch running target = some owner := by
          rwa [registryDemand, ← sources.activationDemand]
        refine ⟨demandAt, ⟨_, _, native⟩, ?_⟩
        intro effective chosen
        subst resolved
        obtain ⟨updated, next, installed⟩ := readout.offer.installs offered
        rw [registryDemand, installed, publicationWrites.offer before updated next] at demandAt
        obtain ⟨entry, stored, named⟩ := Option.map_eq_some_iff.mp demandAt
        simpa [named] using resume_at_offer pulse.2 offered priorResume stored
      have readersAfter := pairWrites.forward.preserve_routes readout pulse.2 priorReaders tapeGrew activationAt
      have pairsAfter := pairWrites.preserve readout pulse.2 priorPairs tapeGrew
        (fun running target resolved offered => RuntimePairRegistry.Selection.of_activation readout
          (fun owner left right ownerAt selected =>
            activationAt running target resolved offered owner (.Join left right) ownerAt selected))
      have resumes : QueuedResumesSupported (plan after) P.sorts.interp (tables after) (pending after) := by
        intro ticket target instruction queued
        have delta := RuntimeResumeTrace.step readout resumeWrites pulse.1 pulse.2
        rcases delta ⟨ticket, .ResumeActivation target instruction⟩ queued with earlier | born
        · obtain ⟨old, oldAt, ⟨resolved⟩⟩ := priorResume ticket target instruction earlier
          obtain ⟨current, kept, same⟩ := publicationWrites.preservesDemand pulse.2 target.val old oldAt
          have address := congrArg rwlog_graph.activation.Demand.instruction same
          exact ⟨current, kept, ⟨address.symm ▸ resolved.extend tapeGrew⟩⟩
        · obtain ⟨origin⟩ := born
          obtain ⟨entry, stored, installed⟩ :=
            resumeInputs before after ticket target instruction pulse.1.1 pulse.2 origin
          have reads := probeCompiler.reads_extend (probesAfterRun earlier probeReads) tapeGrew
          exact ⟨entry, stored, RuntimeProbeCompiler.resume_of_compiler origin probeCompiler reads installed⟩
      have copyLayer (target : Usize) (running : State) (input : RuntimeRootDispatch.LayerInput) (entry : TableRead)
          (offered : pump.offer before = .ok (.Ready (.CopyCompletion target), running))
          (rooted : readout.rootDispatch.root running = some target)
          (selected : readout.rootDispatch.layerInput running = some input)
          (stored : (tables before)[target.val]? = some entry) :
          Nonempty (GraphCompletionLayers.LiveLayerAt (plan before) P.sorts.interp entry.demand.instruction
            (readout.rootDispatch.tape running).val input.cursor) := by
        obtain ⟨cursorFrame, rootFrame, tapeFrame⟩ := cursorWrites.atOffer readout tapeWrites offered
        have rootBefore := rootFrame.symm.trans rooted
        have cursorBefore := cursorFrame.symm.trans selected
        have present : readout.rootDispatch.layerInput before ≠ none := by
          simp [cursorBefore]
        obtain ⟨native, found, named⟩ := (observations.registered before pulse.1.1).selected rootBefore
        have read : (tables before)[target.val]? = some
            ⟨readout.rootDispatch.subscription.demandOf native, readout.rootDispatch.subscription.rowsOf native⟩ := by
          simp [tables, registryTables, List.getElem?_map, found]
        have entryAt : entry.demand.instruction = instruction := by
          have same := Option.some.inj (stored.symm.trans read)
          rw [same]
          simp [named, rootAddress before pulse.1.1]
        have rootPc : instruction.val = (plan before).root := by rw [decoded]; rfl
        have described := (RuntimeLayerCursor.Step.stable (root := readout.rootDispatch)
          cursorFrame tapeFrame).preserves readout.rootDispatch priorCursor
        have reads : GraphLowering.DecodesTape (plan before) compilerTerms (readout.rootDispatch.tape running).val := by
          intro pc code codeAt
          rw [tapeFrame] at codeAt
          rw [decoded before, GraphProgramDriver.decodePlan_read, codeAt]
          exact congrArg some (compilerOperands before pulse.1.1 present code (List.mem_of_getElem? codeAt)).symm
        exact entryAt.symm ▸ described.live readout.rootDispatch selected compiledBefore rootPc reads
      have currentSupport : SnapshotSupported (plan := plan after) (M := P.sorts.interp)
          (Observes P.sorts.interp names identify (arena after) (tables after)) := by
        rintro demand σ ⟨place, entry, stored, named, row, member, meaningAt⟩
        obtain ⟨prior, priorAt, key, origin⟩ := publicationWrites.row_source pulse.2 stored member
        have priorName : demandOf identify prior = demand := by simpa [demandOf, key] using named
        have fromSource : ∃ depth, Allowed (plan before) P.sorts.interp demand depth σ := by
          rcases origin with retained | ⟨target, held, ticket, address, same, queued⟩
          · have rowAt := captured before pulse.1.1 place prior priorAt row retained
            exact priorSound demand σ ⟨place, prior, priorAt, priorName, row, retained,
              (meaning_stable arenaGrew rowAt σ).mpr meaningAt⟩
          · subst place row
            obtain ⟨source, sourceAt, rowAt, sound⟩ := priorQueue ticket target held queued
            have sameSource := Option.some.inj (sourceAt.symm.trans priorAt)
            subst source
            exact priorName ▸ sound σ ((meaning_stable arenaGrew rowAt σ).mpr meaningAt)
        obtain ⟨depth, keyHolds, derivation⟩ := fromSource
        exact ⟨depth, keyHolds, DecodedPlan.DerivesWithin.extend _ derivation tapeGrew⟩
      refine ⟨currentSupport, readersAfter, cursorAfter, tapeAfter, pairsAfter, resumes,
          sources.kernel_step publicationWrites pulse.1 pulse.2 priorKernels priorResume priorSound
            (captured before pulse.1.1) pairPhysical pairWrites priorPairs
            (fun _ _ _ _ _ offered readerAt =>
              RuntimeForwardRegistry.SupportedRoutes.installed readout.rootDispatch
                (pairWrites.forward.running_routes readout offered priorReaders) readerAt)
            arenaGrew tapeGrew,
          sources.reduction_step publicationWrites reductionRuntime pulse.1 pulse.2 priorKernels priorResume priorReductions arenaGrew tapeGrew,
          ?_, ?_⟩
      · intro ticket target held enqueued
        have origin := RuntimePublicationTrace.step_publications (readout := readout) pulse.1 pulse.2 ticket target held enqueued
        have carry :
            PublicationSupported (plan before) P.sorts.interp (arena before) names identify
              (tables before) target held.row →
            PublicationSupported (plan after) P.sorts.interp (arena after) names identify
              (tables after) target held.row := by
          rintro ⟨old, stored, rowAt, sound⟩
          obtain ⟨current, kept, key⟩ := publicationWrites.preservesDemand pulse.2 target.val old stored
          refine ⟨current, kept, rowAt.retained arenaGrew, ?_⟩
          intro σ meaningAt
          obtain ⟨depth, keyHolds, derivation⟩ := sound σ ((meaning_stable arenaGrew rowAt σ).mpr meaningAt)
          have oldDemand : demandOf identify current = demandOf identify old := by simp [demandOf, key]
          rw [oldDemand]
          exact ⟨depth, keyHolds, DecodedPlan.DerivesWithin.extend _ derivation tapeGrew⟩
        rcases origin with old | ⟨olderTicket, olderRow, sameRow, reused⟩ | born
        · exact carry (priorQueue ticket target held old)
        · exact carry (sameRow ▸ priorQueue olderTicket target olderRow reused)
        · exact sources.supported publicationWrites reductionRuntime pulse.1.1 pulse.2 born
            (captured before pulse.1.1) priorSound
            (fun _ _ _ offered => RuntimeForwardRegistry.SupportedRoutes.forward readout.rootDispatch
              (pairWrites.forward.running_routes readout offered priorReaders))
            priorResume priorKernels priorReductions (copyLayer target) arenaGrew tapeGrew
            (fun target => publicationWrites.preservesDemand pulse.2 target.val)
      · intro noFault
        obtain ⟨activationBefore, independentBefore, known⟩ :=
          priorSettled (fun failedBefore => pulse.2.1 (.inl failedBefore))
        obtain ⟨activationAfter, fresh⟩ :=
          RuntimeBirthDispatch.advance readout birthWrites settlement.componentTables publicationWrites
            pulse.1 pulse.2 noFault activationBefore
        have references : (plan before).ReferencesClosed := by
          rw [decoded before]
          exact GraphLowering.decodePlan_referencesClosed instruction roots (terms before) P.sorts priorTape.ordered priorTape.calls
        have independentAfter := independentBefore.advance sources publicationWrites pulse.1 noFault pulse.2 tapeGrew
          references arenaGrew unitDirect (settlement.address before pulse.1.1) fresh
        refine ⟨activationAfter, independentAfter, ?_⟩
        have inLaterPlan := known.restrict_plan (later := plan after) (fun slot entry stored _ _ _ allowed =>
          ⟨allowed.1, allowed.2.restrict tapeGrew references
            (settlement.address before pulse.1.1 slot entry stored)⟩)
        refine inLaterPlan.step (fun slot sealed => (RuntimeSealedBuffers.step readout publicationWrites settlement.writes
          settlement.componentWrites settlement.leafWrites settlement.latchBits pulse.1 pulse.2 slot sealed).2)
          arenaGrew (fun slot entry stored _ => captured before pulse.1.1 slot.val entry stored) ?_
        intro slot entry stored wasOpen nowClosed depth σ allowed
        obtain ⟨_, exactAt⟩ := settlement.saved readout observations publicationWrites pulse.1 boundary pulse.2 noFault
          (sourceAfterRun (.snoc earlier pulse) compiled) (rootPc after boundary.1) arenaGrew
          (fun slot => captured before pulse.1.1 slot.val) (unique after boundary.1)
          inLaterPlan (fun _ => currentSupport) activationAfter independentAfter stored wasOpen nowClosed
        exact (observe_selected stored (unique after boundary.1 slot entry stored) σ).mpr (exactAt depth σ allowed)
  have initialDescribed := initialCursor.elim id (RuntimeLayerCursor.Fresh.described readout.rootDispatch)
  obtain ⟨finalSupport, finalReaders, finalCursor, finalTape, finalPairs, finalResume, finalKernels, finalReductions,
    finalQueued, finalSettled⟩ :=
    after_run run healthy initialSettled initialCompiled initialProbeReads initialSupport initialReaders initialDescribed
      initialTape initialPairs initialResume initialKernels initialReductions initialQueued
  have finalSource := sourceAfterRun run initialCompiled
  have sound : Supported (plan final) (plan final).sorts.interp
      (fun _ => Observes P.sorts.interp names identify (arena final) (tables final)) := by
    rw [finalSource.sorts_eq]
    exact fun _ => finalSupport
  have finalSaved (sealed : closed final) (noFault : ¬ failed final) :
      Saved (plan := plan final) (M := P.sorts.interp) ⟨(plan final).root, []⟩
        (fun _ => Observes P.sorts.interp names identify (arena final) (tables final)) := by
    have selectedClosed := (observations.selectedSeal final).mp sealed
    cases selected : readout.rootDispatch.root final with
    | none => simp [RuntimeQuery.rootClosed, RuntimeQuery.rootEntry, selected] at selectedClosed
    | some root =>
      obtain ⟨native, stored, demand⟩ := (observations.registered final healthy.1).selected selected
      let entry : TableRead :=
        ⟨readout.rootDispatch.subscription.demandOf native, readout.rootDispatch.subscription.rowsOf native⟩
      have known : (tables final)[root.val]? = some entry := by
        simp [tables, registryTables, List.getElem?_map, stored, entry]
      have atRoot : demandOf identify entry = ⟨(plan final).root, []⟩ := by
        simp [entry, demandOf, demand, rootPc final healthy.1, decodeBindings, RuntimeDemand.cells, rwlog_graph.demand.GroundKey.EMPTY]
      have bit : RuntimeSealReadout.bit readout.rootDispatch final root = true := by
        simpa [RuntimeSealReadout.bit, RuntimeQuery.rootClosed, RuntimeQuery.rootEntry, selected] using selectedClosed
      exact atRoot ▸ (finalSettled noFault).2.2.saved known bit
  change valid final ∧ (plan final).SourceAt P query ∧ SnapshotSupported (plan := plan final) (M := P.sorts.interp)
    (Observes P.sorts.interp names identify (arena final) (tables final)) ∧
    RuntimeForwardRegistry.SupportedRoutes readout.rootDispatch (plan final) P.sorts.interp identify final ∧
    GraphLowering.DecodesTape (plan final) probeCompiler.term probeCompiler.tape ∧
    RuntimeLayerCursor.Described readout.rootDispatch P query instruction roots compilerTerms final ∧
    RuntimeLayerCursor.TapeAt readout.rootDispatch final ∧
    RuntimePairRegistry.Supported readout (plan final) P.sorts.interp identify final ∧
    QueuedResumesSupported (plan final) P.sorts.interp (tables final) (pending final) ∧
    QueuedKernelSources readout (plan final) P.sorts.interp (arena final) names identify (tables final) final ∧
    QueuedReductionsSupported reductionRuntime (plan final) identify final ∧
    QueuedPublicationsSupported (plan final) P.sorts.interp (arena final) names identify
      (tables final) (pending final) ∧
    (¬ failed final → settled final) ∧
    (closed final → ¬ failed final →
      Saved (plan := plan final) (M := P.sorts.interp) ⟨(plan final).root, []⟩
        (fun _ => Observes P.sorts.interp names identify (arena final) (tables final))) ∧
    rows final = rows state ++ ((rows final).take report.end.val).drop report.first.val ∧ _
  rw [emitted]
  refine ⟨healthy, finalSource, finalSupport, finalReaders, probesAfterRun run initialProbeReads,
    finalCursor, finalTape, finalPairs, finalResume, finalKernels, finalReductions, finalQueued, finalSettled, finalSaved,
    append, ?_, ?_, ?_⟩
  · apply Set.ext
    intro pair
    rw [append]
    constructor
    · rintro ⟨σ, left, right, row, member, validRow⟩
      rcases List.mem_append.mp member with prior | fresh
      · exact Or.inl ⟨σ, left, right, row, prior,
          (meaning_stable extension (rootCaptured state initial.1 row prior) σ).mpr validRow⟩
      · exact Or.inr ⟨σ, left, right, row, fresh, validRow⟩
    · rintro (⟨σ, left, right, row, prior, validRow⟩ | ⟨σ, left, right, row, fresh, validRow⟩)
      · exact ⟨σ, left, right, row, List.mem_append.mpr (.inl prior),
          (meaning_stable extension (rootCaptured state initial.1 row prior) σ).mp validRow⟩
      · exact ⟨σ, left, right, row, List.mem_append.mpr (.inr fresh), validRow⟩
  · rintro pair ⟨σ, left, right, observed⟩
    exact root_report_sound finalSource sound 0 ⟨σ, left, right, (readRoot final healthy.1 σ).mp observed⟩
  · intro complete
    obtain ⟨sealed, noFault⟩ := observations.complete_seals (readStatus.symm.trans complete)
    have saved : Saved (plan := plan final) (M := (plan final).sorts.interp) ⟨(plan final).root, []⟩
        (fun _ => Observes P.sorts.interp names identify (arena final) (tables final)) := by
      rw [finalSource.sorts_eq]
      exact finalSaved sealed noFault
    have exactReport := RuntimeCompletion.saved_report_exact finalSource _ sound saved
    have exactPairs : rootPairs P.sorts (arena final) names (rows final) = P.pairs query := by
      rw [← exactReport]
      ext pair
      constructor
      · rintro ⟨σ, left, right, observed⟩
        exact ⟨σ, left, right, (readRoot final healthy.1 σ).mp observed⟩
      · rintro ⟨σ, left, right, observed⟩
        exact ⟨σ, left, right, (readRoot final healthy.1 σ).mpr observed⟩
    exact ⟨exactPairs, fun sourceValid => exactPairs.trans (EpochTrace.allEmittedPairs_eq_pairs sourceValid).symm⟩

end RwLogVerified.RuntimeSnapshot
