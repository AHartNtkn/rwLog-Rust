import RwLogVerified.RuntimeSnapshot
import RwLogVerified.RuntimeLayerSupport
import RwLogVerified.RuntimeOrdinarySeal
import RwLogVerified.RuntimeComponentSettlement
import RwLogVerified.RuntimeComponentSealTrace

/-! The public report uses the root table selected by the live query
and follows its native scheduler trace. -/

namespace RwLogVerified.RuntimeSnapshot

open Aeneas Aeneas.Std RwLog RwLog.Optimized RwLog.Runtime ScopedEngineCorrect
open RuntimePublication (ObservesRows)
open RuntimeProducer (ServiceView)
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
structure RootSealCredit (before after : S) (root : Usize)
    (site : RuntimeComponentSealTrace.Site S) : Prop where
  step : RuntimeAdvance.NativeStep pump physical invalid
    (fun state => failed state ∨ closed state) pending rows before after
  openBefore : RuntimeSealReadout.bit readout.rootDispatch before root = false
  closedAfter : RuntimeSealReadout.bit readout.rootDispatch after root = true
  serviceAt : ∃ work running event,
    pump.offer before = .ok (.Ready work, running) ∧
    RuntimeProducer.ServiceStep physical running work invalid (.Ok event) after ∧
    ((∃ checked, site = .checked checked ∧ RuntimeSealTrace.Origin readout root running after work (some checked)) ∨
      (RuntimeSealTrace.Origin readout root running after work none ∧ RuntimeComponentSealTrace.Origin readout root site))

/-- Read the inputs of the specific scheduler path that seals the root. -/
structure RootSettlement (P : Program) (query : Rel) (plan : S → DecodedPlan)
    (arena : S → Slice Node) (names : Nat → Sym) (identify : Usize → GTerm) : Prop where
  writes : RuntimeSealTrace.PumpWrites readout
  componentWrites : RuntimeComponentSealTrace.Physical readout
  rootSlot : ∀ before after,
    RuntimeAdvance.NativeStep pump physical invalid (fun state => failed state ∨ closed state) pending rows before after →
    readout.rootDispatch.root after = readout.rootDispatch.root before
  closedIdle : ∀ state root, wellFormed state → RuntimeSealReadout.bit readout.rootDispatch state root = true →
    RuntimeConsume.rowWork physical state root = 0
  ordinary : ∀ start before opened settled final root,
    readout.rootDispatch.root final = some root → wellFormed final →
    RootSealCredit readout start final root (.checked (.ordinary before opened settled)) →
    RuntimeSealTrace.OrdinaryAt readout before opened settled root →
    RuntimeOrdinarySeal.SealReadout physical.closure before root (.Ok ()) settled (plan final) P.sorts.interp
      (Observes P.sorts.interp names identify (arena final) (registryTables readout.rootDispatch final)) ⟨(plan final).root, []⟩
  copy : ∀ start before observed final root reply,
    readout.rootDispatch.root final = some root → wellFormed final →
    RootSealCredit readout start final root (.checked (.drain before observed)) →
    RuntimeSealReadout.DrainAt readout.rootDispatch before root reply observed →
    Nonempty (RuntimeLayerSupport.CopySealReceipt
      (service := physical) (construct := readout.deliveryWork) (fifo := readout.consume.storage.fifo)
      (pump := pump) (agenda := pending)
      readout.rootDispatch.view final root (plan final) P query names identify arena (registryTables readout.rootDispatch))
  component : ∀ start probing stamped released sealed final root probe next result,
    readout.rootDispatch.root final = some root → wellFormed final →
    RootSealCredit readout start final root (.direct probing stamped released sealed) →
    rwlog_agenda.completion.service_component readout.component.graph probing probe =
      .ok (.Ok (.Sealed root), stamped, next) →
    readout.component.requestView.released stamped root released →
    physical.closure.sealTable released root result sealed →
    RuntimeSealReadout.NativeSealAt readout.rootDispatch released root sealed →
    Nonempty (RuntimeComponentSettlement.AtPublishedSeal queryReadout readout.component.graph stamped released final
      next root (plan final) P.sorts.interp identify
      (Observes P.sorts.interp names identify (arena final) (registryTables readout.rootDispatch final)))

theorem RootSettlement.saved {P : Program} {query : Rel} {plan : S → DecodedPlan}
    {arena : S → Slice Node} {names : Nat → Sym} {identify : Usize → GTerm}
    (settlement : RootSettlement readout queryReadout P query plan arena names identify)
    {before after : S}
    (initial : RuntimeAdvance.BoundaryAt physical pending first allocated wellFormed failed before)
    (final : RuntimeAdvance.BoundaryAt physical pending first allocated wellFormed failed after)
    (step : RuntimeAdvance.NativeStep pump physical invalid (fun state => failed state ∨ closed state) pending rows before after)
    (closedAfter : closed after) (noFault : ¬ failed after) (compiled : (plan after).SourceAt P query)
    (sound : Supported (plan after) P.sorts.interp
      (fun _ => Observes P.sorts.interp names identify (arena after) (registryTables readout.rootDispatch after))) :
    Saved (plan := plan after) (M := P.sorts.interp) ⟨(plan after).root, []⟩
      (fun _ => Observes P.sorts.interp names identify (arena after) (registryTables readout.rootDispatch after)) := by
  have selectedClosed := (queryReadout.selectedSeal after).mp closedAfter
  have selected : ∃ root, readout.rootDispatch.root after = some root := by
    cases found : readout.rootDispatch.root after with
    | none => simp [RuntimeQuery.rootClosed, RuntimeQuery.rootEntry, found] at selectedClosed
    | some root => exact ⟨root, rfl⟩
  obtain ⟨root, selected⟩ := selected
  have closedBit : RuntimeSealReadout.bit readout.rootDispatch after root = true := by
    simpa [RuntimeSealReadout.bit, RuntimeQuery.rootClosed, RuntimeQuery.rootEntry, selected] using selectedClosed
  have earlierSlot := (settlement.rootSlot before after step).symm.trans selected
  have openBit : RuntimeSealReadout.bit readout.rootDispatch before root = false := by
    cases bitAt : RuntimeSealReadout.bit readout.rootDispatch before root with
    | false => rfl
    | true =>
      exact (step.1 (.inr ((queryReadout.selectedSeal before).mpr (by
        simpa [RuntimeSealReadout.bit, RuntimeQuery.rootClosed, RuntimeQuery.rootEntry, earlierSlot] using bitAt)))).elim
  obtain ⟨head, running, event, _, offered, ready, ran, _⟩ := readout.successful initial step noFault
  obtain ⟨site, origin⟩ :=
    RuntimeSealTrace.of_service readout settlement.writes root ready offered ran openBit closedBit
  have settleChecked {site : RuntimeSealTrace.CheckSite S}
      (credit : RootSealCredit readout before after root (.checked site))
      (checked : RuntimeSealTrace.CheckedSeal readout root site) :
      Saved (plan := plan after) (M := P.sorts.interp) ⟨(plan after).root, []⟩
        (fun _ => Observes P.sorts.interp names identify (arena after) (registryTables readout.rootDispatch after)) := by
    cases checked with
    | drain _ drain =>
      obtain ⟨receipt⟩ := settlement.copy before _ _ after root _ selected final.1 credit drain
      have debt := ((final.2.resolve_left noFault).2 root).symm.trans (settlement.closedIdle after root final.1 closedBit)
      exact receipt.saved compiled debt
    | ordinary ordinary =>
      obtain ⟨_, _, _, inputs, ready⟩ := ordinary.ready
      exact (RuntimeOrdinarySeal.SealInvocation.of_local ordinary.observed ordinary.noProbe inputs ready ordinary.sealed).saved
        (settlement.ordinary before _ _ _ after root selected final.1 credit ordinary) sound
  cases site with
  | some site =>
    have checked : RuntimeSealTrace.CheckedSeal readout root site := by
      cases origin with
      | retired _ _ _ checked | direct _ _ checked | consume _ _ checked | closeReaders _ _ checked => exact checked
    exact settleChecked ⟨step, openBit, closedBit, head.work, running, event, offered, ran, .inl ⟨site, rfl, origin⟩⟩ checked
  | none =>
    obtain ⟨sent, native, call, openRoot, closedRoot⟩ :
        ∃ sent native,
          rwlog_agenda.completion.service_component_ticket readout.component.graph readout.closing
            readout.component.requests readout.component.native readout.component.conversion running invalid =
              .ok (native, sent) ∧
          RuntimeSealReadout.bit readout.rootDispatch running root = false ∧ RuntimeSealReadout.bit readout.rootDispatch sent root = true := by
      cases origin with
      | componentVisit _ _ call openRoot closedRoot => exact ⟨_, _, call, openRoot, closedRoot⟩
    obtain ⟨site, cause⟩ := RuntimeComponentSealTrace.of_native readout settlement.componentWrites
      settlement.writes.closureWrites root ready call openRoot closedRoot
    have credit : RootSealCredit readout before after root site :=
      ⟨step, openBit, closedBit, head.work, running, event, offered, ran, .inr ⟨origin, cause⟩⟩
    cases cause with
    | retry _ _ _ checked => exact settleChecked credit checked
    | sealed visited released sealed exactSeal =>
      obtain ⟨receipt⟩ := settlement.component before _ _ _ _ after root _ _ _ selected final.1
        credit visited released sealed exactSeal
      exact receipt.saved sound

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
    (settlement : RootSettlement readout observations P query plan arena names identify)
    (state : State) (work : Usize) (initial : RuntimeAdvance.BoundaryAt physical pending first allocated wellFormed failed state)
    (initialCompiled : (plan state).SourceAt P query)
    (initialProbeReads : GraphLowering.DecodesTape (plan state) probeCompiler.term probeCompiler.tape)
    (initialSaved : closed state → ¬ failed state →
      Saved (plan := plan state) (M := P.sorts.interp) ⟨(plan state).root, []⟩
        (fun _ => Observes P.sorts.interp names identify (arena state) (registryTables readout.rootDispatch state)))
    (initialSupport : SnapshotSupported (plan := plan state) (M := P.sorts.interp)
      (Observes P.sorts.interp names identify (arena state) (registryTables readout.rootDispatch state)))
    (initialReaders : RuntimeForwardRegistry.SupportedRoutes readout.rootDispatch (plan state) P.sorts.interp identify state)
    (initialCursor : RuntimeLayerCursor.Described readout.rootDispatch P query instruction roots compilerTerms state ∨
      RuntimeLayerCursor.Fresh readout.rootDispatch P query instruction roots compilerTerms state)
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
      RuntimePairRegistry.Supported readout (plan final) P.sorts.interp identify final ∧
      QueuedResumesSupported (plan final) P.sorts.interp (registryTables readout.rootDispatch final) (pending final) ∧
      QueuedKernelSources readout (plan final) P.sorts.interp (arena final) names identify (registryTables readout.rootDispatch final) final ∧
      QueuedReductionsSupported reductionRuntime (plan final) identify final ∧
      QueuedPublicationsSupported (plan final) P.sorts.interp (arena final) names identify
        (registryTables readout.rootDispatch final) (pending final) ∧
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
  have readRoot (state : State) (ready : wellFormed state) (σ : Assignment) :
      ObservesRows (meaning P.sorts.interp (arena state) names) (rows state) σ ↔
        Observes P.sorts.interp names identify (arena state) (tables state) ⟨(plan state).root, []⟩ σ := by
    have rootPc : (observations.instruction state).val = (plan state).root := by
      rw [rootAddress state ready, decoded state]
      rfl
    rw [← rootPc]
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
      (compiled : (plan prior).SourceAt P query)
      (probeReads : GraphLowering.DecodesTape (plan prior) probeCompiler.term probeCompiler.tape)
      (supported : SnapshotSupported (plan := plan prior) (M := P.sorts.interp)
        (Observes P.sorts.interp names identify (arena prior) (tables prior)))
      (readers : RuntimeForwardRegistry.SupportedRoutes readout.rootDispatch (plan prior) P.sorts.interp identify prior)
      (cursor : RuntimeLayerCursor.Described readout.rootDispatch P query instruction roots compilerTerms prior)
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
      RuntimePairRegistry.Supported readout (plan later) P.sorts.interp identify later ∧
      QueuedResumesSupported (plan later) P.sorts.interp (tables later) (pending later) ∧
      QueuedKernelSources readout (plan later) P.sorts.interp (arena later) names identify (tables later) later ∧
      QueuedReductionsSupported reductionRuntime (plan later) identify later ∧
      QueuedPublicationsSupported (plan later) P.sorts.interp (arena later) names identify
        (tables later) (pending later) := by
    induction path with
    | zero => exact ⟨supported, readers, cursor, pairs, resuming, kernels, reductions, queued⟩
    | @snoc _ _ before after earlier pulse previous =>
      obtain ⟨priorSound, priorReaders, priorCursor, priorPairs, priorResume, priorKernels, priorReductions, priorQueue⟩ :=
        previous compiled probeReads supported readers cursor pairs resuming kernels reductions queued
      have compiledBefore := sourceAfterRun earlier compiled
      have cursorAfter := priorCursor.through readout.rootDispatch (cursorWrites.trace readout tapeWrites pulse.2)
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
          cursorFrame (tapeFrame.symm ▸ List.prefix_rfl)).preserves readout.rootDispatch priorCursor
        have reads : GraphLowering.DecodesTape (plan before) compilerTerms (readout.rootDispatch.tape running).val := by
          intro pc code codeAt
          rw [tapeFrame] at codeAt
          rw [decoded before, GraphProgramDriver.decodePlan_read, codeAt]
          exact congrArg some (compilerOperands before pulse.1.1 present code (List.mem_of_getElem? codeAt)).symm
        exact entryAt.symm ▸ described.live readout.rootDispatch selected compiledBefore rootPc reads
      constructor
      · rintro demand σ ⟨place, entry, stored, named, row, member, meaningAt⟩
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
      · refine ⟨readersAfter, cursorAfter, pairsAfter, resumes,
          sources.kernel_step publicationWrites pulse.1 pulse.2 priorKernels priorResume priorSound
            (captured before pulse.1.1) pairPhysical pairWrites priorPairs
            (fun _ _ _ _ _ offered readerAt =>
              RuntimeForwardRegistry.SupportedRoutes.installed readout.rootDispatch
                (pairWrites.forward.running_routes readout offered priorReaders) readerAt)
            arenaGrew tapeGrew,
          sources.reduction_step publicationWrites reductionRuntime pulse.1 pulse.2 priorKernels priorResume priorReductions arenaGrew tapeGrew,
          ?_⟩
        intro ticket target held enqueued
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
  have initialDescribed := initialCursor.elim id (RuntimeLayerCursor.Fresh.described readout.rootDispatch)
  obtain ⟨finalSupport, finalReaders, finalCursor, finalPairs, finalResume, finalKernels, finalReductions, finalQueued⟩ :=
    after_run run initialCompiled initialProbeReads initialSupport initialReaders initialDescribed initialPairs initialResume initialKernels initialReductions initialQueued
  have finalSource := sourceAfterRun run initialCompiled
  have sound : Supported (plan final) (plan final).sorts.interp
      (fun _ => Observes P.sorts.interp names identify (arena final) (tables final)) := by
    rw [finalSource.sorts_eq]
    exact fun _ => finalSupport
  have savedByRun {n : Nat} {tail : State} (path : RuntimeAdvance.Runs offered n state tail)
      (boundary : valid tail) (compiled : (plan tail).SourceAt P query)
      (supported : SnapshotSupported (plan := plan tail) (M := P.sorts.interp)
        (Observes P.sorts.interp names identify (arena tail) (tables tail)))
      (sealed : closed tail) (noFault : ¬ failed tail) :
      Saved (plan := plan tail) (M := P.sorts.interp) ⟨(plan tail).root, []⟩
        (fun _ => Observes P.sorts.interp names identify (arena tail) (tables tail)) := by
    cases path with
    | zero => exact initialSaved sealed noFault
    | snoc _ pulse =>
      exact settlement.saved readout observations pulse.1 boundary pulse.2 sealed noFault compiled (fun _ => supported)
  have finalSaved := savedByRun run healthy finalSource finalSupport
  change valid final ∧ (plan final).SourceAt P query ∧ SnapshotSupported (plan := plan final) (M := P.sorts.interp)
    (Observes P.sorts.interp names identify (arena final) (tables final)) ∧
    RuntimeForwardRegistry.SupportedRoutes readout.rootDispatch (plan final) P.sorts.interp identify final ∧
    GraphLowering.DecodesTape (plan final) probeCompiler.term probeCompiler.tape ∧
    RuntimeLayerCursor.Described readout.rootDispatch P query instruction roots compilerTerms final ∧
    RuntimePairRegistry.Supported readout (plan final) P.sorts.interp identify final ∧
    QueuedResumesSupported (plan final) P.sorts.interp (tables final) (pending final) ∧
    QueuedKernelSources readout (plan final) P.sorts.interp (arena final) names identify (tables final) final ∧
    QueuedReductionsSupported reductionRuntime (plan final) identify final ∧
    QueuedPublicationsSupported (plan final) P.sorts.interp (arena final) names identify
      (tables final) (pending final) ∧
    (closed final → ¬ failed final →
      Saved (plan := plan final) (M := P.sorts.interp) ⟨(plan final).root, []⟩
        (fun _ => Observes P.sorts.interp names identify (arena final) (tables final))) ∧
    rows final = rows state ++ ((rows final).take report.end.val).drop report.first.val ∧ _
  rw [emitted]
  refine ⟨healthy, finalSource, finalSupport, finalReaders, probesAfterRun run initialProbeReads,
    finalCursor, finalPairs, finalResume, finalKernels, finalReductions, finalQueued, finalSaved, append, ?_, ?_, ?_⟩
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
