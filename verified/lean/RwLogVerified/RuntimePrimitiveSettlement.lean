import RwLogVerified.RuntimeComponentSettlement
import RwLogVerified.RuntimeSnapshot
import RwLogVerified.RuntimeStart
import RwLog.Runtime.PlanClosure

/-! Exact native seeds for the independent operators at a checked drain. -/

namespace RwLogVerified.RuntimePrimitiveSettlement

open Aeneas Aeneas.Std rwlog_agenda RwLog RwLog.Optimized RwLog.Runtime
open ScopedEngineCorrect DemandSemantics
open RuntimeActivationDispatch (Readout)
open RuntimeAdvance (NativeStep PumpReadout)
open RuntimeComponent (ComponentSeal TableSnapshot)
open RuntimeComponentSettlement (OperatorAt registryDemand)
open RuntimePublication (FifoBefore ObservesRows)
open RuntimeRowArena (meaning)
open RuntimeSnapshot (Observes TableRead demandOf registryTables)
open RuntimeDemand (Normal cells decodeBindings)
open RuntimeMetadata (Grounds)

section NativePrefix

private abbrev NativeWork (Job ReductionState Key : Type) :=
  RuntimeConsume.Work Job rwlog_answers.Answer (reduction.ReductionJob ReductionState) Key

variable {S Job ReductionState Key Effect Error : Type}
local notation "Row" => rwlog_answers.Answer

variable {pump : queue.Pump S (NativeWork Job ReductionState Key) Effect Error} {service : RuntimeProducer.ServiceView S (NativeWork Job ReductionState Key) Effect Error}
  {pending : S → List (queue.Ticketed (NativeWork Job ReductionState Key))} {first allocated : S → U64} {rows : S → List Row}
  {wellFormed failed closed : S → Prop} {invalid : Error}
  {readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid}

local notation "Step" => NativeStep pump service invalid (fun state => failed state ∨ closed state) pending rows


/-- A successful owned activation's seed remains on the agenda through
producer retirement and the following closure check. -/
theorem activation_seed_after_service {running after : S} {target : Usize} {resolved : Option Usize}
    {effect : Effect}
    (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)
    (ran : RuntimeProducer.ServiceStep service running (RuntimeKernelTrace.activationWork target resolved)
      invalid (.Ok effect) after) :
    ∃ raw prepared, readout.activation.demandOf running target = some raw ∧
      readout.activation.selected running raw resolved prepared ∧
      readout.activation.SelectedSeed running after target raw.key prepared := by
  have owner : service.owner (RuntimeKernelTrace.activationWork target resolved) = some target := by
    rw [readout.owns]
    cases resolved <;> rfl
  generalize output : (core.result.Result.Ok effect : core.result.Result Effect Error) = result at ran
  cases ran with
  | dispatchFailed | missingOwner | underflow => cases output
  | unowned absent _ => rw [owner] at absent; cases absent
  | @retired sentEffect sent ownerSlot _ remaining retired checked final owned dispatched _ _ installed _ checkedAt =>
    have same := Option.some.inj (owned.symm.trans owner)
    subst ownerSlot
    cases checked with
    | Err => simp [RuntimeProducer.afterCheck] at output
    | Ok done =>
      cases done
      have dispatch := (readout.activation.dispatch_spec resolved dispatched).2
      obtain ⟨_, _, receipt⟩ := dispatch
      obtain ⟨raw, prepared, demandAt, selected, seeded⟩ := receipt.selected_seed
      have kept := RuntimeRelay.closure_queue_prefix readout.publication.closeQueue checkedAt
      rw [readout.retireFrame _ _ _ _ installed |>.1] at kept
      refine ⟨raw, prepared, demandAt, selected, ?_⟩
      cases prepared with
      | Probe _ => trivial
      | Install event =>
        cases event <;> try trivial
        case Unit =>
          obtain ⟨ticket, waiting, seed⟩ := seeded
          exact ⟨ticket, kept.subset waiting, seed⟩
        case Equation _ _ => exact kept.subset seeded
        case Domain _ => exact kept.subset seeded

open Runtime.Term (Node TermAt)
open RuntimeRowArena (Captured InRow decode)
open RuntimePublication (nativeRowKey native_key_denotation)

private structure UnitPayload (M : Interp) (nodes : Slice Node) (names : Nat → Sym)
    (identify : Usize → GTerm) (key : rwlog_graph.demand.GroundKey) (row : Row) : Prop where
  captured : Captured nodes names row
  exactKey : ∀ σ, meaning M nodes names row σ ↔ Holds (decodeBindings identify key) σ

private theorem UnitPayload.extend {M : Interp} {nodes later : Slice Node} {names : Nat → Sym}
    {identify : Usize → GTerm} {key : rwlog_graph.demand.GroundKey} {row : Row}
    (payload : UnitPayload M nodes names identify key row) (kept : RwLogAnswers.PrefixAt nodes later) :
    UnitPayload M later names identify key row :=
  ⟨payload.captured.retained kept,
    fun σ => (RuntimeSnapshot.meaning_stable kept payload.captured σ).symm.trans (payload.exactKey σ)⟩

private theorem UnitPayload.same_key {M : Interp} {nodes : Slice Node} {names : Nat → Sym}
    {identify : Usize → GTerm} {key : rwlog_graph.demand.GroundKey} {row replacement : Row}
    (payload : UnitPayload M nodes names identify key row)
    (same : nativeRowKey replacement = nativeRowKey row) :
    UnitPayload M nodes names identify key replacement := by
  have shape := RuntimePublicationKey.row_key_injective same
  have width := congrArg RuntimePublicationKey.RowKey.width shape
  have columns := congrArg RuntimePublicationKey.RowKey.columns shape
  have guards := congrArg RuntimePublicationKey.RowKey.constraints shape
  change replacement.width = row.width at width
  change replacement.columns.val = row.columns.val at columns
  change replacement.constraints.val = row.constraints.val at guards
  refine ⟨?_, fun σ => (native_key_denotation M (fun w => decode nodes names w.val) same σ).trans
    (payload.exactKey σ)⟩
  intro handle present
  have fromOld : InRow row handle := by simpa [InRow, columns, guards] using present
  rw [width]
  exact payload.captured handle fromOld

/-- A Unit's exact key row is either on the shared agenda or has a
physically retained row with the same meaning. -/
inductive UnitProgress
    (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)
    (M : Interp) (arena : S → Slice Node) (names : Nat → Sym) (identify : Usize → GTerm)
    (target : Usize) (key : rwlog_graph.demand.GroundKey) (state : S) : Prop where
  | queued {stamp : U64} {held : publication.RowPublication Row} :
      (⟨stamp, .Publish target held⟩ : queue.Ticketed (NativeWork Job ReductionState Key)) ∈ pending state →
      UnitPayload M (arena state) names identify key held.row →
      UnitProgress readout M arena names identify target key state
  | retained {row : Row} :
      row ∈ (readout.publication.rows state target).val →
      UnitPayload M (arena state) names identify key row →
      UnitProgress readout M arena names identify target key state

variable {M : Interp} {arena : S → Slice Node} {names : Nat → Sym} {identify : Usize → GTerm}

theorem UnitProgress.from_seed
    {before after : S} {target : Usize} {key : rwlog_graph.demand.GroundKey}
    {ticket : queue.Ticketed (NativeWork Job ReductionState Key)}
    (seed : readout.activation.UnitSeed before target key ticket)
    (waiting : ticket ∈ pending after)
    (direct : ∀ row, row.constraints.val = [] → readout.activation.reductionState row = none)
    (unitRow : ∀ row, readout.activation.unitRow before key row →
      ∃ (Space : Type) (native : rwlog_answers.assemble.Reserve Space),
        RwLogAnswers.JoinAssembly.Reserves native ∧
        rwlog_answers.assemble.restriction native key.first key.second = .ok (.Ok row) ∧
        ∀ cell ∈ cells key, TermAt (arena after) names 0
          ⟨cell.2, 0#usize⟩ ((identify cell.2).rename Empty.elim)) :
    UnitProgress readout M arena names identify target key after := by
  cases seed with
  | publish built _ _ =>
    obtain ⟨_, _, reserves, made, handles⟩ := unitRow _ built
    have payload := RuntimeKeyRestriction.restriction_arena reserves made handles
    exact .queued waiting ⟨payload.1, payload.2 M⟩
  | reduce built reduced _ =>
    obtain ⟨_, native, reserves, made, _⟩ := unitRow _ built
    have shape := RuntimeKeyRestriction.restriction_spec native reserves key.first key.second
    rw [made, WP.spec_ok] at shape
    rw [direct _ (shape _ rfl).2.2.2] at reduced
    cases reduced

private theorem UnitProgress.publication_step
    {before running after : S} {target : Usize} {key : rwlog_graph.demand.GroundKey}
    {held : publication.RowPublication Row} {effect : Effect}
    (covered : UnitPayload M (arena before) names identify key held.row)
    (kept : RwLogAnswers.PrefixAt (arena before) (arena after))
    (ran : RuntimeProducer.ServiceStep service running (.Publish target held) invalid (.Ok effect) after) :
    UnitProgress readout M arena names identify target key after := by
  let decoder : Row → Assignment → Prop := fun row _ => nativeRowKey row = nativeRowKey held.row
  let observed : Nat → Set Assignment := fun _ _ =>
    ∃ row ∈ (readout.publication.rows after target).val, nativeRowKey row = nativeRowKey held.row
  have owner : service.owner (.Publish target held) = some target := by rw [readout.owns]; rfl
  obtain ⟨step, _, action⟩ := readout.publication.serviced (state := fun _ => after) (tick := 0)
    owner ran decoder (fun _ => True) observed (fun _ _ => rfl)
    (fun _ _ same _ => by simp [decoder, same]) (fun _ accepted => accepted)
  cases step with
  | Cell _ next =>
    obtain ⟨path, waiting⟩ := action
    obtain ⟨⟨stamp, _⟩, queued, rfl⟩ := List.mem_map.mp waiting
    exact .queued queued (covered.extend kept)
  | Skip next =>
    obtain ⟨⟨stamp, _⟩, queued, rfl⟩ := List.mem_map.mp action
    exact .queued queued (covered.extend kept)
  | Finish =>
    obtain ⟨row, retained, same⟩ := @action (fun _ => Term.sym "") trivial
    exact .retained retained ((covered.extend kept).same_key same)

/-- Recover a successful service from one actual healthy credit. A
successful query may become closed at this credit. -/
private theorem successful_credit
    (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)
    {before after : S}
    (ready : RuntimeAdvance.BoundaryAt service pending first allocated wellFormed failed before)
    (healthy : ¬ failed after) (step : Step before after) :
    ∃ head running effect, pending before = head :: pending running ∧
      pump.offer before = .ok (.Ready head.work, running) ∧ pending running <+: pending after ∧
      RuntimeProducer.ServiceStep service running head.work invalid (.Ok effect) after := by
  obtain ⟨live, head, running, outcome, sent, front, offered, _, serviced, returned, kept, _, called⟩ := step
  cases outcome with
  | Err fault =>
    have offer := readout.offer.offers before ready.1 (ready.2.resolve_left fun failed => live (.inl failed))
    rw [offered, WP.spec_ok] at offer
    have ran := RuntimeProducer.service_spec readout.handler running head.work invalid offer.1.1 (readout.owns head.work)
    rw [← readout.runs, called, WP.spec_ok] at ran
    obtain ⟨⟨effect, latched⟩, _⟩ := returned
    have ended := readout.latch sent fault ran.1
    rw [latched, WP.spec_ok] at ended
    exact (healthy ended.2.1).elim
  | Ok effect => exact ⟨head, running, effect, front, offered, kept, returned ▸ serviced⟩

/-- One healthy pump credit either leaves the ticket on the FIFO,
advances its exact publication cursor, or retains its unit row. -/
theorem UnitProgress.step {before after : S} {target : Usize} {key : rwlog_graph.demand.GroundKey}
    (progress : UnitProgress readout M arena names identify target key before)
    (ready : RuntimeAdvance.BoundaryAt service pending first allocated wellFormed failed before)
    (healthy : ¬ failed after) (actual : Step before after)
    (kept : RwLogAnswers.PrefixAt (arena before) (arena after))
    (grows : (readout.publication.rows before target).val <+: (readout.publication.rows after target).val) :
    UnitProgress readout M arena names identify target key after := by
  cases progress with
  | queued waiting covered =>
    obtain ⟨head, running, effect, front, _, tail, serviced⟩ := successful_credit readout ready healthy actual
    rw [front, List.mem_cons] at waiting
    rcases waiting with same | later
    · subst head
      exact UnitProgress.publication_step covered kept serviced
    · exact .queued (tail.subset later) (covered.extend kept)
  | retained rowAt covered => exact .retained (grows.subset rowAt) (covered.extend kept)

theorem UnitProgress.operator_at_idle {plan : DecodedPlan} {tables : TableSnapshot}
    {demand : Usize → Demand} {state : S} {target : Usize} {raw : rwlog_graph.activation.Demand}
    (progress : UnitProgress readout M arena names identify target raw.key state)
    (idle : RuntimeProducer.Owed RuntimeProducer.workOwner target (pending state) none = 0)
    {entry : TableRead}
    (stored : (registryTables readout.rootDispatch state)[target.val]? = some entry)
    (readRows : (readout.publication.rows state target).val = entry.rows)
    (same : entry.demand = raw) (named : demand target = demandOf identify entry) :
    OperatorAt plan M tables demand (Observes M names identify (arena state)
      (registryTables readout.rootDispatch state)) target .unit := by
  cases progress with
  | queued waiting _ =>
    exact ((RuntimeProducer.zero_owed RuntimeProducer.workOwner target _).mp idle _ waiting rfl).elim
  | retained rowAt covered =>
    apply OperatorAt.unit
    intro σ keyed
    have holds : Holds (decodeBindings identify raw.key) σ := by simpa [named, demandOf, same] using keyed
    exact ⟨target.val, entry, stored, named.symm, _, readRows ▸ rowAt, (covered.exactKey σ).mpr holds⟩

private theorem independent_preparation {plan : DecodedPlan} {M : Interp} {pattern : Nat → Pat}
    {identify : Usize → GTerm} {valid : Usize → Prop} {raw : rwlog_graph.activation.Demand}
    {probe : Option rwlog_graph.open_calls.CompletionProbe} {prepared : rwlog_graph.activation.Prepared}
    (instruction : plan.nodes[raw.instruction.val]? = some .unit ∨ plan.nodes[raw.instruction.val]? = some .empty)
    (checked : RuntimeActivation.PreparedAt plan M pattern identify valid raw none probe (.Ok prepared)) :
    (prepared = .Install .Empty ∧ EmptyDemand plan M (registryDemand identify raw)) ∨
      prepared = .Install .Unit := by
  have other {op : DecodedInstruction} (found : plan.nodes[raw.instruction.val]? = some op)
      (notUnit : op ≠ .unit) (notEmpty : op ≠ .empty) : False :=
    instruction.elim (fun unit => notUnit (Option.some.inj (found.symm.trans unit)))
      (fun empty => notEmpty (Option.some.inj (found.symm.trans empty)))
  cases prepared with
  | Probe selected =>
    obtain ⟨_, _, _, _, join⟩ := checked
    exact (other join.1 (by nofun) (by nofun)).elim
  | Install event =>
    have activated : RuntimeActivation.ActivationAt plan M pattern identify valid raw.instruction raw.key (.Ok event) :=
      checked.1
    cases event with
    | Empty => exact .inl ⟨rfl, activated⟩
    | Unit => exact .inr rfl
    | Equation _ _ => exact (other activated (by nofun) (by nofun)).elim
    | Domain _ => exact (other activated (by nofun) (by nofun)).elim
    | Join _ _ => exact (other activated.1 (by nofun) (by nofun)).elim
    | Subscribe edge second =>
      cases second with
      | some _ => exact (other activated.2.2.2.2 (by nofun) (by nofun)).elim
      | none =>
        cases route : edge.route with
        | Forward => simp [RuntimeActivation.ActivationAt, route] at activated
        | Hide _ =>
          simp only [RuntimeActivation.ActivationAt, route] at activated
          exact (other activated.1 (by nofun) (by nofun)).elim
        | Transport _ _ =>
          simp only [RuntimeActivation.ActivationAt, route] at activated
          exact (other activated.1 (by nofun) (by nofun)).elim

private theorem empty_extend {before after : DecodedPlan} {demand : Demand}
    (empty : EmptyDemand before M demand) (tape : before.nodes.toList <+: after.nodes.toList)
    (closedTape : before.ReferencesClosed) (inside : demand.pc < before.nodes.size) :
    EmptyDemand after M demand := by
  rintro depth σ ⟨holds, derived⟩
  exact empty depth σ ⟨holds, derived.restrict tape closedTape inside⟩

/-- Physical reads for the first activation of an independent table.
The tape preparation and built key row come from that offered callback. -/
structure ActivationReads
    (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)
    (plan : S → DecodedPlan) (arena : S → Slice Node) (names : Nat → Sym) (identify : Usize → GTerm)
    (before after : S) (target : Usize) (raw : rwlog_graph.activation.Demand) : Prop where
  demand : ∀ running, pump.offer before = .ok (.Ready (.Activate target), running) →
    readout.activation.demandOf running target = some raw
  prepare : ∀ running prepared, pump.offer before = .ok (.Ready (.Activate target), running) →
    readout.activation.selected running raw none prepared →
    ∃ fields : RuntimeActivation.PrepareReadout (plan before) identify,
      raw.instruction.val < fields.nodes.val.length ∧ Normal raw.key ∧ Grounds fields.valid raw.key ∧
      rwlog_graph.activation.prepare fields.nodes fields.empty fields.mandatory fields.slots fields.probes
        raw none = .ok (.Ok prepared)
  unitRow : ∀ running row, pump.offer before = .ok (.Ready (.Activate target), running) →
    readout.activation.unitRow running raw.key row →
    ∃ (Space : Type) (native : rwlog_answers.assemble.Reserve Space),
      RwLogAnswers.JoinAssembly.Reserves native ∧
      rwlog_answers.assemble.restriction native raw.key.first raw.key.second = .ok (.Ok row) ∧
      ∀ cell ∈ cells raw.key, TermAt (arena after) names 0
        ⟨cell.2, 0#usize⟩ ((identify cell.2).rename Empty.elim)
  direct : ∀ row, row.constraints.val = [] → readout.activation.reductionState row = none

/-- The existing native publication projections already identify the
first activation's demand, exact plan preparation, and assembled key row. -/
theorem ActivationReads.of_sources {plan : S → DecodedPlan} {sorts : Sorts}
    (sources : RuntimeSnapshot.PublicationSources readout plan sorts arena names identify)
    (writes : RuntimeSnapshot.PublicationWrites readout)
    {before after : S} {target : Usize} {entry : TableRead}
    (ready : wellFormed before)
    (stored : (registryTables readout.rootDispatch before)[target.val]? = some entry)
    (kept : RwLogAnswers.PrefixAt (arena before) (arena after))
    (direct : ∀ row, row.constraints.val = [] → readout.activation.reductionState row = none) :
    ActivationReads readout plan arena names identify before after target entry.demand := by
  have demand (running : S) (offered : pump.offer before = .ok (.Ready (.Activate target), running)) :
      readout.activation.demandOf running target = some entry.demand := by
    obtain ⟨updated, next, installed⟩ := readout.offer.installs offered
    rw [sources.activationDemand, installed, writes.offer before updated next, stored]
    rfl
  refine ⟨demand, ?_, ?_, direct⟩
  · intro running prepared offered selected
    exact sources.activation before running target entry.demand none prepared ready offered
      (demand running offered) selected
  · intro running row _ built
    obtain ⟨space, native, reserves, made, handles⟩ :=
      sources.unitRow before running entry.demand.key row ready built
    exact ⟨space, native, reserves, made, fun cell member => RwLogAnswers.TermAt.stable kept (handles cell member)⟩

/-- An independent producer starts with its first physical activation,
then certifies native pruning or follows its Unit publication. -/
inductive IndependentProgress
    (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)
    (plan : S → DecodedPlan) (M : Interp) (arena : S → Slice Node) (names : Nat → Sym) (identify : Usize → GTerm)
    (target : Usize) (raw : rwlog_graph.activation.Demand) (state : S) : Prop where
  | waiting {stamp : U64} :
      (⟨stamp, .Activate target⟩ : queue.Ticketed (NativeWork Job ReductionState Key)) ∈ pending state →
      IndependentProgress readout plan M arena names identify target raw state
  | pruned : EmptyDemand (plan state) M (registryDemand identify raw) →
      IndependentProgress readout plan M arena names identify target raw state
  | unit : UnitProgress readout M arena names identify target raw.key state →
      IndependentProgress readout plan M arena names identify target raw state

private theorem IndependentProgress.activated {before running after : S}
    {plan : S → DecodedPlan} {target : Usize} {raw : rwlog_graph.activation.Demand} {effect : Effect}
    (reads : ActivationReads readout plan arena names identify before after target raw)
    (instruction : (plan before).nodes[raw.instruction.val]? = some .unit ∨
      (plan before).nodes[raw.instruction.val]? = some .empty)
    (tape : (plan before).nodes.toList <+: (plan after).nodes.toList)
    (closedTape : (plan before).ReferencesClosed)
    (inside : raw.instruction.val < (plan before).nodes.size)
    (offered : pump.offer before = .ok (.Ready (.Activate target), running))
    (ran : RuntimeProducer.ServiceStep service running (.Activate target) invalid (.Ok effect) after) :
    IndependentProgress readout plan M arena names identify target raw after := by
  obtain ⟨demand, prepared, known, selected, seeded⟩ :=
    activation_seed_after_service (resolved := none) readout ran
  have same := Option.some.inj (known.symm.trans (reads.demand running offered))
  subst demand
  obtain ⟨fields, pc, normal, ground, called⟩ := reads.prepare running prepared offered selected
  have checked := fields.selected (M := M) (resolved := none) pc normal ground called
  rcases independent_preparation instruction checked with ⟨_, excluded⟩ | unit
  · exact .pruned (empty_extend excluded tape closedTape inside)
  · subst prepared
    obtain ⟨ticket, waiting, seed⟩ := seeded
    exact .unit (UnitProgress.from_seed seed waiting reads.direct (fun row built => reads.unitRow running row offered built))

/-- Update the independent operator's obligation through the actual
FIFO credit, including the first owned activation. -/
theorem IndependentProgress.step {before after : S} {plan : S → DecodedPlan} {target : Usize}
    {raw : rwlog_graph.activation.Demand}
    (progress : IndependentProgress readout plan M arena names identify target raw before)
    (ready : RuntimeAdvance.BoundaryAt service pending first allocated wellFormed failed before)
    (healthy : ¬ failed after) (actual : Step before after)
    (reads : ActivationReads readout plan arena names identify before after target raw)
    (instruction : (plan before).nodes[raw.instruction.val]? = some .unit ∨
      (plan before).nodes[raw.instruction.val]? = some .empty)
    (tape : (plan before).nodes.toList <+: (plan after).nodes.toList)
    (closedTape : (plan before).ReferencesClosed)
    (kept : RwLogAnswers.PrefixAt (arena before) (arena after))
    (grows : (readout.publication.rows before target).val <+: (readout.publication.rows after target).val) :
    IndependentProgress readout plan M arena names identify target raw after := by
  have inside : raw.instruction.val < (plan before).nodes.size :=
    instruction.elim (fun code => (Array.getElem?_eq_some_iff.mp code).1)
      (fun code => (Array.getElem?_eq_some_iff.mp code).1)
  cases progress with
  | waiting onQueue =>
    obtain ⟨head, _, _, front, offered, tail, serviced⟩ := successful_credit readout ready healthy actual
    rw [front, List.mem_cons] at onQueue
    rcases onQueue with same | later
    · subst head
      exact IndependentProgress.activated reads instruction tape closedTape inside offered serviced
    · exact .waiting (tail.subset later)
  | pruned empty => exact .pruned (empty_extend empty tape closedTape inside)
  | unit row => exact .unit (row.step ready healthy actual kept grows)

/-- Apply one native credit to an occupied independent producer using
the same publication fields that track the live registry. -/
theorem IndependentProgress.step_registered {before after : S} {plan : S → DecodedPlan} {sorts : Sorts}
    {target : Usize} {entry : TableRead}
    (progress : IndependentProgress readout plan sorts.interp arena names identify target entry.demand before)
    (sources : RuntimeSnapshot.PublicationSources readout plan sorts arena names identify)
    (writes : RuntimeSnapshot.PublicationWrites readout)
    (stored : (registryTables readout.rootDispatch before)[target.val]? = some entry)
    (ready : RuntimeAdvance.BoundaryAt service pending first allocated wellFormed failed before)
    (healthy : ¬ failed after) (actual : Step before after)
    (instruction : (plan before).nodes[entry.demand.instruction.val]? = some .unit ∨
      (plan before).nodes[entry.demand.instruction.val]? = some .empty)
    (tape : (plan before).nodes.toList <+: (plan after).nodes.toList)
    (closedTape : (plan before).ReferencesClosed)
    (kept : RwLogAnswers.PrefixAt (arena before) (arena after))
    (direct : ∀ row, row.constraints.val = [] → readout.activation.reductionState row = none) :
    ∃ current, (registryTables readout.rootDispatch after)[target.val]? = some current ∧
      current.demand = entry.demand ∧
      IndependentProgress readout plan sorts.interp arena names identify target current.demand after := by
  obtain ⟨current, found, same, monotone⟩ := writes.retains_slot actual target.val entry stored
  have grows : (readout.publication.rows before target).val <+: (readout.publication.rows after target).val := by
    rw [writes.readRows before target entry stored, writes.readRows after target current found]
    exact monotone
  have next := progress.step ready healthy actual (ActivationReads.of_sources sources writes ready.1 stored kept direct)
    instruction tape closedTape kept grows
  exact ⟨current, found, same, same.symm ▸ next⟩

/-- A checked idle independent table has discharged its actual first
activation and any publication successors. -/
theorem IndependentProgress.operator_at_idle {plan : S → DecodedPlan} {tables : TableSnapshot}
    {demand : Usize → Demand} {state : S} {target : Usize} {raw : rwlog_graph.activation.Demand}
    (progress : IndependentProgress readout plan M arena names identify target raw state)
    (idle : RuntimeProducer.Owed RuntimeProducer.workOwner target (pending state) none = 0)
    {entry : TableRead}
    (stored : (registryTables readout.rootDispatch state)[target.val]? = some entry)
    (readRows : (readout.publication.rows state target).val = entry.rows)
    (same : entry.demand = raw) (named : demand target = demandOf identify entry)
    {op : DecodedInstruction} (independent : op = .unit ∨ op = .empty) :
    OperatorAt (plan state) M tables demand (Observes M names identify (arena state)
      (registryTables readout.rootDispatch state)) target op := by
  rcases independent with rfl | rfl
  · cases progress with
    | waiting queued =>
      exact ((RuntimeProducer.zero_owed RuntimeProducer.workOwner target _).mp idle _ queued rfl).elim
    | pruned empty =>
      apply OperatorAt.pruned
      rw [named]
      simpa [demandOf, registryDemand, same] using empty
    | unit row => exact row.operator_at_idle idle stored readRows same named
  · exact .empty

/-- Every occupied independent slot carries its own native progress. -/
def SlotsAt (plan : S → DecodedPlan) (M : Interp) (state : S) : Prop :=
  ∀ (target : Usize) (entry : TableRead),
    (registryTables readout.rootDispatch state)[target.val]? = some entry →
    ((plan state).nodes[entry.demand.instruction.val]? = some .unit ∨
      (plan state).nodes[entry.demand.instruction.val]? = some .empty) →
    IndependentProgress readout plan M arena names identify target entry.demand state

theorem SlotsAt.of_start {state : S} {plan : S → DecodedPlan}
    {key : rwlog_graph.activation.Demand} {build : Bool} {directory : readout.rootDispatch.subscription.Index}
    {result : Option Usize × core.result.Result Unit producer.ProducerError}
    (receipt : RuntimeStart.StartAt readout.rootDispatch.subscription.mapping
      readout.rootDispatch.subscription.demandOf readout.rootDispatch.subscription.initialized
      readout.consume.storage.entries key build directory result (readout.rootDispatch.subscription.tables state)
      (readout.rootDispatch.subscription.ids state) (readout.consume.storage.debt state)
      (readout.consume.storage.storage state) (allocated state)) :
    SlotsAt (readout := readout) (arena := arena) (names := names) (identify := identify) plan M state := by
  obtain ⟨root, outcome⟩ := result
  intro target entry stored _
  cases root with
  | none =>
    cases outcome with
    | Ok done => cases done; exact receipt.2.elim
    | Err error =>
      cases error with
      | Invalid => exact receipt.2.elim
      | Capacity =>
        have empty := receipt.2.1
        simp [registryTables, empty] at stored
  | some root =>
    cases outcome with
    | Err error => cases error <;> exact receipt.2.elim
    | Ok done =>
      cases done
      obtain ⟨_, ⟨raw, tables, _, _⟩, _, _, queued, _⟩ := receipt.2
      have zero : target.val = 0 := by
        have inside := (List.getElem?_eq_some_iff.mp stored).1
        simpa [registryTables, tables] using inside
      have selected : target = 0#usize := UScalar.eq_of_val_eq (by simpa using zero)
      subst target
      apply IndependentProgress.waiting (stamp := 0#u64)
      rw [(readout.consume.storage.aligned state).symm.trans queued]
      exact List.mem_cons_self

theorem SlotsAt.advance {before after : S} {plan : S → DecodedPlan} {sorts : Sorts}
    (known : SlotsAt (readout := readout) (arena := arena) (names := names) (identify := identify)
      plan sorts.interp before)
    (sources : RuntimeSnapshot.PublicationSources readout plan sorts arena names identify)
    (writes : RuntimeSnapshot.PublicationWrites readout)
    (ready : RuntimeAdvance.BoundaryAt service pending first allocated wellFormed failed before)
    (healthy : ¬ failed after) (actual : Step before after)
    (tape : (plan before).nodes.toList <+: (plan after).nodes.toList)
    (closedTape : (plan before).ReferencesClosed)
    (kept : RwLogAnswers.PrefixAt (arena before) (arena after))
    (direct : ∀ row, row.constraints.val = [] → readout.activation.reductionState row = none)
    (address : ∀ (target : Usize) (entry : TableRead),
      (registryTables readout.rootDispatch before)[target.val]? = some entry →
      entry.demand.instruction.val < (plan before).nodes.size)
    (fresh : ∀ (target : Usize) demand, (readout.rootDispatch.subscription.keys before)[target.val]? = none →
      (readout.rootDispatch.subscription.keys after)[target.val]? = some demand →
      ∃ id, (⟨id, .Activate target⟩ : queue.Ticketed (NativeWork Job ReductionState Key)) ∈ pending after) :
    SlotsAt (readout := readout) (arena := arena) (names := names) (identify := identify) plan sorts.interp after := by
  intro target entry stored instruction
  cases old : (registryTables readout.rootDispatch before)[target.val]? with
  | none =>
    have absent : (readout.rootDispatch.subscription.keys before)[target.val]? = none := by
      unfold registryTables at old
      revert old
      simp only [RuntimeSubscription.Readout.keys, List.getElem?_map]
      cases (readout.rootDispatch.subscription.tables before).val[target.val]? <;> simp
    have present : (readout.rootDispatch.subscription.keys after)[target.val]? = some entry.demand := by
      simpa [RuntimeSubscription.Readout.keys, registryTables, List.getElem?_map, Function.comp_def] using
        congrArg (Option.map TableRead.demand) stored
    obtain ⟨_, enqueued⟩ := fresh target entry.demand absent present
    exact .waiting enqueued
  | some prior =>
    obtain ⟨current, currentAt, same, _⟩ := writes.retains_slot actual target.val prior old
    have currentIs := Option.some.inj (currentAt.symm.trans stored)
    subst current
    have sameCode : (plan after).nodes[entry.demand.instruction.val]? =
        (plan before).nodes[prior.demand.instruction.val]? := by
      rw [same, ← Array.getElem?_toList, ← Array.getElem?_toList]
      obtain ⟨suffix, extended⟩ := tape
      rw [← extended, List.getElem?_append_left (by simpa using address target prior old)]
    rw [sameCode] at instruction
    obtain ⟨next, nextAt, _, progress⟩ :=
      (known target prior old instruction).step_registered sources writes old ready healthy actual
        instruction tape closedTape kept direct
    simpa [Option.some.inj (nextAt.symm.trans stored)] using progress

end NativePrefix

end RwLogVerified.RuntimePrimitiveSettlement
