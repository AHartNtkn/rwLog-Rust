import RwLogVerified.RuntimeSnapshot

/-! A native table keeps the activation ticket first assigned to its
registry slot. The ticket stays pending until its actual FIFO service,
after which its service receipt remains usable across advances. -/

namespace RwLogVerified.RuntimeActivationHistory

open Aeneas Aeneas.Std rwlog_agenda
open RuntimeAdvance (BoundaryAt NativeStep PumpReadout Runs)
open RuntimeProducer (ServiceStep ServiceView)
open RuntimeSnapshot (PublicationWrites TableRead registryTables)

variable {S Job ReductionState Key Effect Error : Type}
local notation "Row" => rwlog_answers.Answer
local notation "Work" => RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key

variable {pump : queue.Pump S (RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key) Effect Error}
  {physical : ServiceView S (RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key) Effect Error}
  {pending : S → List (queue.Ticketed (RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key))}
  {first allocated : S → U64} {rows : S → List Row}
  {wellFormed failed closed : S → Prop} {invalid : Error}
  (readout : PumpReadout pump physical pending first allocated rows wellFormed failed closed invalid)

local notation "Step" => NativeStep pump physical invalid (fun state => failed state ∨ closed state) pending rows
local notation "Boundary" => BoundaryAt physical pending first allocated wellFormed failed
local notation "Demand" => rwlog_graph.activation.Demand

private abbrev keys (state : S) : List Demand :=
  (readout.rootDispatch.subscription.tables state).val.map readout.rootDispatch.subscription.demandOf

private theorem keys_of_tables {before after : S}
    (same : registryTables readout.rootDispatch after = registryTables readout.rootDispatch before) :
    keys readout after = keys readout before := by
  simpa [keys, registryTables, List.map_map, Function.comp_def] using
    congrArg (List.map TableRead.demand) same

private abbrev activation (target : Usize) (ticket : U64) : queue.Ticketed Work :=
  ⟨ticket, .Activate target⟩

private abbrev NoActivation (waiting : List (queue.Ticketed Work)) (target : Usize) : Prop :=
  ∀ ticket, activation target ticket ∉ waiting

/-- The stored activation was the native FIFO head at a live boundary.
The suffix counts only actual successful credits from its service to
the current query snapshot. -/
def Serviced (current : S) (target : Usize) (demand : Demand) (ticket : U64) : Prop :=
  ∃ before running after event count,
    Boundary before ∧ Step before after ∧ ¬ failed after ∧
    pending before = activation target ticket :: pending running ∧
    pump.offer before = .ok (.Ready (.Activate target), running) ∧
    wellFormed running ∧
    RuntimeForwardRegistry.demand readout.rootDispatch running target = some demand ∧
    ServiceStep physical running (.Activate target) invalid (.Ok event) after ∧
    Runs (fun a b => Boundary a ∧ Step a b ∧ ¬ failed b) count after current

theorem Serviced.advance {before after : S} {target : Usize} {demand : Demand} {ticket : U64}
    (done : Serviced readout before target demand ticket)
    (boundary : Boundary before) (step : Step before after) (healthy : ¬ failed after) :
    Serviced readout after target demand ticket := by
  obtain ⟨start, running, endAt, event, count, ready, ran, noFault, front, popped, runningOk,
    named, result, rest⟩ := done
  exact ⟨start, running, endAt, event, count + 1, ready, ran, noFault, front, popped,
    runningOk, named, result, rest.snoc ⟨boundary, step, healthy⟩⟩

/-- Every occupied slot has one activation. A vacant or serviced slot has
no activation in the pending queue. -/
def At (state : S) : Prop :=
  ∀ target, match (keys readout state)[target.val]? with
  | none => NoActivation (pending state) target
  | some demand =>
    (∃ ticket, activation target ticket ∈ pending state ∧
      ∀ other, activation target other ∈ pending state → other = ticket) ∨
    (∃ ticket, Serviced readout state target demand ticket ∧ NoActivation (pending state) target)

/-- Zero owned work excludes the queued case and returns the exact service
of the first activation of this physical demand. -/
theorem At.serviced_of_idle {state : S} {target : Usize} {demand : Demand}
    (known : At readout state)
    (registered : RuntimeForwardRegistry.demand readout.rootDispatch state target = some demand)
    (idle : RuntimeProducer.Owed physical.owner target (pending state) none = 0) :
    ∃ ticket, Serviced readout state target demand ticket := by
  have has := known target
  have named : (keys readout state)[target.val]? = some demand := by
    simpa [keys, RuntimeForwardRegistry.demand, List.getElem?_map] using registered
  rw [named] at has
  rcases has with ⟨ticket, present, _⟩ | ⟨ticket, ran, _⟩
  · have excluded := (RuntimeProducer.zero_owed physical.owner target (pending state)).mp idle
    exact (excluded _ present ((readout.owns _).trans rfl)).elim
  · exact ⟨ticket, ran⟩

/-- The offered head can settle its activation and the retained suffix
can introduce activations for fresh slots. Existing slots keep their key
and cannot acquire a second activation. -/
theorem At.advance {before running after : S} {head : queue.Ticketed Work} {event : Effect}
    (known : At readout before)
    (writes : PublicationWrites readout)
    (boundary : Boundary before) (step : Step before after) (healthy : ¬ failed after)
    (front : pending before = head :: pending running)
    (popped : pump.offer before = .ok (.Ready head.work, running))
    (runningOk : wellFormed running)
    (ran : ServiceStep physical running head.work invalid (.Ok event) after)
    (admitted : RuntimeSubscription.BirthDelta (keys readout before) (keys readout after)
      (pending running) (pending after)) :
    At readout after := by
  have keeps := admitted.keeps
  obtain ⟨suffix, queued, born, source, once⟩ := admitted.agenda
  have tailKept (ticket : queue.Ticketed Work) (present : ticket ∈ pending running) :
      ticket ∈ pending before := by
    rw [front]
    exact List.mem_cons_of_mem head present
  have aligned := (boundary.2.resolve_left (fun bad => step.1 (.inl bad))).1
  rw [front] at aligned
  have noRepeat := aligned.head_not_mem_tail
  have oldKeys : keys readout running = keys readout before := by
    obtain ⟨updated, next, installed⟩ := readout.offer.installs popped
    rw [installed]
    exact keys_of_tables readout (writes.offer before updated next)
  intro target
  have earlier := known target
  cases old : (keys readout before)[target.val]? with
  | none =>
    rw [old] at earlier
    cases next : (keys readout after)[target.val]? with
    | none =>
      intro ticket member
      rw [queued, List.mem_append] at member
      rcases member with retained | fresh
      · exact earlier ticket (tailKept _ retained)
      · obtain ⟨_, demand, stored⟩ := source ticket target fresh
        simp [next] at stored
    | some demand =>
      obtain ⟨ticket, created⟩ := born target demand old next
      refine .inl ⟨ticket, queued.symm ▸ List.mem_append_right _ created, ?_⟩
      intro another member
      rw [queued, List.mem_append] at member
      rcases member with carried | fresh
      · exact (earlier another (tailKept _ carried)).elim
      · exact once target another ticket fresh created
  | some demand =>
    rw [old] at earlier
    obtain ⟨more, appended⟩ := keeps
    have occupied : (keys readout after)[target.val]? = some demand := by
      rw [← appended, List.getElem?_append_left (List.getElem?_eq_some_iff.mp old).1, old]
    rw [occupied]
    have noFresh : NoActivation suffix target := by
      intro ticket present
      have absent := (source ticket target present).1
      rw [old] at absent
      cases absent
    rcases earlier with ⟨ticket, stored, unique⟩ | ⟨ticket, done, excluded⟩
    · by_cases selected : head = activation target ticket
      · have noTail : NoActivation (pending running) target := by
          intro other member
          have same := unique other (tailKept _ member)
          subst other
          exact noRepeat (selected.symm ▸ member)
        have settled : Serviced readout after target demand ticket := by
          have named : RuntimeForwardRegistry.demand readout.rootDispatch running target = some demand := by
            have atOffer : (keys readout running)[target.val]? = some demand := oldKeys.symm ▸ old
            simpa [keys, RuntimeForwardRegistry.demand, List.getElem?_map] using atOffer
          subst head
          exact ⟨before, running, after, event, 0, boundary, step, healthy, front, popped, runningOk,
            named, ran, .zero after⟩
        refine .inr ⟨ticket, settled, ?_⟩
        intro other member
        rw [queued, List.mem_append] at member
        exact member.elim (noTail other) (noFresh other)
      · have waiting : activation target ticket ∈ pending running := by
          rw [front, List.mem_cons] at stored
          exact stored.resolve_left (fun same => selected same.symm)
        refine .inl ⟨ticket, queued.symm ▸ List.mem_append_left _ waiting, ?_⟩
        intro other member
        rw [queued, List.mem_append] at member
        exact member.elim (fun old => unique other (tailKept _ old)) (fun fresh => (noFresh other fresh).elim)
    · refine .inr ⟨ticket, done.advance readout boundary step healthy, ?_⟩
      intro other member
      rw [queued, List.mem_append] at member
      exact member.elim (fun old => excluded other (tailKept _ old)) (noFresh other)

/-- An engine rejected before registration has no activation history. -/
theorem At.vacant {state : S} (empty : keys readout state = []) (queueEmpty : pending state = []) :
    At readout state := by
  intro slot
  simp [empty, NoActivation, queueEmpty]

/-- An accepted native start provides the initial activation for slot
zero. The optional layer build ticket belongs to the controller. -/
theorem At.of_start {state : S} {demand : Demand} {build : Bool}
    {directory : readout.rootDispatch.subscription.Index}
    {result : Option Usize × core.result.Result Unit producer.ProducerError}
    (receipt : RuntimeStart.StartAt readout.rootDispatch.subscription.mapping
      readout.rootDispatch.subscription.demandOf readout.rootDispatch.subscription.initialized
      readout.consume.storage.entries demand build directory result (readout.rootDispatch.subscription.tables state)
      (readout.rootDispatch.subscription.ids state) (readout.consume.storage.debt state)
      (readout.consume.storage.storage state) (allocated state)) :
    At readout state := by
  obtain ⟨root, outcome⟩ := result
  cases root with
  | none =>
    cases outcome with
    | Ok done => cases done; exact receipt.2.elim
    | Err error =>
      cases error with
      | Invalid => exact receipt.2.elim
      | Capacity =>
        have empty := receipt.2.1
        apply At.vacant readout (by simp [keys, empty])
        exact (readout.consume.storage.aligned state).symm.trans receipt.2.2.2.2.1
  | some root =>
    cases outcome with
    | Err error => cases error <;> exact receipt.2.elim
    | Ok done =>
      cases done
      obtain ⟨_, ⟨entry, table, named, _⟩, _, _, queued, _⟩ := receipt.2
      have registry : keys readout state = [demand] := by simp [keys, table, named]
      have agenda := (readout.consume.storage.aligned state).symm.trans queued
      intro slot
      by_cases selected : slot = 0#usize
      · subst slot
        rw [registry, show (0#usize : Usize).val = 0 from rfl, List.getElem?_cons_zero]
        left
        refine ⟨0#u64, ?_, ?_⟩
        · rw [agenda]
          exact List.mem_cons_self
        · intro another present
          rw [agenda] at present
          cases build <;> simpa [RuntimeStart.startupQueue, activation] using present
      · have outside : slot.val ≠ 0 := fun zero => selected (UScalar.eq_of_val_eq (by simpa using zero))
        have absent : (keys readout state)[slot.val]? = none := by
          rw [registry]
          exact List.getElem?_eq_none_iff.mpr (by simp; omega)
        rw [absent]
        intro tick present
        rw [agenda] at present
        cases build <;> simp_all [RuntimeStart.startupQueue, activation]

end RwLogVerified.RuntimeActivationHistory
