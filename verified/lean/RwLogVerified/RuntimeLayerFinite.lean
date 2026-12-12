import RwLogVerified.GraphCompletionLayers
import RwLogVerified.RuntimeActivation
import RwLogVerified.RuntimeLocalDrain
import RwLogVerified.RuntimeFairDelivery
import RwLogVerified.RuntimeRelay
import RwLogVerified.RuntimeRegistry
import RwLogVerified.RuntimeSnapshot

/-! A completion layer's producers use the ordinary activation path. After
slot translation and key narrowing, each installed dependency still points
to a smaller finite producer on the same tape. -/

namespace RwLogVerified.RuntimeLayerFinite

open Aeneas Aeneas.Std rwlog_graph
open RwLog RwLog.Optimized RwLog.Runtime
open GraphOpenCalls
open GraphLowering (decodeInstruction)

def Earlier (nodes : List Instruction) (parent child : Nat) : Prop :=
  child < parent ∧ FiniteAt nodes child

private def InstructionWithin (nodes : List Instruction) (pc : Nat) : DecodedInstruction → Prop
  | .empty | .unit | .equation _ _ | .domain _ => True
  | .call _ _ _ => False
  | .choice left right | .both left right => Earlier nodes pc left ∧ Earlier nodes pc right
  | .hide _ body => Earlier nodes pc body

private theorem decoded_operands {nodes : List Instruction} {pc : Nat} {term : Usize → Pat}
    {plan : DecodedPlan} {decoded : DecodedInstruction} (finite : FiniteAt nodes pc)
    (reads : ∀ code, nodes[pc]? = some code →
      plan.nodes[pc]? = some (decodeInstruction term code)) (read : plan.nodes[pc]? = some decoded) :
    InstructionWithin nodes pc decoded := by
  cases finite with
  | leaf stored terminal =>
    obtain rfl := Option.some.inj (read.symm.trans (reads _ stored))
    rename_i code
    cases code <;> simp_all [InstructionWithin, LeafInstruction, decodeInstruction]
  | choice stored l r first second =>
    obtain rfl := Option.some.inj (read.symm.trans (reads _ stored))
    exact ⟨⟨l, first⟩, ⟨r, second⟩⟩
  | both stored l r first second =>
    obtain rfl := Option.some.inj (read.symm.trans (reads _ stored))
    exact ⟨⟨l, first⟩, ⟨r, second⟩⟩
  | hide stored prior inside =>
    obtain rfl := Option.some.inj (read.symm.trans (reads _ stored))
    exact ⟨prior, inside⟩

/-- A successful activation only issues dependencies at strictly smaller
producer addresses. Primitive jobs and certified empty demands issue none. -/
def ActivationWithin (nodes : List Instruction) (pc : Nat) : activation.Activation → Prop
  | .Subscribe first none => Earlier nodes pc first.demand.instruction.val
  | .Subscribe first (some second) =>
    Earlier nodes pc first.demand.instruction.val ∧ Earlier nodes pc second.demand.instruction.val
  | .Join left right => Earlier nodes pc left.instruction.val ∧ Earlier nodes pc right.instruction.val
  | .Empty | .Unit | .Equation _ _ | .Domain _ => True

theorem activation_within {nodes : List Instruction} {pc : Usize} {term : Usize → Pat}
    {plan : DecodedPlan} {M : Interp} {pattern : Nat → Pat}
    {identify : Usize → GTerm} {valid : Usize → Prop} {key : RuntimeDemand.Key}
    {event : activation.Activation} (finite : FiniteAt nodes pc.val)
    (reads : ∀ code, nodes[pc.val]? = some code →
      plan.nodes[pc.val]? = some (decodeInstruction term code))
    (active : RuntimeActivation.ActivationAt plan M pattern identify valid pc key (.Ok event)) :
    ActivationWithin nodes pc.val event := by
  cases event with
  | Empty | Unit | Equation _ _ | Domain _ => trivial
  | Subscribe first other =>
    cases other with
    | none =>
      cases route : first.route with
      | Forward =>
        simp [RuntimeActivation.ActivationAt, route] at active
      | Transport left right =>
        simp only [RuntimeActivation.ActivationAt, route] at active
        exact (decoded_operands finite reads active.1).elim
      | Hide count =>
        simp only [RuntimeActivation.ActivationAt, route] at active
        exact decoded_operands finite reads active.1
    | some second => exact decoded_operands finite reads active.2.2.2.2
  | Join left right => exact decoded_operands finite reads active.1

section NativeActivation
open Result

open RuntimeActivation (ActivationAt Effects InstalledAt SinkAt WhenOk)
open RuntimeMetadata (RawNode Grounds FullReadout KeyCertified)
open RuntimeConstructors (EmptyFlagsAt CertifiedBound)
open ConstructorSummary (Shape)
open RuntimeDemand (Key Normal)

/-- Both tape snapshots name the same instruction at an initialized
producer address. Either snapshot may precede the other in the run. -/
private theorem activation_within_prefix {prior : List Instruction} {nodes : Slice Instruction}
    {live : DecodedPlan} {M : Interp} {pattern : Nat → Pat} {terms : Slice RawNode}
    {identify : Usize → GTerm} {valid : Usize → Prop} {pc : Usize} {key : Key}
    {event : activation.Activation}
    (finite : FiniteAt prior pc.val) (address : pc.val < nodes.val.length)
    (shared : prior <+: nodes.val ∨ nodes.val <+: prior)
    (tape : RuntimeMetadata.SourceTape live pattern terms nodes)
    (active : ActivationAt live M pattern identify valid pc key (.Ok event)) :
    ActivationWithin prior pc.val event := by
  apply activation_within (term := fun id => pattern id.val) finite _ active
  intro instruction stored
  apply tape.instruction
  rcases shared with ⟨extra, appended⟩ | ⟨extra, appended⟩
  · rw [← appended, List.getElem?_append_left (List.getElem?_eq_some_iff.mp stored).1, stored]
  · rwa [← appended, List.getElem?_append_left address] at stored

/-- The native static probe lookup remains vacant for a watched finite
producer. This covers an empty probe directory, reused source addresses,
and addresses allocated beyond the original tape. -/
theorem finite_prefix_probe_absent
    {original : Slice Instruction} {prior : List Instruction} {pc : Usize}
    {term : Usize → Pat} {graphs : Nat → Optimized.Graph} {M : Interp}
    (source : GraphOpenCalls.SourceTape term graphs original.val)
    (empty : original.val[rwlog_native_graph.open_calls.EMPTY.val]? = some .Empty)
    (room : original.val.length + (1 + 5 * original.val.length) ≤ Usize.max)
    {cut : Option open_calls.Cut} {probes : List (Option open_calls.CompletionProbe)}
    (built : rwlog_native_graph.open_calls.build original = .ok cut)
    (directory : probes = (cut.map (fun cut => cut.probes.val)).getD [])
    (kept : original.val <+: prior) (finite : FiniteAt prior pc.val) :
    probes[pc.val]?.join = none := by
  rw [directory]
  cases cut with
  | none => rfl
  | some cut =>
    have checked := GraphOpenCalls.build_spec original term M graphs source empty room
    rw [built, WP.spec_ok] at checked
    obtain ⟨length, known⟩ := checked cut rfl
    exact known.no_finite_probe length kept source finite

/-- A successful native preparation of a finite producer selects the
ordinary install branch. Its child requests rank in the watched tape
even if activation and watch registration see different prefixes. -/
theorem checked_install_within_prefix {State Reader Error : Type}
    (native : activation.ActivationSink State Reader Error)
    (effects : Effects State Reader) (laws : SinkAt native effects) (before : State) (target : Usize)
    (live : DecodedPlan) (M : Interp) (pattern : Nat → Pat) (identify : Usize → GTerm)
    (valid : Usize → Prop) (terms : Slice RawNode) (nodes : Slice Instruction) (empty : Slice Bool)
    (mandatory : Slice (Option Key)) (slots : Slice demand.Slots)
    (probes : Slice (Option open_calls.CompletionProbe)) (pc : Usize) (key : Key)
    {prior : List Instruction} (finite : FiniteAt prior pc.val) (address : pc.val < nodes.val.length)
    (shared : prior <+: nodes.val ∨ nodes.val <+: prior)
    (tape : RuntimeMetadata.SourceTape live pattern terms nodes) (normal : Normal key) (ground : Grounds valid key)
    (knowledge : FullReadout (KeyCertified live identify valid) nodes mandatory.val)
    (canonical : ∀ a b, valid a → valid b → identify a = identify b → a = b)
    (label : Usize → Shape) (known : Usize → Prop)
    (bounds : EmptyFlagsAt (CertifiedBound live label known) nodes empty.val)
    (noProbe : probes.val[pc.val]?.join = none) {selected : activation.Prepared}
    (ran : activation.prepare nodes empty mandatory slots probes ⟨pc, key⟩ none = .ok (.Ok selected)) :
    ∃ event, selected = .Install event ∧ ActivationAt live M pattern identify valid pc key (.Ok event) ∧
      ActivationWithin prior pc.val event ∧
      (activation.install native before target key event ⦃ (outcome, after) =>
        WhenOk outcome fun issued => InstalledAt effects before target key event issued after ⦄) := by
  have checked := RuntimeActivation.prepare_spec live M pattern identify valid terms nodes empty mandatory
    slots probes ⟨pc, key⟩ none address tape normal ground knowledge canonical label known bounds
  rw [ran, WP.spec_ok] at checked
  cases selected with
  | Install event =>
    exact ⟨event, rfl, checked.1, activation_within_prefix finite address shared tape checked.1,
      RuntimeActivation.install_spec native effects laws before target key event⟩
  | Probe probe =>
    simp [RuntimeActivation.PreparedAt, noProbe] at checked

end NativeActivation

open rwlog_agenda.delivery (Consumer)
open RuntimeActivation (Effects InstalledAt)
open RuntimeDelivery (RegisterAt)

/-- Read the physical table and cursor selected by a returned registration. -/
structure RegistrationReadout (State Registration : Type) where
  source : Registration → Usize
  index : Registration → Usize
  demand : State → Usize → Option activation.Demand
  readers : State → Usize → List (RuntimeDelivery.Reader Consumer)

def RegisteredAt {S Registration : Type} (readout : RegistrationReadout S Registration)
    (state : S) (registration : Registration) (demand : activation.Demand) (route : Consumer) : Prop :=
  readout.demand state (readout.source registration) = some demand ∧
    ((readout.readers state (readout.source registration)).map (·.route))[(
      readout.index registration).val]? = some route

/-- The actual registration append assigns the returned cursor its
consumer route and preserves all earlier routes. -/
theorem registered_route {Route : Type} (before after : alloc.vec.Vec (RuntimeDelivery.Reader Route))
    (retained debt : Usize) (route : Route) (record : rwlog_agenda.delivery.Registered)
    (registered : RegisterAt before retained route debt (.Ok record, after)) :
    (after.val.map (·.route))[record.reader.val]? = some route ∧
      before.val.map (·.route) <+: after.val.map (·.route) := by
  obtain ⟨position, _, _, appended⟩ := registered
  rw [appended, List.map_append, List.map_singleton]
  refine ⟨?_, ⟨[route], rfl⟩⟩
  rw [position, ← List.length_map (f := fun r : RuntimeDelivery.Reader Route => r.route),
    List.getElem?_concat_length]

def subscribeRoute (target : Usize) : activation.Route → Consumer
  | .Forward => .Forward target
  | .Transport left right => .Transport target left right
  | .Hide count => .Hide target count

def joinRoute (target : Usize) (left : Bool) : Consumer :=
  if left then .JoinLeft target else .JoinRight target

def PreservesRegistrations {S Registration : Type} (readout : RegistrationReadout S Registration)
    (before after : S) : Prop :=
  ∀ receipt demand route, RegisteredAt readout before receipt demand route →
    RegisteredAt readout after receipt demand route

open RuntimeRegistry (SubscribedAt)
open Aeneas.Std.alloc.vec (Vec)

/-- Read the registered demand and reader vector from the same physical
table slots as the native subscription kernel. -/
structure RegistrationTableReadout {State Token Table : Type}
    (readout : RegistrationReadout State Token)
    (tables : State → List Table) (demandOf : Table → activation.Demand)
    (readersOf : Table → Vec (RuntimeDelivery.Reader Consumer)) : Prop where
  demand : ∀ state table, readout.demand state table = ((tables state)[table.val]?).map demandOf
  readers : ∀ state table entry, (tables state)[table.val]? = some entry →
    readout.readers state table = (readersOf entry).val

/-- A successful native subscription names its actual new reader. The
other registrations use their old physical indices, including earlier
readers on the very table that just gained a reader. -/
theorem registration_of_subscribed_at {State Token Table Row : Type}
    {readout : RegistrationReadout State Token}
    {tables : State → List Table} {demandOf : Table → activation.Demand}
    {rowsOf : Table → List Row} {closedOf : Table → Bool} {readersOf : Table → Vec (RuntimeDelivery.Reader Consumer)}
    (view : RegistrationTableReadout readout tables demandOf readersOf)
    {before after : State} {demand : activation.Demand} {route : Consumer} {token : Token}
    {receipt : rwlog_agenda.registry.Registration}
    (sourceAt : readout.source token = receipt.source) (readerAt : readout.index token = receipt.reader)
    (native : SubscribedAt demandOf rowsOf closedOf readersOf (tables before) (tables after) demand route receipt) :
    RegisteredAt readout after token demand route ∧ PreservesRegistrations readout before after := by
  obtain ⟨chosen, chosenAt, chosenDemand, actualAt, _⟩ := native.selected
  constructor
  · refine ⟨?_, ?_⟩
    · simp [sourceAt, view.demand after receipt.source, chosenAt, chosenDemand]
    · rw [sourceAt, readerAt, view.readers after receipt.source chosen chosenAt, List.getElem?_map,
        actualAt, Option.map_some]
  · intro prior demand route stored
    let slot := readout.source prior
    have oldKey : ((tables before)[slot.val]?).map demandOf = some demand :=
      (view.demand before slot).symm.trans stored.1
    obtain ⟨old, oldAt, previousDemand⟩ := Option.map_eq_some_iff.mp oldKey
    obtain ⟨current, currentAt, sameDemand, _, _, sameReaders⟩ := native.retained slot.val old oldAt
    refine ⟨?_, ?_⟩
    · rw [view.demand after slot, currentAt, Option.map_some, sameDemand, previousDemand]
    · have previousRoute := stored.2
      rw [view.readers before slot old oldAt] at previousRoute
      obtain ⟨suffix, appended⟩ := sameReaders.map (fun reader => reader.route)
      rw [view.readers after slot current currentAt, ← appended,
        List.getElem?_append_left (List.getElem?_eq_some_iff.mp previousRoute).1]
      exact previousRoute

/-- Both activation callbacks report the same native subscription
operation. The table and token projections are shared. -/
structure RegistrationLaws {S Registration : Type} (effects : Effects S Registration)
    (readout : RegistrationReadout S Registration) where
  Table : Type
  Row : Type
  tables : S → List Table
  demandOf : Table → activation.Demand
  rowsOf : Table → List Row
  closedOf : Table → Bool
  readersOf : Table → Vec (RuntimeDelivery.Reader Consumer)
  tableReadout : RegistrationTableReadout readout tables demandOf readersOf
  nativeToken : Registration → rwlog_agenda.registry.Registration
  sourceRead : ∀ token, readout.source token = (nativeToken token).source
  indexRead : ∀ token, readout.index token = (nativeToken token).reader
  nativeSubscribe : ∀ before target edge token after, effects.subscribe before target edge token after →
    SubscribedAt demandOf rowsOf closedOf readersOf (tables before) (tables after)
      edge.demand (subscribeRoute target edge.route) (nativeToken token)
  nativeJoinInput : ∀ before target demand left token after, effects.joinInput before target demand left token after →
    SubscribedAt demandOf rowsOf closedOf readersOf (tables before) (tables after)
      demand (joinRoute target left) (nativeToken token)

theorem RegistrationLaws.subscribe {S Registration : Type} {effects : Effects S Registration}
    {readout : RegistrationReadout S Registration} (laws : RegistrationLaws effects readout)
    (before : S) (target : Usize) (edge : activation.Subscription) (token : Registration) (after : S)
    (sent : effects.subscribe before target edge token after) :
    RegisteredAt readout after token edge.demand (subscribeRoute target edge.route) ∧
      PreservesRegistrations readout before after :=
  registration_of_subscribed_at laws.tableReadout (laws.sourceRead token) (laws.indexRead token)
    (laws.nativeSubscribe before target edge token after sent)

theorem RegistrationLaws.joinInput {S Registration : Type} {effects : Effects S Registration}
    {readout : RegistrationReadout S Registration} (laws : RegistrationLaws effects readout)
    (before : S) (target : Usize) (demand : activation.Demand) (left : Bool) (token : Registration) (after : S)
    (sent : effects.joinInput before target demand left token after) :
    RegisteredAt readout after token demand (joinRoute target left) ∧
      PreservesRegistrations readout before after :=
  registration_of_subscribed_at laws.tableReadout (laws.sourceRead token) (laws.indexRead token)
    (laws.nativeJoinInput before target demand left token after sent)

def installedReaders {Registration : Type} : activation.Installed Registration → List Registration
  | .Independent => []
  | .Forward first second => first :: second.toList
  | .Join left right => [left, right]

/-- Read each installed dependency at its source table and reader index.
The source key is the one routed by activation, and the consumer
belongs to the parent table that requested it. -/
theorem installed_readers_within {S Registration : Type} {effects : Effects S Registration}
    {readout : RegistrationReadout S Registration} (laws : RegistrationLaws effects readout)
    {nodes : List Instruction} {target pc : Usize} {key : RuntimeDemand.Key}
    {event : activation.Activation} {issued : activation.Installed Registration} {before after : S}
    (within : ActivationWithin nodes pc.val event)
    (installed : InstalledAt effects before target key event issued after) :
    ∀ reader ∈ installedReaders issued, ∃ demand route,
      RegisteredAt readout after reader demand route ∧ RuntimeRelay.target route = target ∧
        Earlier nodes pc.val demand.instruction.val := by
  have subscribed (edge : activation.Subscription) (receipt : Registration) (start finish : S)
      (registered : effects.subscribe start target edge receipt finish) :
      RegisteredAt readout finish receipt edge.demand (subscribeRoute target edge.route) ∧
        RuntimeRelay.target (subscribeRoute target edge.route) = target :=
    ⟨(laws.subscribe _ _ _ _ _ registered).1, by cases edge.route <;> rfl⟩
  cases event <;> cases issued <;> simp only [InstalledAt, installedReaders] at installed ⊢
  all_goals try simp only [List.not_mem_nil, false_implies, implies_true]
  case Subscribe.Forward first second firstReceipt secondReceipt =>
    cases second <;> cases secondReceipt <;> try contradiction
    · intro reader member
      have same : reader = firstReceipt := by simpa using member
      subst reader
      obtain ⟨owns, receiver⟩ := subscribed first firstReceipt before after installed
      exact ⟨_, _, owns, receiver, within⟩
    · rename_i second secondReceipt
      obtain ⟨between, firstDone, secondDone⟩ := installed
      obtain ⟨firstOwns, firstTarget⟩ := subscribed first firstReceipt before between firstDone
      obtain ⟨secondOwns, secondTarget⟩ := subscribed second secondReceipt between after secondDone
      have preserved := (laws.subscribe _ _ _ _ _ secondDone).2 _ _ _ firstOwns
      intro reader member
      rcases (show reader = firstReceipt ∨ reader = secondReceipt from by simpa using member) with rfl | rfl
      · exact ⟨_, _, preserved, firstTarget, within.1⟩
      · exact ⟨_, _, secondOwns, secondTarget, within.2⟩
  case Join.Join left right leftReceipt rightReceipt =>
    obtain ⟨between, leftDone, rightDone⟩ := installed
    obtain ⟨rightOwns, preserves⟩ := laws.joinInput _ _ _ _ _ _ rightDone
    have leftOwns := preserves _ _ _ (laws.joinInput _ _ _ _ _ _ leftDone).1
    intro reader member
    rcases (show reader = leftReceipt ∨ reader = rightReceipt from by simpa using member) with rfl | rfl
    · exact ⟨_, _, leftOwns, rfl, within.1⟩
    · exact ⟨_, _, rightOwns, rfl, within.2⟩

private theorem installed_route {S Registration : Type}
    {readout : RegistrationReadout S Registration} {state : S} {receipt : Registration}
    {demand : activation.Demand} {route : Consumer}
    (registered : RegisteredAt readout state receipt demand route)
    (readers : alloc.vec.Vec (RuntimeDelivery.Reader Consumer))
    (snapshot : readers.val = readout.readers state (readout.source receipt)) :
    ∃ current, readers.val[(readout.index receipt).val]? = some current ∧ current.route = route := by
  have located := registered.2
  rw [← snapshot, List.getElem?_map] at located
  cases atReader : readers.val[(readout.index receipt).val]? with
  | none => simp [atReader] at located
  | some current => exact ⟨current, rfl, Option.some.inj (by simpa only [atReader, Option.map_some] using located)⟩

/-- The reader indices returned by native activation identify the inputs
that stop submitting work once their finite producer prefixes drain. -/
theorem installed_inputs_stop {State Registration Row : Type}
    {readout : RegistrationReadout State Registration}
    {issued : activation.Installed Registration}
    (state : Nat → State) (installed sealed : Nat) (afterInstall : installed ≤ sealed)
    (routes : ∀ reader ∈ installedReaders issued, ∃ demand route,
      RegisteredAt readout (state installed) reader demand route)
    (readers : Nat → Nat → alloc.vec.Vec (RuntimeDelivery.Reader Consumer))
    (rows : Nat → Nat → alloc.vec.Vec Row)
    (snapshot : ∀ table, (readers installed table.val).val = readout.readers (state installed) table)
    (pending : Nat → List DeliveryInvariant.GlobalJob) (offered : Nat → Option DeliveryInvariant.GlobalJob)
    (runs : ∀ reader ∈ installedReaders issued,
      RuntimeDeliveryInvariant.NativeReaderRun (readout.source reader).val (readout.index reader)
        (fun tick => readers tick (readout.source reader).val) (fun tick => rows tick (readout.source reader).val)
        pending offered)
    (fixed : ∀ reader ∈ installedReaders issued, ∀ tick, sealed ≤ tick →
      (rows tick (readout.source reader).val).val.length = (rows sealed (readout.source reader).val).val.length) :
    ∃ horizon, sealed ≤ horizon ∧ ∀ tick, horizon ≤ tick → ∀ reader ∈ installedReaders issued,
      (∃ current, (readers tick (readout.source reader).val).val[(readout.index reader).val]? = some current ∧
        current.next.val = (rows tick (readout.source reader).val).val.length) ∧
      some ((readout.source reader).val, .consume (readout.index reader).val) ∉ pending tick ∧
      offered tick ≠ some (some ((readout.source reader).val, .consume (readout.index reader).val)) := by
  let port (reader : Registration) := ((readout.source reader).val, readout.index reader)
  let inputs := (installedReaders issued).map port
  have nativeRun source index (member : (source, index) ∈ inputs) :
      RuntimeDeliveryInvariant.NativeReaderRun source index (fun tick => readers tick source)
        (fun tick => rows tick source) pending offered := by
    obtain ⟨reader, installedAt, named⟩ := List.mem_map.mp member
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj named
    exact runs reader installedAt
  have registered source index (member : (source, index) ∈ inputs) :
      ∃ current, (readers installed source).val[index.val]? = some current := by
    obtain ⟨reader, installedAt, named⟩ := List.mem_map.mp member
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj named
    obtain ⟨_, _, receipt⟩ := routes reader installedAt
    obtain ⟨current, stored, _⟩ := installed_route receipt _ (snapshot (readout.source reader))
    exact ⟨current, stored⟩
  have frozen source index (member : (source, index) ∈ inputs) tick (afterSeal : sealed ≤ tick) :
      (rows tick source).val.length = (rows sealed source).val.length := by
    obtain ⟨reader, installedAt, named⟩ := List.mem_map.mp member
    obtain ⟨rfl, _⟩ := Prod.mk.inj named
    exact fixed reader installedAt tick afterSeal
  obtain ⟨horizon, afterSeal, quiet⟩ := RuntimeDeliveryInvariant.sealed_inputs_stop readers rows
    pending offered inputs installed sealed afterInstall nativeRun registered frozen
  exact ⟨horizon, afterSeal, fun tick past reader member =>
    quiet tick past (readout.source reader).val (readout.index reader) (List.mem_map_of_mem member)⟩

open RuntimeLocalDrain (ClosedReadPrefixes InstalledService)
open RuntimeProducer (ServiceView)
open rwlog_agenda.queue (Ticketed)
open SchedulerInvariant (Continues services_position)

/-- The first snapshot of a demand contains the activation appended by
the registry. The table keeps the same demand at that index thereafter. -/
structure ActivationQueue {S Registration Work : Type}
    (readout : RegistrationReadout S Registration) (state : Nat → S)
    (pending : Nat → List (Ticketed Work)) (activate : Work → Option Usize) : Prop where
  initial : ∀ table demand, readout.demand (state 0) table = some demand →
    ∃ job ∈ pending 0, activate job.work = some table
  created : ∀ tick table demand, readout.demand (state tick) table = none →
    readout.demand (state (tick + 1)) table = some demand →
    ∃ job ∈ pending (tick + 1), activate job.work = some table
  retained : ∀ tick table demand, readout.demand (state tick) table = some demand →
    readout.demand (state (tick + 1)) table = some demand

/-- A reader may attach after the producer's activation. FIFO service
applies to the original ticket at allocation. -/
theorem ActivationQueue.services_known_demand {S Registration Work : Type}
    {readout : RegistrationReadout S Registration} {state : Nat → S}
    {pending : Nat → List (Ticketed Work)} {offered : Nat → Option (Ticketed Work)}
    {activate : Work → Option Usize}
    (run : ActivationQueue readout state pending activate) (fifo : Continues pending offered)
    {clock : Nat} {table : Usize} {demand : activation.Demand}
    (stored : readout.demand (state clock) table = some demand) :
    ∃ tick job, offered tick = some job ∧ activate job.work = some table ∧
      readout.demand (state tick) table = some demand := by
  classical
  let found : ℕ → Prop := fun tick => readout.demand (state tick) table = some demand
  have existsDemand : ∃ tick, found tick := ⟨clock, stored⟩
  let birth := Nat.find existsDemand
  have born : readout.demand (state birth) table = some demand := Nat.find_spec existsDemand
  have queued : ∃ job ∈ pending birth, activate job.work = some table := by
    cases atTime : birth with
    | zero => exact run.initial table demand (atTime ▸ born)
    | succ previous =>
      have earlier : ¬ found previous := Nat.find_min existsDemand (by
        change previous < birth
        omega)
      have empty : readout.demand (state previous) table = none := by
        cases before : readout.demand (state previous) table with
        | none => rfl
        | some old =>
          have held := run.retained previous table old before
          have same : old = demand := Option.some.inj (held.symm.trans (atTime ▸ born))
          apply False.elim
          apply earlier
          simpa only [found, same] using before
      exact run.created previous table demand empty (atTime ▸ born)
  obtain ⟨job, member, servesTable⟩ := queued
  obtain ⟨offset, located⟩ := List.mem_iff_getElem?.mp member
  have keeps (offset : Nat) : readout.demand (state (birth + offset)) table = some demand := by
    induction offset with
    | zero => simpa using born
    | succ offset prior => exact run.retained (birth + offset) table demand prior
  exact ⟨birth + offset, job, services_position fifo birth offset located, servesTable, keeps offset⟩


/-- The finite producers use the shared native FIFO. These readouts and
local transition laws are restricted to the watched tape prefix. -/
structure FiniteRun {S Registration Work : Type} (readout : RegistrationReadout S Registration)
    (state : Nat → S) (closed : Nat → Usize → Bool) (nodes : List Instruction)
    (waiting : Nat → List Work) (services : Nat → Option Work) where
  Row : Type
  Effect : Type
  Error : Type
  Rank : Type
  order : Preorder Rank
  founded : @WellFoundedLT Rank order.toLT
  effects : Effects S Registration
  laws : RegistrationLaws effects readout
  service : ServiceView S Work Effect Error
  inputs : S → Usize → List (Usize × Usize)
  readers : Nat → Nat → alloc.vec.Vec (RuntimeDelivery.Reader Consumer)
  rows : Nat → Nat → alloc.vec.Vec Row
  pending : Nat → List (Ticketed Work)
  offered : Nat → Option (Ticketed Work)
  queueRead : ∀ tick, (pending tick).map Ticketed.work = waiting tick
  offeredRead : ∀ tick, (offered tick).map Ticketed.work = services tick
  readJob : Work → DeliveryInvariant.GlobalJob
  notices : Usize → Usize → Usize → Work
  rank : Work → Rank
  rowWork : Nat → Usize → Usize
  relay : RuntimeRelay.Effects S Row
  activate : Work → Option Usize
  activationQueue : ActivationQueue readout state pending activate
  fifo : Continues pending offered
  sourceFrame : ∀ tick source, closed tick source = true →
    closed (tick + 1) source = true ∧
      (rows (tick + 1) source.val).val.length = (rows tick source.val).val.length
  sealBit : ∀ tick table, service.closure.sealed (state tick) table = .Ok true →
    closed tick table = true
  snapshot : ∀ tick table, (readers tick table.val).val = readout.readers (state tick) table
  readerRun : ∀ tick table issued, inputs (state tick) table =
    (installedReaders issued).map (fun reader => (readout.source reader, readout.index reader)) →
    ∀ reader ∈ installedReaders issued,
      RuntimeDeliveryInvariant.NativeReaderRun (readout.source reader).val (readout.index reader)
        (fun time => readers time (readout.source reader).val) (fun time => rows time (readout.source reader).val)
        (fun time => (pending time).map (fun entry => readJob entry.work))
        (fun time => (offered time).map (fun entry => readJob entry.work))
  installation : ∀ tick table demand job,
    readout.demand (state tick) table = some demand → FiniteAt nodes demand.instruction.val →
    offered tick = some job → activate job.work = some table →
    service.owner job.work = some table ∧
      ∃ event issued before after, ActivationWithin nodes demand.instruction.val event ∧
        InstalledAt effects before table demand.key event issued after ∧
        PreservesRegistrations readout after (state (tick + 1)) ∧
        inputs (state (tick + 1)) table =
          (installedReaders issued).map (fun reader => (readout.source reader, readout.index reader))
  live : ∀ tick table (demand : activation.Demand) event issued before after,
    FiniteAt nodes demand.instruction.val →
    ActivationWithin nodes demand.instruction.val event →
    InstalledAt effects before table demand.key event issued after →
    PreservesRegistrations readout after (state (tick + 1)) →
    inputs (state (tick + 1)) table =
      (installedReaders issued).map (fun reader => (readout.source reader, readout.index reader)) →
    @InstalledService S Work Effect Error Rank Row order service state table tick
      (inputs (state (tick + 1)) table)
      (fun time source => readers time source.val) (fun time source => rows time source.val)
      closed pending offered readJob notices rank (fun time => rowWork time table) relay

/-- Native activation points to smaller producers. Under continued
successful service, their sealed prefixes drain through the live readers
and force an ordinary closure callback. -/
theorem finite_producer_seals {S Registration Work : Type}
    {readout : RegistrationReadout S Registration} {state : Nat → S}
    {closed : Nat → Usize → Bool} {nodes : List Instruction}
    {waiting : Nat → List Work} {services : Nat → Option Work}
    (run : FiniteRun readout state closed nodes waiting services)
    {clock : Nat} {table : Usize} {demand : activation.Demand}
    (stored : readout.demand (state clock) table = some demand)
    (finite : FiniteAt nodes demand.instruction.val) :
    ∃ later, clock ≤ later ∧ closed later table = true := by
  let ordering : Preorder run.Rank := run.order
  let founded : WellFoundedLT run.Rank := run.founded
  have frozen {first last : Nat} (table : Usize) (since : first ≤ last) (sealed : closed first table = true) :
      closed last table = true ∧ (run.rows last table.val).val.length = (run.rows first table.val).val.length := by
    induction since with
    | refl => exact ⟨sealed, rfl⟩
    | @step tick _ prior =>
      obtain ⟨kept, size⟩ := run.sourceFrame tick table prior.1
      exact ⟨kept, size.trans prior.2⟩
  have monotone table first last since sealed := (frozen (first := first) (last := last) table since sealed).1
  have sealedCount first last table since sealed := (frozen (first := first) (last := last) table since sealed).2
  have together (start : Nat) (readers : List Registration)
      (eventually : ∀ reader ∈ readers, ∃ tick, start ≤ tick ∧ closed tick (readout.source reader) = true) :
      ∃ tick, start ≤ tick ∧ ∀ reader ∈ readers, closed tick (readout.source reader) = true := by
    induction readers with
    | nil => exact ⟨start, le_rfl, by simp⟩
    | cons head rest ih =>
      obtain ⟨first, afterStart, firstSealed⟩ := eventually head List.mem_cons_self
      obtain ⟨last, _, restSealed⟩ := ih (fun reader member => eventually reader (List.mem_cons_of_mem _ member))
      refine ⟨max first last, afterStart.trans (Nat.le_max_left _ _), fun reader member => ?_⟩
      rcases List.mem_cons.mp member with rfl | other
      · exact monotone _ _ _ (Nat.le_max_left _ _) firstSealed
      · exact monotone _ _ _ (Nat.le_max_right _ _) (restSealed reader other)
  have finish (pc : Nat) : ∀ clock table demand, demand.instruction.val = pc →
      readout.demand (state clock) table = some demand → FiniteAt nodes pc →
      ∃ later, clock ≤ later ∧ closed later table = true := by
    induction pc using Nat.strong_induction_on with
    | h pc smaller =>
      intro clock table demand atRank stored finite
      have actual : FiniteAt nodes demand.instruction.val := atRank.symm ▸ finite
      obtain ⟨tick, job, served, activatesTable, thenStored⟩ := run.activationQueue.services_known_demand run.fifo stored
      obtain ⟨owns, event, issued, before, after, within, installed, preserved, saved⟩ :=
        run.installation tick table demand job thenStored actual served activatesTable
      have dependencies (reader : Registration) (member : reader ∈ installedReaders issued) :
          ∃ child route, RegisteredAt readout (state (tick + 1)) reader child route ∧
            RuntimeRelay.target route = table ∧ Earlier nodes demand.instruction.val child.instruction.val := by
        obtain ⟨child, route, stored, owns, earlier⟩ := installed_readers_within run.laws within installed reader member
        exact ⟨child, route, preserved _ _ _ stored, owns, earlier⟩
      have eventual : ∀ reader ∈ installedReaders issued,
          ∃ later, tick + 1 ≤ later ∧ closed later (readout.source reader) = true := by
        intro reader member
        obtain ⟨child, _, registered, _, earlier, childFinite⟩ := dependencies reader member
        exact smaller _ (earlier.trans_le atRank.le) _ _ child rfl registered.1 childFinite
      obtain ⟨settled, installedLe, allSealed⟩ := together (tick + 1) (installedReaders issued) eventual
      obtain ⟨horizon, settledBefore, quiet⟩ := installed_inputs_stop (issued := issued)
        state (tick + 1) settled installedLe (fun reader member => by
          obtain ⟨child, route, receipt, _, _⟩ := dependencies reader member
          exact ⟨child, route, receipt⟩) run.readers run.rows (run.snapshot (tick + 1))
        (fun time => (run.pending time).map (fun entry => run.readJob entry.work))
        (fun time => (run.offered time).map (fun entry => run.readJob entry.work))
        (run.readerRun (tick + 1) table issued saved)
        (fun reader member later since => sealedCount settled later _ since (allSealed reader member))
      let ports := (installedReaders issued).map (fun reader => (readout.source reader, readout.index reader))
      have prefixes : ∃ later, tick < later ∧ ∀ time, later ≤ time →
          ClosedReadPrefixes ports closed (fun time source => run.readers time source.val)
            (fun time source => run.rows time source.val) time := by
        refine ⟨horizon, by omega, ?_⟩
        intro time since input member
        obtain ⟨reader, installedReader, rfl⟩ := List.mem_map.mp member
        exact ⟨monotone _ _ _ (settledBefore.trans since) (allSealed reader installedReader),
          (quiet time since reader installedReader).1⟩
      have runs : ∀ input ∈ ports, RuntimeDeliveryInvariant.NativeReaderRun input.1.val input.2
          (fun time => run.readers time input.1.val) (fun time => run.rows time input.1.val)
          (fun time => (run.pending time).map (fun entry => run.readJob entry.work))
          (fun time => (run.offered time).map (fun entry => run.readJob entry.work)) := by
        intro input member
        obtain ⟨reader, installedReader, rfl⟩ := List.mem_map.mp member
        exact run.readerRun _ table issued saved reader installedReader
      have registered : ∀ input ∈ ports, ∃ current,
          (run.readers (tick + 1) input.1.val).val[input.2.val]? = some current ∧
            RuntimeRelay.target current.route = table := by
        intro input member
        obtain ⟨reader, installedReader, rfl⟩ := List.mem_map.mp member
        obtain ⟨_, route, receipt, own, _, _⟩ := dependencies reader installedReader
        obtain ⟨current, found, named⟩ := installed_route receipt _ (run.snapshot (tick + 1) (readout.source reader))
        exact ⟨current, found, named ▸ own⟩
      have localService := run.live tick table demand event issued before after actual within installed preserved saved
      rw [saved] at localService
      obtain ⟨later, afterActivation, sealed⟩ := RuntimeLocalDrain.installed_target_drains_to_seal
        run.service state table tick ports (fun time source => run.readers time source.val)
        (fun time source => run.rows time source.val) closed run.pending run.offered run.readJob run.fifo run.notices run.rank
        (fun time => run.rowWork time table) prefixes run.sourceFrame runs registered ⟨job, served, owns⟩ run.relay localService
      exact ⟨max clock later, Nat.le_max_left _ _,
        monotone _ _ _ (Nat.le_max_right _ _) (run.sealBit later table sealed)⟩
  exact finish demand.instruction.val clock table demand rfl stored finite

open RwLogAnswers (ColumnsAt ColumnFunctional)
open RwLogAnswers.JoinAssembly (NativeAnswer)
open RwLogAnswers.ScopeAssembly (inputRow)
open Runtime.Term (Node)
open RuntimeRowArena (decode functional_columns)
open RuntimePublication (ObservesRows)
open RuntimeRowArena (meaning)

/-- Each native row with ordered columns has a ground witness in the
universal interpretation, even if its actual guard conjunction is empty. -/
theorem row_has_top_witness (arena : Slice Node) (names : Nat → Sym) (row : NativeAnswer)
    (ordered : row.columns.val.Pairwise (fun a b => a.1.val < b.1.val)) :
    ∃ external, meaning ⊤ arena names row external := by
  classical
  let decoded := inputRow row (decode arena names row.width.val)
  have functional : ColumnFunctional decoded.columns := functional_columns _ _ ordered
  let witness : Assignment := fun _ => .sym ""
  let external : Assignment := fun slot =>
    if found : ∃ column ∈ decoded.columns, column.1 = slot then
      (Classical.choose found).2.bind witness else .sym ""
  refine ⟨external, witness, ?_, fun _ _ => Set.mem_univ _⟩
  intro column present
  have found : ∃ candidate ∈ decoded.columns, candidate.1 = column.1 := ⟨column, present, rfl⟩
  obtain ⟨member, sameSlot⟩ := Classical.choose_spec found
  change column.2.bind witness = external column.1
  simp only [external, dite_eq_left found]
  rw [functional _ present _ member sameSlot.symm]

/-- A final reference round refutes any physical row in the upper table
whose publication is sound in the universal interpretation. -/
theorem reference_final_upper_empty
    (source : alloc.vec.Vec Instruction) (root : Usize) (roots : GraphSpanDriver.Roots)
    (term : Usize → Pat) (raw : Nat → Graph) (P : Program) (q : Rel)
    (compiled : (GraphProgramDriver.decodePlan source root roots term P.sorts).SourceAt P q)
    (order : GraphLowering.Postorder source.val) (sourceAt : SourceTape term raw source.val)
    (depth : Nat)
    (final : Epoch1.Reference.roundFinal (Epoch1.ofProgram P) (Epoch1.ofRel q) depth = true)
    {nodes : List Instruction} {index : Usize} {count : Nat}
    {before after : open_calls.CompletionLayers} {probe : open_calls.CompletionProbe}
    (ready : GraphCompletionLayers.RecordedLayer term ⊤
      (GraphCompletionLayers.describedLayers source.val order term raw depth) nodes index root count
      before after (.Ready probe))
    (plan : DecodedPlan) (reads : GraphLowering.DecodesTape plan term nodes)
    (arena : Slice Node) (names : Nat → Sym) (rows : List NativeAnswer)
    (ordered : ∀ row ∈ rows, row.columns.val.Pairwise (fun a b => a.1.val < b.1.val))
    (sound : ∀ σ, ObservesRows (meaning ⊤ arena names) rows σ →
      ∃ stage, plan.DerivesWithin ⊤ stage probe.with_call.val σ) : rows = [] := by
  obtain ⟨_, _, _, partition, _, _, address, exactAt⟩ := ready
  cases rows with
  | nil => rfl
  | cons row rest =>
    have member : row ∈ row :: rest := List.mem_cons_self
    obtain ⟨σ, witness⟩ := row_has_top_witness arena names row (ordered row member)
    obtain ⟨stage, derived⟩ := sound σ ⟨row, member, witness⟩
    rw [address] at derived
    have marked := (exactAt.withCall plan reads stage σ).mp derived
    exact ((GraphCompletionLayers.compiled_layer_final source root roots term raw P q compiled
      order sourceAt ⊤ depth final σ).1 marked).elim

open RuntimeSnapshot (TableRead demandOf Observes)
open ScopedEngineCorrect (SnapshotSupported)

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
  apply reference_final_upper_empty source root roots term raw P q compiled order sourceAt
    depth final ready live reads arena names upper.rows ordered
  intro σ member
  obtain ⟨stage, _, derived⟩ := supported (demandOf identify upper) σ ⟨id, upper, registered, rfl, member⟩
  exact ⟨stage, by simpa [demandOf, address] using derived⟩

end RwLogVerified.RuntimeLayerFinite
