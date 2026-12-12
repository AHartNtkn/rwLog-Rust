import RwLogVerified.GraphCompletionLayers
import RwLogVerified.RuntimeActivation
import RwLogVerified.RuntimeCompletion
import RwLogVerified.RuntimeFairDelivery
import RwLogVerified.RuntimeRelay
import RwLogVerified.RuntimeSnapshot

/-! A completion layer's producers use the ordinary activation path. After
slot translation and key narrowing, each installed dependency still points
to a smaller finite producer on the same tape. -/

namespace RwLogVerified.RuntimeLayerFinite

open Aeneas Aeneas.Std rwlog_graph
open RwLog RwLog.Optimized RwLog.Runtime
open GraphOpenCalls
open GraphLowering (DecodesTape decodeInstruction)

def Earlier (nodes : List Instruction) (parent child : Nat) : Prop :=
  child < parent ∧ FiniteAt nodes child

private def InstructionWithin (nodes : List Instruction) (pc : Nat) : DecodedInstruction → Prop
  | .empty | .unit | .equation _ _ | .domain _ => True
  | .call _ _ _ => False
  | .choice left right | .both left right => Earlier nodes pc left ∧ Earlier nodes pc right
  | .hide _ body => Earlier nodes pc body

private theorem decoded_operands {nodes : List Instruction} {pc : Nat} {term : Usize → Pat}
    {plan : DecodedPlan} {decoded : DecodedInstruction} (finite : FiniteAt nodes pc)
    (reads : DecodesTape plan term nodes) (read : plan.nodes[pc]? = some decoded) :
    InstructionWithin nodes pc decoded := by
  cases finite with
  | leaf stored terminal =>
    obtain rfl := Option.some.inj (read.symm.trans (reads _ _ stored))
    rename_i code
    cases code <;> simp_all [InstructionWithin, LeafInstruction, decodeInstruction]
  | choice stored l r first second =>
    obtain rfl := Option.some.inj (read.symm.trans (reads _ _ stored))
    exact ⟨⟨l, first⟩, ⟨r, second⟩⟩
  | both stored l r first second =>
    obtain rfl := Option.some.inj (read.symm.trans (reads _ _ stored))
    exact ⟨⟨l, first⟩, ⟨r, second⟩⟩
  | hide stored prior inside =>
    obtain rfl := Option.some.inj (read.symm.trans (reads _ _ stored))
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
    (reads : DecodesTape plan term nodes)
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

/-- A successful native callback records the source selected by the keyed
registry and the reader index returned by registration. A second
registration keeps those entries, even when it uses the same table. -/
structure RegistrationLaws {S Registration : Type} (effects : Effects S Registration)
    (readout : RegistrationReadout S Registration) : Prop where
  subscribe : ∀ before target edge receipt after, effects.subscribe before target edge receipt after →
    RegisteredAt readout after receipt edge.demand (subscribeRoute target edge.route) ∧
      PreservesRegistrations readout before after
  joinInput : ∀ before target demand left receipt after, effects.joinInput before target demand left receipt after →
    RegisteredAt readout after receipt demand (joinRoute target left) ∧
      PreservesRegistrations readout before after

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
    {term : Usize → Pat} {plan : DecodedPlan} {M : Interp} {pattern : Nat → Pat}
    {identify : Usize → GTerm} {valid : Usize → Prop}
    (finite : FiniteAt nodes pc.val) (reads : DecodesTape plan term nodes)
    (active : RuntimeActivation.ActivationAt plan M pattern identify valid pc key (.Ok event))
    (installed : InstalledAt effects before target key event issued after) :
    ∀ reader ∈ installedReaders issued, ∃ demand route,
      RegisteredAt readout after reader demand route ∧ RuntimeRelay.target route = target ∧
        Earlier nodes pc.val demand.instruction.val := by
  have within := activation_within finite reads active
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

open rwlog_agenda.completion (InputProgress can_close)

/-- The reader indices returned by native activation identify the inputs
that stop submitting work once their finite producer prefixes drain. -/
theorem installed_inputs_stop {State Registration Row : Type}
    {effects : Effects State Registration} {readout : RegistrationReadout State Registration}
    (laws : RegistrationLaws effects readout)
    {nodes : List Instruction} {target pc : Usize} {key : RuntimeDemand.Key}
    {event : activation.Activation} {issued : activation.Installed Registration} {before : State}
    {term : Usize → Pat} {plan : DecodedPlan} {M : Interp} {pattern : Nat → Pat}
    {identify : Usize → GTerm} {valid : Usize → Prop}
    (finite : FiniteAt nodes pc.val) (reads : DecodesTape plan term nodes)
    (active : RuntimeActivation.ActivationAt plan M pattern identify valid pc key (.Ok event))
    (state : Nat → State) (installed sealed : Nat) (afterInstall : installed ≤ sealed)
    (activation : InstalledAt effects before target key event issued (state installed))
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
    obtain ⟨_, _, receipt, _, _, _⟩ :=
      installed_readers_within laws finite reads active activation reader installedAt
    have located := receipt.2
    rw [← snapshot, List.getElem?_map] at located
    cases atReader : (readers installed (readout.source reader).val).val[(readout.index reader).val]? with
    | none => simp [atReader] at located
    | some current => exact ⟨current, rfl⟩
  have frozen source index (member : (source, index) ∈ inputs) tick (afterSeal : sealed ≤ tick) :
      (rows tick source).val.length = (rows sealed source).val.length := by
    obtain ⟨reader, installedAt, named⟩ := List.mem_map.mp member
    obtain ⟨rfl, _⟩ := Prod.mk.inj named
    exact fixed reader installedAt tick afterSeal
  obtain ⟨horizon, afterSeal, quiet⟩ := RuntimeDeliveryInvariant.sealed_inputs_stop readers rows
    pending offered inputs installed sealed afterInstall nativeRun registered frozen
  exact ⟨horizon, afterSeal, fun tick past reader member =>
    quiet tick past (readout.source reader).val (readout.index reader) (List.mem_map_of_mem member)⟩

/-- Finite tape rank reduces sealing to the local scheduler obligations.
Once the installed inputs seal, the trace either has sealed the table or
reaches a local check with settled readers and row work. -/
theorem finite_producer_seals {S Registration Row : Type} {effects : Effects S Registration}
    {readout : RegistrationReadout S Registration} (laws : RegistrationLaws effects readout)
    {nodes : List Instruction} {term : Usize → Pat} {plan : DecodedPlan} {M : Interp}
    {pattern : Nat → Pat} {identify : Usize → GTerm} {valid : Usize → Prop}
    (reads : DecodesTape plan term nodes) (state : Nat → S) (sealed : Nat → Usize → Prop)
    (inputs : S → Usize → List (Usize × Usize))
    (checking : Nat → Usize → Usize → Bool → InputProgress → InputProgress → Prop)
    (monotone : ∀ table first last, first ≤ last → sealed first table → sealed last table)
    (readers : Nat → Nat → alloc.vec.Vec (RuntimeDelivery.Reader Consumer))
    (rows : Nat → Nat → alloc.vec.Vec Row)
    (snapshot : ∀ tick table, (readers tick table.val).val = readout.readers (state tick) table)
    (pending : Nat → List DeliveryInvariant.GlobalJob) (offered : Nat → Option DeliveryInvariant.GlobalJob)
    (readerRun : ∀ tick table issued, inputs (state tick) table =
      (installedReaders issued).map (fun reader => (readout.source reader, readout.index reader)) →
      ∀ reader ∈ installedReaders issued,
        RuntimeDeliveryInvariant.NativeReaderRun (readout.source reader).val (readout.index reader)
          (fun time => readers time (readout.source reader).val) (fun time => rows time (readout.source reader).val)
          pending offered)
    (sealedCount : ∀ first last table, first ≤ last → sealed first table →
      (rows last table.val).val.length = (rows first table.val).val.length)
    (activates : ∀ clock table demand,
      readout.demand (state clock) table = some demand → FiniteAt nodes demand.instruction.val →
      ∃ tick, clock ≤ tick ∧ (sealed tick table ∨
        ∃ event issued,
          RuntimeActivation.ActivationAt plan M pattern identify valid demand.instruction demand.key (.Ok event) ∧
          InstalledAt effects (state tick) table demand.key event issued (state (tick + 1)) ∧
          inputs (state (tick + 1)) table =
            (installedReaders issued).map (fun reader => (readout.source reader, readout.index reader))))
    (locallyDrains : ∀ installed settled table issued, installed ≤ settled →
      inputs (state installed) table =
        (installedReaders issued).map (fun reader => (readout.source reader, readout.index reader)) →
      (∀ reader ∈ installedReaders issued, sealed settled (readout.source reader)) →
      (∀ tick, settled ≤ tick → ∀ reader ∈ installedReaders issued,
        (∃ current, (readers tick (readout.source reader).val).val[(readout.index reader).val]? = some current ∧
          current.next.val = (rows tick (readout.source reader).val).val.length) ∧
        some ((readout.source reader).val, .consume (readout.index reader).val) ∉ pending tick ∧
        offered tick ≠ some (some ((readout.source reader).val, .consume (readout.index reader).val))) →
      ∃ tick, settled ≤ tick ∧ (sealed tick table ∨
        ∃ pending join left right, checking tick table pending join left right ∧
          RuntimeCompletion.Ready pending.val join left right))
    (serviceClose : ∀ tick table pending join left right, checking tick table pending join left right →
      can_close pending join left right = .ok true → sealed (tick + 1) table)
    {clock : Nat} {table : Usize} {demand : activation.Demand}
    (stored : readout.demand (state clock) table = some demand)
    (finite : FiniteAt nodes demand.instruction.val) :
    ∃ later, clock ≤ later ∧ sealed later table := by
  have together (start : Nat) (readers : List Registration)
      (eventually : ∀ reader ∈ readers, ∃ tick, start ≤ tick ∧ sealed tick (readout.source reader)) :
      ∃ tick, start ≤ tick ∧ ∀ reader ∈ readers, sealed tick (readout.source reader) := by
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
      ∃ later, clock ≤ later ∧ sealed later table := by
    induction pc using Nat.strong_induction_on with
    | h pc smaller =>
      intro clock table demand rank stored finite
      have actual : FiniteAt nodes demand.instruction.val := rank.symm ▸ finite
      obtain ⟨tick, clockLe, already | ⟨event, issued, active, installed, saved⟩⟩ :=
        activates clock table demand stored actual
      · exact ⟨tick, clockLe, already⟩
      have dependencies := installed_readers_within laws actual reads active installed
      have eventual : ∀ reader ∈ installedReaders issued,
          ∃ later, tick + 1 ≤ later ∧ sealed later (readout.source reader) := by
        intro reader member
        obtain ⟨child, _, registered, _, earlier, childFinite⟩ := dependencies reader member
        exact smaller _ (earlier.trans_le rank.le) _ _ child rfl registered.1 childFinite
      obtain ⟨settled, installedLe, allSealed⟩ := together (tick + 1) (installedReaders issued) eventual
      obtain ⟨horizon, settledBefore, quiet⟩ := installed_inputs_stop laws actual reads active
        state (tick + 1) settled installedLe installed readers rows (snapshot (tick + 1)) pending offered
        (readerRun (tick + 1) table issued saved)
        (fun reader member later since => sealedCount settled later _ since (allSealed reader member))
      obtain ⟨later, settledLe, already | ⟨pending, join, left, right, seen, ready⟩⟩ :=
        locallyDrains (tick + 1) horizon table issued (installedLe.trans settledBefore) saved
          (fun reader member => monotone _ _ _ settledBefore (allSealed reader member)) quiet
      · exact ⟨later, by omega, already⟩
      have computed : can_close pending join left right = .ok true := by
        have checked := RuntimeCompletion.can_close_spec pending join left right
        cases tested : can_close pending join left right using Result.cases with
        | ret answer =>
          rw [tested, WP.spec_ok] at checked
          exact congrArg Result.ok (checked.mpr ready)
        | vis effect next =>
          rw [tested, WP.spec_vis] at checked
          exact checked.elim
        | div =>
          rw [tested, WP.spec_div] at checked
          exact checked.elim
      exact ⟨later + 1, by omega, serviceClose later table pending join left right seen computed⟩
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
    (plan : DecodedPlan) (reads : DecodesTape plan term nodes)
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
