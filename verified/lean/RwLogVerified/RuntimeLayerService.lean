import RwLogVerified.GraphCompletionLayers
import RwLogVerified.RuntimeLayerFinite
import RwLogVerified.RuntimeRootCompletion
import RwLogVerified.RuntimeControllerFrame

/-! A finite source layer completes on the shared FIFO when service continues.
The proof uses the extracted controller's reschedule and watch effects and
the native layer builder's tape receipts. -/

namespace RwLogVerified.RuntimeLayerService

open Aeneas Aeneas.Std
open RwLog RwLog.Optimized RwLog.Runtime SchedulerInvariant
open rwlog_graph GraphOpenCalls GraphCompletionLayers RuntimeRootCompletion
open rwlog_agenda.completion (RootPhase)
open RuntimeLayerFinite (RegistrationReadout RegisteredAt RegistrationTableReadout registration_of_subscribed_at)

/-- A controller watch installs one reader on the keyed producer and its
table and cursor still identify that registration after the phase write
and any remaining work in the dispatch. -/
def InstalledWatch {S Registration : Type} (readout : RegistrationReadout S Registration)
    (before dispatched after : S) (root instruction source : Usize) : Prop :=
  ∃ receipt demand rootDemand, readout.source receipt = source ∧
    readout.demand before root = some rootDemand ∧
    demand.instruction = instruction ∧ demand.key = rootDemand.key ∧
    RegisteredAt readout dispatched receipt demand (.Probe root) ∧
    RegisteredAt readout after receipt demand (.Probe root)

/-- The graph step has one physical result. Its proof relates that same
result to each guard interpretation. -/
theorem recorded_step_all_interpretations
    (state : open_calls.CompletionLayers) (nodes : alloc.vec.Vec Instruction)
    (original : List Instruction) (order : GraphLowering.Postorder original)
    (ports : Slice (Option cut_scope.Ports)) (root : Usize) (term : Usize → Pat) (raw : Nat → Graph)
    (source : SourceTape term raw original) (callPorts : CallPortsAt term original ports.val)
    (targets : GraphLowering.CallTargetsAt original) (count : ports.val.length = original.length)
    (rootInside : root.val < ports.val.length) (depth : Nat)
    (known : ∀ M, DescribedStateAt original order term raw M depth nodes.val state)
    (room : nodes.val.length + 16 ≤ Usize.max)
    {done : open_calls.LayerStep} {next : open_calls.CompletionLayers} {after : alloc.vec.Vec Instruction}
    (ran : rwlog_native_graph.open_calls.CompletionLayers.step state nodes ports root = .ok (some done, next, after)) :
    ∀ M, RecordedLayer term M (describedLayers original order term raw depth)
      after.val state.current.len root ports.val.length state next done.progress ∧
      DescribedStateAt original order term raw M
        (match done.progress with | .Working => depth | .Ready _ => depth + 1) after.val next := by
  intro M
  have checked := step_described_spec state nodes original order ports root term raw M depth
    source callPorts targets count rootInside (known M) room
  rw [ran, WP.spec_ok] at checked
  obtain ⟨actual, same, _, recorded, nextState⟩ := checked
  obtain rfl := Option.some.inj same
  exact ⟨recorded, nextState⟩

private theorem common_ready_split {term : Usize → Pat} {graphs : Nat → Graph}
    {nodes : List Instruction} {index root : Usize} {count : Nat}
    {before after : open_calls.CompletionLayers} {probe : open_calls.CompletionProbe}
    (recorded : ∀ M, RecordedLayer term M graphs nodes index root count before after (.Ready probe)) :
    ∃ partition, probe.without_calls = partition.without_calls ∧ probe.with_call = partition.with_call ∧
      ∀ M, SplitAt term M nodes (graphs root.val) partition := by
  obtain ⟨_, _, _, partition, stored, retained, upper, _⟩ := recorded ⊤
  refine ⟨partition, retained, upper, fun M => ?_⟩
  obtain ⟨_, _, _, second, read, _, _, split⟩ := recorded M
  obtain rfl := Option.some.inj (stored.symm.trans read)
  exact split

open rwlog_agenda.delivery (Consumer)
open rwlog_agenda.queue (Ticketed)
open RuntimeDelivery (Reader)
open RuntimeProducer (ProbeSubscribedAt)
open RuntimeRelay (SealAt)
open RuntimeLocalDrain (NoticeRun retained_route)

/-- Queue and dispatch projections for both native ways a watched source
notifies the root. Each callback receipt uses its actual dispatch snapshots. -/
structure WatchNoticeRun {State Work Registration : Type} (view : Effects State)
    (readout : RegistrationReadout State Registration) (state : Nat → State) (root : Usize)
    (waiting : Nat → List Work) (offered : Nat → Option Work) (checked : Nat → Prop) where
  Error : Type
  Job : Type
  Publish : Type
  Reduce : Type
  Key : Type
  Queue : Type
  entries : Queue → List (Ticketed (rwlog_agenda.producer.Work Job Publish Reduce Key))
  nativeQueue : State → Queue
  probe : State → Option rwlog_agenda.completion.ComponentProbe
  allocated : State → U64
  work : rwlog_agenda.producer.Work Job Publish Reduce Key → Work
  Table : Type
  Row : Type
  tables : State → List Table
  demandOf : Table → activation.Demand
  rowsOf : Table → List Row
  closedOf : Table → Bool
  readersOf : Table → alloc.vec.Vec (Reader Consumer)
  tableReadout : RegistrationTableReadout readout tables demandOf readersOf
  closedRead : ∀ snapshot source entry, (tables snapshot)[source.val]? = some entry →
    view.closed snapshot source = closedOf entry
  pending : State → List (Ticketed Work)
  nativeRead : ∀ snapshot, pending snapshot =
    (entries (nativeQueue snapshot)).map (fun entry => ⟨entry.ticket, work entry.work⟩)
  closeReaders : Usize → Usize → Usize → Work
  readers : State → Usize → Slice (Reader Consumer)
  closure : RuntimeCompletion.ClosureView State Error
  checkIn : Nat → Usize → State
  checkOut : Nat → Usize → State
  queueRead : ∀ tick, (pending (state tick)).map (·.work) = waiting tick
  readback : ∀ snapshot source, readout.readers snapshot source = (readers snapshot source).val
  sourceSealed : ∀ tick source,
    view.closed (state tick) source = false → view.closed (state (tick + 1)) source = true →
    ∃ sealIn sealOut count allocated next,
      view.closed sealIn source = false ∧
      count.val = (readers sealIn source).val.length ∧
      ((readers (state tick) source).val.map (·.route)) <+: ((readers sealIn source).val.map (·.route)) ∧
      ((readers sealIn source).val.map (·.route)) <+: ((readers (state (tick + 1)) source).val.map (·.route)) ∧
      SealAt closeReaders source count (view.rowWork sealIn source) (view.closed sealIn source)
        (pending sealIn) (pending sealOut) allocated next (.Ok ()) (view.closed sealOut source) ∧
      (pending sealOut) <+: pending (state (tick + 1))
  checkCloseOffered : ∀ tick, offered tick = some (work (.CheckClose root)) →
    RuntimeCompletion.ClosureStep closure (checkIn tick root) root (.Ok ()) (checkOut tick root)
  closeReadersRun : ∀ source,
    NoticeRun (fun tick => readers (state tick) source) (fun tick => view.closed (state tick) source)
      waiting offered (closeReaders source)
      (fun tick target => RuntimeCompletion.ClosureStep closure (checkIn tick target) target (.Ok ()) (checkOut tick target))
  rootChecked : ∀ tick, RuntimeCompletion.ClosureStep closure (checkIn tick root) root (.Ok ()) (checkOut tick root) →
    checked tick

/-- One native probe registration and the physical frame of the rest of its
dispatch. When the root stays open, the epilogue cannot seal the watched
source. The selected demand and reader array survive either way. -/
def WatchNoticeRun.WatchAt {State Work Registration : Type}
    {view : Effects State} {readout : RegistrationReadout State Registration}
    {state : Nat → State} {root : Usize} {waiting : Nat → List Work}
    {offered : Nat → Option Work} {checked : Nat → Prop}
    (run : WatchNoticeRun view readout state root waiting offered checked)
    (before dispatched after : State) (instruction source : Usize) : Prop :=
  ∃ token receipt rootDemand, readout.demand before root = some rootDemand ∧
    readout.source token = receipt.source ∧ readout.index token = receipt.reader ∧ receipt.source = source ∧
    ProbeSubscribedAt run.demandOf run.rowsOf run.closedOf run.readersOf run.entries
      (run.tables before) (run.tables dispatched) ⟨instruction, rootDemand.key⟩ root receipt
      (run.probe before) (run.nativeQueue dispatched) (run.allocated dispatched) ∧
    (∀ old, (run.tables dispatched)[source.val]? = some old →
      ∃ retained, (run.tables after)[source.val]? = some retained ∧
        run.demandOf retained = run.demandOf old ∧ run.readersOf retained = run.readersOf old ∧
        (view.closed after root = false → run.closedOf retained = run.closedOf old)) ∧
    run.pending dispatched <+: run.pending after

/-- The native success chooses the producer with the root's key and puts
the exact probe cursor in its reader array. The enclosing phase write and
closure epilogue retain those two slots. -/
theorem WatchNoticeRun.WatchAt.installed {State Work Registration : Type}
    {view : Effects State} {readout : RegistrationReadout State Registration}
    {state : Nat → State} {root : Usize} {waiting : Nat → List Work}
    {offered : Nat → Option Work} {checked : Nat → Prop}
    {run : WatchNoticeRun view readout state root waiting offered checked}
    {before dispatched after : State} {instruction source : Usize}
    (watch : run.WatchAt before dispatched after instruction source) :
    InstalledWatch readout before dispatched after root instruction source := by
  obtain ⟨token, receipt, rootDemand, rootRead, tokenSource, tokenReader, sourceAt, subscribed, frame, _⟩ := watch
  let requested : activation.Demand := ⟨instruction, rootDemand.key⟩
  have registered : RegisteredAt readout dispatched token requested (.Probe root) :=
    (registration_of_subscribed_at run.tableReadout (before := before) (after := dispatched)
      tokenSource tokenReader subscribed.1).1
  obtain ⟨old, oldAt, _, _, _⟩ := subscribed.1.selected
  rw [sourceAt] at oldAt
  obtain ⟨current, currentAt, sameDemand, sameReaders, _⟩ := frame old oldAt
  have keptDemand : readout.demand after source = readout.demand dispatched source := by
    rw [run.tableReadout.demand after source, run.tableReadout.demand dispatched source,
      currentAt, oldAt, Option.map_some, Option.map_some, sameDemand]
  have keptReaders : readout.readers after source = readout.readers dispatched source := by
    rw [run.tableReadout.readers after source current currentAt,
      run.tableReadout.readers dispatched source old oldAt, sameReaders]
  have labelled := tokenSource.trans sourceAt
  refine ⟨token, requested, rootDemand, labelled, rootRead, rfl, rfl, registered, ?_⟩
  exact ⟨by rw [labelled, keptDemand, ← labelled]; exact registered.1,
    by rw [labelled, keptReaders, ← labelled]; exact registered.2⟩

structure BuildRun {State Work Registration : Type} (view : Effects State)
    (readout : RegistrationReadout State Registration)
    (state running : Nat → State) (phase : State → RootPhase)
    (layers : State → open_calls.CompletionLayers) (tape : State → List Instruction)
    (rootTable rootInstruction : Usize) (original : List Instruction) (order : GraphLowering.Postorder original)
    (term : Usize → Pat) (raw : Nat → Graph)
    (waiting : Nat → List Work) (offered : Nat → Option Work) (build : Work)
    {checked : Nat → Prop} (notifications : WatchNoticeRun view readout state rootTable waiting offered checked) : Prop where
  fifo : Continues waiting offered
  frame : ∀ tick, phase (state tick) = .Build → offered tick ≠ some build →
    phase (state (tick + 1)) = .Build ∧ layers (state (tick + 1)) = layers (state tick) ∧
      tape (state (tick + 1)) = tape (state tick)
  offeredFrame : ∀ tick, offered tick = some build →
    tape (running tick) = tape (state tick) ∧ layers (running tick) = layers (state tick)
  service : ∀ tick, phase (state tick) = .Build → offered tick = some build →
    ∃ dispatched, BuiltAt view (running tick) rootTable (phase (state (tick + 1))) dispatched ∧
      tape (state (tick + 1)) = tape dispatched ∧ layers (state (tick + 1)) = layers dispatched ∧
      (∀ extended, view.scheduleBuild extended dispatched → build ∈ waiting (tick + 1)) ∧
      (∀ extended instruction source, view.watch extended rootTable instruction source dispatched →
        notifications.WatchAt extended dispatched (state (tick + 1)) instruction source)
  extend : ∀ depth before ready after,
    (∀ M, DescribedStateAt original order term raw M depth (tape before) (layers before)) →
    view.extend before ready after →
    ∃ completed,
      (ready = match completed with
        | .Working => none
        | .Ready probe => some (probe.with_call, probe.without_calls)) ∧
      ∀ M, RecordedLayer term M (describedLayers original order term raw depth) (tape after)
        (layers before).current.len rootInstruction original.length (layers before) (layers after) completed ∧
        DescribedStateAt original order term raw M
          (match completed with | .Working => depth | .Ready _ => depth + 1) (tape after) (layers after)
  rescheduled : ∀ extended after, view.scheduleBuild extended after →
    tape after = tape extended ∧ layers after = layers extended
  watched : ∀ before target instruction source after, view.watch before target instruction source after →
    tape after = tape before ∧ layers after = layers before

variable {State Work Registration : Type} {view : Effects State}
variable {readout : RegistrationReadout State Registration}
variable {state running : Nat → State} {phase : State → RootPhase}
variable {layers : State → open_calls.CompletionLayers} {tape : State → List Instruction}
variable {rootTable rootInstruction : Usize} {original : List Instruction}
variable {order : GraphLowering.Postorder original} {term : Usize → Pat} {raw : Nat → Graph}
variable {waiting : Nat → List Work} {offered : Nat → Option Work} {build : Work}

private theorem first_service {Job : Type} {waiting : Nat → List Job} {offered : Nat → Option Job}
    (fifo : Continues waiting offered) {start : Nat} {job : Job} (queued : job ∈ waiting start) :
    ∃ offset, offered (start + offset) = some job ∧
      ∀ earlier, earlier < offset → offered (start + earlier) ≠ some job := by
  classical
  obtain ⟨offset, atPosition⟩ := List.getElem?_of_mem queued
  have finite : ∃ j, offered (start + j) = some job :=
    ⟨offset, services_position fifo start offset atPosition⟩
  exact ⟨Nat.find finite, Nat.find_spec finite, fun earlier before => Nat.find_min finite before⟩

private theorem BuildRun.next_build {checked : Nat → Prop}
    {notifications : WatchNoticeRun view readout state rootTable waiting offered checked}
    (run : BuildRun view readout state running phase layers tape rootTable rootInstruction
      original order term raw waiting offered build notifications)
    {start : Nat} (building : phase (state start) = .Build) (queued : build ∈ waiting start) :
    ∃ tick, start ≤ tick ∧ offered tick = some build ∧
      phase (state tick) = .Build ∧ layers (state tick) = layers (state start) ∧
        tape (state tick) = tape (state start) := by
  obtain ⟨first, served, earliest⟩ := first_service run.fifo queued
  have unchanged : ∀ j, j ≤ first →
      phase (state (start + j)) = .Build ∧ layers (state (start + j)) = layers (state start) ∧
        tape (state (start + j)) = tape (state start) := by
    intro j bound
    induction j with
    | zero => simpa using building
    | succ j ih =>
      have before := ih (by omega)
      have unserved : offered (start + j) ≠ some build := earliest j (by omega)
      obtain ⟨samePhase, sameLayer, sameTape⟩ := run.frame (start + j) before.1 unserved
      exact ⟨by simpa only [Nat.add_assoc] using samePhase,
        by simpa only [Nat.add_assoc] using sameLayer.trans before.2.1,
        by simpa only [Nat.add_assoc] using sameTape.trans before.2.2⟩
  exact ⟨start + first, by omega, served, unchanged first (Nat.le_refl _)⟩

/-- Servicing a queued build finishes this layer in a finite number of
dispatches, regardless of other packets appended behind its build tickets. -/
theorem BuildRun.pending_layer_reaches_test {checked : Nat → Prop}
    {notifications : WatchNoticeRun view readout state rootTable waiting offered checked}
    (run : BuildRun view readout state running phase layers tape rootTable rootInstruction
      original order term raw waiting offered build notifications)
    {start depth : Nat} (building : phase (state start) = .Build) (queued : build ∈ waiting start)
    (described : ∀ M, DescribedStateAt original order term raw M depth (tape (state start)) (layers (state start))) :
    ∃ tick, start ≤ tick ∧ ∃ extended dispatched probe source,
      phase (state (tick + 1)) = .Test source probe.without_calls ∧
      view.watch extended rootTable probe.with_call source dispatched ∧
      notifications.WatchAt extended dispatched (state (tick + 1)) probe.with_call source ∧
      tape (state (tick + 1)) = tape extended ∧
      ∀ M, RecordedLayer term M (describedLayers original order term raw depth) (tape extended)
        (layers (running tick)).current.len rootInstruction original.length (layers (running tick))
        (layers extended) (.Ready probe) ∧
      DescribedStateAt original order term raw M (depth + 1) (tape (state (tick + 1))) (layers (state (tick + 1))) := by
  let left (atTick : Nat) := original.length - (layers (state atTick)).current.val.length
  have finish (remaining : Nat) : ∀ atTick, left atTick = remaining →
      phase (state atTick) = .Build → build ∈ waiting atTick →
      (∀ M, DescribedStateAt original order term raw M depth (tape (state atTick)) (layers (state atTick))) →
      ∃ tick, atTick ≤ tick ∧ ∃ extended dispatched probe source,
        phase (state (tick + 1)) = .Test source probe.without_calls ∧
        view.watch extended rootTable probe.with_call source dispatched ∧
        notifications.WatchAt extended dispatched (state (tick + 1)) probe.with_call source ∧
        tape (state (tick + 1)) = tape extended ∧
        ∀ M, RecordedLayer term M (describedLayers original order term raw depth) (tape extended)
          (layers (running tick)).current.len rootInstruction original.length (layers (running tick))
          (layers extended) (.Ready probe) ∧
        DescribedStateAt original order term raw M (depth + 1) (tape (state (tick + 1))) (layers (state (tick + 1))) := by
    induction remaining using Nat.strong_induction_on with
    | h remaining smaller =>
      intro atTick remainingAt current registered known
      have within := (known ⊤).position
      obtain ⟨tick, afterStart, offer, active, same, sameTape⟩ := run.next_build current registered
      obtain ⟨runningTape, runningLayers⟩ := run.offeredFrame tick offer
      have native (M : Interp) :
          DescribedStateAt original order term raw M depth (tape (running tick)) (layers (running tick)) := by
        simpa only [runningTape, runningLayers, same, sameTape] using known M
      obtain ⟨dispatched, built, finalTape, finalLayers, queuedNext, registeredWatch⟩ := run.service tick active offer
      obtain ⟨extended, ready, grown, action⟩ := built
      obtain ⟨progress, result, checkedLayer⟩ := run.extend depth _ _ _ native grown
      cases progress with
      | Working =>
        subst ready
        obtain ⟨newPhase, schedule⟩ := action
        obtain ⟨keptTape, keptLayers⟩ := run.rescheduled extended dispatched schedule
        have kept := finalLayers.trans keptLayers
        have tapeKept := finalTape.trans keptTape
        have pending := queuedNext extended schedule
        have grew := (checkedLayer ⊤).1.2.1
        have cursor : (layers (running tick)).current.len.val =
            (layers (state atTick)).current.val.length := by
          simp [runningLayers, same]
        have earlier : left (tick + 1) < remaining := by
          simp only [left, kept, grew, cursor] at *
          omega
        obtain ⟨final, finalAt, rest⟩ := smaller _ earlier _ rfl newPhase pending
          (fun M => by simpa only [tapeKept, kept] using (checkedLayer M).2)
        exact ⟨final, by omega, rest⟩
      | Ready probe =>
        subst ready
        obtain ⟨source, newPhase, watch⟩ := action
        obtain ⟨keptTape, keptLayers⟩ := run.watched _ _ _ _ _ watch
        exact ⟨tick, afterStart, extended, dispatched, probe, source, newPhase, watch,
          registeredWatch extended probe.with_call source watch, finalTape.trans keptTape,
          fun M => ⟨(checkedLayer M).1,
            by simpa only [finalTape, finalLayers, keptTape, keptLayers] using (checkedLayer M).2⟩⟩
  exact finish (left start) start rfl building queued described

structure CopyRun {State Work : Type} (view : Effects State)
    (state running : Nat → State) (phase : State → RootPhase) (root : Usize)
    (waiting : Nat → List Work) (offered : Nat → Option Work) (copy : Work) : Prop where
  fifo : ∀ tick source index limit head rest, phase (state tick) = .Copy source index limit →
    waiting tick = head :: rest → offered tick = some head ∧ FifoStep (waiting tick) head (waiting (tick + 1))
  frame : ∀ tick source index limit, phase (state tick) = .Copy source index limit →
    offered tick ≠ some copy → phase (state (tick + 1)) = .Copy source index limit
  service : ∀ tick source index limit, phase (state tick) = .Copy source index limit →
    offered tick = some copy →
    ∃ dispatched, CopiedAt view (running tick) root source index limit (phase (state (tick + 1))) dispatched ∧
      ∀ published, view.scheduleCopy published root dispatched → copy ∈ waiting (tick + 1)

def PrefixSubmitted {State : Type} (view : Effects State) (state : Nat → State)
    (root source first limit : Usize) (start drained : Nat) : Prop :=
  ∀ row : Usize, first.val ≤ row.val → row.val < limit.val →
    ∃ tick, start ≤ tick ∧ tick < drained ∧
      ∃ published, view.publish (state tick) root source row published

/-- Each submitted row records the copy ticket and cursor that actually
served it, so native publication can recover the same dispatch. -/
def PrefixServiced {State Work : Type} (view : Effects State)
    (state running : Nat → State) (phase : State → RootPhase) (offered : Nat → Option Work) (copy : Work)
    (root source first limit : Usize) (start drained : Nat) : Prop :=
  ∀ row : Usize, first.val ≤ row.val → row.val < limit.val →
    ∃ tick, start ≤ tick ∧ tick < drained ∧ offered tick = some copy ∧
      phase (state tick) = .Copy source row limit ∧
      ∃ published, view.publish (running tick) root source row published

theorem PrefixServiced.submitted {State Work : Type} {view : Effects State}
    {state running : Nat → State} {phase : State → RootPhase} {offered : Nat → Option Work} {copy : Work}
    {root source first limit : Usize} {start drained : Nat}
    (serviced : PrefixServiced view state running phase offered copy root source first limit start drained) :
    PrefixSubmitted view running root source first limit start drained := by
  intro row fromFirst atLimit
  obtain ⟨tick, since, before, _, _, submitted⟩ := serviced row fromFirst atLimit
  exact ⟨tick, since, before, submitted⟩

private theorem CopyRun.next_copy {State Work : Type} {view : Effects State}
    {state running : Nat → State} {phase : State → RootPhase} {root : Usize}
    {waiting : Nat → List Work} {offered : Nat → Option Work} {copy : Work}
    (run : CopyRun view state running phase root waiting offered copy) {start : Nat} {source index limit : Usize}
    (copying : phase (state start) = .Copy source index limit) (queued : copy ∈ waiting start) :
    ∃ tick, start ≤ tick ∧ offered tick = some copy ∧ phase (state tick) = .Copy source index limit := by
  classical
  obtain ⟨offset, positioned⟩ := List.getElem?_of_mem queued
  have finds (offset : Nat) : ∀ start, (waiting start)[offset]? = some copy →
      phase (state start) = .Copy source index limit →
      ∃ tick, start ≤ tick ∧ offered tick = some copy ∧ phase (state tick) = .Copy source index limit := by
    induction offset with
    | zero =>
      intro start positioned copying
      cases current : waiting start with
      | nil => simp [current] at positioned
      | cons head rest =>
        have same : head = copy := by simpa [current] using positioned
        exact ⟨start, le_rfl, same ▸ (run.fifo start source index limit head rest copying current).1, copying⟩
    | succ offset ih =>
      intro start positioned copying
      cases current : waiting start with
      | nil => simp [current] at positioned
      | cons head rest =>
        obtain ⟨seen, suffix, added, before, after⟩ := run.fifo start source index limit head rest copying current
        have sameTail := (List.cons.inj (before.symm.trans current)).2
        subst suffix
        by_cases same : head = copy
        · exact ⟨start, le_rfl, same ▸ seen, copying⟩
        · have notYet : offered start ≠ some copy := fun served => same (Option.some.inj (seen.symm.trans served))
          have within : rest[offset]? = some copy := by simpa [current] using positioned
          have stillQueued : (waiting (start + 1))[offset]? = some copy := by
            rw [after, List.getElem?_append_left (List.getElem?_eq_some_iff.mp within).1, within]
          obtain ⟨later, reached, served, ready⟩ := ih (start + 1) stillQueued
            (run.frame start source index limit copying notYet)
          exact ⟨later, by omega, served, ready⟩
  exact finds offset start positioned copying

/-- Copy service reaches the drain phase after every member of the captured
prefix has been submitted to the existing publication path. -/
theorem CopyRun.services_prefix {State Work : Type} {view : Effects State}
    {state running : Nat → State} {phase : State → RootPhase} {root : Usize}
    {waiting : Nat → List Work} {offered : Nat → Option Work} {copy : Work}
    (run : CopyRun view state running phase root waiting offered copy) {start : Nat} {source index limit : Usize}
    (copying : phase (state start) = .Copy source index limit) (queued : copy ∈ waiting start) :
    ∃ drained, start < drained ∧ phase (state drained) = .Drain ∧
      offered (drained - 1) = some copy ∧
      PrefixServiced view state running phase offered copy root source index limit start drained := by
  let remaining (index : Usize) := limit.val - index.val
  have finish (fuel : Nat) : ∀ start index, remaining index = fuel →
      phase (state start) = .Copy source index limit → copy ∈ waiting start →
      ∃ drained, start < drained ∧ phase (state drained) = .Drain ∧
        offered (drained - 1) = some copy ∧
        PrefixServiced view state running phase offered copy root source index limit start drained := by
    induction fuel using Nat.strong_induction_on with
    | h fuel smaller =>
      intro start index amount copying queued
      obtain ⟨tick, later, served, ready⟩ := run.next_copy copying queued
      obtain ⟨dispatched, service, nextQueued⟩ :=
        run.service tick source index limit ready served
      by_cases inside : index.val < limit.val
      · simp only [CopiedAt, inside, ↓reduceIte] at service
        obtain ⟨published, wrote, continued⟩ := service
        by_cases more : index.val + 1 < limit.val
        · simp only [more, ↓reduceIte] at continued
          obtain ⟨after, successor, nextPhase, schedule⟩ := continued
          have reduced : remaining after < fuel := by
            dsimp [remaining] at amount ⊢
            omega
          obtain ⟨drained, endAt, completed, lastCopy, copied⟩ := smaller _ reduced (tick + 1) after rfl
            nextPhase (nextQueued published schedule)
          refine ⟨drained, by omega, completed, lastCopy, fun row needed atLimit => ?_⟩
          by_cases equal : row.val = index.val
          · have same := UScalar.eq_of_val_eq equal
            subst row
            exact ⟨tick, later, by omega, served, ready, published, wrote⟩
          · obtain ⟨time, visited, during, submitted⟩ := copied row (by omega) atLimit
            exact ⟨time, by omega, during, submitted⟩
        · simp only [more, ↓reduceIte] at continued
          refine ⟨tick + 1, by omega, continued.1, by simpa using served, fun row needed atLimit => ?_⟩
          have equal : row.val = index.val := by omega
          have same := UScalar.eq_of_val_eq equal
          subst row
          exact ⟨tick, later, by omega, served, ready, published, wrote⟩
      · simp only [CopiedAt, inside, ↓reduceIte] at service
        exact ⟨tick + 1, by omega, service.1, by simpa using served,
          fun row needed atLimit => by omega⟩
  exact finish (remaining index) start index rfl copying queued

theorem CopyRun.submits_prefix {State Work : Type} {view : Effects State}
    {state running : Nat → State} {phase : State → RootPhase} {root : Usize}
    {waiting : Nat → List Work} {offered : Nat → Option Work} {copy : Work}
    (run : CopyRun view state running phase root waiting offered copy) {start : Nat} {source index limit : Usize}
    (copying : phase (state start) = .Copy source index limit) (queued : copy ∈ waiting start) :
    ∃ drained, start < drained ∧ phase (state drained) = .Drain ∧
      offered (drained - 1) = some copy ∧ PrefixSubmitted view running root source index limit start drained := by
  obtain ⟨drained, since, phaseAt, last, serviced⟩ := run.services_prefix copying queued
  exact ⟨drained, since, phaseAt, last, serviced.submitted⟩

private theorem first_check_preserves_phase {State : Type} {state : Nat → State}
    {phase : State → RootPhase} {checked : Nat → Prop} {start : Nat} {current : RootPhase}
    (began : phase (state start) = current)
    (eventual : ∃ tick, start ≤ tick ∧ checked tick)
    (frame : ∀ tick, phase (state tick) = current → ¬ checked tick →
      phase (state (tick + 1)) = current) :
    ∃ tick, start ≤ tick ∧ phase (state tick) = current ∧ checked tick ∧
      ∀ time, start ≤ time → time ≤ tick → phase (state time) = current := by
  classical
  obtain ⟨time, reached, noticeAt⟩ := eventual
  have notified : ∃ offset, checked (start + offset) := by
    refine ⟨time - start, ?_⟩
    rw [Nat.add_sub_cancel' reached]
    exact noticeAt
  let first := Nat.find notified
  have unchanged : ∀ offset ≤ first, phase (state (start + offset)) = current := by
    intro offset before
    induction offset with
    | zero => simpa using began
    | succ offset ih =>
      have idle : ¬ checked (start + offset) := Nat.find_min notified (by omega)
      simpa only [Nat.add_assoc] using frame (start + offset) (ih (by omega)) idle
  refine ⟨start + first, by omega, unchanged first (Nat.le_refl _), Nat.find_spec notified, ?_⟩
  intro time since before
  have same : start + (time - start) = time := Nat.add_sub_cancel' since
  exact same ▸ unchanged (time - start) (by omega)

/-- When the root receives a closure check for its sealed upper producer,
the final count selects a deeper build or the retained producer. -/
theorem upper_seal_advances_root
    {State : Type} {view : Effects State} {state controllerIn controllerOut : Nat → State} {phase : State → RootPhase}
    {checked : Nat → Prop} {start : Nat} {root upper retained : Usize}
    (testing : phase (state start) = .Test upper retained)
    (eventual : ∃ tick, start ≤ tick ∧ checked tick)
    (frontier : ∀ tick, start ≤ tick → phase (state tick) = .Test upper retained → checked tick →
      view.closed (controllerIn tick) upper = true ∧
      view.count (controllerIn tick) upper = view.count (state start) upper)
    (frame : ∀ tick, phase (state tick) = .Test upper retained → ¬ checked tick →
      phase (state (tick + 1)) = .Test upper retained)
    (observed : ∀ tick, phase (state tick) = .Test upper retained → checked tick →
      ObservedAt view (controllerIn tick) root (.Test upper retained)
        (phase (state (tick + 1))) (controllerOut tick)) :
    ∃ tick, start ≤ tick ∧ checked tick ∧
      (∀ time, start ≤ time → time ≤ tick → phase (state time) = .Test upper retained) ∧
      if view.count (state start) upper = 0#usize then
        ∃ source, phase (state (tick + 1)) = .Read source ∧
          view.watch (controllerIn tick) root retained source (controllerOut tick)
      else phase (state (tick + 1)) = .Build ∧ view.scheduleBuild (controllerIn tick) (controllerOut tick) := by
  obtain ⟨tick, since, stillTesting, serviced, untilCheck⟩ := first_check_preserves_phase testing eventual frame
  obtain ⟨closedAt, countAt⟩ := frontier tick since stillTesting serviced
  refine ⟨tick, since, serviced, untilCheck, ?_⟩
  simpa only [ObservedAt, closedAt, ↓reduceIte, countAt] using observed tick stillTesting serviced

/-- The root's closure check of the sealed retained producer starts
copying the complete captured frontier. -/
theorem retained_seal_starts_copy
    {State : Type} {view : Effects State} {state controllerIn controllerOut : Nat → State} {phase : State → RootPhase}
    {checked : Nat → Prop} {start : Nat} {root source : Usize}
    (reading : phase (state start) = .Read source)
    (eventual : ∃ tick, start ≤ tick ∧ checked tick)
    (frontier : ∀ tick, start ≤ tick → phase (state tick) = .Read source → checked tick →
      view.closed (controllerIn tick) source = true ∧
      view.count (controllerIn tick) source = view.count (state start) source)
    (frame : ∀ tick, phase (state tick) = .Read source → ¬ checked tick →
      phase (state (tick + 1)) = .Read source)
    (observed : ∀ tick, phase (state tick) = .Read source → checked tick →
      ObservedAt view (controllerIn tick) root (.Read source)
        (phase (state (tick + 1))) (controllerOut tick)) :
    ∃ tick, start ≤ tick ∧ checked tick ∧
      (∀ time, start ≤ time → time ≤ tick → phase (state time) = .Read source) ∧
      phase (state (tick + 1)) = .Copy source 0#usize (view.count (state start) source) ∧
      view.scheduleCopy (controllerIn tick) root (controllerOut tick) := by
  obtain ⟨tick, since, stillReading, serviced, untilCheck⟩ := first_check_preserves_phase reading eventual frame
  obtain ⟨closedAt, countAt⟩ := frontier tick since stillReading serviced
  exact ⟨tick, since, serviced, untilCheck,
    by simpa [ObservedAt, closedAt, countAt] using observed tick stillReading serviced⟩

def WaitsOn (current : RootPhase) (source : Usize) : Prop :=
  (∃ retained, current = .Test source retained) ∨ current = .Read source

/-- The first sealed boundary after the native watch is enough to find
a later successful root callback on the shared FIFO. An already closed
source admits a direct check; an open one captures the retained reader
in the source's eventual close notice. -/
theorem WatchNoticeRun.first_seal_checks_root {State Work Registration : Type}
    {view : Effects State} {readout : RegistrationReadout State Registration}
    {state : Nat → State} {root : Usize} {waiting : Nat → List Work}
    {offered : Nat → Option Work} {checked : Nat → Prop}
    (run : WatchNoticeRun view readout state root waiting offered checked)
    {registered sealed : Nat} {before dispatched : State} {instruction source : Usize}
    (watch : run.WatchAt before dispatched (state registered) instruction source)
    (since : registered ≤ sealed)
    (earlierOpen : ∀ earlier, registered ≤ earlier → earlier < sealed → view.closed (state earlier) source = false)
    (closed : view.closed (state sealed) source = true)
    (rootOpen : view.closed (state registered) root = false) :
    ∃ tick, sealed ≤ tick ∧ checked tick := by
  have notices := run.closeReadersRun source
  by_cases same : registered = sealed
  · subst sealed
    obtain ⟨_, receipt, _, _, _, _, sourceAt, subscribed, frame, kept⟩ := watch
    obtain ⟨selected, queued, issued, selectedAt, notice⟩ := subscribed.2
    have selectedClosed : run.closedOf selected = true := by
      rw [sourceAt] at selectedAt
      obtain ⟨current, currentAt, _, _, closedAt⟩ := frame selected selectedAt
      exact (closedAt rootOpen).symm.trans ((run.closedRead _ _ _ currentAt).symm.trans closed)
    have appended := (ite_eq_left selectedClosed ▸ notice).2.1
    have ticketed : (⟨issued, run.work (.CheckClose root)⟩ : Ticketed Work) ∈
        run.pending dispatched := by
      rw [run.nativeRead, appended, List.map_append, List.map_singleton]
      exact List.mem_append_right _ (by simp)
    have queued : run.work (.CheckClose root) ∈ waiting registered := by
      rw [← run.queueRead registered]
      exact List.mem_map.mpr ⟨_, kept.subset ticketed, rfl⟩
    obtain ⟨offset, position⟩ := List.getElem?_of_mem queued
    exact ⟨registered + offset, by omega,
      run.rootChecked _ (run.checkCloseOffered _ (services_position notices.fifo registered offset position))⟩
  · have past : registered ≤ sealed - 1 := by omega
    have after : sealed - 1 + 1 = sealed := by omega
    have oldRoutes (last : Nat) (since : registered ≤ last) :
        ((run.readers (state registered) source).val.map (·.route)) <+:
        ((run.readers (state last) source).val.map (·.route)) := by
      induction since with
      | refl => exact List.prefix_rfl
      | @step tick _ previous => exact previous.trans (notices.routes tick)
    obtain ⟨sealIn, sealOut, count, allocated, next, sealOpened, exactCount, atSeal, toBoundary, nativeSeal, kept⟩ :=
      run.sourceSealed (sealed - 1) source (earlierOpen _ past (by omega)) (after.symm ▸ closed)
    obtain ⟨receipt, demand, rootDemand, src, initial, instructionAt, keyAt, during, registeredRead⟩ := watch.installed
    have route : ((run.readers (state registered) source).val.map (·.route))[(readout.index receipt).val]? =
        some (.Probe root) := by
      rw [← run.readback, ← src]
      exact registeredRead.2
    have captured := retained_route ((oldRoutes _ past).trans atSeal) route
    have inside : (readout.index receipt).val < count.val := by
      simpa only [List.length_map, exactCount] using (List.getElem?_eq_some_iff.mp captured).1
    rw [sealOpened] at nativeSeal
    have keptQueue : (run.pending sealOut) <+: run.pending (state sealed) := after ▸ kept
    have queued := run.queueRead sealed ▸ keptQueue.map Ticketed.work
    have bound : count.val ≤ (run.readers (state sealed) source).val.length := by
      have length := toBoundary.length_le
      simpa only [List.length_map, after, exactCount] using length
    have finalRoute := retained_route (show ((run.readers sealIn source).val.map (·.route)) <+:
        ((run.readers (state sealed) source).val.map (·.route)) from after ▸ toBoundary) captured
    obtain ⟨tick, later, checkedRoot⟩ := notices.seal_checks_reader (source := source) nativeSeal closed queued bound inside finalRoute
    exact ⟨tick, later, run.rootChecked _ (by simpa only [RuntimeRelay.target] using checkedRoot)⟩

/-- The controller reads its own dispatch snapshot. The surrounding
queue, cursor, and phase updates retain the controller's registrations
and scheduled work. A sealed watched count stays fixed on controller entry. -/
structure WatchRun {State Work Registration : Type} (view : Effects State)
    (readout : RegistrationReadout State Registration) (state controllerIn controllerOut : Nat → State)
    (phase : State → RootPhase) (layers : State → open_calls.CompletionLayers)
    (tape : State → List Instruction) (root : Usize) (checked : Nat → Prop)
    (waiting : Nat → List Work) (offered : Nat → Option Work) (build copy : Work)
    (notifications : WatchNoticeRun view readout state root waiting offered checked) : Prop where
  finite : ∀ start before dispatched instruction source,
    view.watch before root instruction source dispatched →
    InstalledWatch readout before dispatched (state start) root instruction source →
    FiniteAt (tape before) instruction.val →
    Nonempty (RuntimeLayerFinite.FiniteRun readout state (fun tick => view.closed (state tick))
      (tape before) waiting offered)
  observe : ∀ tick current, phase (state tick) = current → checked tick →
    phase (controllerIn tick) = current ∧
    ObservedAt view (controllerIn tick) root current (phase (state (tick + 1))) (controllerOut tick)
  controllerReads : Nonempty (RuntimeControllerFrame.FrontierReadout (Work := Work)
    state controllerIn view.closed view.count root checked)
  readTape : ∀ tick, checked tick → tape (controllerIn tick) = tape (state tick)
  watched : ∀ tick instruction source, checked tick →
    view.watch (controllerIn tick) root instruction source (controllerOut tick) →
    notifications.WatchAt (controllerIn tick) (controllerOut tick) (state (tick + 1)) instruction source
  schedulesBuild : ∀ tick, checked tick → view.scheduleBuild (controllerIn tick) (controllerOut tick) →
    build ∈ waiting (tick + 1)
  schedulesCopy : ∀ tick, checked tick → view.scheduleCopy (controllerIn tick) root (controllerOut tick) →
    copy ∈ waiting (tick + 1)
  frame : ∀ tick current source, WaitsOn current source → phase (state tick) = current → ¬ checked tick →
    phase (state (tick + 1)) = current
  storage : ∀ tick, phase (state tick) ≠ .Build →
    tape (state (tick + 1)) = tape (state tick) ∧ layers (state (tick + 1)) = layers (state tick)

theorem WatchRun.readsFrontier {checked : Nat → Prop}
    {controllerIn controllerOut : Nat → State} {copy : Work}
    {notifications : WatchNoticeRun view readout state rootTable waiting offered checked}
    (run : WatchRun view readout state controllerIn controllerOut phase layers tape rootTable checked waiting offered
      build copy notifications) (tick : Nat) (source : Usize) (due : checked tick) :
    view.closed (controllerIn tick) source = view.closed (state tick) source ∧
      (view.closed (state tick) source = true →
        view.count (controllerIn tick) source = view.count (state tick) source) := by
  obtain ⟨readout⟩ := run.controllerReads
  exact readout.reads tick source due

private theorem WaitsOn.not_build {current : RootPhase} {source : Usize} (waiting : WaitsOn current source) :
    current ≠ .Build := by
  rcases waiting with ⟨_, rfl⟩ | rfl <;> simp

private theorem WatchRun.sealed_read_frontier {checked : Nat → Prop}
    {controllerIn controllerOut : Nat → State} {copy : Work}
    {notifications : WatchNoticeRun view readout state rootTable waiting offered checked}
    (run : WatchRun view readout state controllerIn controllerOut phase layers tape rootTable checked waiting offered build copy notifications)
    {start tick : Nat} {source : Usize}
    (since : start ≤ tick)
    (sealed : view.closed (state start) source = true)
    (due : checked tick) :
    view.closed (controllerIn tick) source = true ∧
      view.count (controllerIn tick) source = view.count (state start) source := by
  obtain ⟨readout⟩ := run.controllerReads
  obtain ⟨closed, count⟩ := readout.sealed_through since sealed
  obtain ⟨sameClosed, sameCount⟩ := readout.reads tick source due
  exact ⟨sameClosed.trans closed, (sameCount closed).trans count⟩

private theorem WatchRun.storage_through {checked : Nat → Prop}
    {controllerIn controllerOut : Nat → State} {copy : Work}
    {notifications : WatchNoticeRun view readout state rootTable waiting offered checked}
    (run : WatchRun view readout state controllerIn controllerOut phase layers tape rootTable checked waiting offered build copy notifications)
    {start finish : Nat} {current : RootPhase} {source : Usize}
    (waiting : WaitsOn current source) (later : start ≤ finish)
    (stayed : ∀ tick, start ≤ tick → tick ≤ finish → phase (state tick) = current) :
    tape (state finish) = tape (state start) ∧ layers (state finish) = layers (state start) := by
  have preserve (offset : Nat) : start + offset ≤ finish →
      tape (state (start + offset)) = tape (state start) ∧
        layers (state (start + offset)) = layers (state start) := by
    induction offset with
    | zero => simp
    | succ offset ih =>
      intro inside
      obtain ⟨oldTape, oldLayers⟩ := ih (by omega)
      have active := stayed (start + offset) (by omega) (by omega)
      have notBuilding : phase (state (start + offset)) ≠ .Build := active ▸ waiting.not_build
      obtain ⟨keepsTape, keepsLayers⟩ := run.storage (start + offset) notBuilding
      exact ⟨by simpa only [Nat.add_assoc] using keepsTape.trans oldTape,
        by simpa only [Nat.add_assoc] using keepsLayers.trans oldLayers⟩
  have exactTime : start + (finish - start) = finish := Nat.add_sub_cancel' later
  exact exactTime ▸ preserve (finish - start) (by omega)

private theorem WatchRun.reaches_sealed {checked : Nat → Prop}
    {controllerIn controllerOut : Nat → State} {copy : Work}
    {notifications : WatchNoticeRun view readout state rootTable waiting offered checked}
    (run : WatchRun view readout state controllerIn controllerOut phase layers tape rootTable checked waiting offered build copy notifications)
    {start : Nat} {before dispatched : State} {instruction source : Usize} {current : RootPhase}
    (watch : view.watch before rootTable instruction source dispatched)
    (watched : InstalledWatch readout before dispatched (state start) rootTable instruction source)
    (finite : FiniteAt (tape before) instruction.val)
    (waiting : WaitsOn current source) (entered : phase (state start) = current) :
    ∃ sealed, start ≤ sealed ∧ view.closed (state sealed) source = true ∧
      (∀ tick, start ≤ tick → tick < sealed → view.closed (state tick) source = false) ∧
      (∀ tick, start ≤ tick → tick ≤ sealed → phase (state tick) = current) := by
  classical
  obtain ⟨producers⟩ := run.finite start before dispatched instruction source watch watched finite
  obtain ⟨receipt, demand, _, registeredSource, _, instructionAt, _, _, registered⟩ := watched
  have stored : readout.demand (state start) source = some demand := registeredSource ▸ registered.1
  obtain ⟨tick, reached, found⟩ := RuntimeLayerFinite.finite_producer_seals producers stored
    (instructionAt.symm ▸ finite)
  have stops : ∃ offset, view.closed (state (start + offset)) source = true := by
    refine ⟨tick - start, ?_⟩
    rwa [Nat.add_sub_cancel' reached]
  let limit := Nat.find stops
  have same (offset : Nat) : offset ≤ limit → phase (state (start + offset)) = current := by
    induction offset with
    | zero => simpa using entered
    | succ offset ih =>
      intro beforeSeal
      have still := ih (by omega)
      have openTable : view.closed (state (start + offset)) source ≠ true := Nat.find_min stops (by omega)
      have next : phase (state ((start + offset) + 1)) = current := by
        by_cases due : checked (start + offset)
        · have serviced := (run.observe _ _ still due).2
          have readOpen : view.closed (controllerIn (start + offset)) source ≠ true :=
            fun closed => openTable ((run.readsFrontier _ _ due).1.symm.trans closed)
          rcases waiting with ⟨_, rfl⟩ | rfl
          · exact (show _ ∧ _ from by simpa only [ObservedAt, readOpen, Bool.false_eq_true, ite_false] using serviced).1
          · exact (show _ ∧ _ from by simpa only [ObservedAt, readOpen, Bool.false_eq_true, ite_false] using serviced).1
        · exact run.frame _ _ _ waiting still due
      simpa only [Nat.add_assoc] using next
  refine ⟨start + limit, by omega, Nat.find_spec stops, ?_, ?_⟩
  · intro time since beforeSeal
    have before : time - start < limit := by omega
    have stillOpen : view.closed (state (start + (time - start))) source ≠ true := Nat.find_min stops before
    rw [Nat.add_sub_cancel' since] at stillOpen
    exact Bool.eq_false_of_not_eq_true stillOpen
  · intro time since beforeSeal
    exact (Nat.add_sub_cancel' since) ▸ same (time - start) (by omega)

open RuntimeSnapshot (TableRead Observes demandOf)
open Runtime.Term (Node)
open ScopedEngineCorrect (SnapshotSupported)

/-- Copy starts from the same layer and watched tables accepted by the
controller. The partition has one physical root entry whose two
producers carry their meanings under every guard interpretation. -/
def CopyStartsBy {State Work Registration : Type} (view : Effects State)
    (readout : RegistrationReadout State Registration) (state controllerIn controllerOut : Nat → State)
    (phase : State → RootPhase) (tape : State → List Instruction) (root rootInstruction : Usize)
    (original : List Instruction) (order : GraphLowering.Postorder original)
    (term : Usize → Pat) (raw : Nat → Graph) (waiting : Nat → List Work) (copy : Work)
    (start limitDepth : Nat) : Prop :=
  ∃ depth, depth ≤ limitDepth ∧ ∃ (built accepted copied : Nat) (extended dispatched : State)
      (probe : open_calls.CompletionProbe) (partition : open_calls.Split) (upper source limit : Usize),
    start ≤ built ∧ built < accepted ∧ accepted < copied ∧
    phase (state (built + 1)) = .Test upper probe.without_calls ∧
    view.watch extended root probe.with_call upper dispatched ∧
    InstalledWatch readout extended dispatched (state (built + 1)) root probe.with_call upper ∧
    phase (controllerIn accepted) = .Test upper probe.without_calls ∧
    view.closed (controllerIn accepted) upper = true ∧ view.count (controllerIn accepted) upper = 0#usize ∧
    phase (state (accepted + 1)) = .Read source ∧
    view.watch (controllerIn accepted) root probe.without_calls source (controllerOut accepted) ∧
    InstalledWatch readout (controllerIn accepted) (controllerOut accepted)
      (state (accepted + 1)) root probe.without_calls source ∧
    probe.without_calls = partition.without_calls ∧ probe.with_call = partition.with_call ∧
    tape (controllerIn accepted) = tape (state (copied + 1)) ∧
    tape (controllerIn copied) = tape (state (copied + 1)) ∧
    (∀ M, SplitAt term M (tape (state (copied + 1)))
      (describedLayers original order term raw depth rootInstruction.val) partition) ∧
    phase (controllerIn copied) = .Read source ∧
    view.closed (controllerIn copied) source = true ∧ view.count (controllerIn copied) source = limit ∧
    phase (state (copied + 1)) = .Copy source 0#usize limit ∧
    view.scheduleCopy (controllerIn copied) root (controllerOut copied) ∧ copy ∈ waiting (copied + 1)

/-- Under continued successful host service, a reference-final depth
bounds how far the native root can advance the unfold builder. Each
rejected attempt reads a nonempty sealed table. At the final depth,
the physical supported upper buffer is empty and the retained table
starts copying after it seals. Ordinary root completion may end service earlier. -/
theorem bounded_layers_reach_copy
    {checked : Nat → Prop} {controllerIn controllerOut : Nat → State} {copy : Work}
    (source : alloc.vec.Vec Instruction)
    (order : GraphLowering.Postorder source.val) (roots : GraphSpanDriver.Roots) (P : Program) (q : Rel)
    (compiled : (GraphProgramDriver.decodePlan source rootInstruction roots term P.sorts).SourceAt P q)
    (sourceAt : SourceTape term raw source.val) (finalDepth : Nat)
    (final : Epoch1.Reference.roundFinal (Epoch1.ofProgram P) (Epoch1.ofRel q) finalDepth = true)
    (start : Nat) (building : phase (state start) = .Build) (queued : build ∈ waiting start)
    (initial : ∀ M, DescribedStateAt source.val order term raw M 0 (tape (state start)) (layers (state start)))
    (runs : (∀ tick, start ≤ tick → view.closed (state tick) rootTable ≠ true) →
      ∃ notifications : WatchNoticeRun view readout state rootTable waiting offered checked,
        BuildRun view readout state running phase layers tape rootTable rootInstruction
          source.val order term raw waiting offered build notifications ∧
        WatchRun view readout state controllerIn controllerOut phase layers tape rootTable checked waiting offered build copy
          notifications)
    (live : State → DecodedPlan) (arena : State → Slice Node) (tables : State → List TableRead)
    (names : Nat → Sym) (identify : Usize → GTerm)
    (sealedSnapshot : ∀ stage sealed extended dispatched instruction table, stage ≤ sealed →
      InstalledWatch readout extended dispatched (state stage) rootTable instruction table →
      view.closed (state sealed) table = true →
      ∃ upper : TableRead, GraphLowering.DecodesTape (live (state sealed)) term (tape extended) ∧
        (tables (state sealed))[table.val]? = some upper ∧ upper.demand.instruction = instruction ∧
        (view.count (state sealed) table).val = upper.rows.length ∧
        (∀ row ∈ upper.rows, row.columns.val.Pairwise (fun a b => a.1.val < b.1.val)) ∧
        SnapshotSupported (plan := live (state sealed)) (M := ⊤)
          (Observes ⊤ names identify (arena (state sealed)) (tables (state sealed)))) :
    (∃ tick, start ≤ tick ∧ view.closed (state tick) rootTable = true) ∨
      CopyStartsBy view readout state controllerIn controllerOut phase tape rootTable rootInstruction
        source.val order term raw waiting copy start finalDepth := by
  classical
  by_cases closed : ∃ tick, start ≤ tick ∧ view.closed (state tick) rootTable = true
  · exact .inl closed
  have keepsRunning : ∀ tick, start ≤ tick → view.closed (state tick) rootTable ≠ true :=
    fun tick since done => closed ⟨tick, since, done⟩
  obtain ⟨notifications, builds, watches⟩ := runs keepsRunning
  apply Or.inr
  let distance (depth : Nat) := finalDepth - depth
  have finish (remaining : Nat) : ∀ depth began, distance depth = remaining → depth ≤ finalDepth →
      start ≤ began → phase (state began) = .Build → build ∈ waiting began →
      (∀ M, DescribedStateAt source.val order term raw M depth (tape (state began)) (layers (state began))) →
      CopyStartsBy view readout state controllerIn controllerOut phase tape rootTable rootInstruction
        source.val order term raw waiting copy start finalDepth := by
    induction remaining using Nat.strong_induction_on with
    | h remaining smaller =>
      intro depth began measure bounded since current pending described
      obtain ⟨built, afterBegin, extended, dispatched, probe, upper, testing, upperWatch, upperReceipt,
        beforeTape, allRecorded⟩ := builds.pending_layer_reaches_test current pending described
      have registration := upperReceipt.installed
      have recorded := (allRecorded ⊤).1
      have ranked := recorded.ready_producers
      have waits : WaitsOn (.Test upper probe.without_calls) upper := .inl ⟨_, rfl⟩
      obtain ⟨sealed, afterWatch, upperClosed, upperOpen, waiting⟩ :=
        watches.reaches_sealed upperWatch registration ranked.1 waits testing
      have testAt := waiting sealed afterWatch le_rfl
      have readyCheck := notifications.first_seal_checks_root upperReceipt afterWatch upperOpen upperClosed
        (Bool.eq_false_of_not_eq_true (keepsRunning _ (by omega)))
      obtain ⟨checkedAt, afterSeal, checkServed, untilCheck, next⟩ := upper_seal_advances_root testAt readyCheck
        (fun _ later _ due => watches.sealed_read_frontier later upperClosed due)
        (fun tick active overdue => watches.frame tick _ upper waits active overdue)
        (fun tick active due => (watches.observe tick _ active due).2)
      have storage := watches.storage_through waits (afterWatch.trans afterSeal) (fun time registered served => by
        by_cases early : time ≤ sealed
        · exact waiting time registered early
        · exact untilCheck time (by omega) served)
      have atCheck := untilCheck checkedAt afterSeal le_rfl
      have frontier := watches.sealed_read_frontier afterSeal upperClosed checkServed
      have finalEmpty (atFinal : depth = finalDepth) : view.count (state sealed) upper = 0#usize := by
        obtain ⟨rowTable, reads, registered, addr, count, ordered, support⟩ :=
          sealedSnapshot _ _ _ _ _ _ afterWatch registration upperClosed
        have rowsEmpty := RuntimeLayerFinite.final_upper_buffer_empty
          source rootInstruction roots term raw P q compiled order sourceAt depth (atFinal.symm ▸ final)
          recorded reads (arena (state sealed)) names identify registered addr ordered support
        exact UScalar.eq_of_val_eq (by simpa [rowsEmpty] using count)
      by_cases empty : view.count (state sealed) upper = 0#usize
      · rw [ite_eq_left empty] at next
        obtain ⟨retained, reading, retainedWatch⟩ := next
        have retainedReceipt := watches.watched checkedAt _ _ checkServed retainedWatch
        have retainedRegistration := retainedReceipt.installed
        have retainedFinite : FiniteAt (tape (controllerIn checkedAt)) probe.without_calls.val := by
          simpa only [watches.readTape checkedAt checkServed, storage.1, beforeTape] using ranked.2
        have waitingForRead : WaitsOn (.Read retained) retained := .inr rfl
        obtain ⟨retainedSeal, retainedAfter, retainedClosed, retainedOpen, phaseAt⟩ :=
          watches.reaches_sealed retainedWatch retainedRegistration retainedFinite waitingForRead reading
        have readingOnSeal := phaseAt retainedSeal retainedAfter le_rfl
        have notify := notifications.first_seal_checks_root retainedReceipt
          retainedAfter retainedOpen retainedClosed (Bool.eq_false_of_not_eq_true (keepsRunning _ (by omega)))
        obtain ⟨copyAt, copiedAfter, copyChecked, untilCopy, copying, scheduled⟩ :=
          retained_seal_starts_copy readingOnSeal notify
          (fun _ later _ due => watches.sealed_read_frontier later retainedClosed due)
          (fun tick active overdue => watches.frame tick _ retained waitingForRead active overdue)
          (fun tick active due => (watches.observe tick _ active due).2)
        have retainedStorage := watches.storage_through waitingForRead (retainedAfter.trans copiedAfter)
          (fun time registered seen => by
            by_cases early : time ≤ retainedSeal
            · exact phaseAt time registered early
            · exact untilCopy time (by omega) seen)
        have beforeCopy := untilCopy copyAt copiedAfter le_rfl
        have copyFrontier :=
          watches.sealed_read_frontier copiedAfter retainedClosed copyChecked
        have acceptedTape := ((watches.readTape checkedAt checkServed).trans storage.1).trans beforeTape
        have enteringRead := (watches.storage checkedAt (atCheck ▸ waits.not_build)).1
        have enteringCopy := (watches.storage copyAt (beforeCopy ▸ waitingForRead.not_build)).1
        have readCopyTape := (watches.readTape copyAt copyChecked).trans enteringCopy.symm
        have copyTape : tape (state (copyAt + 1)) = tape extended :=
          enteringCopy.trans (retainedStorage.1.trans (enteringRead.trans (storage.1.trans beforeTape)))
        obtain ⟨partition, retainedAt, upperAt, split⟩ :=
          common_ready_split (fun M => (allRecorded M).1)
        exact ⟨depth, bounded, built, checkedAt, copyAt, extended, dispatched, probe, partition, upper, retained,
          view.count (state retainedSeal) retained, by omega, by omega, by omega, testing, upperWatch, registration,
          (watches.observe _ _ atCheck checkServed).1, frontier.1, frontier.2.trans empty,
          reading, retainedWatch, retainedRegistration, retainedAt, upperAt,
          acceptedTape.trans copyTape.symm, readCopyTape, fun M => by simpa only [copyTape] using split M,
          (watches.observe _ _ beforeCopy copyChecked).1, copyFrontier.1, copyFrontier.2,
          copying, scheduled, watches.schedulesCopy _ copyChecked scheduled⟩
      · rw [ite_eq_right empty] at next
        obtain ⟨rebuilding, scheduled⟩ := next
        have beforeFinal : depth < finalDepth := lt_of_le_of_ne bounded (fun eq => empty (finalEmpty eq))
        have nextPending := watches.schedulesBuild checkedAt checkServed scheduled
        obtain ⟨sameTape, sameLayers⟩ := watches.storage checkedAt (atCheck ▸ waits.not_build)
        have nextFrame (M : Interp) : DescribedStateAt source.val order term raw M (depth + 1)
            (tape (state (checkedAt + 1))) (layers (state (checkedAt + 1))) := by
          simpa only [sameTape, sameLayers, storage.1, storage.2] using (allRecorded M).2
        have nearer : distance (depth + 1) < remaining := by
          dsimp only [distance] at measure ⊢
          omega
        exact smaller _ nearer (depth + 1) (checkedAt + 1) rfl (by omega)
          (by omega) rebuilding nextPending nextFrame
  exact finish (distance 0) 0 start rfl (Nat.zero_le _) le_rfl building queued initial

/-- A halted pinned evaluator fixes a finite bound for the live root's
layer watches. The controller either sees ordinary root closure or starts
Copy at a depth no greater than the first pinned final round. -/
theorem reference_termination_reaches_copy
    {State Work Registration : Type} {view : Effects State}
    {readout : RegistrationReadout State Registration}
    {state running controllerIn controllerOut : Nat → State} {phase : State → RootPhase}
    {layers : State → open_calls.CompletionLayers} {tape : State → List Instruction}
    {rootTable rootInstruction : Usize} {checked : Nat → Prop}
    {waiting : Nat → List Work} {offered : Nat → Option Work} {build copy : Work}
    (source : alloc.vec.Vec Instruction)
    (order : GraphLowering.Postorder source.val) (roots : GraphSpanDriver.Roots)
    (term : Usize → Pat) (raw : Nat → Graph) (P : Program) (q : Rel)
    (compiled : (GraphProgramDriver.decodePlan source rootInstruction roots term P.sorts).SourceAt P q)
    (sourceAt : SourceTape term raw source.val)
    (terminates : Epoch1.Reference.Terminates (Epoch1.ofProgram P) (Epoch1.ofRel q))
    (start : Nat) (building : phase (state start) = .Build) (queued : build ∈ waiting start)
    (initial : ∀ M, DescribedStateAt source.val order term raw M 0 (tape (state start)) (layers (state start)))
    (runs : (∀ tick, start ≤ tick → view.closed (state tick) rootTable ≠ true) →
      ∃ notifications : WatchNoticeRun view readout state rootTable waiting offered checked,
        BuildRun view readout state running phase layers tape rootTable rootInstruction
          source.val order term raw waiting offered build notifications ∧
        WatchRun view readout state controllerIn controllerOut phase layers tape rootTable checked waiting offered build copy
          notifications)
    (live : State → DecodedPlan) (arena : State → Slice Node) (tables : State → List TableRead)
    (names : Nat → Sym) (identify : Usize → GTerm)
    (sealedRead : ∀ stage sealed extended dispatched instruction table demand, stage ≤ sealed →
      InstalledWatch readout extended dispatched (state stage) rootTable instruction table →
      readout.demand (state stage) table = some demand → view.closed (state sealed) table = true →
      ∃ upper : TableRead, GraphLowering.DecodesTape (live (state sealed)) term (tape extended) ∧
        (tables (state sealed))[table.val]? = some upper ∧ upper.demand = demand ∧
        (view.count (state sealed) table).val = upper.rows.length ∧
        (∀ row ∈ upper.rows, row.columns.val.Pairwise (fun a b => a.1.val < b.1.val)) ∧
        SnapshotSupported (plan := live (state sealed)) (M := ⊤)
          (Observes ⊤ names identify (arena (state sealed)) (tables (state sealed)))) :
    ∃ finalDepth, Epoch1.Reference.roundFinal (Epoch1.ofProgram P) (Epoch1.ofRel q) finalDepth = true ∧
      (∀ earlier < finalDepth, Epoch1.Reference.roundFinal (Epoch1.ofProgram P) (Epoch1.ofRel q) earlier = false) ∧
      ((∃ tick, start ≤ tick ∧ view.closed (state tick) rootTable = true) ∨
        CopyStartsBy view readout state controllerIn controllerOut phase tape rootTable rootInstruction
          source.val order term raw waiting copy start finalDepth) := by
  classical
  have terminatesCurrent := (EpochTrace.terminates_iff_reference P q).mp terminates
  have finalExists := EpochTrace.terminates_iff_finalRound.mp terminatesCurrent
  let finalDepth := Nat.find finalExists
  have final : Epoch1.Reference.roundFinal (Epoch1.ofProgram P) (Epoch1.ofRel q) finalDepth = true := by
    rw [EpochTrace.roundFinal_eq]
    exact Nat.find_spec finalExists
  refine ⟨finalDepth, final, fun earlier prior => ?_, ?_⟩
  · rw [EpochTrace.roundFinal_eq]
    simpa using Nat.find_min finalExists prior
  · apply bounded_layers_reach_copy source order roots P q compiled sourceAt finalDepth final start building
      queued initial runs live arena tables names identify
    intro stage sealed extended dispatched instruction table since installed closed
    have watch := installed
    obtain ⟨reader, demand, _, atSource, _, atInstruction, _, _, readAfter⟩ := installed
    have atDemand := atSource ▸ readAfter.1
    obtain ⟨upper, decodes, rowAt, sameDemand, amount, ordered, supported⟩ :=
      sealedRead stage sealed extended dispatched instruction table demand since watch atDemand closed
    exact ⟨upper, decodes, rowAt, (congrArg (·.instruction) sameDemand).trans atInstruction,
      amount, ordered, supported⟩

end RwLogVerified.RuntimeLayerService
