import RwLogVerified.GraphCompletionLayers
import RwLogVerified.RuntimeLayerFinite
import RwLogVerified.RuntimeRootCompletion

/-! A finite source layer completes on the shared FIFO when service continues.
The proof uses the extracted controller's reschedule and watch effects and
the native layer builder's tape receipts. -/

namespace RwLogVerified.RuntimeLayerService

open Aeneas Aeneas.Std
open RwLog RwLog.Optimized RwLog.Runtime SchedulerInvariant
open rwlog_graph GraphOpenCalls GraphCompletionLayers RuntimeRootCompletion
open rwlog_agenda.completion (RootPhase)

structure BuildRun {State Work : Type} (view : Effects State)
    (state : Nat → State) (phase : State → RootPhase)
    (layers : State → open_calls.CompletionLayers) (tape : State → List Instruction)
    (rootTable rootInstruction : Usize) (original : List Instruction) (order : GraphLowering.Postorder original)
    (term : Usize → Pat) (raw : Nat → Graph) (M : Interp)
    (waiting : Nat → List Work) (offered : Nat → Option Work) (build : Work) : Prop where
  fifo : Continues waiting offered
  frame : ∀ tick, phase (state tick) = .Build → offered tick ≠ some build →
    phase (state (tick + 1)) = .Build ∧ layers (state (tick + 1)) = layers (state tick) ∧
      tape (state (tick + 1)) = tape (state tick)
  service : ∀ tick, phase (state tick) = .Build → offered tick = some build →
    BuiltAt view (state tick) rootTable (phase (state (tick + 1))) (state (tick + 1))
  extend : ∀ depth before ready after,
    DescribedStateAt original order term raw M depth (tape before) (layers before) → view.extend before ready after →
    ∃ completed,
      RecordedLayer term M (describedLayers original order term raw depth) (tape after)
        (layers before).current.len rootInstruction original.length (layers before) (layers after) completed ∧
      (ready = match completed with
        | .Working => none
        | .Ready probe => some (probe.with_call, probe.without_calls)) ∧
      DescribedStateAt original order term raw M
        (match completed with | .Working => depth | .Ready _ => depth + 1) (tape after) (layers after)
  reschedule : ∀ tick extended, view.scheduleBuild extended (state (tick + 1)) →
    layers (state (tick + 1)) = layers extended ∧ tape (state (tick + 1)) = tape extended ∧
      build ∈ waiting (tick + 1)
  watched : ∀ before target instruction source after, view.watch before target instruction source after →
    tape after = tape before ∧ layers after = layers before

variable {State Work : Type} {view : Effects State}
variable {state : Nat → State} {phase : State → RootPhase}
variable {layers : State → open_calls.CompletionLayers} {tape : State → List Instruction}
variable {rootTable rootInstruction : Usize} {original : List Instruction}
variable {order : GraphLowering.Postorder original} {term : Usize → Pat} {M : Interp} {raw : Nat → Graph}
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

private theorem BuildRun.next_build
    (run : BuildRun view state phase layers tape rootTable rootInstruction original order term raw M waiting offered build)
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
theorem BuildRun.pending_layer_reaches_test
    (run : BuildRun view state phase layers tape rootTable rootInstruction original order term raw M waiting offered build)
    {start depth : Nat} (building : phase (state start) = .Build) (queued : build ∈ waiting start)
    (described : DescribedStateAt original order term raw M depth (tape (state start)) (layers (state start))) :
    ∃ tick, start ≤ tick ∧ ∃ extended probe source,
      phase (state (tick + 1)) = .Test source probe.without_calls ∧
      view.watch extended rootTable probe.with_call source (state (tick + 1)) ∧
      RecordedLayer term M (describedLayers original order term raw depth) (tape extended)
        (layers (state tick)).current.len rootInstruction original.length (layers (state tick))
        (layers extended) (.Ready probe) ∧
      DescribedStateAt original order term raw M (depth + 1) (tape (state (tick + 1))) (layers (state (tick + 1))) := by
  let left (atTick : Nat) := original.length - (layers (state atTick)).current.val.length
  have finish (remaining : Nat) : ∀ atTick, left atTick = remaining →
      phase (state atTick) = .Build → build ∈ waiting atTick →
      DescribedStateAt original order term raw M depth (tape (state atTick)) (layers (state atTick)) →
      ∃ tick, atTick ≤ tick ∧ ∃ extended probe source,
        phase (state (tick + 1)) = .Test source probe.without_calls ∧
        view.watch extended rootTable probe.with_call source (state (tick + 1)) ∧
        RecordedLayer term M (describedLayers original order term raw depth) (tape extended)
          (layers (state tick)).current.len rootInstruction original.length (layers (state tick))
          (layers extended) (.Ready probe) ∧
        DescribedStateAt original order term raw M (depth + 1) (tape (state (tick + 1))) (layers (state (tick + 1))) := by
    induction remaining using Nat.strong_induction_on with
    | h remaining smaller =>
      intro atTick remainingAt current registered known
      have within := known.position
      obtain ⟨tick, afterStart, offer, active, same, sameTape⟩ := run.next_build current registered
      have native : DescribedStateAt original order term raw M depth (tape (state tick)) (layers (state tick)) := by
        simpa only [same, sameTape] using known
      obtain ⟨extended, ready, grown, action⟩ := run.service tick active offer
      obtain ⟨progress, recorded, result, nextDescribed⟩ := run.extend depth _ _ _ native grown
      cases progress with
      | Working =>
        subst ready
        obtain ⟨newPhase, schedule⟩ := action
        obtain ⟨kept, tapeKept, pending⟩ := run.reschedule tick extended schedule
        have grew := recorded.2.1
        have cursor : (layers (state tick)).current.len.val =
            (layers (state atTick)).current.val.length := by
          simp [same]
        have earlier : left (tick + 1) < remaining := by
          simp only [left, kept, grew, cursor] at *
          omega
        obtain ⟨final, finalAt, rest⟩ := smaller _ earlier _ rfl newPhase pending
          (by simpa only [tapeKept, kept] using nextDescribed)
        exact ⟨final, by omega, rest⟩
      | Ready probe =>
        subst ready
        obtain ⟨source, newPhase, watch⟩ := action
        obtain ⟨keptTape, keptLayers⟩ := run.watched _ _ _ _ _ watch
        exact ⟨tick, afterStart, extended, probe, source, newPhase, watch, recorded,
          by simpa only [keptTape, keptLayers] using nextDescribed⟩
  exact finish (left start) start rfl building queued described

open rwlog_agenda.delivery (Consumer)
open RuntimeDelivery (Reader)
open RuntimeRelay (target CloseNoticeAt)

structure NoticeRun {Work : Type} (readers : Nat → Slice (Reader Consumer)) (closed : Nat → Bool)
    (waiting : Nat → List Work) (offered : Nat → Option Work)
    (notice : Usize → Usize → Work) (checked : Nat → Usize → Prop) : Prop where
  fifo : Continues waiting offered
  sealed : ∀ tick, closed tick = true → closed (tick + 1) = true
  routes : ∀ tick, ((readers tick).val.map (·.route)) <+: ((readers (tick + 1)).val.map (·.route))
  service : ∀ tick next limit, offered tick = some (notice next limit) →
    ∃ result, CloseNoticeAt (readers tick) (closed tick) next limit result ∧
      ∀ node resume, result = some (node, resume) →
        checked tick node ∧ ∀ after ∈ resume, notice after limit ∈ waiting (tick + 1)

private theorem retained_route {old new : List Consumer} {index : Nat} {route : Consumer}
    (kept : old <+: new) (stored : old[index]? = some route) : new[index]? = some route := by
  obtain ⟨suffix, rfl⟩ := kept
  exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp stored).1).trans stored

/-- Once a producer seals, each reader in the captured prefix receives a
closure check. Later readers and changes to delivery cursors preserve the
registered routes covered by this ticket. -/
theorem NoticeRun.checks_retained_reader {Work : Type}
    {readers : Nat → Slice (Reader Consumer)} {closed : Nat → Bool}
    {waiting : Nat → List Work} {offered : Nat → Option Work}
    {notice : Usize → Usize → Work} {checked : Nat → Usize → Prop}
    (run : NoticeRun readers closed waiting offered notice checked)
    {start position : Nat} {next limit : Usize} {route : Consumer}
    (sealed : closed start = true) (pending : notice next limit ∈ waiting start)
    (inside : next.val ≤ position ∧ position < limit.val ∧ limit.val ≤ (readers start).val.length)
    (registered : ((readers start).val.map (·.route))[position]? = some route) :
    ∃ tick, start ≤ tick ∧ checked tick (target route) := by
  let remaining (index : Usize) := position - index.val
  have stable {first last : Nat} (before : first ≤ last) (sealed : closed first = true) :
      closed last = true ∧ ((readers first).val.map (·.route)) <+: ((readers last).val.map (·.route)) := by
    induction before with
    | refl => exact ⟨sealed, List.prefix_rfl⟩
    | @step pass _ ih => exact ⟨run.sealed pass ih.1, ih.2.trans (run.routes pass)⟩
  have finish (fuel : Nat) : ∀ start next, remaining next = fuel →
      closed start = true → notice next limit ∈ waiting start →
      next.val ≤ position → limit.val ≤ (readers start).val.length →
      ((readers start).val.map (·.route))[position]? = some route →
      ∃ tick, start ≤ tick ∧ checked tick (target route) := by
    induction fuel using Nat.strong_induction_on with
    | h fuel smaller =>
      intro start next amount sealed pending below size registered
      obtain ⟨offset, atPosition⟩ := List.getElem?_of_mem pending
      let tick := start + offset
      have later : start ≤ tick := by omega
      obtain ⟨stillClosed, earlierRoutes⟩ := stable later sealed
      have limitAt : limit.val ≤ (readers tick).val.length :=
        size.trans (by simpa only [List.length_map] using earlierRoutes.length_le)
      have atRoute : ((readers tick).val.map (·.route))[position]? = some route :=
        retained_route earlierRoutes registered
      obtain ⟨result, read, dispatched⟩ := run.service tick next limit
        (services_position run.fifo start offset atPosition)
      cases result with
      | none =>
        change closed tick = false ∨ limit.val ≤ next.val ∨ (readers tick).val.length < limit.val at read
        rcases read with openTable | pastEnd | beyondPrefix
        · simp [stillClosed] at openTable
        · have beforeEnd := below.trans_lt inside.2.1
          omega
        · omega
      | some selection =>
        obtain ⟨node, resume⟩ := selection
        obtain ⟨seen, queued⟩ := dispatched node resume rfl
        obtain ⟨_, _, _, installed, moved⟩ := read
        by_cases same : next.val = position
        · obtain ⟨reader, stored, named⟩ := installed
          have matched : reader.route = route := by
            rw [← same, List.getElem?_map, stored, Option.map_some, Option.some.injEq] at atRoute
            exact atRoute
          exact ⟨tick, later, (named.trans (congrArg target matched)) ▸ seen⟩
        · cases resume with
          | none =>
            change next.val + 1 = limit.val at moved
            have bound := inside.2.1
            omega
          | some after =>
            obtain ⟨nextAt, _⟩ := moved
            obtain ⟨closedNext, nextPrefix⟩ := stable (show tick ≤ tick + 1 by omega) stillClosed
            have reduced : remaining after < fuel := by
              dsimp [remaining] at amount ⊢
              omega
            have sizeNext : limit.val ≤ (readers (tick + 1)).val.length :=
              limitAt.trans (by simpa only [List.length_map] using nextPrefix.length_le)
            have routeNext : ((readers (tick + 1)).val.map (·.route))[position]? = some route :=
              retained_route nextPrefix atRoute
            obtain ⟨final, finalAt, gotChecked⟩ := smaller _ reduced (tick + 1) after rfl closedNext
              (queued after rfl) (by omega) sizeNext routeNext
            exact ⟨final, by omega, gotChecked⟩
  exact finish (remaining next) start next rfl sealed pending inside.1 inside.2.2 registered

structure CopyRun {State Work : Type} (view : Effects State)
    (state running : Nat → State) (phase : State → RootPhase) (root : Usize)
    (waiting : Nat → List Work) (offered : Nat → Option Work) (copy : Work) : Prop where
  fifo : Continues waiting offered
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

/-- Copy service reaches the drain phase after every member of the captured
prefix has been submitted to the existing publication path. -/
theorem CopyRun.submits_prefix {State Work : Type} {view : Effects State}
    {state running : Nat → State} {phase : State → RootPhase} {root : Usize}
    {waiting : Nat → List Work} {offered : Nat → Option Work} {copy : Work}
    (run : CopyRun view state running phase root waiting offered copy) {start : Nat} {source index limit : Usize}
    (copying : phase (state start) = .Copy source index limit) (queued : copy ∈ waiting start) :
    ∃ drained, start < drained ∧ phase (state drained) = .Drain ∧
      offered (drained - 1) = some copy ∧
      PrefixSubmitted view running root source index limit start drained := by
  let remaining (index : Usize) := limit.val - index.val
  have finish (fuel : Nat) : ∀ start index, remaining index = fuel →
      phase (state start) = .Copy source index limit → copy ∈ waiting start →
      ∃ drained, start < drained ∧ phase (state drained) = .Drain ∧
        offered (drained - 1) = some copy ∧
        PrefixSubmitted view running root source index limit start drained := by
    induction fuel using Nat.strong_induction_on with
    | h fuel smaller =>
      intro start index amount copying queued
      obtain ⟨offset, served, first⟩ := first_service run.fifo queued
      let tick := start + offset
      have later : start ≤ tick := by omega
      have frozen : ∀ n, n ≤ offset → phase (state (start + n)) = .Copy source index limit := by
        intro n bound
        induction n with
        | zero => simpa using copying
        | succ n ih =>
          simpa only [Nat.add_assoc] using run.frame (start + n) source index limit
            (ih (by omega)) (first n (by omega))
      obtain ⟨dispatched, service, nextQueued⟩ :=
        run.service tick source index limit (frozen offset (Nat.le_refl _)) served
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
            exact ⟨tick, later, by omega, published, wrote⟩
          · obtain ⟨time, visited, during, submitted⟩ := copied row (by omega) atLimit
            exact ⟨time, by omega, during, submitted⟩
        · simp only [more, ↓reduceIte] at continued
          refine ⟨tick + 1, by omega, continued.1, by simpa [tick] using served, fun row needed atLimit => ?_⟩
          have equal : row.val = index.val := by omega
          have same := UScalar.eq_of_val_eq equal
          subst row
          exact ⟨tick, later, by omega, published, wrote⟩
      · simp only [CopiedAt, inside, ↓reduceIte] at service
        exact ⟨tick + 1, by omega, service.1, by simpa [tick] using served,
          fun row needed atLimit => by omega⟩
  exact finish (remaining index) start index rfl copying queued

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
    {State : Type} {view : Effects State} {state : Nat → State} {phase : State → RootPhase}
    {checked : Nat → Prop} {start : Nat} {root upper retained : Usize}
    (testing : phase (state start) = .Test upper retained)
    (eventual : ∃ tick, start ≤ tick ∧ checked tick)
    (frontier : ∀ tick, start ≤ tick →
      view.closed (state tick) upper = true ∧
      view.count (state tick) upper = view.count (state start) upper)
    (frame : ∀ tick, phase (state tick) = .Test upper retained → ¬ checked tick →
      phase (state (tick + 1)) = .Test upper retained)
    (observed : ∀ tick, phase (state tick) = .Test upper retained → checked tick →
      ObservedAt view (state tick) root (.Test upper retained)
        (phase (state (tick + 1))) (state (tick + 1))) :
    ∃ tick, start ≤ tick ∧ (∀ time, start ≤ time → time ≤ tick → phase (state time) = .Test upper retained) ∧
      if view.count (state start) upper = 0#usize then
        ∃ source, phase (state (tick + 1)) = .Read source ∧
          view.watch (state tick) root retained source (state (tick + 1))
      else phase (state (tick + 1)) = .Build ∧ view.scheduleBuild (state tick) (state (tick + 1)) := by
  obtain ⟨tick, since, stillTesting, serviced, untilCheck⟩ := first_check_preserves_phase testing eventual frame
  obtain ⟨closedAt, countAt⟩ := frontier tick since
  refine ⟨tick, since, untilCheck, ?_⟩
  simpa only [ObservedAt, closedAt, ↓reduceIte, countAt] using observed tick stillTesting serviced

/-- The root's closure check of the sealed retained producer starts
copying the complete captured frontier. -/
theorem retained_seal_starts_copy
    {State : Type} {view : Effects State} {state : Nat → State} {phase : State → RootPhase}
    {checked : Nat → Prop} {start : Nat} {root source : Usize}
    (reading : phase (state start) = .Read source)
    (eventual : ∃ tick, start ≤ tick ∧ checked tick)
    (frontier : ∀ tick, start ≤ tick →
      view.closed (state tick) source = true ∧
      view.count (state tick) source = view.count (state start) source)
    (frame : ∀ tick, phase (state tick) = .Read source → ¬ checked tick →
      phase (state (tick + 1)) = .Read source)
    (observed : ∀ tick, phase (state tick) = .Read source → checked tick →
      ObservedAt view (state tick) root (.Read source)
        (phase (state (tick + 1))) (state (tick + 1))) :
    ∃ tick, start ≤ tick ∧ phase (state (tick + 1)) = .Copy source 0#usize (view.count (state start) source) ∧
      view.scheduleCopy (state tick) root (state (tick + 1)) := by
  obtain ⟨tick, since, stillReading, serviced, _⟩ := first_check_preserves_phase reading eventual frame
  obtain ⟨closedAt, countAt⟩ := frontier tick since
  exact ⟨tick, since, by simpa [ObservedAt, closedAt, countAt] using observed tick stillReading serviced⟩

def WaitsOn (current : RootPhase) (source : Usize) : Prop :=
  (∃ retained, current = .Test source retained) ∨ current = .Read source

/-- A watched finite producer seals under its installed readout and continued
local service. Its registered closure notification reaches the root. -/
structure WatchRun {State : Type} (view : Effects State) (state : Nat → State)
    (phase : State → RootPhase) (layers : State → open_calls.CompletionLayers)
    (tape : State → List Instruction) (root : Usize) (checked : Nat → Prop) : Prop where
  finiteSeals : ∀ start before instruction source,
    view.watch before root instruction source (state start) → FiniteAt (tape before) instruction.val →
    ∃ tick, start ≤ tick ∧ view.closed (state tick) source = true
  frontier : ∀ start tick source, start ≤ tick → view.closed (state start) source = true →
    view.closed (state tick) source = true ∧ view.count (state tick) source = view.count (state start) source
  notice : ∀ registered sealed before instruction source current, registered ≤ sealed →
    view.watch before root instruction source (state registered) → WaitsOn current source →
    phase (state sealed) = current → view.closed (state sealed) source = true →
    ∃ tick, sealed ≤ tick ∧ checked tick
  observe : ∀ tick current, phase (state tick) = current → checked tick →
    ObservedAt view (state tick) root current (phase (state (tick + 1))) (state (tick + 1))
  frame : ∀ tick current source, WaitsOn current source → phase (state tick) = current → ¬ checked tick →
    phase (state (tick + 1)) = current
  storage : ∀ tick, phase (state tick) ≠ .Build →
    tape (state (tick + 1)) = tape (state tick) ∧ layers (state (tick + 1)) = layers (state tick)

private theorem WaitsOn.not_build {current : RootPhase} {source : Usize} (waiting : WaitsOn current source) :
    current ≠ .Build := by
  rcases waiting with ⟨_, rfl⟩ | rfl <;> simp

private theorem WatchRun.storage_through {checked : Nat → Prop}
    (run : WatchRun view state phase layers tape rootTable checked)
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
    (run : WatchRun view state phase layers tape rootTable checked)
    {start : Nat} {before : State} {instruction source : Usize} {current : RootPhase}
    (watched : view.watch before rootTable instruction source (state start))
    (finite : FiniteAt (tape before) instruction.val)
    (waiting : WaitsOn current source) (entered : phase (state start) = current) :
    ∃ sealed, start ≤ sealed ∧ view.closed (state sealed) source = true ∧
      ∀ tick, start ≤ tick → tick ≤ sealed → phase (state tick) = current := by
  classical
  obtain ⟨tick, reached, found⟩ := run.finiteSeals start before instruction source watched finite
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
        · have serviced := run.observe _ _ still due
          rcases waiting with ⟨_, rfl⟩ | rfl
          · exact (show _ ∧ _ from by simpa only [ObservedAt, openTable, Bool.false_eq_true, ite_false] using serviced).1
          · exact (show _ ∧ _ from by simpa only [ObservedAt, openTable, Bool.false_eq_true, ite_false] using serviced).1
        · exact run.frame _ _ _ waiting still due
      simpa only [Nat.add_assoc] using next
  refine ⟨start + limit, by omega, Nat.find_spec stops, fun time since beforeSeal => ?_⟩
  exact (Nat.add_sub_cancel' since) ▸ same (time - start) (by omega)

open RuntimeSnapshot (TableRead Observes demandOf)
open Runtime.Term (Node)
open ScopedEngineCorrect (SnapshotSupported)

def CopyStartsBy {State : Type} (view : Effects State) (state : Nat → State)
    (phase : State → RootPhase) (root : Usize) (start limitDepth : Nat) : Prop :=
  ∃ depth, depth ≤ limitDepth ∧ ∃ accepted copied upper source limit,
    start ≤ accepted ∧ accepted < copied ∧
    view.closed (state accepted) upper = true ∧ view.count (state accepted) upper = 0#usize ∧
    phase (state (accepted + 1)) = .Read source ∧
    phase (state (copied + 1)) = .Copy source 0#usize limit ∧
    view.scheduleCopy (state copied) root (state (copied + 1))

/-- Under continued successful host service, a reference-final depth
bounds how far the native root can advance the unfold builder. Each
rejected attempt reads a nonempty sealed table. At the final depth,
the physical supported upper buffer is empty and the retained table
starts copying after it seals. Ordinary root completion may end service earlier. -/
theorem bounded_layers_reach_copy
    {checked : Nat → Prop} (source : alloc.vec.Vec Instruction)
    (order : GraphLowering.Postorder source.val) (roots : GraphSpanDriver.Roots) (P : Program) (q : Rel)
    (compiled : (GraphProgramDriver.decodePlan source rootInstruction roots term P.sorts).SourceAt P q)
    (sourceAt : SourceTape term raw source.val) (finalDepth : Nat)
    (final : Epoch1.Reference.roundFinal (Epoch1.ofProgram P) (Epoch1.ofRel q) finalDepth = true)
    (start : Nat) (building : phase (state start) = .Build) (queued : build ∈ waiting start)
    (initial : DescribedStateAt source.val order term raw ⊤ 0 (tape (state start)) (layers (state start)))
    (runBuild : (∀ tick, start ≤ tick → view.closed (state tick) rootTable ≠ true) →
      BuildRun view state phase layers tape rootTable rootInstruction source.val order term raw ⊤ waiting offered build)
    (runWatch : (∀ tick, start ≤ tick → view.closed (state tick) rootTable ≠ true) →
      WatchRun view state phase layers tape rootTable checked)
    (live : State → DecodedPlan) (arena : State → Slice Node) (tables : State → List TableRead)
    (names : Nat → Sym) (identify : Usize → GTerm)
    (sealedSnapshot : ∀ stage sealed extended instruction table, stage ≤ sealed →
      view.watch extended rootTable instruction table (state stage) → view.closed (state sealed) table = true →
      ∃ upper : TableRead, GraphLowering.DecodesTape (live (state sealed)) term (tape extended) ∧
        (tables (state sealed))[table.val]? = some upper ∧ upper.demand.instruction = instruction ∧
        (view.count (state sealed) table).val = upper.rows.length ∧
        (∀ row ∈ upper.rows, row.columns.val.Pairwise (fun a b => a.1.val < b.1.val)) ∧
        SnapshotSupported (plan := live (state sealed)) (M := ⊤)
          (Observes ⊤ names identify (arena (state sealed)) (tables (state sealed)))) :
    (∃ tick, start ≤ tick ∧ view.closed (state tick) rootTable = true) ∨
      CopyStartsBy view state phase rootTable start finalDepth := by
  classical
  by_cases closed : ∃ tick, start ≤ tick ∧ view.closed (state tick) rootTable = true
  · exact .inl closed
  have keepsRunning : ∀ tick, start ≤ tick → view.closed (state tick) rootTable ≠ true :=
    fun tick since done => closed ⟨tick, since, done⟩
  let builds := runBuild keepsRunning
  let watches := runWatch keepsRunning
  apply Or.inr
  let distance (depth : Nat) := finalDepth - depth
  have finish (remaining : Nat) : ∀ depth began, distance depth = remaining → depth ≤ finalDepth →
      start ≤ began → phase (state began) = .Build → build ∈ waiting began →
      DescribedStateAt source.val order term raw ⊤ depth (tape (state began)) (layers (state began)) →
      CopyStartsBy view state phase rootTable start finalDepth := by
    induction remaining using Nat.strong_induction_on with
    | h remaining smaller =>
      intro depth began measure bounded since current pending described
      obtain ⟨built, afterBegin, extended, probe, upper, testing, watched, recorded, rotated⟩ :=
        builds.pending_layer_reaches_test current pending described
      have ranked := recorded.ready_producers
      have waits : WaitsOn (.Test upper probe.without_calls) upper := .inl ⟨_, rfl⟩
      obtain ⟨sealed, afterWatch, upperClosed, waiting⟩ :=
        watches.reaches_sealed watched ranked.1 waits testing
      have testAt := waiting sealed afterWatch le_rfl
      have readyCheck := watches.notice _ _ _ _ _ _ afterWatch watched waits testAt upperClosed
      obtain ⟨checkedAt, afterSeal, untilCheck, next⟩ := upper_seal_advances_root testAt readyCheck
        (fun tick later => watches.frontier sealed tick upper later upperClosed)
        (fun tick active overdue => watches.frame tick _ upper waits active overdue)
        (fun tick active due => watches.observe tick _ active due)
      have storage := watches.storage_through waits (afterWatch.trans afterSeal) (fun time registered served => by
        by_cases early : time ≤ sealed
        · exact waiting time registered early
        · exact untilCheck time (by omega) served)
      have frontier := watches.frontier sealed checkedAt upper afterSeal upperClosed
      have finalEmpty (atFinal : depth = finalDepth) : view.count (state sealed) upper = 0#usize := by
        obtain ⟨rowTable, reads, registered, addr, count, ordered, support⟩ :=
          sealedSnapshot _ _ _ _ _ afterWatch watched upperClosed
        have rowsEmpty := RuntimeLayerFinite.reference_final_upper_empty
          source rootInstruction roots term raw P q compiled order sourceAt depth (atFinal.symm ▸ final)
          recorded (live (state sealed)) reads (arena (state sealed)) names rowTable.rows ordered (fun σ member => by
            obtain ⟨stage, _, derived⟩ := support (demandOf identify rowTable) σ
              ⟨upper.val, rowTable, registered, rfl, member⟩
            exact ⟨stage, by simpa [demandOf, addr] using derived⟩)
        exact UScalar.eq_of_val_eq (by simpa [rowsEmpty] using count)
      by_cases empty : view.count (state sealed) upper = 0#usize
      · rw [ite_eq_left empty] at next
        obtain ⟨retained, reading, retainedWatch⟩ := next
        have beforeTape := (builds.watched _ _ _ _ _ watched).1
        have retainedFinite : FiniteAt (tape (state checkedAt)) probe.without_calls.val := by
          simpa only [storage.1, beforeTape] using ranked.2
        have waitingForRead : WaitsOn (.Read retained) retained := .inr rfl
        obtain ⟨retainedSeal, retainedAfter, retainedClosed, phaseAt⟩ :=
          watches.reaches_sealed retainedWatch retainedFinite waitingForRead reading
        have readingOnSeal := phaseAt retainedSeal retainedAfter le_rfl
        have notify := watches.notice _ _ _ _ _ _ retainedAfter retainedWatch waitingForRead readingOnSeal retainedClosed
        obtain ⟨copyAt, copiedAfter, copying, scheduled⟩ := retained_seal_starts_copy readingOnSeal notify
          (fun tick later => watches.frontier retainedSeal tick retained later retainedClosed)
          (fun tick active overdue => watches.frame tick _ retained waitingForRead active overdue)
          (fun tick active due => watches.observe tick _ active due)
        exact ⟨depth, bounded, checkedAt, copyAt, upper, retained, view.count (state retainedSeal) retained,
          by omega, by omega, frontier.1, frontier.2.trans empty, reading, copying, scheduled⟩
      · rw [ite_eq_right empty] at next
        obtain ⟨rebuilding, scheduled⟩ := next
        have beforeFinal : depth < finalDepth := lt_of_le_of_ne bounded (fun eq => empty (finalEmpty eq))
        obtain ⟨sameLayers, sameTape, nextPending⟩ := builds.reschedule checkedAt (state checkedAt) scheduled
        have nextFrame : DescribedStateAt source.val order term raw ⊤ (depth + 1)
            (tape (state (checkedAt + 1))) (layers (state (checkedAt + 1))) := by
          simpa only [sameTape, sameLayers, storage.1, storage.2] using rotated
        have nearer : distance (depth + 1) < remaining := by
          dsimp only [distance] at measure ⊢
          omega
        exact smaller _ nearer (depth + 1) (checkedAt + 1) rfl (by omega)
          (by omega) rebuilding nextPending nextFrame
  exact finish (distance 0) 0 start rfl (Nat.zero_le _) le_rfl building queued initial

end RwLogVerified.RuntimeLayerService
