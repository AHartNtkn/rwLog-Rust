import RwLogVerified.GraphCompletionLayers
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
    (rootTable rootInstruction : Usize) (count : Nat)
    (term : Usize → Pat) (M : Interp) (graphs : Nat → Graph)
    (waiting : Nat → List Work) (offered : Nat → Option Work) (build : Work) : Prop where
  fifo : Continues waiting offered
  frame : ∀ tick, phase (state tick) = .Build → offered tick ≠ some build →
    phase (state (tick + 1)) = .Build ∧ layers (state (tick + 1)) = layers (state tick)
  service : ∀ tick, phase (state tick) = .Build → offered tick = some build →
    BuiltAt view (state tick) rootTable (phase (state (tick + 1))) (state (tick + 1))
  extend : ∀ before ready after, view.extend before ready after →
    ∃ completed,
      RecordedLayer term M graphs (tape after) (layers before).current.len rootInstruction count
        (layers before) (layers after) completed ∧
      ready = match completed with
        | .Working => none
        | .Ready probe => some (probe.with_call, probe.without_calls)
  reschedule : ∀ tick extended, view.scheduleBuild extended (state (tick + 1)) →
    layers (state (tick + 1)) = layers extended ∧ build ∈ waiting (tick + 1)

variable {State Work : Type} {view : Effects State}
variable {state : Nat → State} {phase : State → RootPhase}
variable {layers : State → open_calls.CompletionLayers} {tape : State → List Instruction}
variable {rootTable rootInstruction : Usize} {count : Nat}
variable {term : Usize → Pat} {M : Interp} {graphs : Nat → Graph}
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
    (run : BuildRun view state phase layers tape rootTable rootInstruction count term M graphs waiting offered build)
    {start : Nat} (building : phase (state start) = .Build) (queued : build ∈ waiting start) :
    ∃ tick, start ≤ tick ∧ offered tick = some build ∧
      phase (state tick) = .Build ∧ layers (state tick) = layers (state start) := by
  obtain ⟨first, served, earliest⟩ := first_service run.fifo queued
  have unchanged : ∀ j, j ≤ first →
      phase (state (start + j)) = .Build ∧ layers (state (start + j)) = layers (state start) := by
    intro j bound
    induction j with
    | zero => simpa using building
    | succ j ih =>
      have before := ih (by omega)
      have unserved : offered (start + j) ≠ some build := earliest j (by omega)
      obtain ⟨samePhase, sameLayer⟩ := run.frame (start + j) before.1 unserved
      exact ⟨by simpa only [Nat.add_assoc] using samePhase,
        by simpa only [Nat.add_assoc] using sameLayer.trans before.2⟩
  exact ⟨start + first, by omega, served, unchanged first (Nat.le_refl _)⟩

/-- Servicing a queued build finishes this layer in a finite number of
dispatches, regardless of other packets appended behind its build tickets. -/
theorem BuildRun.pending_layer_reaches_test
    (run : BuildRun view state phase layers tape rootTable rootInstruction count term M graphs waiting offered build)
    {start : Nat} (building : phase (state start) = .Build) (queued : build ∈ waiting start)
    (inside : (layers (state start)).current.val.length < count) :
    ∃ tick, start ≤ tick ∧ ∃ extended probe source,
      phase (state (tick + 1)) = .Test source probe.without_calls ∧
      view.watch extended rootTable probe.with_call source (state (tick + 1)) ∧
      RecordedLayer term M graphs (tape extended) (layers (state tick)).current.len rootInstruction count
        (layers (state tick)) (layers extended) (.Ready probe) := by
  let left (atTick : Nat) := count - (layers (state atTick)).current.val.length
  have finish (remaining : Nat) : ∀ atTick, left atTick = remaining →
      phase (state atTick) = .Build → build ∈ waiting atTick →
      (layers (state atTick)).current.val.length < count →
      ∃ tick, atTick ≤ tick ∧ ∃ extended probe source,
        phase (state (tick + 1)) = .Test source probe.without_calls ∧
        view.watch extended rootTable probe.with_call source (state (tick + 1)) ∧
        RecordedLayer term M graphs (tape extended) (layers (state tick)).current.len rootInstruction count
          (layers (state tick)) (layers extended) (.Ready probe) := by
    induction remaining using Nat.strong_induction_on with
    | h remaining smaller =>
      intro atTick remainingAt current registered within
      obtain ⟨tick, afterStart, offer, active, same⟩ := run.next_build current registered
      obtain ⟨extended, ready, grown, action⟩ := run.service tick active offer
      obtain ⟨progress, recorded, result⟩ := run.extend _ _ _ grown
      cases progress with
      | Working =>
        subst ready
        obtain ⟨newPhase, schedule⟩ := action
        obtain ⟨kept, pending⟩ := run.reschedule tick extended schedule
        have grew := recorded.2.1
        have cursor : (layers (state tick)).current.len.val =
            (layers (state atTick)).current.val.length := by
          simp [same]
        have room : (layers (state (tick + 1))).current.val.length < count :=
          kept.symm ▸ recorded.2.2.1
        have earlier : left (tick + 1) < remaining := by
          simp only [left, kept, grew, cursor] at *
          omega
        obtain ⟨final, finalAt, rest⟩ := smaller _ earlier _ rfl newPhase pending room
        exact ⟨final, by omega, rest⟩
      | Ready probe =>
        subst ready
        obtain ⟨source, newPhase, watch⟩ := action
        exact ⟨tick, afterStart, extended, probe, source, newPhase, watch, recorded⟩
  exact finish (left start) start rfl building queued inside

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
    (state : Nat → State) (phase : State → RootPhase) (root : Usize)
    (waiting : Nat → List Work) (offered : Nat → Option Work) (copy : Work) : Prop where
  fifo : Continues waiting offered
  frame : ∀ tick source index limit, phase (state tick) = .Copy source index limit →
    offered tick ≠ some copy → phase (state (tick + 1)) = .Copy source index limit
  service : ∀ tick source index limit, phase (state tick) = .Copy source index limit →
    offered tick = some copy →
    CopiedAt view (state tick) root source index limit (phase (state (tick + 1))) (state (tick + 1))
  queued : ∀ tick published, view.scheduleCopy published root (state (tick + 1)) →
    copy ∈ waiting (tick + 1)

def PrefixSubmitted {State : Type} (view : Effects State) (state : Nat → State)
    (root source first limit : Usize) (start drained : Nat) : Prop :=
  ∀ row : Usize, first.val ≤ row.val → row.val < limit.val →
    ∃ tick, start ≤ tick ∧ tick < drained ∧
      ∃ published, view.publish (state tick) root source row published

/-- Copy service reaches the drain phase after every member of the captured
prefix has been submitted to the existing publication path. -/
theorem CopyRun.submits_prefix {State Work : Type} {view : Effects State}
    {state : Nat → State} {phase : State → RootPhase} {root : Usize}
    {waiting : Nat → List Work} {offered : Nat → Option Work} {copy : Work}
    (run : CopyRun view state phase root waiting offered copy) {start : Nat} {source index limit : Usize}
    (copying : phase (state start) = .Copy source index limit) (queued : copy ∈ waiting start) :
    ∃ drained, start < drained ∧ phase (state drained) = .Drain ∧
      PrefixSubmitted view state root source index limit start drained := by
  let remaining (index : Usize) := limit.val - index.val
  have finish (fuel : Nat) : ∀ start index, remaining index = fuel →
      phase (state start) = .Copy source index limit → copy ∈ waiting start →
      ∃ drained, start < drained ∧ phase (state drained) = .Drain ∧
        PrefixSubmitted view state root source index limit start drained := by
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
      have service := run.service tick source index limit (frozen offset (Nat.le_refl _)) served
      by_cases inside : index.val < limit.val
      · simp only [CopiedAt, inside, ↓reduceIte] at service
        obtain ⟨published, wrote, continued⟩ := service
        by_cases more : index.val + 1 < limit.val
        · simp only [more, ↓reduceIte] at continued
          obtain ⟨after, successor, nextPhase, schedule⟩ := continued
          have reduced : remaining after < fuel := by
            dsimp [remaining] at amount ⊢
            omega
          obtain ⟨drained, endAt, completed, copied⟩ := smaller _ reduced (tick + 1) after rfl
            nextPhase (run.queued tick published schedule)
          refine ⟨drained, by omega, completed, fun row needed atLimit => ?_⟩
          by_cases equal : row.val = index.val
          · have same := UScalar.eq_of_val_eq equal
            subst row
            exact ⟨tick, later, by omega, published, wrote⟩
          · obtain ⟨time, visited, during, submitted⟩ := copied row (by omega) atLimit
            exact ⟨time, by omega, during, submitted⟩
        · simp only [more, ↓reduceIte] at continued
          refine ⟨tick + 1, by omega, continued.1, fun row needed atLimit => ?_⟩
          have equal : row.val = index.val := by omega
          have same := UScalar.eq_of_val_eq equal
          subst row
          exact ⟨tick, later, by omega, published, wrote⟩
      · simp only [CopiedAt, inside, ↓reduceIte] at service
        exact ⟨tick + 1, by omega, service.1, fun row needed atLimit => by omega⟩
  exact finish (remaining index) start index rfl copying queued

private theorem first_check_preserves_phase {State : Type} {state : Nat → State}
    {phase : State → RootPhase} {checked : Nat → Prop} {start : Nat} {current : RootPhase}
    (began : phase (state start) = current)
    (eventual : ∃ tick, start ≤ tick ∧ checked tick)
    (frame : ∀ tick, phase (state tick) = current → ¬ checked tick →
      phase (state (tick + 1)) = current) :
    ∃ tick, start ≤ tick ∧ phase (state tick) = current ∧ checked tick := by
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
  exact ⟨start + first, by omega, unchanged first (Nat.le_refl _), Nat.find_spec notified⟩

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
    ∃ tick, start ≤ tick ∧
      if view.count (state start) upper = 0#usize then
        ∃ source, phase (state (tick + 1)) = .Read source ∧
          view.watch (state tick) root retained source (state (tick + 1))
      else phase (state (tick + 1)) = .Build ∧ view.scheduleBuild (state tick) (state (tick + 1)) := by
  obtain ⟨tick, since, stillTesting, serviced⟩ := first_check_preserves_phase testing eventual frame
  obtain ⟨closedAt, countAt⟩ := frontier tick since
  refine ⟨tick, since, ?_⟩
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
  obtain ⟨tick, since, stillReading, serviced⟩ := first_check_preserves_phase reading eventual frame
  obtain ⟨closedAt, countAt⟩ := frontier tick since
  exact ⟨tick, since, by simpa [ObservedAt, closedAt, countAt] using observed tick stillReading serviced⟩

end RwLogVerified.RuntimeLayerService
