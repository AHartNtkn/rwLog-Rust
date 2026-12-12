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

private theorem BuildRun.next_build
    (run : BuildRun view state phase layers tape rootTable rootInstruction count term M graphs waiting offered build)
    {start : Nat} (building : phase (state start) = .Build) (queued : build ∈ waiting start) :
    ∃ tick, start ≤ tick ∧ offered tick = some build ∧
      phase (state tick) = .Build ∧ layers (state tick) = layers (state start) := by
  classical
  obtain ⟨offset, atPosition⟩ := List.getElem?_of_mem queued
  have finite : ∃ j, offered (start + j) = some build :=
    ⟨offset, services_position run.fifo start offset atPosition⟩
  let first := Nat.find finite
  have unchanged : ∀ j, j ≤ first →
      phase (state (start + j)) = .Build ∧ layers (state (start + j)) = layers (state start) := by
    intro j bound
    induction j with
    | zero => simpa using building
    | succ j ih =>
      have before := ih (by omega)
      have unserved : offered (start + j) ≠ some build := Nat.find_min finite (by omega)
      obtain ⟨samePhase, sameLayer⟩ := run.frame (start + j) before.1 unserved
      exact ⟨by simpa only [Nat.add_assoc] using samePhase,
        by simpa only [Nat.add_assoc] using sameLayer.trans before.2⟩
  exact ⟨start + first, by omega, Nat.find_spec finite, unchanged first (Nat.le_refl _)⟩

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

end RwLogVerified.RuntimeLayerService
