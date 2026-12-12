import RwLogAnswers.JoinedMatchProgress
import RwLogAnswers.JoinSlots
import RwLogVerified.RuntimeJoinService
import RwLogVerified.RuntimeRelay
import RwLogVerified.RuntimeRowArena
import RwLog.Runtime.SchedulerInvariant
import Mathlib.Order.Prod.Lex.Basic

/-! A matching answer job keeps its draft and terms on the live FIFO. The held
unification state advances only when its ticket is offered. -/

namespace RwLogVerified.RuntimeMatchService

open Aeneas Aeneas.Std Result rwlog_term RwLog
open RwLog.Runtime.SchedulerInvariant RwLogAnswers Runtime.Term
open alloc.vec (Vec)
open rwlog_answers.solve (DraftSolver SolvePhase SolveStep)
open rwlog_answers.solve (JobProgress KernelHost KernelStep)
open RuntimeRelay (OnSuccess)

structure KernelEffects (State Job Row : Type) where
  stepped : State → Job → JobProgress Job Row → State → Prop
  resumed : State → Usize → U64 → Job → Bool → State → Prop
  retired : State → State → Prop
  keyed : State → Usize → Row → Bool
  restricted : State → Usize → Row → State → Prop
  reduced : State → Usize → Row → State → Prop

structure KernelHostAt {State Job Row Error : Type} (host : KernelHost State Job Row Error)
    (view : KernelEffects State Job Row) : Prop where
  step : ∀ state job, host.step_job state job ⦃ (result, after) =>
    OnSuccess result fun progress => view.stepped state job progress after ⦄
  resume : ∀ state target id job enforce, host.resume_job state target id job enforce ⦃ (result, after) =>
    OnSuccess result fun _ => view.resumed state target id job enforce after ⦄
  retire : ∀ state, host.retire_kernel state ⦃ (result, after) =>
    OnSuccess result fun _ => view.retired state after ⦄
  key : ∀ state target row, host.satisfies_key state target row ⦃ out => out = view.keyed state target row ⦄
  restrict : ∀ state target row, host.restrict_row state target row ⦃ (result, after) =>
    OnSuccess result fun _ => view.restricted state target row after ⦄
  reduce : ∀ state target row, host.reduce_row state target row ⦃ (result, after) =>
    OnSuccess result fun _ => view.reduced state target row after ⦄

def KernelDispatchAt {State Job Row : Type} (view : KernelEffects State Job Row)
    (state : State) (target : Usize) (id : U64) (job : Job) (enforce : Bool)
    (after : State) : KernelStep → Prop
  | .Pending => ∃ stepped next, view.stepped state job (.Pending next) stepped ∧
      view.resumed stepped target id next enforce after
  | .Ready false => ∃ stepped, view.stepped state job (.Ready none) stepped ∧ view.retired stepped after
  | .Ready true => ∃ stepped retired row, view.stepped state job (.Ready (some row)) stepped ∧
      view.retired stepped retired ∧
      if !enforce || view.keyed retired target row then view.reduced retired target row after
      else view.restricted retired target row after

/-- The live service retains the job's identity while it pauses. A ready
row goes to restriction or reduction after the completed kernel retires. -/
theorem service_job_spec {State Job Row Error : Type} (host : KernelHost State Job Row Error)
    (view : KernelEffects State Job Row) (law : KernelHostAt host view)
    (state : State) (target : Usize) (id : U64) (job : Job) (enforce : Bool) :
    rwlog_answers.solve.service_job host state target id job enforce ⦃ (result, after) =>
      OnSuccess result (KernelDispatchAt view state target id job enforce after) ⦄ := by
  unfold rwlog_answers.solve.service_job
  step with law.step state job as ⟨result, stepped, service⟩
  cases result with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess]
  | Ok progress =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    cases progress with
    | Pending next =>
      step with law.resume stepped target id next enforce as ⟨queued, after, resumed⟩
      cases queued with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess]
      | Ok done =>
        simp only [Std.bind_ok, WP.spec_ok, OnSuccess, KernelDispatchAt]
        exact ⟨stepped, next, service, resumed⟩
    | Ready candidate =>
      step with law.retire stepped as ⟨retiredResult, retired, paid⟩
      cases retiredResult with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess]
      | Ok done =>
        simp only [Std.bind_ok]
        cases candidate with
        | none =>
          rw [WP.spec_ok]
          exact ⟨stepped, service, paid⟩
        | some row =>
          have accepted : (if enforce then host.satisfies_key retired target row else ok true) ⦃ result =>
              result = (!enforce || view.keyed retired target row) ⦄ := by
            cases enforce
            · simp [WP.spec_ok]
            · simpa using law.key retired target row
          step with accepted as ⟨accepts, agrees⟩
          split
          · rename_i reduces
            step with law.reduce retired target row as ⟨routed, reduced⟩
            rcases routed with ⟨submitted, after⟩
            cases submitted with
            | Err error =>
              simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess]
            | Ok done =>
              simp [OnSuccess, KernelDispatchAt]
              have acceptedKey : enforce = false ∨ view.keyed retired target row = true := by
                simpa using agrees.symm.trans reduces
              exact ⟨stepped, retired, row, service, paid, by simpa [acceptedKey, OnSuccess] using reduced⟩
          · rename_i restricts
            step with law.restrict retired target row as ⟨routed, restricted⟩
            rcases routed with ⟨submitted, after⟩
            cases submitted with
            | Err error =>
              simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess]
            | Ok done =>
              simp [OnSuccess, KernelDispatchAt]
              have rejectedKey : ¬ (enforce = false ∨ view.keyed retired target row = true) := by
                have rejected : ¬ ((!enforce || view.keyed retired target row) = true) :=
                  fun accepted => restricts (agrees.trans accepted)
                simpa using rejected
              exact ⟨stepped, retired, row, service, paid, by simpa [rejectedKey, OnSuccess] using restricted⟩

/-- A pending solve job has an ordered allocation, match, or readback
phase. A phase successor may start with a new local rank. -/
def solveWork {State Registers Matching Read Rank : Type}
    (allocate : State → Registers → Rank) (matchRank : State → Matching → Rank)
    (read : State → Read → Rank) (state : State) : SolvePhase Registers Matching Read → Nat ×ₗ Rank
  | .Allocate job => toLex (2, allocate state job)
  | .Match job => toLex (1, matchRank state job)
  | .Read job => toLex (0, read state job)

/-- Every pending transition of the extracted solver either advances
its current phase or hands off to the next phase. -/
theorem solve_pending_decreases {State Registers Matching Read Row Rank : Type} [LT Rank]
    (native : DraftSolver State Registers Matching Read Row)
    (allocate : State → Registers → Rank) (matchRank : State → Matching → Rank)
    (read : State → Read → Rank) (state : State) (phase : SolvePhase Registers Matching Read)
    (allocates : ∀ job, phase = .Allocate job →
      native.allocate state job ⦃ (result, after, next) =>
        result = .Ok false → allocate after next < allocate state job ⦄)
    (advancesMatch : ∀ job, phase = .Match job →
      native.match_step state job 1#usize ⦃ (result, after, next) =>
        result = .Ok .Pending → matchRank after next < matchRank state job ⦄)
    (reads : ∀ job, phase = .Read job →
      native.read_step state job ⦃ (result, after, next) =>
        result = .Ok none → read after next < read state job ⦄)
    (beginMatch : ∀ before job, native.begin_match before job ⦃ _ => True ⦄)
    (beginRead : ∀ before job, native.begin_read before job ⦃ _ => True ⦄) :
    rwlog_answers.solve.step native state phase ⦃ (result, after) =>
      match result with
      | .Ok (.Pending next) => solveWork allocate matchRank read after next < solveWork allocate matchRank read state phase
      | _ => True ⦄ := by
  unfold rwlog_answers.solve.step
  cases phase with
  | Allocate job =>
    step with allocates job rfl as ⟨result, after, next, progress⟩
    cases result with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok]
    | Ok finished =>
      cases finished with
      | false =>
        simp [core.result.Result.Insts.CoreOpsTry.branch, WP.spec_ok, solveWork, Prod.Lex.lt_iff, progress rfl]
      | true =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, ite_true]
        step with beginMatch after next as ⟨matching, started⟩
        simp [solveWork, Prod.Lex.lt_iff]
  | Match job =>
    step with advancesMatch job rfl as ⟨result, after, next, progress⟩
    cases result with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok]
    | Ok event =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      cases event with
      | Pending => simp [WP.spec_ok, solveWork, Prod.Lex.lt_iff, progress rfl]
      | Impossible => exact (WP.spec_ok _).mpr trivial
      | Solved =>
        step with beginRead after next as ⟨reading, started⟩
        cases reading with
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok]
        | Ok _ => simp [solveWork, Prod.Lex.lt_iff]
  | Read job =>
    step with reads job rfl as ⟨result, after, next, progress⟩
    cases result with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok]
    | Ok outcome =>
      cases outcome with
      | none => simp [core.result.Result.Insts.CoreOpsTry.branch, WP.spec_ok, solveWork, Prod.Lex.lt_iff, progress rfl]
      | some _ => simp [core.result.Result.Insts.CoreOpsTry.branch, WP.spec_ok]

def MatchHandoff {M Work : Type} (impl : unify.OccursMemo M)
    (matchTicket : KernelState M → Work) (readTicket : Vec (Option View) → Work)
    (pending : Nat → List Work) (retired failed : Nat → Prop) (later : Nat)
    (after : KernelState M) : Status → Prop
  | .Paused => matchTicket after ∈ pending later
  | .Solved => ∃ bindings, unify.take_solved_bindings impl after = .ok (some bindings) ∧
      readTicket bindings ∈ pending later
  | .NoSolution => retired later
  | .Malformed => failed later

/-- The two ticket constructors retain the identity, target, and captured
terms of this one job. They differ only in its matching or readback payload. -/
structure MatchRun {M Work : Type} (impl : unify.OccursMemo M) (original : Slice Node)
    (matchTicket : KernelState M → Work) (readTicket : Vec (Option View) → Work)
    (arena : Nat → Slice Node) (pending : Nat → List Work) (offered : Nat → Option Work)
    (retired failed : Nat → Prop) (capturedAt : Nat) : Prop where
  fifo : Continues pending offered
  grows : ∀ tick, capturedAt ≤ tick → PrefixAt original (arena tick)
  service : ∀ tick before, capturedAt ≤ tick → offered tick = some (matchTicket before) →
    ∃ status after remaining, unify.Unification.resume impl before (arena tick) (1#usize) = .ok (status, after, remaining) ∧
      MatchHandoff impl matchTicket readTicket pending retired failed (tick + 1) after status

variable {M Work : Type} {impl : unify.OccursMemo M} {members : M → Set View}
variable {original : Slice Node} {symbol : Nat → Sym}
variable {matchTicket : KernelState M → Work} {readTicket : Vec (Option View) → Work}
variable {arena : Nat → Slice Node} {pending : Nat → List Work} {offered : Nat → Option Work}
variable {retired failed : Nat → Prop}
variable {capturedAt : Nat}

private theorem MatchRun.service_queued
    (run : MatchRun impl original matchTicket readTicket arena pending offered retired failed capturedAt)
    (laws : MemoLaws impl members) (injective : Function.Injective symbol)
    {start : Nat} {before after : KernelState M} {θ : Nat → Pat} {status : Status} {remaining : Usize}
    (captured : capturedAt ≤ start) (queued : matchTicket before ∈ pending start)
    (well : KernelWell members original symbol before θ)
    (live : ∀ status, before.phase ≠ .Done status) (room : Room before (1#usize))
    (fixed : unify.Unification.resume impl before original (1#usize) = .ok (status, after, remaining)) :
    ∃ tick, start ≤ tick ∧ offered tick = some (matchTicket before) ∧
      unify.Unification.resume impl before (arena tick) (1#usize) = .ok (status, after, remaining) ∧
      MatchHandoff impl matchTicket readTicket pending retired failed (tick + 1) after status := by
  obtain ⟨offset, atPosition⟩ := List.getElem?_of_mem queued
  have serves := services_position run.fifo start offset atPosition
  have afterCapture : capturedAt ≤ start + offset := by omega
  have stable := match_credit_on_appended_arena laws injective
    (run.grows (start + offset) afterCapture) well live room
  have liveCall := stable.symm.trans fixed
  obtain ⟨got, resumed, unused, ran, handoff⟩ := run.service (start + offset) before afterCapture serves
  have exactCall : unify.Unification.resume impl before (arena (start + offset)) (1#usize) ⦃ out =>
      out = (status, after, remaining) ⦄ := by
    rw [liveCall]
    exact (WP.spec_ok _).mpr rfl
  rw [ran] at exactCall
  have ⟨rfl, rfl, rfl⟩ : status = got ∧ after = resumed ∧ remaining = unused := by
    simpa only [Prod.mk.injEq] using ((WP.spec_ok _).mp exactCall).symm
  exact ⟨start + offset, by omega, serves, liveCall, handoff⟩

private theorem live_of_pause {after : KernelState M} {θ : Nat → Pat} {remaining : Usize}
    (well : KernelWell members original symbol after θ) (reported : StatusAt .Paused after.phase remaining) :
    ∀ status, after.phase ≠ .Done status := by
  intro status done
  rw [done] at reported
  change unify.Status.Paused = status at reported
  subst status
  have impossible := well.phase
  rw [done] at impossible
  exact impossible

/-- Follow the exact finite sequence of paused transitions on the original
arena through the actual offer of each successor on the growing arena. -/
private theorem MatchRun.pauses_enqueued
    (run : MatchRun impl original matchTicket readTicket arena pending offered retired failed capturedAt)
    (laws : MemoLaws impl members) (injective : Function.Injective symbol)
    {startTick : Nat} {start current : KernelState M} {count : Nat}
    (captured : capturedAt ≤ startTick) (queued : matchTicket start ∈ pending startTick)
    (initial : ∃ θ, KernelWell members original symbol start θ)
    (live : ∀ status, start.phase ≠ .Done status)
    (fits : ∀ count before, NativeMatchPauses impl original symbol start count before → Room before (1#usize))
    (pauses : InterleavedMatchPauses impl (fun _ => original) start count current) :
    ∃ tick, startTick ≤ tick ∧ matchTicket current ∈ pending tick ∧
      NativeMatchPauses impl original symbol start count current ∧
      (∃ θ, KernelWell members original symbol current θ) ∧
      ∀ status, current.phase ≠ .Done status := by
  induction pauses with
  | root => exact ⟨startTick, le_rfl, queued, .root, initial, live⟩
  | @service count before after remaining prior paused paid ih =>
    obtain ⟨readyTick, sinceStart, waiting, expected, ⟨θ, well⟩, inProgress⟩ := ih
    have room := fits count before expected
    obtain ⟨tick, later, _, _, handed⟩ := run.service_queued laws injective (captured.trans sinceStart)
      waiting well inProgress room paused
    have observed := resume_correct members impl laws original symbol injective before (1#usize) ⟨⟨θ, well⟩, room⟩
    rw [paused] at observed
    obtain ⟨⟨state, _⟩, reported, edge, _⟩ := (WP.spec_ok _).mp observed
    obtain ⟨θ', held⟩ := state
    exact ⟨tick + 1, by omega, handed, expected.pause paused paid edge, ⟨θ', held⟩, live_of_pause held reported⟩

/-- The finite native match decision is actually reached by a FIFO offer
and its final effect uses the same unification result. -/
theorem MatchRun.draft_match_is_serviced
    (run : MatchRun impl original matchTicket readTicket arena pending offered retired failed capturedAt)
    (laws : MemoLaws impl members) (injective : Function.Injective symbol)
    {draft : Draft} {start : KernelState M} {startTick : Nat} (captured : capturedAt ≤ startTick)
    (queued : matchTicket start ∈ pending startTick)
    (held : SolverAt (members := members) original symbol draft.equations start)
    (startsPending : start.phase = .Pending) (empty : ∀ v, slot start.bindings.val v = none)
    (fits : ∀ count before, NativeMatchPauses impl original symbol start count before → Room before (1#usize)) :
    ∃ tick before after status remaining, startTick ≤ tick ∧ offered tick = some (matchTicket before) ∧
      unify.Unification.resume impl before (arena tick) (1#usize) = .ok (status, after, remaining) ∧
      remaining.val = 0 ∧ DraftMatchResult impl original symbol draft after status ∧
      MatchHandoff impl matchTicket readTicket pending retired failed (tick + 1) after status := by
  have stable : ∀ (_ : Nat), PrefixAt original original := fun _ _ _ read => read
  obtain ⟨count, before, after, status, remaining, pauses, decided, paid, result⟩ :=
    (finite_draft_match laws original symbol injective draft start held startsPending empty
      (fun _ => original) stable fits).outcome
  have live : ∀ status, start.phase ≠ .Done status := by
    intro status ended
    rw [startsPending] at ended
    cases ended
  obtain ⟨readyTick, started, waiting, past, ⟨θ, well⟩, inProgress⟩ :=
    run.pauses_enqueued laws injective captured queued held.well live fits pauses
  obtain ⟨tick, next, offered, resumed, handoff⟩ :=
    run.service_queued laws injective (captured.trans started) waiting well inProgress
      (fits count before past) decided
  exact ⟨tick, before, after, status, remaining, by omega, offered, resumed, paid, result, handoff⟩

open JoinAssembly (NativeAnswer NativeDraft NativeView Compiled Reserves InputsAt firstPosition decodedDraft)
open JoinSelect (Position InRange remaining)

/-- The dispatched answer job assembles the same two captured rows and
preserves its draft across offers. The last assembly step hands the
finished draft to allocation or readback on the same queue. -/
structure AssemblyRun {Space : Type} (storage : rwlog_answers.assemble.Reserve Space)
    (left right : NativeAnswer) (pending : Nat → List Work) (offered : Nat → Option Work)
    (select : Work → Option (Position × NativeDraft))
    (handoff : Work → NativeDraft → Prop) : Prop where
  fifo : Continues pending offered
  service : ∀ tick work position draft, offered tick = some work →
    select work = some (position, draft) →
    ∃ finished next updated,
      rwlog_answers.assemble.join storage left right position draft = .ok (.Ok finished, next, updated) ∧
      if finished then ∃ work ∈ pending (tick + 1), handoff work updated
      else ∃ work ∈ pending (tick + 1), select work = some (next, updated)

theorem AssemblyRun.assembles_draft {Space : Type} {storage : rwlog_answers.assemble.Reserve Space}
    {left right : NativeAnswer} {select : Work → Option (Position × NativeDraft)}
    {handoff : Work → NativeDraft → Prop}
    (run : AssemblyRun storage left right pending offered select handoff) (reserves : Reserves storage)
    {start : Nat} {work : Work} {position : Position} {draft : NativeDraft}
    (queued : work ∈ pending start) (selected : select work = some (position, draft))
    (initial : InRange left.columns.val.length right.columns.val.length left.constraints.val.length
      right.constraints.val.length position) :
    ∃ tick finished continued, start < tick ∧ Compiled storage left right position draft finished ∧
      continued ∈ pending tick ∧ handoff continued finished := by
  let workLeft := remaining left.columns.val.length right.columns.val.length
    left.constraints.val.length right.constraints.val.length
  have finish (fuel : Nat) : ∀ start work position draft, workLeft position = fuel →
      work ∈ pending start → select work = some (position, draft) →
      InRange left.columns.val.length right.columns.val.length left.constraints.val.length
        right.constraints.val.length position →
      ∃ tick finished continued, start < tick ∧ Compiled storage left right position draft finished ∧
        continued ∈ pending tick ∧ handoff continued finished := by
    induction fuel using Nat.strong_induction_on with
    | h fuel smaller =>
      intro start work position draft measured queued decoded valid
      obtain ⟨offset, waiting⟩ := List.getElem?_of_mem queued
      let tick := start + offset
      obtain ⟨finished, next, updated, ran, result⟩ := run.service tick work position draft
        (services_position run.fifo start offset waiting) decoded
      cases finished with
      | true =>
        obtain ⟨continued, present, handed⟩ := result
        exact ⟨tick + 1, updated, continued, by omega, .done ran, present, handed⟩
      | false =>
        obtain ⟨successor, present, retained⟩ := result
        have step := JoinAssembly.join_progress storage reserves left right position draft valid
        rw [ran, WP.spec_ok] at step
        obtain ⟨_, nextValid, reduced⟩ := step
        have fewer : workLeft next < fuel := measured ▸ reduced
        obtain ⟨reached, finished, continued, later, assembled, waiting, handed⟩ :=
          smaller _ fewer (tick + 1) successor next updated rfl present retained nextValid
        exact ⟨reached, finished, continued, by omega, .next ran assembled, waiting, handed⟩
  exact finish _ start work position draft rfl queued selected initial

/-- The kernel queued by an admitted pair assembles exactly the retained
operands read by the join dispatch. -/
theorem submitted_pair_assembles {Space : Type} {storage : rwlog_answers.assemble.Reserve Space}
    {origin : RuntimeJoinService.JoinOrigin} {tick : Nat} {opposite : Usize}
    {readRow : Nat → RuntimeJoinService.RowAddress → Option NativeAnswer}
    {kernel : Work → Usize → NativeAnswer → NativeAnswer → Prop}
    (select : NativeAnswer → NativeAnswer → Work → Option (Position × NativeDraft))
    (handoff : Work → NativeDraft → Prop) (reserves : Reserves storage)
    (runs : ∀ work left right, kernel work origin.target left right →
      AssemblyRun storage left right pending offered (select left right) handoff)
    (starts : ∀ work left right, kernel work origin.target left right →
      ∃ draft, select left right work = some (firstPosition, draft) ∧
        draft.terms.columns.val = [] ∧ draft.equations.val = [] ∧ draft.terms.constraints.val = [])
    (submitted : RuntimeJoinService.SubmittedAt origin pending readRow kernel tick opposite) :
    ∃ later left right initial finished continued, tick + 1 < later ∧
      readRow tick (origin.rows opposite).1 = some left ∧ readRow tick (origin.rows opposite).2 = some right ∧
      (initial.terms.columns.val = [] ∧ initial.equations.val = [] ∧ initial.terms.constraints.val = []) ∧
      Compiled storage left right firstPosition initial finished ∧
      continued ∈ pending later ∧ handoff continued finished := by
  obtain ⟨left, right, work, leftAt, rightAt, job, queued⟩ := submitted
  obtain ⟨draft, selected, empty⟩ := starts work left right job
  obtain ⟨later, finished, continued, afterQueue, assembled, ready, next⟩ :=
    (runs work left right job).assembles_draft reserves queued selected (by simp [InRange, firstPosition])
  exact ⟨later, left, right, draft, finished, continued, afterQueue, leftAt, rightAt, empty, assembled, ready, next⟩

/-- The answer and term crates expose separate Lean types for the same Rust
view. This projects the term crate's fields from the saved equation vector. -/
def matchEquations (draft : NativeDraft) : Vec Equation :=
  Vec.from (draft.equations.val.map (fun (left, right) =>
    (RuntimeRowArena.viewOf left, RuntimeRowArena.viewOf right))) (by simp)

/-- Each allocation offer pads the current draft with one empty register
or moves the whole vector into the match ticket. -/
structure AllocationRun {Space : Type} (allocator : rwlog_answers.slots.AllocateSlot Space View)
    (impl : unify.OccursMemo M) (draft : NativeDraft) (pending : Nat → List Work) (offered : Nat → Option Work)
    (allocate : Work → Option (Vec (Option View))) (matchTicket : KernelState M → Work) : Prop where
  fifo : Continues pending offered
  service : ∀ tick work bindings, offered tick = some work → allocate work = some bindings →
    ∃ ready after,
      rwlog_answers.slots.prepare allocator bindings draft.width = .ok (.Ok ready, after) ∧
      if ready then ∃ started, unify.Unification.with_memo impl after (matchEquations draft) = .ok started ∧
        matchTicket started ∈ pending (tick + 1)
      else ∃ continued ∈ pending (tick + 1), allocate continued = some after

theorem AllocationRun.match_is_queued {Space : Type}
    {allocator : rwlog_answers.slots.AllocateSlot Space View} {draft : NativeDraft}
    {allocate : Work → Option (Vec (Option View))}
    (run : AllocationRun allocator impl draft pending offered allocate matchTicket)
    (allocates : JoinSlots.Allocates allocator)
    {start : Nat} {work : Work} {bindings : Vec (Option View)}
    (queued : work ∈ pending start) (decoded : allocate work = some bindings)
    (fits : bindings.val.length ≤ draft.width.val) (empty : ∀ entry ∈ bindings.val, entry = none) :
    ∃ tick registers matching, start < tick ∧ registers.val.length = draft.width.val ∧
      (∀ v, slot registers.val v = none) ∧
      unify.Unification.with_memo impl registers (matchEquations draft) = .ok matching ∧
      matchTicket matching ∈ pending tick := by
  have finish (fuel : Nat) : ∀ start work bindings,
      draft.width.val - bindings.val.length = fuel → work ∈ pending start →
      allocate work = some bindings → bindings.val.length ≤ draft.width.val →
      (∀ entry ∈ bindings.val, entry = none) →
      ∃ tick registers matching, start < tick ∧ registers.val.length = draft.width.val ∧
        (∀ v, slot registers.val v = none) ∧
        unify.Unification.with_memo impl registers (matchEquations draft) = .ok matching ∧
        matchTicket matching ∈ pending tick := by
    induction fuel using Nat.strong_induction_on with
    | h fuel smaller =>
      intro start work bindings measured queued decoded inRange empty
      obtain ⟨offset, waiting⟩ := List.getElem?_of_mem queued
      let tick := start + offset
      obtain ⟨ready, after, ran, result⟩ := run.service tick work bindings
        (services_position run.fifo start offset waiting) decoded
      have stepped := JoinSlots.prepare_spec allocates bindings draft.width inRange
      rw [ran, WP.spec_ok] at stepped
      cases ready with
      | true =>
        obtain ⟨matching, compiled, present⟩ := result
        obtain ⟨kept, length⟩ := stepped
        have clean : ∀ entry ∈ after.val, entry = none := by simpa [kept] using empty
        exact ⟨tick + 1, after, matching, by omega, length, JoinSlots.all_empty_slots clean, compiled, present⟩
      | false =>
        obtain ⟨continued, present, retained⟩ := result
        obtain ⟨added, beforeFull⟩ := stepped
        have size : after.val.length = bindings.val.length + 1 := by simp [added]
        have clean : ∀ entry ∈ after.val, entry = none := by
          rw [added]
          intro entry mem
          exact (List.mem_append.mp mem).elim (empty entry) List.mem_singleton.mp
        obtain ⟨finishTick, registers, matching, later, width, clean, compiled, present⟩ :=
          smaller _ (by omega) (tick + 1) continued after rfl present retained (by omega) clean
        exact ⟨finishTick, registers, matching, by omega, width, clean, compiled, present⟩
  exact finish _ start work bindings rfl queued decoded fits empty

/-- Start from the real compiled join draft and the actual empty register
vector moved into its matching phase. A refutation excludes the conjunction
of the captured rows under the chosen interpretation. -/
theorem MatchRun.joined_match_is_serviced {Space : Type} {storage : rwlog_answers.assemble.Reserve Space}
    (run : MatchRun impl original matchTicket readTicket arena pending offered retired failed capturedAt)
    (laws : MemoLaws impl members) (injective : Function.Injective symbol)
    (reserves : Reserves storage) {left right : NativeAnswer} {initial final : NativeDraft}
    (compiled : Compiled storage left right firstPosition initial final)
    (emptyDraft : initial.terms.columns.val = [] ∧ initial.equations.val = [] ∧ initial.terms.constraints.val = [])
    (lhs rhs : Row) (term : NativeView → Pat) (inputs : InputsAt left right lhs rhs term)
    (meaning : Interp) (bindings : Vec (Option View))
    (emptyBindings : ∀ v, slot bindings.val v = none)
    (captured : EquationListAt original symbol bindings.val.length (matchEquations final).val
      (decodedDraft term final).equations)
    {start : KernelState M} (made : unify.Unification.with_memo impl bindings (matchEquations final) = .ok start)
    {startTick : Nat} (sinceCapture : capturedAt ≤ startTick) (queued : matchTicket start ∈ pending startTick)
    (fits : ∀ count before, NativeMatchPauses impl original symbol start count before → Room before (1#usize)) :
    ∃ tick before after status remaining, startTick ≤ tick ∧ offered tick = some (matchTicket before) ∧
      unify.Unification.resume impl before (arena tick) (1#usize) = .ok (status, after, remaining) ∧
      remaining.val = 0 ∧ DraftMatchResult impl original symbol (decodedDraft term final) after status ∧
      MatchHandoff impl matchTicket readTicket pending retired failed (tick + 1) after status ∧
      (status = .NoSolution → ∀ external, ¬ (lhs.ValidInterp meaning external ∧ rhs.ValidInterp meaning external)) := by
  have read := solver_start laws bindings (matchEquations final) emptyBindings captured
  rw [made] at read
  have startShape : unify.Unification.with_memo impl bindings (matchEquations final) ⦃ state =>
      state.phase = .Pending ∧ state.bindings = bindings ⦄ := by
    rw [unify.Unification.with_memo]
    have initialized := laws.empty
    step with initialized as ⟨fresh, memoEmpty⟩
  rw [made] at startShape
  obtain ⟨phase, checkedBindings⟩ := (WP.spec_ok _).mp startShape
  obtain ⟨tick, before, after, status, remaining, later, offeredAt, executed, paid, correct, handed⟩ :=
    run.draft_match_is_serviced laws injective sinceCapture queued ((WP.spec_ok _).mp read) phase
      (by rw [checkedBindings]; exact emptyBindings) fits
  refine ⟨tick, before, after, status, remaining, later, offeredAt, executed, paid, correct, handed, ?_⟩
  rintro rfl external matched
  have exactDraft := compiled.decoded_exact reserves emptyDraft lhs rhs term inputs meaning external
  exact no_solution_exact_interp meaning _ external correct (exactDraft.mpr matched)

/-- The queued readback uses exactly the solved binding vector certified
by the match of this draft. -/
theorem solved_read_ticket {draft : Draft} {after : KernelState M} {later : Nat}
    (correct : DraftMatchResult impl original symbol draft after .Solved)
    (handed : MatchHandoff impl matchTicket readTicket pending retired failed later after .Solved) :
    readTicket after.bindings ∈ pending later ∧ SolvedAt original symbol draft.equations after := by
  obtain ⟨bindings, moved, queued⟩ := handed
  change unify.take_solved_bindings impl after ⦃ found =>
    found = some after.bindings ∧ SolvedAt original symbol draft.equations after ⦄ at correct
  rw [moved] at correct
  obtain ⟨same, solved⟩ := (WP.spec_ok _).mp correct
  exact ⟨Option.some.inj same ▸ queued, solved⟩

end RwLogVerified.RuntimeMatchService
