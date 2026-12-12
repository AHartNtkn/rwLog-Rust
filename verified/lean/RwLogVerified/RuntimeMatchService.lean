import RwLogAnswers.JoinedMatchProgress
import RwLogVerified.RuntimeRowArena
import RwLog.Runtime.SchedulerInvariant

/-! A matching answer job keeps its draft and terms on the live FIFO. The held
unification state advances only when its ticket is offered. -/

namespace RwLogVerified.RuntimeMatchService

open Aeneas Aeneas.Std Result rwlog_term RwLog
open RwLog.Runtime.SchedulerInvariant RwLogAnswers Runtime.Term
open alloc.vec (Vec)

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

/-- The answer and term crates expose separate Lean types for the same Rust
view. This projects the term crate's fields from the saved equation vector. -/
def matchEquations (draft : NativeDraft) : Vec Equation :=
  Vec.from (draft.equations.val.map (fun (left, right) =>
    (RuntimeRowArena.viewOf left, RuntimeRowArena.viewOf right))) (by simp)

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
