import RwLogAnswers.MatchProgress

/-! Fair delivery of native one-credit Match tickets eventually decides
the held equation system, provided every requested ticket can be served. -/

namespace RwLogAnswers

open Aeneas Aeneas.Std Result rwlog_term RwLog
open RwLogVerified.Runtime.Term

theorem result_exact {A : Type} {computation : Result A} {post : A → Prop}
    (checked : WP.spec computation post) : ∃ value, computation = .ok value ∧ post value := by
  cases computation with
  | ret value => exact ⟨value, rfl, (WP.spec_ok _).mp checked⟩
  | vis action next => exact ((WP.spec_vis action next).mp checked).elim
  | div => exact (WP.spec_div.mp checked).elim

theorem resume_single_step {M : Type} {impl : unify.OccursMemo M}
    (nodes : Slice Node) (before : KernelState M) (p : KernelState M → Prop)
    (live : ∀ status, before.phase ≠ .Done status)
    (step : unify.Unification.step impl before nodes ⦃ after => p after ⦄) :
    unify.Unification.resume impl before nodes (1#usize) ⦃ statuses after remaining =>
      remaining.val = 0 ∧ StatusAt statuses after.phase remaining ∧ p after ⦄ := by
  let valid (state : KernelState M) (work : Usize) :=
    (work.val = 1 ∧ state = before) ∨ (work.val = 0 ∧ p state)
  have each : ∀ state available remaining, remaining.val + 1 = available.val → valid state available →
      unify.Unification.step impl state nodes ⦃ after => valid after remaining ∧ True ⦄ := by
    intro state available remaining used preserved
    rcases preserved with ⟨one, same⟩ | ⟨none, _⟩
    · subst state
      apply WP.spec_mono step
      exact fun _ represents => ⟨.inr ⟨by omega, represents⟩, trivial⟩
    · omega
  have initial : valid before (1#usize) := .inl ⟨rfl, rfl⟩
  apply WP.spec_mono (resume_budget_spec impl valid (fun _ _ => True) nodes before (1#usize) initial each)
  rintro ⟨status, after, remaining⟩ ⟨⟨_, held, _, _⟩, reported⟩
  rcases held with ⟨none, same⟩ | ⟨paid, afterStep⟩
  · subst after
    cases phase : before.phase with
    | Done status => exact (live status phase).elim
    | Pending | Left | Right | Occurs =>
      rw [phase] at reported
      have impossible := reported.2
      omega
  · exact ⟨paid, reported, afterStep⟩

theorem match_credit {M : Type} {impl : unify.OccursMemo M} {members : M → Set View}
    (laws : MemoLaws impl members) (nodes : Slice Node) (symbol : Nat → Sym)
    (injective : Function.Injective symbol) {allowed : Finset View} {before : KernelState M}
    {θ : Nat → Pat} {rank : View → Nat} {since : Nat}
    (held : MatchProgress members nodes symbol allowed before θ rank since)
    (live : ∀ status, before.phase ≠ .Done status) (room : Room before (1#usize)) :
    unify.Unification.resume impl before nodes (1#usize) ⦃ status after remaining =>
      MatchAdvance members nodes symbol allowed before θ since after ∧
        RunAt members nodes symbol before (1#usize) status after remaining ∧ remaining.val = 0 ⦄ := by
  have pendingRoom : before.pending.val.length + 2 ≤ Usize.max := room.1
  have occursRoom : before.occurs.val.length + 2 ≤ Usize.max := room.2
  have observed := match_step_receipt laws nodes symbol injective before θ held.correct pendingRoom occursRoom
  have semanticStep := step_spec members impl laws nodes symbol injective before θ held.correct pendingRoom occursRoom
  have measured : unify.Unification.step impl before nodes ⦃ after =>
      MatchAdvance members nodes symbol allowed before θ since after ⦄ := by
    apply WP.spec_mono (WP.spec_and observed semanticStep)
    intro after exactStep
    exact measured_match_transition held exactStep.1 exactStep.2 live
  have sound := resume_correct members impl laws nodes symbol injective before (1#usize) ⟨⟨θ, held.correct⟩, room⟩
  apply WP.spec_mono (WP.spec_and (resume_single_step nodes before _ live measured) sound)
  rintro ⟨status, after, remaining⟩ ⟨⟨paid, reported, advance⟩, semantic⟩
  exact ⟨advance, semantic, paid⟩

inductive NativeMatchPauses {M : Type} (impl : unify.OccursMemo M) (nodes : Slice Node)
    (symbol : Nat → Sym) (start : KernelState M) : Nat → KernelState M → Prop where
  | root : NativeMatchPauses impl nodes symbol start 0 start
  | pause {count : Nat} {before after : KernelState M} {remaining : Usize} :
      NativeMatchPauses impl nodes symbol start count before →
      unify.Unification.resume impl before nodes (1#usize) = .ok (.Paused, after, remaining) →
      remaining.val = 0 → SemanticEdge nodes symbol before after →
      NativeMatchPauses impl nodes symbol start (count + 1) after

theorem NativeMatchPauses.exact {M : Type} {impl : unify.OccursMemo M} {nodes : Slice Node}
    {symbol : Nat → Sym} {start after : KernelState M} {count : Nat}
    (visited : NativeMatchPauses impl nodes symbol start count after) :
    SemanticEdge nodes symbol start after := by
  induction visited with
  | root => exact ⟨rfl, fun _ => Iff.rfl⟩
  | pause _ _ _ edge ih => exact ⟨edge.1.trans ih.1, fun σ => (ih.2 σ).trans (edge.2 σ)⟩

structure NativeMatchDecision {M : Type} (impl : unify.OccursMemo M) (nodes : Slice Node)
    (symbol : Nat → Sym) (start : KernelState M) : Prop where
  result : ∃ (count : Nat) (before after : KernelState M) (status : Status) (remaining : Usize),
    NativeMatchPauses impl nodes symbol start count before ∧
    unify.Unification.resume impl before nodes (1#usize) = .ok (status, after, remaining) ∧
    remaining.val = 0 ∧ StatusAt status after.phase remaining ∧ (status = .Solved ∨ status = .NoSolution) ∧
    DecisionAt nodes symbol start after status

private theorem terminal_decision {M : Type} {nodes : Slice Node} {symbol : Nat → Sym}
    {start before after : KernelState M} {status : Status}
    (earlier : SemanticEdge nodes symbol start before) (terminal : status = .Solved ∨ status = .NoSolution)
    (decision : DecisionAt nodes symbol before after status) : DecisionAt nodes symbol start after status := by
  rcases terminal with rfl | rfl
  · obtain ⟨θ, modeled, sound, principal⟩ := decision
    exact ⟨θ, modeled, (earlier.2 θ).mpr sound,
      fun σ agrees => principal σ ((earlier.2 σ).mp agrees)⟩
  · exact fun σ agrees => decision σ ((earlier.2 σ).mp agrees)

private theorem pause_live {M : Type} {members : M → Set View} {nodes : Slice Node} {symbol : Nat → Sym}
    {after : KernelState M} {θ : Nat → Pat} {remaining : Usize}
    (well : KernelWell members nodes symbol after θ) (paused : StatusAt .Paused after.phase remaining) :
    ∀ status, after.phase ≠ .Done status := by
  intro status terminal
  rw [terminal] at paused
  change unify.Status.Paused = status at paused
  subst status
  have invariant := well.phase
  rw [terminal] at invariant
  exact invariant

/-- The condition on word room is explicit. An unavailable credit cannot
be used as evidence that the original draft is empty. -/
theorem native_match_eventually {M : Type} {impl : unify.OccursMemo M} {members : M → Set View}
    (laws : MemoLaws impl members) (nodes : Slice Node) (symbol : Nat → Sym)
    (injective : Function.Injective symbol) (start : KernelState M)
    (fits : ∀ count state, NativeMatchPauses impl nodes symbol start count state → Room state (1#usize))
    {allowed : Finset View} {before : KernelState M} {θ : Nat → Pat} {rank : View → Nat} {since count : Nat}
    (served : NativeMatchPauses impl nodes symbol start count before)
    (held : MatchProgress members nodes symbol allowed before θ rank since)
    (live : ∀ status, before.phase ≠ .Done status) :
    NativeMatchDecision impl nodes symbol start := by
  have sound := match_credit laws nodes symbol injective held live (fits count before served)
  obtain ⟨⟨status, after, remaining⟩, executed, advance, reference, paid⟩ := result_exact sound
  obtain ⟨ready, reported, edge, answer, trace⟩ := reference
  cases status with
  | Solved =>
    exact ⟨count, before, after, _, remaining, served, executed, paid, reported, .inl rfl,
      terminal_decision (after := after) served.exact (.inl rfl) answer⟩
  | NoSolution =>
    exact ⟨count, before, after, _, remaining, served, executed, paid, reported, .inr rfl,
      terminal_decision (after := after) served.exact (.inr rfl) answer⟩
  | Malformed => exact answer.elim
  | Paused =>
    cases advance with
    | solved decided => simp [StatusAt, decided] at reported
    | rejected decided => simp [StatusAt, decided] at reported
    | next progressive decreased =>
      exact native_match_eventually laws nodes symbol injective start fits
        (served.pause executed paid edge) progressive (pause_live progressive.correct reported)
termination_by matchMeasure nodes symbol allowed before θ since
decreasing_by exact decreased

end RwLogAnswers
