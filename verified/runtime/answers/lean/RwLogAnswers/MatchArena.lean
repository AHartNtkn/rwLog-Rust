import RwLogAnswers.MatchFinite

/-! A suspended match observes only held views. An append to the shared
arena cannot change the native result of a one-credit ticket. -/

namespace RwLogAnswers

open Aeneas Aeneas.Std Result rwlog_term RwLog
open RwLogVerified.Runtime.Term

theorem hop_on_appended_arena {original later : Slice Node} {env : Slice (Option View)} {v : View}
    (extension : PrefixAt original later)
    (ready : ∃ head, HeadAt original env.val.length v head) :
    view.hop original env v = view.hop later env v := by
  obtain ⟨head, loaded⟩ := ready
  have node : ∃ n, original.val[v.term.val]? = some n := by
    cases head with
    | Var slot =>
      obtain ⟨raw, found, _, _⟩ := loaded
      exact ⟨_, found⟩
    | Sym code => exact ⟨_, loaded⟩
    | App l r => exact ⟨_, loaded.1⟩
  obtain ⟨stored, read⟩ := node
  have retained := extension v.term.val stored read
  simp only [view.hop, view.read, slice_get_list, read, retained]

private theorem scan_on_appended_arena {M : Type} {impl : unify.OccursMemo M}
    {original later : Slice Node} (extension : PrefixAt original later) (state : KernelState M)
    (target : Usize) (rhs : View)
    (valid : ∀ v, (.Visit v : ScanFrame) ∈ state.occurs.val →
      ∃ head, HeadAt original state.bindings.deref.val.length v head) :
    unify.Unification.scan_occurs impl state original target rhs =
      unify.Unification.scan_occurs impl state later target rhs := by
  obtain ⟨⟨item, tail⟩, takenAt, taken⟩ := result_exact (take_last_spec
    rwlog_term.unify.ScanFrame.Insts.CoreMarkerCopy state.occurs)
  simp only [unify.Unification.scan_occurs, takenAt, bind_ok]
  cases item with
  | none => rfl
  | some frame =>
    cases frame with
    | Finish v => rfl
    | Visit v =>
      have previous : state.occurs.val = tail.val ++ [.Visit v] := taken
      have stable := hop_on_appended_arena extension (valid v (by simp [previous]))
      simp [stable]

theorem match_step_on_appended_arena {M : Type} {impl : unify.OccursMemo M} {members : M → Set View}
    {original later : Slice Node} {symbol : Nat → Sym} {before : KernelState M} {θ : Nat → Pat}
    (extension : PrefixAt original later) (well : KernelWell members original symbol before θ) :
    unify.Unification.step impl before original = unify.Unification.step impl before later := by
  simp only [unify.Unification.step.eq_def]
  have active := well.phase
  cases phase : before.phase with
  | Pending => rfl
  | Done status => rfl
  | Left l r =>
    rw [phase] at active
    have known : ∃ head, HeadAt original before.bindings.deref.val.length l head := by
      simpa only [deref_list] using valid_head active.2.2.1
    simp only [hop_on_appended_arena extension known]
  | Right l head r =>
    rw [phase] at active
    have known : ∃ head, HeadAt original before.bindings.deref.val.length r head := by
      simpa only [deref_list] using valid_head active.2.2.1.2
    simp only [hop_on_appended_arena extension known]
  | Occurs target rhs =>
    rw [phase] at active
    obtain ⟨term, raw, _, _, _, search⟩ := active
    have valid (v : View) (seen : (.Visit v : ScanFrame) ∈ before.occurs.val) :
        ∃ head, HeadAt original before.bindings.deref.val.length v head := by
      simpa only [deref_list] using valid_head (scan_visit_valid search.stack seen)
    simp only [scan_on_appended_arena extension before target rhs valid]

private theorem reported_status_unique {phase : Phase} {first second : Status} {a b : Usize}
    (prior : StatusAt first phase a) (later : StatusAt second phase b) : first = second := by
  cases phase with
  | Done status => exact prior.trans later.symm
  | Pending | Left | Right | Occurs => exact prior.1.trans later.1.symm

theorem match_credit_on_appended_arena {M : Type} {impl : unify.OccursMemo M} {members : M → Set View}
    (laws : MemoLaws impl members) {original later : Slice Node} {symbol : Nat → Sym}
    (injective : Function.Injective symbol) {before : KernelState M} {θ : Nat → Pat}
    (extension : PrefixAt original later) (well : KernelWell members original symbol before θ)
    (live : ∀ status, before.phase ≠ .Done status) (room : Room before (1#usize)) :
    unify.Unification.resume impl before original (1#usize) = unify.Unification.resume impl before later (1#usize) := by
  have current := step_spec members impl laws original symbol injective before θ well room.1 room.2
  obtain ⟨after, executed, _⟩ := result_exact current
  have unchanged := match_step_on_appended_arena (impl := impl) extension well
  have firstStep : unify.Unification.step impl before original ⦃ out => out = after ⦄ := by
    rw [executed]
    exact (WP.spec_ok _).mpr rfl
  have laterStep : unify.Unification.step impl before later ⦃ out => out = after ⦄ := by
    rw [← unchanged]
    exact firstStep
  obtain ⟨⟨first, oldState, oldRoom⟩, oldResult, oldPaid, oldStatus, oldExact⟩ :=
    result_exact (resume_single_step original before _ live firstStep)
  obtain ⟨⟨second, newState, newRoom⟩, newResult, newPaid, newStatus, newExact⟩ :=
    result_exact (resume_single_step later before _ live laterStep)
  subst oldState newState
  have sameStatus := reported_status_unique oldStatus newStatus
  have sameRoom := UScalar.eq_of_val_eq (oldPaid.trans newPaid.symm)
  rw [oldResult, newResult, sameStatus, sameRoom]

private theorem NativeMatchPauses.ready {M : Type} {impl : unify.OccursMemo M} {members : M → Set View}
    (laws : MemoLaws impl members) {original : Slice Node} {symbol : Nat → Sym}
    (injective : Function.Injective symbol) {start after : KernelState M} {count : Nat}
    (initial : ∃ θ, KernelWell members original symbol start θ)
    (active : ∀ status, start.phase ≠ .Done status)
    (fits : ∀ count state, NativeMatchPauses impl original symbol start count state → Room state (1#usize))
    (visits : NativeMatchPauses impl original symbol start count after) :
    (∃ θ, KernelWell members original symbol after θ) ∧ ∀ status, after.phase ≠ .Done status := by
  induction visits with
  | root => exact ⟨initial, active⟩
  | @pause count prior after remaining earlier ran paid semantic ih =>
    have justified := resume_correct members impl laws original symbol injective prior (1#usize)
      ⟨ih.1, fits count prior earlier⟩
    rw [ran] at justified
    have observed := (WP.spec_ok _).mp justified
    obtain ⟨⟨θ, well⟩, _⟩ := observed.1
    refine ⟨⟨θ, well⟩, ?_⟩
    intro status terminal
    have reported := observed.2.1
    rw [terminal] at reported
    change unify.Status.Paused = status at reported
    subst status
    have impossible := well.phase
    rw [terminal] at impossible
    exact impossible

/-- The queue can interleave other producers and grow the arena between
tickets. At each ticket the held match uses the corresponding live slice. -/
inductive InterleavedMatchPauses {M : Type} (impl : unify.OccursMemo M)
    (arenaAt : Nat → Slice Node) (start : KernelState M) : Nat → KernelState M → Prop where
  | root : InterleavedMatchPauses impl arenaAt start 0 start
  | service {count : Nat} {before after : KernelState M} {remaining : Usize} :
      InterleavedMatchPauses impl arenaAt start count before →
      unify.Unification.resume impl before (arenaAt count) (1#usize) = .ok (.Paused, after, remaining) →
      remaining.val = 0 → InterleavedMatchPauses impl arenaAt start (count + 1) after

theorem NativeMatchPauses.interleave {M : Type} {impl : unify.OccursMemo M} {members : M → Set View}
    (laws : MemoLaws impl members) {original : Slice Node} {symbol : Nat → Sym}
    (injective : Function.Injective symbol) {start after : KernelState M} {count : Nat}
    (initial : ∃ θ, KernelWell members original symbol start θ)
    (active : ∀ status, start.phase ≠ .Done status)
    (fits : ∀ count state, NativeMatchPauses impl original symbol start count state → Room state (1#usize))
    (arenaAt : Nat → Slice Node) (extensions : ∀ count, PrefixAt original (arenaAt count))
    (visits : NativeMatchPauses impl original symbol start count after) :
    InterleavedMatchPauses impl arenaAt start count after := by
  induction visits with
  | root => exact .root
  | @pause count prior after remaining earlier ran paid semantic ih =>
    obtain ⟨⟨θ, well⟩, live⟩ := earlier.ready laws injective initial active fits
    rw [match_credit_on_appended_arena laws injective (extensions count) well live (fits count prior earlier)] at ran
    exact ih.service ran paid

theorem NativeMatchDecision.interleave {M : Type} {impl : unify.OccursMemo M} {members : M → Set View}
    (laws : MemoLaws impl members) {original : Slice Node} {symbol : Nat → Sym}
    (injective : Function.Injective symbol) {start : KernelState M}
    (initial : ∃ θ, KernelWell members original symbol start θ)
    (active : ∀ status, start.phase ≠ .Done status)
    (fits : ∀ count state, NativeMatchPauses impl original symbol start count state → Room state (1#usize))
    (arenaAt : Nat → Slice Node) (extensions : ∀ count, PrefixAt original (arenaAt count))
    (decided : NativeMatchDecision impl original symbol start) :
    ∃ (count : Nat) (before after : KernelState M) (status : Status) (remaining : Usize),
      InterleavedMatchPauses impl arenaAt start count before ∧
      unify.Unification.resume impl before (arenaAt count) (1#usize) = .ok (status, after, remaining) ∧
      remaining.val = 0 ∧ StatusAt status after.phase remaining ∧ (status = .Solved ∨ status = .NoSolution) ∧
      DecisionAt original symbol start after status := by
  obtain ⟨count, before, after, status, remaining, visits, ran, paid, reported, terminal, sound⟩ := decided.result
  obtain ⟨⟨θ, well⟩, live⟩ := visits.ready laws injective initial active fits
  rw [match_credit_on_appended_arena laws injective (extensions count) well live (fits count before visits)] at ran
  exact ⟨count, before, after, status, remaining, visits.interleave laws injective initial active fits arenaAt extensions,
    ran, paid, reported, terminal, sound⟩

end RwLogAnswers
