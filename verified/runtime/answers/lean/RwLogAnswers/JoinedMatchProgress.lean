import RwLogAnswers.MatchArena
import RwLogAnswers.JobMatched

/-! The live joined draft has finite matching service. Exact refutation
or the actual moved binding vector is determined before readback. -/

namespace RwLogAnswers

open Aeneas Aeneas.Std Result rwlog_term RwLog
open RwLogVerified.Runtime.Term

def DraftMatchResult {M : Type} (impl : unify.OccursMemo M) (nodes : Slice Node) (symbol : Nat → Sym)
    (draft : Draft) (after : KernelState M) : Status → Prop
  | .Solved => unify.take_solved_bindings impl after ⦃ moved =>
      moved = some after.bindings ∧ SolvedAt nodes symbol draft.equations after ⦄
  | .NoSolution => ∀ witness : Assignment, ¬ draft.equations.Unifies witness
  | _ => False

structure FiniteDraftMatch {M : Type} (impl : unify.OccursMemo M) (nodes : Slice Node) (symbol : Nat → Sym)
    (arenaAt : Nat → Slice Node) (draft : Draft) (start : KernelState M) : Prop where
  outcome : ∃ (count : Nat) (before after : KernelState M) (status : Status) (remaining : Usize),
    InterleavedMatchPauses impl arenaAt start count before ∧
    unify.Unification.resume impl before (arenaAt count) (1#usize) = .ok (status, after, remaining) ∧
    remaining.val = 0 ∧ DraftMatchResult impl nodes symbol draft after status

theorem finite_draft_match {M : Type} {impl : unify.OccursMemo M} {members : M → Set View}
    (laws : MemoLaws impl members) (nodes : Slice Node) (symbol : Nat → Sym)
    (injective : Function.Injective symbol) (draft : Draft) (start : KernelState M)
    (read : SolverAt (members := members) nodes symbol draft.equations start)
    (pending : start.phase = .Pending) (empty : ∀ v, slot start.bindings.val v = none)
    (arenaAt : Nat → Slice Node) (extensions : ∀ n, PrefixAt nodes (arenaAt n))
    (fits : ∀ count state, NativeMatchPauses impl nodes symbol start count state → Room state (1#usize)) :
    FiniteDraftMatch impl nodes symbol arenaAt draft start := by
  obtain ⟨previous, mode⟩ := read.well
  have exactModel := model_unique mode.model (Model.empty nodes symbol _ _ empty)
  have well := exactModel ▸ mode
  obtain ⟨allowed, rank, held⟩ := joined_match_start well empty pending
  have active (status : Status) : start.phase ≠ .Done status := by intro same; rw [pending] at same; cases same
  have decision := native_match_eventually laws nodes symbol injective start fits .root held active
  obtain ⟨count, before, after, status, remaining, visited, ran, paid, reported, closed, sound⟩ :=
    decision.interleave laws injective read.well active fits arenaAt extensions
  refine ⟨count, before, after, status, remaining, visited, ran, paid, ?_⟩
  rcases closed with rfl | rfl
  · obtain ⟨θ, modeled, unifies, factors⟩ := sound
    apply WP.spec_mono (take_solved_spec (impl := impl) after remaining reported)
    intro moved native
    exact ⟨native, θ, modeled, (read.meaning θ).mpr unifies,
      fun σ matchesDraft => factors σ ((read.meaning σ).mp matchesDraft)⟩
  · exact fun σ matchesDraft => sound σ ((read.meaning σ).mp matchesDraft)

/-- The exact joining draft is obtained from the real scoped equation
vector and the native empty-slot constructor. -/
theorem finite_native_join_match {M : Type} {impl : unify.OccursMemo M} {members : M → Set View}
    (laws : MemoLaws impl members) (nodes : Slice Node) (symbol : Nat → Sym)
    (injective : Function.Injective symbol) (left right : Row) (width : Nat)
    (columns : List ScopedColumn) (pairs : List ScopedEquation) (decodeLeft decodeRight : Usize → Pat)
    (bindings : alloc.vec.Vec (Option View)) (equations : alloc.vec.Vec Equation)
    (empty : ∀ v, slot bindings.val v = none) (offset : Usize)
    (selected : equations.val = pairs.map (scopeEquation offset))
    (represented : ∀ eq ∈ pairs,
      TermAt nodes symbol bindings.val.length (scopeView offset eq.1) (decodeScope decodeLeft decodeRight eq.1) ∧
      TermAt nodes symbol bindings.val.length (scopeView offset eq.2) (decodeScope decodeLeft decodeRight eq.2))
    (start : KernelState M) (made : unify.Unification.with_memo impl bindings equations = .ok start)
    (arenaAt : Nat → Slice Node) (extensions : ∀ n, PrefixAt nodes (arenaAt n))
    (fits : ∀ count state, NativeMatchPauses impl nodes symbol start count state → Room state (1#usize)) :
    FiniteDraftMatch impl nodes symbol arenaAt (mergeDraft left right width columns pairs decodeLeft decodeRight) start := by
  have intended := native_join_start laws bindings equations empty offset pairs decodeLeft decodeRight selected represented
  rw [made] at intended
  have read := (WP.spec_ok _).mp intended
  have initialized : unify.Unification.with_memo impl bindings equations ⦃ state =>
      state.phase = .Pending ∧ state.bindings = bindings ⦄ := by
    rw [unify.Unification.with_memo]
    have initMemo := laws.empty
    step with initMemo as ⟨fresh, known⟩
  rw [made] at initialized
  have phase := (WP.spec_ok _).mp initialized
  exact finite_draft_match laws nodes symbol injective _ start read phase.1
    (by rw [phase.2]; exact empty) arenaAt extensions fits

theorem solved_draft_readback {M : Type} {impl : unify.OccursMemo M} {nodes readNodes : Slice Node}
    {symbol : Nat → Sym} {draft : Draft} {after : KernelState M}
    (terminal : DraftMatchResult impl nodes symbol draft after .Solved)
    {bindings : alloc.vec.Vec (Option View)} (moved : unify.take_solved_bindings impl after = .ok (some bindings))
    (extension : PrefixAt nodes readNodes) {allocated : List Nat} {output : Row}
    (unique : allocated.Nodup) (observed : RowReadbackAt readNodes bindings.deref allocated symbol draft.toRow output)
    (sorts : Sorts) (external : Assignment) :
    output.Valid sorts external ↔ draft.Valid sorts external := by
  change unify.take_solved_bindings impl after ⦃ raw =>
    raw = some after.bindings ∧ SolvedAt nodes symbol draft.equations after ⦄ at terminal
  rw [moved] at terminal
  have ⟨actual, θ, modeled, sound, factors⟩ := (WP.spec_ok _).mp terminal
  obtain rfl := Option.some.inj actual
  have known : Model readNodes symbol after.bindings.deref.val.length after.bindings.deref.val θ := by
    simpa only [deref_list] using model_stable extension modeled
  exact job_readback_exact observed unique known sound factors sorts external

theorem rejected_draft_empty {M : Type} {impl : unify.OccursMemo M} {nodes : Slice Node}
    {symbol : Nat → Sym} {draft : Draft} {after : KernelState M}
    (terminal : DraftMatchResult impl nodes symbol draft after .NoSolution)
    (sorts : Sorts) (external : Assignment) :
    ¬ draft.Valid sorts external := no_solution_exact sorts draft external terminal

end RwLogAnswers
