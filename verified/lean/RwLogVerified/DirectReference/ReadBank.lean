import RwLogVerified.DirectReference.ReadOrder
import RwLogVerified.DirectTerm.Termination

/-! The actual matcher preserves the acyclic finite expansion rank at the
successful bank handed to readback. -/

namespace RwLogVerified.Runtime.Term

open Aeneas Aeneas.Std Result RwLog rwlog_certificate.rwlog_term

private theorem solution_keeps_bank {nodes : Slice Node} {spell : Nat → Sym}
    {before after : KernelState} {θ : Nat → Pat} {rank : View → Nat}
    (receipt : MatchStepAt rank nodes spell before θ after) (solved : after.phase = .Done .Solved) :
    after.bindings = before.bindings := by
  cases active : before.phase
  all_goals rw [MatchStepAt, active] at receipt
  case Done => exact congrArg (fun state : KernelState => state.bindings) receipt
  case Pending =>
    rcases receipt with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
    · rfl
    · cases solved
  case Left =>
    rcases receipt with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases solved
  case Right =>
    rcases receipt with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, compared, rfl⟩
    · cases solved
    · cases compared <;> cases solved
  case Occurs =>
    obtain ⟨_, _, phase, _, scan, _, rfl⟩ := receipt
    change phase = .Done .Solved at solved
    subst phase
    exact scan.2.2.elim

private theorem rank_unchanged {nodes : Slice Node} {spell : Nat → Sym} {before after : KernelState}
    {θ : Nat → Pat} {rank : View → Nat} (old : RankedMatch nodes spell before θ rank)
    (next : StepAt nodes spell before after) (same : after.bindings = before.bindings) :
    RankedMatch nodes spell after θ rank := by
  obtain ⟨witness, well⟩ := next.well
  have equal : witness = θ := model_unique (by simpa only [same] using well.model) old.correct.model
  exact ⟨equal ▸ well, same.symm ▸ old.expanded, same.symm ▸ old.ranks⟩

/-- Every actual non-rejecting matcher step preserves a finite expansion
rank, including the final transition exposing the solved bank. -/
theorem ranked_native_match_step {nodes : Slice Node} {spell : Nat → Sym}
    (distinct : Function.Injective spell) {before after : KernelState} {θ : Nat → Pat} {rank : View → Nat}
    (old : RankedMatch nodes spell before θ rank) (room : Room before) (step : NativeEdge nodes spell before after) :
    after.phase = .Done .NoSolution ∨ ∃ (next : Nat → Pat) (nextRank : View → Nat), RankedMatch nodes spell after next nextRank := by
  have native := match_step_receipt nodes spell distinct before θ old.correct rank old.ranks room.1 room.2
  rw [step.1] at native
  have physical := (WP.spec_ok _).mp native
  by_cases finished : ∃ status, before.phase = .Done status
  · obtain ⟨status, done⟩ := finished
    have identity : after = before := by simpa only [MatchStepAt, done] using physical
    exact .inr ⟨θ, rank, identity.symm ▸ old⟩
  · have outcome := measured_match_transition old physical step.2 (fun status done => finished ⟨status, done⟩)
    cases outcome with
    | solved accepted =>
      exact .inr ⟨θ, rank, rank_unchanged old step.2 (solution_keeps_bank physical accepted)⟩
    | rejected refused => exact .inl refused
    | next rankAt _ => exact .inr ⟨_, _, rankAt⟩

/-- A native trace reaching Solved preserves a finite expansion model for
the exact bank used by the protected reader. -/
theorem solved_trace_ranked {nodes : Slice Node} {spell : Nat → Sym} (distinct : Function.Injective spell)
    {start final : KernelState} {θ : Nat → Pat} {rank : View → Nat} {n : Nat}
    (old : RankedMatch nodes spell start θ rank)
    (trace : Trace (NativeEdge nodes spell) start n final)
    (space : ∀ i state, Trace (NativeEdge nodes spell) start i state → Room state)
    (solved : final.phase = .Done .Solved) :
    ∃ (model : Nat → Pat) (rank : View → Nat), RankedMatch nodes spell final model rank := by
  have observed :
      final.phase = .Done .NoSolution ∨ ∃ (model : Nat → Pat) (rank : View → Nat), RankedMatch nodes spell final model rank := by
    clear solved
    induction trace with
    | root => exact .inr ⟨θ, rank, old⟩
    | extend path step ih =>
      rcases ih with rejected | ⟨other, size, ranked⟩
      · left
        have same := step.1
        rw [direct.Kernel.step.eq_def, rejected] at same
        cases Result.ok_injective same
        exact rejected
      · exact ranked_native_match_step distinct ranked (space _ _ path) step
  rcases observed with impossible | ranked
  · rw [solved] at impossible
    cases impossible
  · exact ranked

/-- The same unifier either allocates dense slots or keeps a ranked model of
the original scoped equations. -/
inductive MatchReadyAt (nodes : Slice Node) (names : Nat → Sym) (width : Usize)
    (equations : List Equation) : direct.Unifier → Prop where
  | boot {state} : BootAt equations width state → MatchReadyAt nodes names width equations state
  | ready {state} : SolutionsAt nodes names width equations state →
      (∃ θ rank, RankedMatch nodes names state.state θ rank) →
      MatchReadyAt nodes names width equations state

theorem checked_add_has_room (count extra : Usize) :
    core.option.Option.is_some (Usize.checked_add count extra) = true ↔
      count.val + extra.val ≤ Usize.max := by
  have exactSum := Usize.checked_add_bv_spec count extra
  cases added : Usize.checked_add count extra with
  | none =>
    rw [added] at exactSum
    change false = true ↔ _
    exact ⟨by simp, fun bounded => (Nat.not_le_of_gt exactSum bounded).elim⟩
  | some sum =>
    rw [added] at exactSum
    change true = true ↔ _
    exact ⟨fun _ => exactSum.1, fun _ => rfl⟩

/-- A successful capacity probe bounds exactly the two stacks used by
the next unifier step. -/
theorem match_has_room {state : direct.Unifier} (enough : state.has_room = .ok true) :
    Room state.state := by
  have pending := checked_add_has_room state.state.pending.len 2#usize
  have occurs := checked_add_has_room state.state.occurs.len 2#usize
  simp only [direct.Unifier.has_room, lift, bind_ok] at enough
  split at enough
  · rename_i allocated
    exact ⟨by simpa using pending.mp allocated,
      by simpa using occurs.mp (Result.ok_injective enough)⟩
  · cases Result.ok_injective enough

private theorem ranked_unifier_step {nodes : Slice Node} {names : Nat → Sym}
    {width : Usize} {equations : List Equation} {before after : direct.Unifier}
    {status : direct.Status}
    (distinct : Function.Injective names) (solutions : SolutionsAt nodes names width equations before)
    (ranked : ∃ θ rank, RankedMatch nodes names before.state θ rank)
    (room : Room before.state) (taken : before.step nodes = .ok (status, after)) :
    DecisionAt nodes names width equations after status ∧
      (status = .Pending → MatchReadyAt nodes names width equations after) ∧
      (status = .Solved → after.state.bindings.val.length = width.val ∧
        ∃ θ rank, RankedMatch nodes names after.state θ rank) := by
  obtain ⟨widthAt, loaded, _, equivalent⟩ := solutions
  have loadedEq : before.state.bindings.len = before.width :=
    UScalar.eq_of_val_eq (loaded.trans (congrArg UScalar.val widthAt).symm)
  have kernelCall := taken
  simp only [direct.Unifier.step, loadedEq, lt_irrefl, ite_false] at kernelCall
  obtain ⟨kernel, called, _⟩ := SourceCertificate.returnedBind kernelCall
  have physical : before = (⟨width, before.state⟩ : direct.Unifier) := by
    cases before
    simp_all
  have returned := unifier_step_of_kernel loaded called
  rw [← physical] at returned
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (taken.symm.trans returned))
  obtain ⟨θ, rank, old⟩ := ranked
  have checked := step_spec nodes names distinct before.state θ old.correct room.1 room.2
  rw [called] at checked
  have mathematical := (WP.spec_ok _).mp checked
  have next : SolutionsAt nodes names width equations ⟨width, kernel⟩ :=
    ⟨rfl, mathematical.width.trans loaded, mathematical.well,
      fun σ => (equivalent σ).trans (mathematical.exactSolutions σ)⟩
  have nextRank := ranked_native_match_step distinct old room ⟨called, mathematical⟩
  refine ⟨decision_of_state nodes names width equations _ next, ?_, ?_⟩
  · intro pending
    rcases nextRank with stopped | ready
    · simp [stopped, StatusOf] at pending
    · exact .ready next ready
  · intro solved
    rcases nextRank with stopped | ready
    · simp [stopped, StatusOf] at solved
    · exact ⟨next.2.1, ready⟩

/-- Retain the exact decision and the expansion rank across one extracted
unifier step. Only a successful solve can hand the bank to readback. -/
theorem match_ready_step {nodes : Slice Node} {names : Nat → Sym}
    {width : Usize} {equations : List Equation} {before after : direct.Unifier}
    {status : direct.Status}
    (distinct : Function.Injective names) (typed : InitialEquations nodes names width equations)
    (ready : MatchReadyAt nodes names width equations before)
    (room : Room before.state) (taken : before.step nodes = .ok (status, after)) :
    DecisionAt nodes names width equations after status ∧
      (status = .Pending → MatchReadyAt nodes names width equations after) ∧
      (status = .Solved → after.state.bindings.val.length = width.val ∧
        ∃ θ rank, RankedMatch nodes names after.state θ rank) := by
  cases ready with
  | boot initial =>
    by_cases short : before.state.bindings.val.length < width.val
    · have allocated := allocate_spec nodes before equations width initial short
      rw [taken, WP.spec_ok] at allocated
      obtain ⟨rfl, started, _⟩ := allocated
      exact ⟨trivial, fun _ => .boot started, by simp⟩
    · have loaded := Nat.le_antisymm initial.2.1 (Nat.le_of_not_gt short)
      have solutions := allocated_at nodes names width equations typed before initial loaded
      obtain ⟨θ, well⟩ := solutions.2.2.1
      have blank := initial.2.2.1
      have fixed : θ = Term.var := model_unique well.model (Model.empty nodes names _ _ blank)
      obtain ⟨rank, ranked⟩ := initial_rank (fixed ▸ well) blank
      exact ranked_unifier_step distinct solutions ⟨Term.var, rank, ranked⟩ room taken
  | ready solutions ranked => exact ranked_unifier_step distinct solutions ranked room taken

end RwLogVerified.Runtime.Term

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result RwLog rwlog_certificate.rwlog_term

/-- The protected cursor takes its expansion rank from the solved native
bank, even when the semantic solver witness was introduced independently. -/
theorem solved_bank_read_order (ctx : ReadContext) (final : Runtime.Term.KernelState)
    (scope : ctx.scope = .Solved final.bindings) (well : ctx.Well)
    {θ : Nat → Pat} {rank : Runtime.Term.View → Nat}
    (modeled : Runtime.Term.RankedMatch ctx.base ctx.spell final θ rank) :
    ∃ rank, ReadOrder ctx rank := by
  rw [ReadContext.Well, scope] at well
  have same := Runtime.Term.model_unique well modeled.correct.model
  exact ordered_solver_readback ctx final.bindings scope (same.symm ▸ modeled.expanded)

end RwLogVerified.DirectReference
