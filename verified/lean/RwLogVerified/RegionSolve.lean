import RwLogVerified.DirectTerm.Termination

/-! A region's concrete equation system uses the same verified unifier as the
reference. The region-facing return codes preserve the native decisions. -/
namespace RwLogVerified.RegionSolve

open Aeneas Aeneas.Std Result RwLog rwlog_certificate.rwlog_term
open Runtime.Term (BootAt DecisionAt Equation InitialEquations NativeRun Room SolutionsAt
  allocate_spec allocated_at boot_terminates_traced step_decision unifier_step_of_kernel)
open direct (Phase Status System Unifier)

def code : Status → U8
  | .Pending => 0#u8
  | .Solved => 1#u8
  | .NoSolution => 2#u8
  | .Malformed => 3#u8

theorem solve_of_step {before : System} {after : Unifier} {status : Status}
    (ran : before.solver.step before.nodes.deref = .ok (status, after)) :
    before.solve = .ok (code status, { before with solver := after }) := by
  cases status <;> simp only [System.solve, ran, bind_ok, code] <;> rfl

theorem numeric_solve_of_step {before : System} {after : Unifier} {status : Status}
    (ran : before.solver.step before.nodes.deref = .ok (status, after)) :
    rwlog_certificate.system.solve before = .ok (code status, { before with solver := after }) := by
  exact solve_of_step ran

private theorem step_witness {α : Type} {computation : Result α} {post : α → Prop}
    (known : computation ⦃ result => post result ⦄) :
    ∃ result, computation = .ok result ∧ post result := by
  cases actual : computation with
  | ret result => exact ⟨result, rfl, by simpa only [actual, WP.spec_ok] using known⟩
  | vis effect next => simp only [actual, WP.spec_vis] at known
  | div => simp only [actual, WP.spec_div] at known

/-- Each region call either allocates one slot or applies the already verified
unifier transition. The returned status reflects the original equations. -/
theorem solve_preserves (before : System) (names : Nat → Sym) (distinct : Function.Injective names)
    (width : Usize) (equations : List Equation)
    (typed : InitialEquations before.nodes.deref names width equations)
    (ready : BootAt equations width before.solver ∨
      SolutionsAt before.nodes.deref names width equations before.solver)
    (space : before.solver.state.bindings.val.length = width.val → Room before.solver.state) :
    ∃ after status, before.solve = .ok (code status, after) ∧ after.nodes = before.nodes ∧
      (BootAt equations width after.solver ∨ SolutionsAt after.nodes.deref names width equations after.solver) ∧
      DecisionAt after.nodes.deref names width equations after.solver status := by
  have loaded (full : SolutionsAt before.nodes.deref names width equations before.solver) :
      ∃ after status, before.solve = .ok (code status, after) ∧ after.nodes = before.nodes ∧
        (BootAt equations width after.solver ∨ SolutionsAt after.nodes.deref names width equations after.solver) ∧
        DecisionAt after.nodes.deref names width equations after.solver status := by
    obtain ⟨⟨status, next⟩, actual, preserved, decided⟩ := step_witness
      (step_decision before.nodes.deref names distinct width equations before.solver full (space full.2.1))
    exact ⟨{ before with solver := next }, status, solve_of_step actual, rfl, .inr preserved, decided⟩
  rcases ready with boot | full
  · by_cases short : before.solver.state.bindings.val.length < width.val
    · obtain ⟨⟨status, next⟩, actual, rfl, allocated, _⟩ := step_witness
        (allocate_spec before.nodes.deref before.solver equations width boot short)
      exact ⟨{ before with solver := next }, .Pending, solve_of_step actual, rfl, .inl allocated, trivial⟩
    · exact loaded (allocated_at before.nodes.deref names width equations typed before.solver boot
        (le_antisymm boot.2.1 (Nat.le_of_not_gt short)))
  · exact loaded full

/-- Each edge is one actual call to the region's Rust method. -/
inductive Run (start : System) : Nat → System → Prop where
  | start : Run start 0 start
  | step {n : Nat} {before after : System} {tag : U8} :
      Run start n before → before.solve = .ok (tag, after) → Run start (n + 1) after

theorem run_of_native {nodes : alloc.vec.Vec view.Node} {start final : Unifier} {n : Nat}
    (trace : NativeRun nodes.deref start n final) : Run ⟨nodes, start⟩ n ⟨nodes, final⟩ := by
  induction trace with
  | start => exact .start
  | step _ called ih => exact ih.step (solve_of_step called)

theorem settled {nodes : alloc.vec.Vec view.Node} {solver : Unifier} {status : Status}
    (dense : solver.state.bindings.val.length = solver.width.val) (done : solver.state.phase = .Done status) :
    (System.mk nodes solver).solve = .ok (code status, ⟨nodes, solver⟩) := by
  have kernel : solver.state.step nodes.deref = .ok solver.state := by
    simp only [direct.Kernel.step, done]
  have unifier : solver.step nodes.deref = .ok (status, solver) := by
    cases solver with
    | mk width state =>
      change state.phase = .Done status at done
      have stepped := unifier_step_of_kernel dense kernel
      rw [done] at stepped
      exact stepped
  exact solve_of_step unifier

/-- A prepared region equation system reaches an exact decision through
finitely many calls to `System.solve`, including any initial slot allocation. -/
theorem solve_terminates (start : System) (names : Nat → Sym) (distinct : Function.Injective names)
    (width : Usize) (equations : List Equation)
    (typed : InitialEquations start.nodes.deref names width equations)
    (boot : BootAt equations width start.solver)
    (space : ∀ n state, Run start n state →
      state.solver.state.bindings.val.length = width.val → Room state.solver.state) :
    ∃ n final status, Run start n final ∧ final.nodes = start.nodes ∧
      (status = .Solved ∨ status = .NoSolution) ∧ final.solve = .ok (code status, final) ∧
      DecisionAt final.nodes.deref names width equations final.solver status := by
  have original : (⟨start.nodes, start.solver⟩ : System) = start := by cases start; rfl
  have capacity : ∀ n state, NativeRun start.nodes.deref start.solver n state →
      state.state.bindings.val.length = width.val → Room state.state := by
    intro n state trace full
    exact space _ ⟨start.nodes, state⟩ (original ▸ run_of_native trace) full
  obtain ⟨n, _, final, status, ran, _, _, _, _, exactWidth, dense, done, normal, decision, _⟩ :=
    boot_terminates_traced start.nodes.deref names distinct width equations start.solver typed boot capacity
  exact ⟨_, ⟨start.nodes, final⟩, status, original ▸ run_of_native ran, rfl, normal,
    settled (dense.trans (congrArg UScalar.val exactWidth).symm) done, decision⟩

end RwLogVerified.RegionSolve
