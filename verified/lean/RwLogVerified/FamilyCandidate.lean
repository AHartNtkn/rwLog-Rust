import RwLogVerified.FamilyPorts
import RwLogVerified.RelationalSource
import RwLogVerified.RegionSolve

/-! From the actual selected multiway join assignment to the finite-term
decision. The lifting stops at the first decision, before projection. -/
namespace RwLogVerified.FamilyCandidate

open Aeneas Aeneas.Std Result rwlog_certificate rwlog_relational RwLog
open rwlog_certificate.rwlog_term
open FamilyPorts (Joint arena radix sorts jointProduct)
open Runtime.Term (BootAt DecisionAt Equation InitialEquations Room SolutionsAt)
open RegionSolve (code)
open RelationalSource (patternReader)

abbrev Candidate := product.Candidate Joint

structure Selected (layout : product.Layout) (region : planner.Region) (candidate : Candidate) : Prop where
  ports : candidate.product.ports = region.incidence.len
  assigned : candidate.offset.val = layout.ports.val.length + layout.selectors.val.length
  matching : candidate.product.solved = false

def withSystem (candidate : Candidate) (system : direct.System) : Candidate :=
  { candidate with product := { candidate.product with arena := system } }

def next (candidate : Candidate) (system : direct.System) (status : direct.Status) : U8 × Candidate :=
  match status with
  | .Solved => (0#u8, { candidate with product := { candidate.product with arena := system, solved := true } })
  | other => (code other, withSystem candidate system)

theorem selected_step {layout : product.Layout} {region : planner.Region} {candidate : Candidate}
    (selected : Selected layout region candidate) (source : gate.AdmittedSource)
    (tables : Slice demand.Table) {system : direct.System} {status : direct.Status}
    (stepped : candidate.product.arena.solve = .ok (code status, system)) :
    candidate.step patternReader jointProduct source layout region tables =
      .ok (next candidate system status) := by
  have lower : layout.ports.len ≤ candidate.offset := by
    have := selected.assigned
    scalar_tac
  have distance : (candidate.offset - layout.ports.len : Result Usize) = .ok layout.selectors.len := by
    have sub := Usize.sub_spec (x := candidate.offset) (y := layout.ports.len) lower
    cases actual : (candidate.offset - layout.ports.len : Result Usize) with
    | ret result =>
      rw [actual, WP.spec_ok] at sub
      have := selected.assigned
      have : result = layout.selectors.len := by scalar_tac
      rw [this]
    | vis effect cont => simp [actual] at sub
    | div => simp [actual] at sub
  have skip : ¬ candidate.offset < layout.ports.len := not_lt.mpr lower
  simp only [product.Candidate.step, jointProduct, rwlog_family.Product.allocate,
    selected.ports, ite_true, bind_ok, skip, ite_false, distance]
  change (do
    let (tag, output) ← rwlog_family.Product.step arena radix sorts
      candidate.product source region.interface.deref
    ok (tag, { candidate with product := output })) = _
  simp only [rwlog_family.Product.step, selected.matching, Bool.false_eq_true,
    ite_false, show arena.solve = direct.System.solve from rfl, stepped, bind_ok]
  cases status <;> simp [code, next, withSystem, selected.matching, bind_tc_eq]

/-- Only pending calls may be followed by another matching transition.
An exact solution hands control to projection, and failure stops here. -/
inductive Reaches (source : gate.AdmittedSource) (layout : product.Layout)
    (region : planner.Region) (tables : Slice demand.Table) (start : Candidate) :
    Nat → direct.System → Prop where
  | start : Reaches source layout region tables start 0 start.product.arena
  | pending {n before after} :
      Reaches source layout region tables start n before →
      (withSystem start before).step patternReader jointProduct source layout region tables =
        .ok (0#u8, withSystem start after) →
      Reaches source layout region tables start (n + 1) after

def Decides (source : gate.AdmittedSource) (layout : product.Layout)
    (region : planner.Region) (tables : Slice demand.Table) (start : Candidate)
    (names : Nat → Sym) (width : Usize) (eqs : List Equation) : Prop :=
  ∃ n before after status, Reaches source layout region tables start n before ∧
    (withSystem start before).step patternReader jointProduct source layout region tables =
      .ok (next start after status) ∧
    (status = .Solved ∨ status = .NoSolution) ∧ after.nodes = start.product.arena.nodes ∧
    DecisionAt after.nodes.deref names width eqs after.solver status

/-- Actual calls to the mixed candidate reach most-general bindings or a
finite-tree contradiction under the unifier's ordinary storage premise. -/
theorem selected_terminates {layout : product.Layout} {region : planner.Region} {start : Candidate}
    (selected : Selected layout region start) (source : gate.AdmittedSource)
    (tables : Slice demand.Table) (names : Nat → Sym) (distinct : Function.Injective names)
    (width : Usize) (eqs : List Equation)
    (typed : InitialEquations start.product.arena.nodes.deref names width eqs)
    (boot : BootAt eqs width start.product.arena.solver)
    (space : ∀ n state, RegionSolve.Run start.product.arena n state →
      state.solver.state.bindings.val.length = width.val → Room state.solver.state) :
    Decides source layout region tables start names width eqs := by
  have ready (system : direct.System) : Selected layout region (withSystem start system) :=
    ⟨selected.ports, selected.assigned, selected.matching⟩
  have through {n state} (trace : RegionSolve.Run start.product.arena n state) :
      Decides source layout region tables start names width eqs ∨
      (Reaches source layout region tables start n state ∧ state.nodes = start.product.arena.nodes ∧
        (BootAt eqs width state.solver ∨ SolutionsAt state.nodes.deref names width eqs state.solver)) := by
    induction trace with
    | start => exact .inr ⟨.start, rfl, .inl boot⟩
    | @step n before after tag prior actual ih =>
      rcases ih with done | ⟨seen, equal, valid⟩
      · exact .inl done
      obtain ⟨updated, status, call, nodes, preserved, decision⟩ :=
        RegionSolve.solve_preserves before names distinct width eqs (by rw [equal]; exact typed)
          valid (space n before prior)
      have step := selected_step (ready before) source tables call
      cases Result.ok_injective (actual.symm.trans call)
      cases status with
      | Pending => exact .inr ⟨.pending seen step, nodes.trans equal, preserved⟩
      | Solved => exact .inl ⟨_, _, _, .Solved, seen, step, .inl rfl, nodes.trans equal, decision⟩
      | NoSolution => exact .inl ⟨_, _, _, .NoSolution, seen, step, .inr rfl, nodes.trans equal, decision⟩
      | Malformed => exact False.elim decision
  obtain ⟨n, final, status, trace, nodes, terminal, stable, decision⟩ :=
    RegionSolve.solve_terminates start.product.arena names distinct width eqs typed boot space
  rcases through trace with done | ⟨seen, _⟩
  · exact done
  have call := selected_step (ready final) source tables stable
  rcases terminal with rfl | rfl
  · exact ⟨n, final, final, .Solved, seen, call, .inl rfl, nodes, decision⟩
  · exact ⟨n, final, final, .NoSolution, seen, call, .inr rfl, nodes, decision⟩

end RwLogVerified.FamilyCandidate
