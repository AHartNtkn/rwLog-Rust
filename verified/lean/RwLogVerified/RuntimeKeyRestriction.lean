import RwLogAnswers.ScopeAssembly
import RwLogVerified.RuntimeDemandDecoding

/-! The scheduler constructs a width-zero restriction from the ground key
and feeds it to the same join assembler used by relational conjunction. -/

namespace RwLogVerified.RuntimeKeyRestriction

open Aeneas Aeneas.Std Result RwLog rwlog_answers
open RwLogAnswers.JoinAssembly (Reserves NativeAnswer NativeView push_spec)
open RwLogAnswers.ScopeAssembly (inputRow localView)
open RwLog.Runtime.DemandSemantics
open RuntimeDemand (Key Cell cells decodeBindings)

def RestrictionAt (cells : List Cell) (row : NativeAnswer) : Prop :=
  row.width = 0#usize ∧ row.visible_width = 0#usize ∧
    row.columns.val = cells ∧ row.constraints.val = []

theorem restriction_spec {Space : Type} (native : assemble.Reserve Space) (law : Reserves native)
    (first second : Option Cell) :
    assemble.restriction native first second ⦃ result =>
      ∀ row, result = .Ok row → RestrictionAt (first.toList ++ second.toList) row ⦄ := by
  cases first <;> cases second
  · simp [assemble.restriction, Answer.unit, RestrictionAt]
  · rename_i binding
    simp only [assemble.restriction, Answer.unit, Std.bind_ok]
    step with push_spec native law _ binding as ⟨result, columns, appended⟩
    cases result with
    | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok]
    | Ok =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.spec_ok]
      rintro _ ⟨rfl⟩
      exact ⟨rfl, rfl, appended, rfl⟩
  · rename_i binding
    simp only [assemble.restriction, Answer.unit, Std.bind_ok]
    step with push_spec native law _ binding as ⟨result, columns, appended⟩
    cases result with
    | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok]
    | Ok =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.spec_ok]
      rintro _ ⟨rfl⟩
      exact ⟨rfl, rfl, appended, rfl⟩
  · rename_i lhs rhs
    simp only [assemble.restriction, Answer.unit, Std.bind_ok]
    step with push_spec native law _ lhs as ⟨firstResult, firstColumns, firstAppended⟩
    cases firstResult with
    | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok]
    | Ok =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      step with push_spec native law firstColumns rhs as ⟨secondResult, columns, appended⟩
      cases secondResult with
      | Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok]
      | Ok =>
        simp only [Std.bind_ok, WP.spec_ok]
        rintro _ ⟨rfl⟩
        refine ⟨rfl, rfl, ?_, rfl⟩
        change columns.val = [lhs, rhs]
        rw [show columns.val = firstColumns.val ++ [rhs] from appended,
          show firstColumns.val = [lhs] from firstAppended]
        rfl

theorem cells_spec (key : Key) :
    rwlog_graph.demand.GroundKey.cells key ⦃ result => result = (key.first, key.second) ⦄ := by
  cases key
  exact (WP.spec_ok _).mpr rfl

/-- Both recorded ground handles survive the actual row construction. -/
theorem restriction_for_key {Space : Type} (native : assemble.Reserve Space) (law : Reserves native)
    (key : Key) :
    (do
      let (first, second) ← rwlog_graph.demand.GroundKey.cells key
      assemble.restriction native first second) ⦃ result =>
        ∀ row, result = .Ok row → RestrictionAt (cells key) row ⦄ := by
  simp only [rwlog_graph.demand.GroundKey.cells, Std.bind_ok]
  exact restriction_spec native law key.first key.second

theorem restriction_den {row : NativeAnswer} {key : Key} (checked : RestrictionAt (cells key) row)
    (sorts : Sorts) (term : NativeView → Pat) (identify : Usize → GTerm)
    (ground : ∀ cell ∈ cells key, ∀ witness : Optimized.Assignment,
      (term (localView cell.2)).bind witness = identify cell.2)
    (σ : Optimized.Assignment) :
    (inputRow row term).Valid sorts σ ↔ Holds (decodeBindings identify key) σ := by
  simp only [inputRow, checked.2.2.1, checked.2.2.2, List.map_nil,
    RwLogAnswers.Row.Valid, RwLogAnswers.Row.ValidAt, RwLogAnswers.ConstraintsAt,
    List.not_mem_nil, false_implies, implies_true, and_true, RwLogAnswers.ColumnsAt,
    Holds, decodeBindings]
  constructor
  · rintro ⟨witness, cols⟩ _ present
    obtain ⟨cell, inKey, rfl⟩ := List.mem_map.mp present
    have read := cols _ (List.mem_map.mpr ⟨cell, inKey, rfl⟩)
    exact read.symm.trans (ground cell inKey witness)
  · intro keyed
    refine ⟨σ, ?_⟩
    intro _ present
    obtain ⟨cell, inKey, rfl⟩ := List.mem_map.mp present
    exact (ground cell inKey σ).trans
      (keyed _ (List.mem_map.mpr ⟨cell, inKey, rfl⟩)).symm


open RwLogAnswers
open RwLogAnswers.JoinAssembly (Compiled InputsAt NativeDraft ready_assembled_join decodedDraft)

theorem ready_restricted {Space S Reg M R Native : Type} {storage : assemble.Reserve Space}
    (reserves : Reserves storage) {left right : NativeAnswer} {draft ready : NativeDraft} {key : Key}
    (restriction : RestrictionAt (cells key) right)
    (compiled : Compiled storage left right RwLogAnswers.JoinAssembly.firstPosition draft ready)
    (empty : draft.terms.columns.val = [] ∧ draft.equations.val = [] ∧ draft.terms.constraints.val = [])
    (lhs : RwLogAnswers.Row) (term : NativeView → Pat) (identify : Usize → GTerm)
    (inputs : InputsAt left right lhs (inputRow right term) term)
    (ground : ∀ cell ∈ cells key, ∀ witness : Optimized.Assignment,
      (term (localView cell.2)).bind witness = identify cell.2)
    (native : solve.DraftSolver S Reg M R Native) (model : SolveFlow.DraftAt S Reg M R Native)
    (sorts : Sorts) (law : SolveFlow.SolverAt native model sorts)
    {first pending : solve.SolvePhase Reg M R} {initial current : S} {steps : Nat}
    (began : SolveFlow.PhaseAt model (decodedDraft term ready) initial first)
    (run : SolveFlow.Pauses native initial first steps current pending) :
    solve.step native current pending ⦃ (result, after) =>
      ∀ value, result = .Ok (.Ready value) → ∀ σ,
        SolveFlow.Observes model sorts after value σ ↔
          lhs.Valid sorts σ ∧ Holds (decodeBindings identify key) σ ⦄ := by
  refine WP.spec_mono (ready_assembled_join reserves compiled empty lhs (inputRow right term)
    term inputs native model sorts law began run) ?_
  rintro ⟨result, after⟩ checked value returned σ
  rw [checked value returned σ, restriction_den restriction sorts term identify ground]

end RwLogVerified.RuntimeKeyRestriction
