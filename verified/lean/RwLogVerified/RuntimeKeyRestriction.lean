import RwLogAnswers.ScopeAssembly
import RwLogVerified.RuntimeDemandDecoding
import RwLogVerified.RuntimeRowArena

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

theorem key_in_row {row : NativeAnswer} {key : Key}
    (covered : cells key ⊆ row.columns.val)
    (interpretation : Interp) (term : NativeView → Pat) (identify : Usize → GTerm)
    (ground : ∀ cell ∈ cells key, ∀ witness : Optimized.Assignment,
      (term (localView cell.2)).bind witness = identify cell.2)
    {σ : Optimized.Assignment} (valid : (inputRow row term).ValidInterp interpretation σ) :
    Holds (decodeBindings identify key) σ := by
  obtain ⟨witness, cols, _⟩ := valid
  intro _ present
  obtain ⟨cell, inKey, rfl⟩ := List.mem_map.mp present
  have read := cols _ (List.mem_map.mpr ⟨cell, covered inKey, rfl⟩)
  exact read.symm.trans (ground cell inKey witness)

theorem restriction_den {row : NativeAnswer} {key : Key} (checked : RestrictionAt (cells key) row)
    (interpretation : Interp) (term : NativeView → Pat) (identify : Usize → GTerm)
    (ground : ∀ cell ∈ cells key, ∀ witness : Optimized.Assignment,
      (term (localView cell.2)).bind witness = identify cell.2)
    (σ : Optimized.Assignment) :
    (inputRow row term).ValidInterp interpretation σ ↔ Holds (decodeBindings identify key) σ := by
  refine ⟨key_in_row (by rw [checked.2.2.1]) interpretation term identify ground, ?_⟩
  intro keyed
  refine ⟨σ, ?_, ?_⟩
  · intro _ present
    obtain ⟨cell, stored, rfl⟩ := List.mem_map.mp present
    have inKey : cell ∈ cells key := checked.2.2.1 ▸ stored
    exact (ground cell inKey σ).trans
      (keyed _ (List.mem_map.mpr ⟨cell, inKey, rfl⟩)).symm
  · simp [inputRow, checked.2.2.2, RwLogAnswers.ConstraintsAtInterp]

open Runtime.Term (Node TermAt)
open RuntimeRowArena (Captured decode decode_eq meaning)

/-- The native width-zero row retains its ground key handles. Their reads
in the same arena give exactly the assignments allowed by the key. -/
theorem restriction_arena {Space : Type} {native : assemble.Reserve Space}
    (reserves : Reserves native) {key : Key} {row : NativeAnswer}
    {nodes : Slice Node} {names : Nat → Sym} {identify : Usize → GTerm}
    (made : assemble.restriction native key.first key.second = .ok (.Ok row))
    (ground : ∀ cell ∈ cells key,
      TermAt nodes names 0 ⟨cell.2, 0#usize⟩ ((identify cell.2).rename Empty.elim)) :
    Captured nodes names row ∧ ∀ (M : Interp) (σ : Optimized.Assignment),
      meaning M nodes names row σ ↔ Holds (decodeBindings identify key) σ := by
  have built := restriction_spec native reserves key.first key.second
  rw [made, WP.spec_ok] at built
  have shape : RestrictionAt (cells key) row := built row rfl
  have width : row.width.val = 0 := by simp [shape.1]
  constructor
  · intro handle recorded
    rcases recorded with ⟨slot, present⟩ | guard
    · have inKey : (slot, handle) ∈ cells key := by rwa [shape.2.2.1] at present
      refine ⟨(identify handle).rename Empty.elim, ?_⟩
      rw [width]
      exact ground (slot, handle) inKey
    · simp [shape.2.2.2] at guard
  · intro M σ
    apply restriction_den shape M (decode nodes names row.width.val) identify _ σ
    intro cell present witness
    rw [width, decode_eq (view := localView cell.2) (ground cell present), RwLog.rename_bind]
    have noVariables : witness ∘ (Empty.elim : Empty → Nat) = Term.var := by
      funext impossible
      exact impossible.elim
    rw [noVariables, Term.bind_var_id]

private theorem contains_ground_spec (items : Slice Cell) (required : Option Cell) (index : Option Usize) :
    columns.contains_ground items (required, index) ⦃ accepted =>
      accepted = true → required.toList ⊆ items.val ⦄ := by
  rcases required with _ | ⟨slot, term⟩
  · simp [columns.contains_ground, WP.spec_ok]
  cases index with
  | none => simp [columns.contains_ground, WP.spec_ok]
  | some index =>
    unfold columns.contains_ground
    step with RwLogAnswers.JoinSelect.read_at_spec _ items index as ⟨found, read⟩
    rcases found with _ | ⟨otherSlot, otherTerm⟩
    · simp [WP.spec_ok]
    · change (if slot = otherSlot then ok (decide (term = otherTerm)) else ok false) ⦃ accepted =>
        accepted = true → (some (slot, term)).toList ⊆ items.val ⦄
      split
      · rename_i eqSlot
        subst otherSlot
        simp only [WP.spec_ok, decide_eq_true_eq]
        intro same
        subst otherTerm
        intro _ member
        have identical := List.mem_singleton.mp member
        subst_vars
        exact List.mem_of_getElem? read.symm
      · simp [WP.spec_ok]

/-- The binary searches may offer any positions. A successful native
check certifies both exact handle equalities against the original row,
so imposing that demand by another join would leave its meaning unchanged. -/
theorem covers_ground_redundant (row : NativeAnswer) (key : Key) (first second : Option Usize)
    (interpretation : Interp) (term : NativeView → Pat) (identify : Usize → GTerm)
    (ground : ∀ cell ∈ cells key, ∀ witness : Optimized.Assignment,
      (term (localView cell.2)).bind witness = identify cell.2) :
    columns.covers_ground row.columns.deref (key.first, first) (key.second, second) ⦃ accepted =>
      accepted = true → ∀ σ,
        (inputRow row term).ValidInterp interpretation σ ↔ (inputRow row term).ValidInterp interpretation σ ∧ Holds (decodeBindings identify key) σ ⦄ := by
  unfold columns.covers_ground
  step with contains_ground_spec row.columns.deref key.first first as ⟨kept, checkedFirst⟩
  cases kept
  · simp [WP.spec_ok]
  · simp only [ite_true]
    apply WP.spec_mono (contains_ground_spec row.columns.deref key.second second)
    intro accepted checkedSecond yes σ
    have covered : cells key ⊆ row.columns.val := by
      intro cell present
      rcases List.mem_append.mp present with lhs | rhs
      · simpa [alloc.vec.Vec.deref] using checkedFirst rfl lhs
      · simpa [alloc.vec.Vec.deref] using checkedSecond yes rhs
    exact ⟨fun rowValid => ⟨rowValid, key_in_row covered interpretation term identify ground rowValid⟩, And.left⟩

/-- For a ready candidate, the native column check gives a demand fact
about all assignments read from the candidate's arena. -/
theorem covers_ground_arena {row : NativeAnswer} {key : Key} {first second : Option Usize}
    {nodes : Slice Node} {names : Nat → Sym} {identify : Usize → GTerm}
    (checked : columns.covers_ground row.columns.deref (key.first, first) (key.second, second) = .ok true)
    (ground : ∀ cell ∈ cells key,
      TermAt nodes names 0 ⟨cell.2, 0#usize⟩ ((identify cell.2).rename Empty.elim))
    {M : Interp} {σ : Optimized.Assignment} (valid : meaning M nodes names row σ) :
    Holds (decodeBindings identify key) σ := by
  have width : row.width.val ≤ 2^UScalarTy.Usize.numBits :=
    Nat.le_of_lt (by simpa [UScalarTy.Usize_numBits_eq] using row.width.bv.isLt)
  have denote cell (present : cell ∈ cells key) (witness : Optimized.Assignment) :
      (decode nodes names row.width.val (localView cell.2)).bind witness = identify cell.2 := by
    have stored := (ground cell present).widen (Nat.zero_le row.width.val) width
    rw [decode_eq (view := localView cell.2) stored, RwLog.rename_bind]
    have noVariables : witness ∘ (Empty.elim : Empty → Nat) = Term.var := by
      funext impossible
      exact impossible.elim
    rw [noVariables, Term.bind_var_id]
  have keyCheck := covers_ground_redundant row key first second M _ identify denote
  rw [checked, WP.spec_ok] at keyCheck
  exact ((keyCheck rfl σ).mp valid).2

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
    (interpretation : Interp) (law : SolveFlow.SolverAtInterp native model interpretation)
    {first pending : solve.SolvePhase Reg M R} {initial current : S} {steps : Nat}
    (began : SolveFlow.PhaseAt model (decodedDraft term ready) initial first)
    (run : SolveFlow.Pauses native initial first steps current pending) :
    solve.step native current pending ⦃ (result, after) =>
      ∀ value, result = .Ok (.Ready value) → ∀ σ,
        SolveFlow.ObservesInterp model interpretation after value σ ↔
          lhs.ValidInterp interpretation σ ∧ Holds (decodeBindings identify key) σ ⦄ := by
  refine WP.spec_mono (ready_assembled_join reserves compiled empty lhs (inputRow right term)
    term inputs native model interpretation law began run) ?_
  rintro ⟨result, after⟩ checked value returned σ
  rw [checked value returned σ, restriction_den restriction interpretation term identify ground]

end RwLogVerified.RuntimeKeyRestriction
