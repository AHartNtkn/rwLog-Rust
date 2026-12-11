import RwLogAnswers.JoinAssembly
import RwLogVerified.GraphArenaStorage

/-! Primitive equations and domain guards enter the same answer controller
with their original scoped term handles. -/

open Aeneas Aeneas.Std Result rwlog_answers RwLog

namespace RwLogAnswers.PrimitiveDraft

open JoinAssembly (NativeDraft NativeView Reserves push_spec decodedDraft)

def EquationAt (draft : NativeDraft) (left right : Usize) (leftWidth rightWidth : Option Usize)
    (out : core.result.Result Unit AnswerError × NativeDraft) : Prop :=
  match out.1 with
  | .Err _ => True
  | .Ok _ => out.2.terms = draft.terms ∧
    out.2.equations.val = draft.equations.val ++ [(⟨left, 0#usize⟩, ⟨right, 0#usize⟩)] ∧
    ∃ l r, leftWidth = some l ∧ rightWidth = some r ∧ out.2.width.val = max l.val r.val

theorem equation_spec {Space : Type} (native : assemble.Reserve Space) (law : Reserves native)
    (draft : NativeDraft) (left right : Usize) (leftWidth rightWidth : Option Usize) :
    assemble.equation native draft left right leftWidth rightWidth ⦃ out =>
      EquationAt draft left right leftWidth rightWidth out ⦄ := by
  unfold assemble.equation
  cases leftWidth with
  | none =>
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, EquationAt]
  | some l =>
    cases rightWidth with
    | none =>
      simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, EquationAt]
    | some r =>
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
        rwlog_answers.«at»]
      have choose :
          (if l < r then ok r else ok l) ⦃ width => width.val = max l.val r.val ⦄ := by
        split
        · apply (WP.spec_ok _).mpr
          exact (max_eq_right (by scalar_tac)).symm
        · apply (WP.spec_ok _).mpr
          exact (max_eq_left (by scalar_tac)).symm
      refine WP.spec_bind choose ?_
      intro width widthAt
      step with push_spec native law draft.equations (⟨left, 0#usize⟩, ⟨right, 0#usize⟩)
        as ⟨result, stored, written⟩
      cases result with
      | Err _ => trivial
      | Ok _ => exact ⟨rfl, written, l, r, rfl, rfl, widthAt⟩

theorem domain_spec {Space : Type} (native : assemble.Reserve Space) (law : Reserves native)
    (draft : NativeDraft) (condition : Usize) :
    assemble.domain native draft condition ⦃ (result, after) =>
      match result with
      | .Err _ => True
      | .Ok _ => after.width = draft.width ∧ after.equations = draft.equations ∧
        after.terms.columns = draft.terms.columns ∧
        after.terms.constraints.val = draft.terms.constraints.val ++ [⟨condition, 0#usize⟩] ⦄ := by
  simp only [assemble.domain, rwlog_answers.«at», Std.bind_ok]
  step with push_spec native law draft.terms.constraints ⟨condition, 0#usize⟩ as ⟨result, stored, written⟩
  cases result with
  | Err _ => trivial
  | Ok _ => exact written

def Covers (columns : List Column) (indices : List Nat) : Prop :=
  (∀ col ∈ columns, col.1 ∈ indices ∧ col.2 = .var col.1) ∧
    ∀ id ∈ indices, (id, .var id) ∈ columns

private theorem covers_exact {columns : List Column} {indices : List Nat}
    (covered : Covers columns indices) (witness external : Assignment) :
    ColumnsAt columns witness external ↔ ∀ slot ∈ indices, witness slot = external slot := by
  constructor
  · exact fun columns slot read => columns (slot, .var slot) (covered.2 slot read)
  · intro agrees column read
    have info := covered.1 column read
    rw [info.2]
    exact agrees column.1 info.1

/-- A prepared primitive equation uses the two original decoded roots
and has precisely their equality as its draft relation. -/
theorem equation_draft_exact {Space : Type} (native : assemble.Reserve Space) (law : Reserves native)
    (draft : NativeDraft) (left right : Usize) (leftWidth rightWidth : Option Usize)
    (term : NativeView → Pat) (lhs rhs : Pat)
    (leftAt : term ⟨left, 0#usize⟩ = lhs) (rightAt : term ⟨right, 0#usize⟩ = rhs)
    (empty : draft.equations.val = [] ∧ draft.terms.constraints.val = [])
    (covered : Covers (decodedDraft term draft).columns (lhs.vars ++ rhs.vars))
    (sorts : Sorts) :
    assemble.equation native draft left right leftWidth rightWidth ⦃ (result, after) =>
      result = .Ok () → ∀ external,
        (decodedDraft term after).Valid sorts external ↔ lhs.bind external = rhs.bind external ⦄ := by
  refine WP.spec_mono (equation_spec native law draft left right leftWidth rightWidth) ?_
  rintro ⟨result, after⟩ certified finished external
  change result = .Ok () at finished
  subst result
  obtain ⟨terms, equations, _⟩ := certified
  change after.terms = draft.terms at terms
  have shape : (decodedDraft term after).equations = [(lhs, rhs)] := by
    simp [decodedDraft, equations, empty.1, leftAt, rightAt]
  have sameColumns : (decodedDraft term after).columns = (decodedDraft term draft).columns := by
    simp [decodedDraft, terms]
  have noGuards : (decodedDraft term after).constraints = [] := by
    simp [decodedDraft, terms, empty.2]
  constructor
  · rintro ⟨witness, unifies, columns, _⟩
    have holds : lhs.bind witness = rhs.bind witness := unifies (lhs, rhs) (by rw [shape]; simp)
    have agreement := (covers_exact covered witness external).mp (sameColumns ▸ columns)
    have lhsEq := Term.bind_congr (t := lhs) (fun slot used => agreement slot (List.mem_append_left _ used))
    have rhsEq := Term.bind_congr (t := rhs) (fun slot used => agreement slot (List.mem_append_right _ used))
    exact lhsEq.symm.trans (holds.trans rhsEq)
  · intro equality
    refine ⟨external, ?_, ?_, ?_⟩
    · rw [shape]
      intro pair present
      obtain rfl := List.mem_singleton.mp present
      exact equality
    · rw [sameColumns]
      exact (covers_exact covered external external).mpr (fun _ _ => rfl)
    · simp [ConstraintsAt, noGuards]

theorem domain_draft_exact {Space : Type} (native : assemble.Reserve Space) (law : Reserves native)
    (draft : NativeDraft) (guard : Usize) (term : NativeView → Pat) (condition : Pat)
    (guardAt : term ⟨guard, 0#usize⟩ = condition)
    (empty : draft.equations.val = [] ∧ draft.terms.constraints.val = [])
    (covered : Covers (decodedDraft term draft).columns condition.vars) (sorts : Sorts) :
    assemble.domain native draft guard ⦃ (result, after) =>
      result = .Ok () → ∀ external,
        (decodedDraft term after).Valid sorts external ↔ sorts.Holds (condition.bind external) ⦄ := by
  refine WP.spec_mono (domain_spec native law draft guard) ?_
  rintro ⟨result, after⟩ certified finished external
  change result = .Ok () at finished
  subst result
  obtain ⟨_, equations, columns, guardList⟩ := certified
  have sameColumns : (decodedDraft term after).columns = (decodedDraft term draft).columns := by
    simp [decodedDraft, columns]
  have oneGuard : (decodedDraft term after).constraints = [condition] := by
    simp [decodedDraft, guardList, empty.2, guardAt]
  constructor
  · rintro ⟨witness, _, saved, checked⟩
    have agreement := (covers_exact covered witness external).mp (sameColumns ▸ saved)
    have holdsConstraint := checked condition (by rw [oneGuard]; simp)
    rwa [Term.bind_congr agreement] at holdsConstraint
  · intro holdsConstraint
    refine ⟨external, ?_, ?_, ?_⟩
    · simp [Eqns.Unifies, decodedDraft, equations, empty.1]
    · rw [sameColumns]
      exact (covers_exact covered external external).mpr (fun _ _ => rfl)
    · simpa [ConstraintsAt, oneGuard] using holdsConstraint

/-- The cached widths and actual initializer cover all local slots needed
by matching, including those absent from one of the roots. -/
theorem equation_scope_adequate {Space : Type} (native : assemble.Reserve Space) (law : Reserves native)
    {nodes : RwLogVerified.GraphAdapterState.Nodes} {names : List Sym}
    (widths : List (Option Usize)) (index : RwLogVerified.ArenaInterning.WidthIndex nodes widths)
    (draft : NativeDraft) (left right : Usize) (lhs rhs : Pat)
    (leftAt : RwLogVerified.GraphAdapterState.PatternAt nodes names left lhs)
    (rightAt : RwLogVerified.GraphAdapterState.PatternAt nodes names right rhs)
    (fits : ∀ slot ∈ lhs.vars ++ rhs.vars, slot < Usize.max) :
    assemble.equation native draft left right widths[left.val]?.join widths[right.val]?.join ⦃ (outcome, after) =>
      outcome = .Ok () → ∀ slot ∈ lhs.vars ++ rhs.vars, slot < after.width.val ⦄ := by
  obtain ⟨l, readLeft, coverLeft⟩ := RwLogVerified.GraphArenaStorage.width_covers_pattern leftAt index
    (fun slot present => fits slot (List.mem_append_left _ present))
  obtain ⟨r, readRight, coverRight⟩ := RwLogVerified.GraphArenaStorage.width_covers_pattern rightAt index
    (fun slot present => fits slot (List.mem_append_right _ present))
  refine WP.spec_mono (equation_spec native law draft left right _ _) ?_
  rintro ⟨result, after⟩ observed finished slot present
  change result = .Ok () at finished
  subst result
  obtain ⟨_, _, l', r', sameLeft, sameRight, width⟩ := observed
  rw [readLeft] at sameLeft
  rw [readRight] at sameRight
  obtain rfl := Option.some.inj sameLeft
  obtain rfl := Option.some.inj sameRight
  change after.width.val = max l.val r.val at width
  rw [width]
  exact (List.mem_append.mp present).elim
    (fun inLeft => (coverLeft _).mp (Nat.le_max_left _ _) slot inLeft)
    (fun inRight => (coverRight _).mp (Nat.le_max_right _ _) slot inRight)

/-- The assembled equality remains the relation observed by the shared
native answer controller after suspension. -/
theorem ready_equation {Space S Reg M R Native : Type}
    {storage : assemble.Reserve Space} (reserves : Reserves storage)
    (draft assembled : NativeDraft) (left right : Usize) (leftWidth rightWidth : Option Usize)
    (made : assemble.equation storage draft left right leftWidth rightWidth = .ok (.Ok (), assembled))
    (term : NativeView → Pat) (lhs rhs : Pat)
    (leftAt : term ⟨left, 0#usize⟩ = lhs) (rightAt : term ⟨right, 0#usize⟩ = rhs)
    (empty : draft.equations.val = [] ∧ draft.terms.constraints.val = [])
    (covered : Covers (decodedDraft term draft).columns (lhs.vars ++ rhs.vars))
    (native : solve.DraftSolver S Reg M R Native) (model : SolveFlow.DraftAt S Reg M R Native)
    (sorts : Sorts) (law : SolveFlow.SolverAt native model sorts)
    {first pending : solve.SolvePhase Reg M R} {initial current : S} {steps : Nat}
    (began : SolveFlow.PhaseAt model (decodedDraft term assembled) initial first)
    (run : SolveFlow.Pauses native initial first steps current pending) :
    solve.step native current pending ⦃ (result, after) =>
      ∀ value, result = .Ok (.Ready value) → ∀ external,
        SolveFlow.Observes model sorts after value external ↔ lhs.bind external = rhs.bind external ⦄ := by
  apply SolveFlow.ready_observes native model sorts _ law began run
  have meaning := equation_draft_exact storage reserves draft left right leftWidth rightWidth term lhs rhs
    leftAt rightAt empty covered sorts
  rw [made, WP.spec_ok] at meaning
  exact meaning rfl

end RwLogAnswers.PrimitiveDraft
