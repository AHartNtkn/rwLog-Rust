import RwLogVerified.NativeTemplateScan
import RwLogVerified.NativeTemplateColumns
import RwLogVerified.NativeEquation

/-! The equation Template obtains its exact draft relation from the
production source-variable scan and ordered column drain. -/

namespace RwLogVerified.NativeEquationTemplate

open Aeneas Aeneas.Std Result rwlog_native_answers
open RwLog (Interp Pat Sym Term)
open RwLogAnswers (PrefixAt Assignment)
open Runtime.Term (TermAt)

def equationInputs (left right : Usize) (lhs rhs : Pat) : List (Usize × Pat) := [(right, rhs), (left, lhs)]

private theorem inputs_typed (original : Slice Runtime.Term.Node) (names : Nat → Sym) (width : Nat)
    (left right : Usize) (lhs rhs : Pat)
    (leftAt : TermAt original names width ⟨left, 0#usize⟩ lhs) (rightAt : TermAt original names width ⟨right, 0#usize⟩ rhs) :
    ∀ root ∈ equationInputs left right lhs rhs, Runtime.Term.GuardHead.TermIdAt original names width root.1 root.2 := by
  intro root member
  simp only [equationInputs, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact rightAt
  · exact leftAt

/-- Exact scanner coverage and the native column drain produce the identity
columns needed to interpret the original pair of equation operands. -/
theorem identity_columns (original : Slice Runtime.Term.Node) (arena : NativeEquation.Arena)
    (stable : PrefixAt original (NativeObservation.termSlice arena)) (names : Nat → Sym) (width : Nat)
    (left right : Usize) (lhs rhs : Pat) (captured ordered : Template)
    (scan : NativeTemplateScan.CapturedLocals original [right, left] captured)
    (drain : NativeTemplateColumns.DrainAt captured.slots.ordered ordered) (empty : ordered.slots.ordered = [])
    (leftAt : TermAt original names width ⟨left, 0#usize⟩ lhs) (rightAt : TermAt original names width ⟨right, 0#usize⟩ rhs) :
    NativeEquation.IdentityColumns arena names width ordered.draft.terms.columns.val (lhs.vars ++ rhs.vars) := by
  let roots := equationInputs left right lhs rhs
  have given := inputs_typed original names width left right lhs rhs leftAt rightAt
  have exactVars := Runtime.Term.Locals.captured_variables (roots := roots) given scan.captured
  have keeps := NativeTemplateColumns.drained_columns drain empty
  unfold NativeEquation.IdentityColumns
  rw [keeps]
  constructor
  · intro column seen
    obtain ⟨⟨slot, id⟩, present, rfl⟩ := List.mem_map.mp seen
    have raw := (scan.captured slot id).mp present
    obtain ⟨root, inRoots, included⟩ := (exactVars slot.val).mp ⟨slot, id, present, rfl⟩
    have bound := (given root inRoots).variables_lt slot.val included
    exact .var ⟨slot, stable id.val (.Var slot) raw.2, by change slot.val = 0 + slot.val; exact (Nat.zero_add _).symm, bound⟩
  · intro index used
    have inRoot : ∃ root ∈ roots, index ∈ root.2.vars := by
      rcases List.mem_append.mp used with fromLeft | fromRight
      · exact ⟨(left, lhs), by simp [roots, equationInputs], fromLeft⟩
      · exact ⟨(right, rhs), by simp [roots, equationInputs], fromRight⟩
    obtain ⟨slot, id, stored, indexAt⟩ := (exactVars index).mpr inRoot
    exact ⟨NativeTemplateColumns.column (slot, id), List.mem_map.mpr ⟨(slot, id), stored, rfl⟩, indexAt⟩

structure Prepared (arena : NativeEquation.Arena) (names : Nat → Sym) (width : Nat)
    (left right : Usize) (lhs rhs : Pat) (template : Template) : Prop where
  primitive : template.primitive = .Equation left right
  stage : template.stage = .Columns
  pristine : template.draft.equations.val = []
  guards : template.draft.terms.constraints.val = []
  identities : NativeEquation.IdentityColumns arena names width template.draft.terms.columns.val (lhs.vars ++ rhs.vars)

theorem prepare_equation (arena : NativeEquation.Arena) (original : Slice Runtime.Term.Node)
    (stable : PrefixAt original (NativeObservation.termSlice arena)) (names : Nat → Sym) (width : Nat)
    (left right : Usize) (lhs rhs : Pat)
    (leftAt : TermAt original names width ⟨left, 0#usize⟩ lhs)
    (rightAt : TermAt original names width ⟨right, 0#usize⟩ rhs)
    (available : Finset Usize) (safe : ∀ id, Runtime.Term.Locals.Reaches original [right, left] id →
      id ∈ available ∧ ∃ node, original.val[id.val]? = some node)
    (initial scanned drained : Template)
    (created : AnswerJob.start_equation left right = .ok ⟨.Template initial⟩)
    (scan : NativeTemplateScan.Trace original initial scanned) (columns : NativeTemplateColumns.Trace scanned drained)
    (columnsStage : scanned.stage = .Columns) (empty : drained.slots.ordered = []) :
    Prepared arena names width left right lhs rhs drained := by
  have initialProof := NativeEquation.start_equation_initial left right
  rw [created, WP.spec_ok] at initialProof
  obtain ⟨pending, capturedRoots, fields⟩ := initialProof
  have actualFields := Phase.Template.inj fields
  subst initial
  have seen : NativeTemplateSlots.visited NativeEquation.initialSlots = ∅ := by
    ext term
    change term ∈ ([] : List Usize) ↔ term ∈ (∅ : Set Usize)
    simp
  have recorded : NativeTemplateSlots.slots NativeEquation.initialSlots = ∅ := by
    ext term
    change term ∈ ([] : List NativeTemplateColumns.Slot) ↔ term ∈ (∅ : Set NativeTemplateColumns.Slot)
    simp
  have startAt : NativeTemplateScan.PhaseAt original [right, left]
      { primitive := .Equation left right, stage := .Scan, pending,
        slots := NativeEquation.initialSlots, draft := NativeEquation.initialDraft } := by
    change Runtime.Term.Locals.ScanAt original [right, left] pending.val (NativeTemplateSlots.visited NativeEquation.initialSlots)
      (NativeTemplateSlots.slots NativeEquation.initialSlots)
    rw [seen, recorded, capturedRoots]
    exact Runtime.Term.Locals.first _ _
  obtain ⟨⟨draftStill, primitiveStill⟩, captured⟩ := NativeTemplateScan.trace_exact original [right, left] available safe scan startAt
  have clipped : NativeTemplateScan.CapturedLocals original [right, left] scanned := ⟨columnsStage, by
    simpa [NativeTemplateScan.PhaseAt, columnsStage] using captured⟩
  have history := NativeTemplateColumns.trace_exact columns (by rw [draftStill]; rfl)
  have identities := identity_columns original arena stable names width left right lhs rhs scanned drained
    clipped history.order empty leftAt rightAt
  have pristine : drained.draft.equations.val = [] := by rw [history.equations, draftStill]; rfl
  have noGuards : drained.draft.terms.constraints.val = [] := by rw [history.constraints, draftStill]; rfl
  exact ⟨history.primitive.trans primitiveStill, history.stage.trans columnsStage, pristine, noGuards, identities⟩

/-- The actual native equation startup, scanning steps, and column drain
provide the complete source draft relation delivered to register allocation. -/
theorem native_template_equation (arena : NativeEquation.Arena) (original : Slice Runtime.Term.Node)
    (stable : PrefixAt original (NativeObservation.termSlice arena)) (M : Interp) (names : Nat → Sym)
    (left right widthL widthR : Usize) (lhs rhs : Pat)
    (readLeft : arena.widths.val[left.val]?.join = some widthL) (readRight : arena.widths.val[right.val]?.join = some widthR)
    (leftAt : TermAt original names (max widthL.val widthR.val) ⟨left, 0#usize⟩ lhs)
    (rightAt : TermAt original names (max widthL.val widthR.val) ⟨right, 0#usize⟩ rhs)
    (available : Finset Usize) (safe : ∀ id, Runtime.Term.Locals.Reaches original [right, left] id →
      id ∈ available ∧ ∃ node, original.val[id.val]? = some node)
    (initial scanned drained : Template)
    (created : AnswerJob.start_equation left right = .ok ⟨.Template initial⟩)
    (scan : NativeTemplateScan.Trace original initial scanned) (columns : NativeTemplateColumns.Trace scanned drained)
    (columnsStage : scanned.stage = .Columns) (empty : drained.slots.ordered = []) :
    AnswerJob.step ⟨.Template drained⟩ arena ⦃ outcome =>
      outcome.2 = arena ∧ (match outcome.1 with
      | .Err error => error = .Capacity
      | .Ok (.Ready _) => False
      | .Ok (.Pending job) => ∃ draft registers,
        job.phase = .Solve (.Allocate (draft, registers)) ∧ registers.val = [] ∧
        draft.equations.val = [(⟨left, 0#usize⟩, ⟨right, 0#usize⟩)] ∧
        ∀ external : Assignment, NativeEquation.Draft.denote M arena names draft external ↔ lhs.bind external = rhs.bind external) ⦄ := by
  have prepared := prepare_equation arena original stable names (max widthL.val widthR.val) left right lhs rhs
    leftAt rightAt available safe initial scanned drained created scan columns columnsStage empty
  exact NativeEquation.step_equation_registers M arena names drained left right widthL widthR lhs rhs
    prepared.primitive prepared.stage empty readLeft readRight prepared.pristine prepared.guards
    (RwLogAnswers.TermAt.stable stable leftAt) (RwLogAnswers.TermAt.stable stable rightAt) prepared.identities

/-- Exact scope data of the actual handoff to Allocate. -/
theorem template_register_fields (arena : NativeEquation.Arena) (names : Nat → Sym) (template : Template)
    (left right widthL widthR : Usize) (lhs rhs : Pat)
    (prepared : Prepared arena names (max widthL.val widthR.val) left right lhs rhs template)
    (empty : template.slots.ordered = [])
    (readLeft : arena.widths.val[left.val]?.join = some widthL) (readRight : arena.widths.val[right.val]?.join = some widthR)
    (draft : NativeEquation.NativeDraft) (registers : NativeEquation.Registers)
    (called : AnswerJob.step ⟨.Template template⟩ arena =
      .ok (.Ok (.Pending ⟨.Solve (.Allocate (draft, registers))⟩), arena)) :
    draft.width.val = max widthL.val widthR.val ∧ draft.terms = template.draft.terms := by
  have verified := NativeEquation.template_equation_registers arena template left right widthL widthR prepared.primitive
    prepared.stage empty readLeft readRight
  cases returned : Template.step template arena with
  | ret parsed =>
    rw [returned, WP.spec_ok] at verified
    have observed := AnswerJob.template_result arena template parsed returned
    rw [called] at observed
    have fields := congrArg Prod.fst (Result.ok_injective observed)
    cases parsed with
    | Err err => cases fields
    | Ok phase =>
      injection fields with pending
      injection pending with job
      injection job with same
      subst phase
      exact ⟨verified.2.1, verified.1.1⟩
  | vis effect continuation =>
    rw [returned] at verified
    simp at verified
  | div =>
    rw [returned] at verified
    simp at verified

end RwLogVerified.NativeEquationTemplate
