import RwLogVerified.NativeEquationAllocation
import RwLogVerified.NativeEquationPipeline
import RwLogVerified.NativeEquationTemplate

/-! Exact source observations from the actual native equation job, including
its template scan and its checked register allocation before matching. -/

namespace RwLogVerified.NativeEquationJob

open Aeneas Aeneas.Std Result rwlog_native_answers
open RwLog (Pat Interp Sym)
open RwLogAnswers (PrefixAt Assignment)
open NativeEquation (Arena NativeDraft NativeMatching Registers)

private theorem binding_values (registers : Registers) :
    (NativeMatcher.bindings registers).val = registers.val.map (Option.map NativeMatcher.view) := by
  change (alloc.vec.Vec.from (registers.val.map (Option.map NativeMatcher.view)) _).val = _
  exact alloc.vec.Vec.from_val _ _

private theorem all_unbound (registers : Registers) (empty : ∀ value ∈ registers.val, value = none) :
    ∀ slot, Runtime.Term.slot (NativeMatcher.bindings registers).val slot = none := by
  intro slot
  rw [Runtime.Term.slot, binding_values, List.getElem?_map]
  cases read : registers.val[slot]? with
  | none => rfl
  | some value =>
    have absent := empty value (List.mem_of_getElem? read)
    subst value
    rfl

/-- Every completed native equation job with these checked source operands
publishes exactly the equation's denotation. Each trace records actual Rust
transitions and allowed append-only growth in the shared arena. -/
theorem verified_source_equation (original : Slice Runtime.Term.Node) (arena matchArena readArena outputArena : Arena)
    (stable : PrefixAt original (NativeObservation.termSlice arena)) (M : Interp) (names : Nat → Sym)
    (injective : Function.Injective names) (left right widthL widthR : Usize) (lhs rhs : Pat)
    (readLeft : arena.widths.val[left.val]?.join = some widthL) (readRight : arena.widths.val[right.val]?.join = some widthR)
    (leftAt : Runtime.Term.TermAt original names (max widthL.val widthR.val) ⟨left, 0#usize⟩ lhs)
    (rightAt : Runtime.Term.TermAt original names (max widthL.val widthR.val) ⟨right, 0#usize⟩ rhs)
    (available : Finset Usize) (safe : ∀ id, Runtime.Term.Locals.Reaches original [right, left] id →
      id ∈ available ∧ ∃ node, original.val[id.val]? = some node)
    (initial scanned drained : Template)
    (created : AnswerJob.start_equation left right = .ok ⟨.Template initial⟩)
    (scan : NativeTemplateScan.Trace original initial scanned) (columns : NativeTemplateColumns.Trace scanned drained)
    (columnsStage : scanned.stage = .Columns) (emptyColumns : drained.slots.ordered = [])
    (draft : NativeDraft) (startBank fullBank : Registers)
    (drafted : AnswerJob.step ⟨.Template drained⟩ arena =
      .ok (.Ok (.Pending ⟨.Solve (.Allocate (draft, startBank))⟩), arena))
    (allocation : NativeEquationAllocation.Trace arena draft startBank fullBank)
    (matchingStart matchingBefore matched : NativeMatching) (remaining : Usize)
    (allocated : AnswerJob.step ⟨.Solve (.Allocate (draft, fullBank))⟩ arena =
      .ok (.Ok (.Pending ⟨.Solve (.Match (draft.terms, matchingStart))⟩), arena))
    (matching : NativeMatcherArena.Trace arena.nodes.deref matchingStart matchArena.nodes.deref matchingBefore)
    (matchRoom : Runtime.Term.Room (NativeMatcher.state matchingBefore) 1#usize)
    (solved : rwlog_native_answers.rwlog_term.unify.Unification.resume NativeMemo.live matchingBefore matchArena.nodes.deref 1#usize =
      .ok (.Solved, matched, remaining))
    (issued : NativeReadbackArena.Issued matchArena)
    (reading finished : Readback) (row : Answer)
    (readTrace : NativeEquationReadback.ReadTrace (NativeEquation.initialReadback draft.terms matched.bindings) matchArena reading readArena)
    (readRoom : NativeReadbackArena.Room readArena)
    (returned : Readback.step reading readArena = .ok (.Ok (some row), finished, outputArena))
    (query : rwlog_engine.Query) (observed : query.engine.plan.arena = outputArena) :
    AnswerJob.step ⟨.Solve (.Match (draft.terms, matchingBefore))⟩ matchArena =
      .ok (.Ok (.Pending ⟨.Solve (.Read (NativeEquation.initialReadback draft.terms matched.bindings))⟩), matchArena) ∧
    AnswerJob.step ⟨.Solve (.Read reading)⟩ readArena = .ok (.Ok (.Ready (some row)), outputArena) ∧
    ∀ σ : Assignment, NativeObservation.answerDenotation M names query row σ ↔ lhs.bind σ = rhs.bind σ := by
  have prepared := NativeEquationTemplate.prepare_equation arena original stable names (max widthL.val widthR.val) left right lhs rhs
    leftAt rightAt available safe initial scanned drained created scan columns columnsStage emptyColumns
  have intoRegisters := NativeEquationTemplate.native_template_equation arena original stable M names left right widthL widthR lhs rhs
    readLeft readRight leftAt rightAt available safe initial scanned drained created scan columns columnsStage emptyColumns
  rw [drafted, WP.spec_ok] at intoRegisters
  obtain ⟨_, made, bank, parsed, zero, exactEquation, meaning⟩ := intoRegisters
  have same := solve.SolvePhase.Allocate.inj (Phase.Solve.inj parsed)
  have draftSame : draft = made := congrArg Prod.fst same
  have bankSame : startBank = bank := congrArg Prod.snd same
  subst made
  subst bank
  obtain ⟨draftWidth, fields⟩ := NativeEquationTemplate.template_register_fields arena names drained left right widthL widthR lhs rhs
    prepared emptyColumns readLeft readRight draft startBank drafted
  obtain ⟨newMatcher, fullWidth, noBindings⟩ := NativeEquationAllocation.trace_match_exact allocation zero matchingStart allocated
  have guards : draft.terms.constraints.val = [] := by rw [fields, prepared.guards]
  have initialWidth : draft.width.val = (NativeReifier.bankView fullBank).val.length := by
    simpa [NativeReifier.bankView, alloc.vec.Vec.deref, binding_values] using fullWidth.symm
  have restoredL := RwLogAnswers.TermAt.stable stable leftAt
  have restoredR := RwLogAnswers.TermAt.stable stable rightAt
  rw [← draftWidth] at restoredL restoredR
  have typed (pair : Usize × NativeMatcher.NView) (listed : pair ∈ draft.terms.columns.val) :
      ∃ pattern, Runtime.Term.TermAt (NativeObservation.termSlice arena) names draft.width.val (NativeMatcher.view pair.2) pattern := by
    rw [fields] at listed
    exact ⟨.var pair.1.val, draftWidth.symm ▸ prepared.identities.1 pair listed⟩
  exact NativeEquationPipeline.verified_equation_row arena matchArena readArena outputArena M names injective draft fullBank
    ⟨left, 0#usize⟩ ⟨right, 0#usize⟩ lhs rhs exactEquation guards issued initialWidth
    (all_unbound fullBank noBindings) restoredL restoredR typed meaning matchingStart matchingBefore matched remaining
    newMatcher matching matchRoom solved reading finished row readTrace readRoom returned query observed

end RwLogVerified.NativeEquationJob
