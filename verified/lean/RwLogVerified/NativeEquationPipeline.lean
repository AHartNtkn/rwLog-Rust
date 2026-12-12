import RwLogVerified.NativeEquationReadback
import RwLogVerified.NativeMatcherArena

/-! Exact native matching followed by exact native readback for one selected
source equation. All observed rows come from the production AnswerJob. -/

namespace RwLogVerified.NativeEquationPipeline

open Aeneas Aeneas.Std Result
open RwLog (Interp Pat Sym)
open RwLogAnswers (PrefixAt Assignment)
open rwlog_native_answers (AnswerJob Answer Readback)
open NativeEquationReadback (ReadTrace)
open NativeReifier (bankView)

abbrev NativeView := NativeMatcher.NView
abbrev Matching := NativeMatcher.NState NativeMemo.Raw

private theorem readback_same {terms : rwlog_native_answers.Terms} {before solved : Matching}
    {arena : NativeEquation.Arena} {rb : Readback} {remaining : Usize}
    (called : rwlog_native_answers.rwlog_term.unify.Unification.resume NativeMemo.live before arena.nodes.deref 1#usize =
      .ok (.Solved, solved, remaining))
    (observed : AnswerJob.step ⟨.Solve (.Match (terms, before))⟩ arena =
      .ok (.Ok (.Pending ⟨.Solve (.Read rb)⟩), arena)) :
    rb = NativeEquation.initialReadback terms solved.bindings := by
  have exactStep := NativeEquation.step_match_solved arena terms before solved remaining called
  rw [exactStep] at observed
  have pending := congrArg Prod.fst (Result.ok_injective observed)
  injection pending with running
  injection running with job
  injection job with phase
  injection phase with solve
  injection solve with read
  exact read.symm

private theorem decoded_equations (arena : NativeEquation.Arena) (names : Nat → Sym) (draft : NativeEquation.NativeDraft)
    (left right : NativeView) (lhs rhs : Pat) (original : draft.equations.val = [(left, right)])
    (leftAt : Runtime.Term.TermAt (NativeObservation.termSlice arena) names draft.width.val (NativeMatcher.view left) lhs)
    (rightAt : Runtime.Term.TermAt (NativeObservation.termSlice arena) names draft.width.val (NativeMatcher.view right) rhs) :
    (NativeEquation.Draft.decoded arena names draft).equations = [(lhs, rhs)] := by
  have l : RuntimeRowArena.decode (NativeObservation.termSlice arena) names draft.width.val (NativeEquation.viewFields left) = lhs :=
    RuntimeRowArena.decode_eq leftAt
  have r : RuntimeRowArena.decode (NativeObservation.termSlice arena) names draft.width.val (NativeEquation.viewFields right) = rhs :=
    RuntimeRowArena.decode_eq rightAt
  simp [NativeEquation.Draft.decoded, original, l, r]

private theorem draft_stable {before after : NativeEquation.Arena} (extension : PrefixAt (NativeObservation.termSlice before)
    (NativeObservation.termSlice after)) (names : Nat → Sym) (draft : NativeEquation.NativeDraft)
    (left right : NativeView) (lhs rhs : Pat) (original : draft.equations.val = [(left, right)]) (noGuards : draft.terms.constraints.val = [])
    (leftAt : Runtime.Term.TermAt (NativeObservation.termSlice before) names draft.width.val (NativeMatcher.view left) lhs)
    (rightAt : Runtime.Term.TermAt (NativeObservation.termSlice before) names draft.width.val (NativeMatcher.view right) rhs)
    (columns : ∀ pair ∈ draft.terms.columns.val, ∃ pattern,
      Runtime.Term.TermAt (NativeObservation.termSlice before) names draft.width.val (NativeMatcher.view pair.2) pattern) :
    NativeEquation.Draft.decoded after names draft = NativeEquation.Draft.decoded before names draft := by
  have eqBefore := decoded_equations before names draft left right lhs rhs original leftAt rightAt
  have eqAfter := decoded_equations after names draft left right lhs rhs original
    (RwLogAnswers.TermAt.stable extension leftAt) (RwLogAnswers.TermAt.stable extension rightAt)
  have compareColumns : (draft.terms.columns.val.map (fun pair => (pair.1.val,
      RuntimeRowArena.decode (NativeObservation.termSlice after) names draft.width.val (NativeEquation.viewFields pair.2)))) =
    draft.terms.columns.val.map (fun pair => (pair.1.val,
      RuntimeRowArena.decode (NativeObservation.termSlice before) names draft.width.val (NativeEquation.viewFields pair.2))) := by
    apply List.map_congr_left
    intro pair member
    obtain ⟨pattern, source⟩ := columns pair member
    have oldValue : RuntimeRowArena.decode (NativeObservation.termSlice before) names draft.width.val (NativeEquation.viewFields pair.2) = pattern :=
      RuntimeRowArena.decode_eq source
    have newValue : RuntimeRowArena.decode (NativeObservation.termSlice after) names draft.width.val (NativeEquation.viewFields pair.2) = pattern :=
      RuntimeRowArena.decode_eq (RwLogAnswers.TermAt.stable extension source)
    rw [oldValue, newValue]
  change ({columns := _, constraints := _, equations := (NativeEquation.Draft.decoded after names draft).equations} : RwLogAnswers.Draft) =
    {columns := _, constraints := _, equations := (NativeEquation.Draft.decoded before names draft).equations}
  rw [eqBefore, eqAfter]
  simp [noGuards, compareColumns]

private def bindingWidth (matching : Matching) : Nat := (bankView matching.bindings).val.length

private theorem native_resume_width (source : Slice NativeMatcher.NNode) (names : Nat → Sym) (injective : Function.Injective names)
    (before after : Matching) (ready : NativeMemo.Ready source names before) (work remaining : Usize)
    (room : Runtime.Term.Room (NativeMatcher.state before) work) (result : NativeMatcher.NStatus)
    (returned : rwlog_native_answers.rwlog_term.unify.Unification.resume NativeMemo.live before source work = .ok (result, after, remaining)) :
    bindingWidth before = bindingWidth after := by
  have applied := NativeMemo.live_resume_correct source names injective before work ready.valid ⟨ready.well, room⟩
  rw [returned, WP.spec_ok] at applied
  obtain ⟨afterChecked, rfl, checked⟩ := applied
  simpa [bindingWidth, bankView, alloc.vec.Vec.deref, NativeMatcher.state, NativeMemo.admit, NativeMatcher.eraseState] using checked.2.2.1.1.symm

private theorem initialized_bindings (registers : NativeEquation.Registers) (draft : NativeEquation.NativeDraft) (actual : Matching)
    (initialized : rwlog_native_answers.rwlog_term.unify.UnificationNativeMemo.new registers draft.equations = .ok actual) :
    actual.bindings = registers := by
  have observed : rwlog_native_answers.rwlog_term.unify.UnificationNativeMemo.new registers draft.equations =
      .ok (⟨registers, draft.equations, alloc.vec.Vec.new _, .Pending, []⟩ : Matching) := by
    simp [rwlog_native_answers.rwlog_term.unify.UnificationNativeMemo.new,
      rwlog_native_answers.rwlog_term.unify.Unification.with_memo,
      rwlog_native_answers.rwlog_term.unify.NativeMemo.Insts.Rwlog_termUnifyOccursMemo.empty,
      rwlog_native_answers.rwlog_term.unify.NativeMemo.Insts.CoreDefaultDefault.default,
      alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default]
  exact congrArg (fun state : Matching => state.bindings) (Result.ok_injective (initialized.symm.trans observed))

/-- Concrete Match and Readback calls compose into the successful equation
job's exact denotation. The source template supplies the scoped draft and
its original operand relation. -/
theorem verified_equation_row (start matchArena ending nextArena : NativeEquation.Arena) (M : Interp) (names : Nat → Sym)
    (injective : Function.Injective names) (draft : NativeEquation.NativeDraft) (registers : NativeEquation.Registers)
    (left right : NativeView) (lhs rhs : Pat) (original : draft.equations.val = [(left, right)])
    (noGuards : draft.terms.constraints.val = []) (issued : NativeReadbackArena.Issued matchArena)
    (initialWidth : draft.width.val = (bankView registers).val.length)
    (unused : ∀ index, Runtime.Term.slot (NativeMatcher.bindings registers).val index = none)
    (leftAt : Runtime.Term.TermAt (NativeObservation.termSlice start) names draft.width.val (NativeMatcher.view left) lhs)
    (rightAt : Runtime.Term.TermAt (NativeObservation.termSlice start) names draft.width.val (NativeMatcher.view right) rhs)
    (columns : ∀ pair ∈ draft.terms.columns.val, ∃ pattern,
      Runtime.Term.TermAt (NativeObservation.termSlice start) names draft.width.val (NativeMatcher.view pair.2) pattern)
    (equation : ∀ σ, NativeEquation.Draft.denote M start names draft σ ↔ lhs.bind σ = rhs.bind σ)
    (initial before solved : Matching) (remaining : Usize)
    (initialized : rwlog_native_answers.rwlog_term.unify.UnificationNativeMemo.new registers draft.equations = .ok initial)
    (matching : NativeMatcherArena.Trace start.nodes.deref initial matchArena.nodes.deref before)
    (matchRoom : Runtime.Term.Room (NativeMatcher.state before) 1#usize)
    (matched : rwlog_native_answers.rwlog_term.unify.Unification.resume NativeMemo.live before matchArena.nodes.deref 1#usize =
      .ok (.Solved, solved, remaining))
    (reading finished : Readback) (row : Answer)
    (trace : ReadTrace (NativeEquation.initialReadback draft.terms solved.bindings) matchArena reading ending)
    (readRoom : NativeReadbackArena.Room ending)
    (returned : Readback.step reading ending = .ok (.Ok (some row), finished, nextArena))
    (query : rwlog_engine.Query) (observed : query.engine.plan.arena = nextArena) :
    AnswerJob.step ⟨.Solve (.Match (draft.terms, before))⟩ matchArena =
      .ok (.Ok (.Pending ⟨.Solve (.Read (NativeEquation.initialReadback draft.terms solved.bindings))⟩), matchArena) ∧
    AnswerJob.step ⟨.Solve (.Read reading)⟩ ending = .ok (.Ok (.Ready (some row)), nextArena) ∧
    ∀ σ, NativeObservation.answerDenotation M names query row σ ↔ lhs.bind σ = rhs.bind σ := by
  have initialBankWidth : draft.width.val = (NativeMatcher.bindings registers).val.length := by
    simpa [bankView, alloc.vec.Vec.deref] using initialWidth
  have leftScope : Runtime.Term.TermAt (NativeObservation.termSlice start) names (NativeMatcher.bindings registers).val.length
      (NativeMatcher.view left) lhs := initialBankWidth ▸ leftAt
  have rightScope : Runtime.Term.TermAt (NativeObservation.termSlice start) names (NativeMatcher.bindings registers).val.length
      (NativeMatcher.view right) rhs := initialBankWidth ▸ rightAt
  have typedEquations : ∀ pair ∈ draft.equations.val, Runtime.Term.WellEquation (NativeMatcher.nodes start.nodes.deref) names
      (NativeMatcher.bindings registers).val.length (NativeMatcher.equation pair) := by
    intro pair member
    rw [original, List.mem_singleton] at member
    subst pair
    exact ⟨⟨lhs, leftScope⟩, ⟨rhs, rightScope⟩⟩
  have admitted := NativeMemo.new_matcher_ready start.nodes.deref names registers draft.equations 0#usize unused typedEquations
    (by simp) (by simp)
  rw [initialized, WP.spec_ok] at admitted
  obtain ⟨valid, well, _⟩ := admitted
  have initialReady : NativeMemo.Ready start.nodes.deref names initial := ⟨valid, well⟩
  obtain ⟨beforeReady, initialToHeld, _⟩ := NativeMatcherArena.trace_exact names injective matching initialReady
  have solvedWidth : draft.width.val = (bankView solved.bindings).val.length := by
    calc
      draft.width.val = (bankView registers).val.length := initialWidth
      _ = bindingWidth initial := by simp [bindingWidth, initialized_bindings registers draft initial initialized]
      _ = bindingWidth before := by simpa [NativeMatcherArena.width, bindingWidth, bankView, alloc.vec.Vec.deref] using initialToHeld
      _ = bindingWidth solved := native_resume_width matchArena.nodes.deref names injective before solved beforeReady
        1#usize remaining matchRoom .Solved matched
  have initialLogic := NativeMemo.initial_equation_meaning start.nodes.deref names registers draft.equations left right lhs rhs
    original unused leftScope rightScope
  rw [initialized, WP.spec_ok] at initialLogic
  obtain ⟨rb, dispatched, θ, solvedModel, soundAtStart, principalAtStart⟩ :=
    NativeMatcherArena.answer_match_principal start.nodes.deref matchArena draft.terms names injective initial before solved
      remaining initialReady matching matchRoom matched
  have soundEq := (initialLogic θ).mp soundAtStart
  have principalEq (σ : Assignment) (accepts : lhs.bind σ = rhs.bind σ) : ∀ x, (θ x).bind σ = σ x :=
    principalAtStart σ ((initialLogic σ).mpr accepts)
  have exactRb := readback_same matched dispatched
  subst rb
  rw [NativeMatcher.readback_bindings_agree] at solvedModel
  have handoff := NativeEquation.step_match_solved matchArena draft.terms before solved remaining matched
  obtain ⟨ready, extended, complete⟩ := NativeEquationReadback.answer_job_readback_trace trace
    (NativeEquationReadback.initial_readback_exact matchArena draft.terms solved.bindings issued noGuards) readRoom row returned
  have completePrefix : PrefixAt (NativeObservation.termSlice start) (NativeObservation.termSlice nextArena) := matching.prefix.trans extended
  have retainedDraft := draft_stable completePrefix names draft left right lhs rhs original noGuards leftAt rightAt columns
  have equations := decoded_equations start names draft left right lhs rhs original leftAt rightAt
  have typed pair (found : pair ∈ draft.terms.columns.val) :
      ∃ pattern, Runtime.Term.TermAt (NativeObservation.termSlice nextArena) names
        (bankView solved.bindings).val.length (NativeMatcher.view pair.2) pattern := by
    obtain ⟨pattern, checked⟩ := columns pair found
    exact ⟨pattern, RwLogAnswers.TermAt.stable completePrefix (solvedWidth ▸ checked)⟩
  have sound : (NativeEquation.Draft.decoded nextArena names draft).equations.Unifies θ := by
    rw [retainedDraft, equations]
    intro pair member
    have selected := List.mem_singleton.mp member
    subst pair
    exact soundEq
  have principal (σ : Assignment) (h : (NativeEquation.Draft.decoded nextArena names draft).equations.Unifies σ) :
      ∀ index, (θ index).bind σ = σ index := by
    rw [retainedDraft, equations] at h
    exact principalEq σ (h (lhs, rhs) (by simp))
  have sameDraft (σ : Assignment) : NativeEquation.Draft.denote M nextArena names draft σ ↔ lhs.bind σ = rhs.bind σ := by
    change (NativeEquation.Draft.decoded nextArena names draft).ValidInterp M σ ↔ _
    rw [retainedDraft]
    exact equation σ
  exact ⟨handoff, ready, NativeEquationReadback.completed_denotation M names complete solvedWidth typed θ
    (RwLogAnswers.model_stable extended solvedModel) sound principal query observed lhs rhs sameDraft⟩

end RwLogVerified.NativeEquationPipeline
