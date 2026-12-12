import RwLogVerified.NativeJoinJob
import RwLogVerified.NativeRowReadback
import RwLogVerified.NativeEquationAllocation
import RwLogVerified.NativeMatcherArena

/-! The joined draft uses the live native matcher and reifier, preserving
the denotation of both original operand rows. -/

namespace RwLogVerified.NativeJoinSolve

open Aeneas Aeneas.Std Result RwLog rwlog_native_answers
open RwLogAnswers (Assignment PrefixAt)
open Runtime.Term (Meaning EqsSat TermAt)
open NativeEquation (Arena NativeDraft Registers)
open NativeReifier (bankView blankBank)
open NativeJoinAssembly (NativeView)
open NativeJoinJob (Prepared At initialUnbound)
open NativeMatcherArena (Matching)
open NativeEquationReadback (ReadTrace activeOutput)
open NativeObservation (termSlice rowFields)
open RuntimeRowArena (decode meaning)

private theorem stable_at {before after : Arena} {names : Nat → Sym} {width : Nat} {view : NativeView}
    (extension : PrefixAt (termSlice before) (termSlice after)) (typed : At before names width view) :
    At after names width view := by
  obtain ⟨pattern, known⟩ := typed
  exact ⟨pattern, RwLogAnswers.TermAt.stable extension known⟩

private theorem decoded_stable {before after : Arena} {names : Nat → Sym} {left right : Answer} {draft : NativeDraft}
    (extension : PrefixAt (termSlice before) (termSlice after)) (prepared : Prepared before names left right draft) :
    NativeEquation.Draft.decoded before names draft = NativeEquation.Draft.decoded after names draft := by
  have stable (view : NativeView) (typed : At before names draft.width.val view) :
      decode (termSlice before) names draft.width.val (NativeEquation.viewFields view) =
        decode (termSlice after) names draft.width.val (NativeEquation.viewFields view) := by
    obtain ⟨pattern, known⟩ := typed
    rw [RuntimeRowArena.decode_eq known, RuntimeRowArena.decode_eq (RwLogAnswers.TermAt.stable extension known)]
  unfold NativeEquation.Draft.decoded
  dsimp only
  apply congrArg₂ RwLogAnswers.Draft.mk
  · apply congrArg₂ RwLogAnswers.Row.mk
    · apply List.map_congr_left
      rintro ⟨slot, view⟩ present
      exact congrArg (fun pattern => (slot.val, pattern)) (stable view (prepared.columns _ present))
    · exact List.map_congr_left (fun guard present => stable guard (prepared.guards _ present))
  · apply List.map_congr_left
    intro pair present
    obtain ⟨one, two⟩ := prepared.equations pair present
    exact Prod.ext (stable _ one) (stable _ two)

private theorem no_registers (registers : Registers) (blank : ∀ value ∈ registers.val, value = none) :
    ∀ slot, Runtime.Term.slot (NativeMatcher.bindings registers).val slot = none := by
  intro slot
  rw [NativeReifier.binding_values]
  unfold Runtime.Term.slot
  rw [List.getElem?_map]
  cases read : registers.val[slot]? with
  | none => rfl
  | some value =>
    have stored := blank value (List.mem_of_getElem? read)
    simp [stored]

private def freshMatcher (registers : Registers) (pending : alloc.vec.Vec (NativeView × NativeView)) : Matching :=
  ⟨registers, pending, alloc.vec.Vec.new _, .Pending, []⟩

private theorem initialized_fields {registers : Registers}
    {pending : alloc.vec.Vec (NativeView × NativeView)} {initial : Matching}
    (initialized : rwlog_native_answers.rwlog_term.unify.UnificationNativeMemo.new registers pending = .ok initial) :
    initial = freshMatcher registers pending := by
  have exactNew : rwlog_native_answers.rwlog_term.unify.UnificationNativeMemo.new registers pending =
      .ok (freshMatcher registers pending) := by
    simp [rwlog_native_answers.rwlog_term.unify.UnificationNativeMemo.new,
      rwlog_native_answers.rwlog_term.unify.Unification.with_memo,
      rwlog_native_answers.rwlog_term.unify.NativeMemo.Insts.Rwlog_termUnifyOccursMemo.empty,
      rwlog_native_answers.rwlog_term.unify.NativeMemo.Insts.CoreDefaultDefault.default,
      alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default, freshMatcher]
  exact Result.ok_injective (initialized.symm.trans exactNew)

private theorem binding_width {registers : Registers} {draft : NativeDraft} {initial : Matching}
    (initialized : rwlog_native_answers.rwlog_term.unify.UnificationNativeMemo.new registers draft.equations = .ok initial)
    (complete : registers.val.length = draft.width.val) :
    NativeMatcherArena.width initial = draft.width.val := by
  rw [initialized_fields initialized]
  simp [NativeMatcherArena.width, freshMatcher, NativeReifier.binding_values, complete]

private theorem matcher_initial_meaning {W : Type} {arena : Arena} {names : Nat → Sym} {left right : Answer}
    {draft : NativeDraft} (prepared : Prepared arena names left right draft)
    {registers : Registers} {initial : Matching}
    (complete : registers.val.length = draft.width.val)
    (unused : ∀ slot, Runtime.Term.slot (NativeMatcher.bindings registers).val slot = none)
    (initialized : rwlog_native_answers.rwlog_term.unify.UnificationNativeMemo.new registers draft.equations = .ok initial)
    (σ : Nat → Term W) :
    Meaning (NativeMatcher.nodes arena.nodes.deref) names (NativeMatcher.state initial) σ ↔
      (NativeEquation.Draft.decoded arena names draft).equations.Unifies σ := by
  rw [initialized_fields initialized]
  let raw := NativeMatcher.state (freshMatcher registers draft.equations)
  change Meaning (NativeMatcher.nodes arena.nodes.deref) names
    (Runtime.Term.initialState raw.bindings raw.pending raw.memo) σ ↔ _
  have empty : ∀ slot, Runtime.Term.slot raw.bindings.val slot = none := unused
  rw [Runtime.Term.empty_initial_meaning _ _ _ _ _ _ empty]
  have width : raw.bindings.val.length = draft.width.val := by
    simp [raw, NativeMatcher.state, freshMatcher, NativeReifier.binding_values, complete]
  simp only [width]
  have pending : raw.pending.val = draft.equations.val.map NativeMatcher.equation := by
    simp [raw, NativeMatcher.state_pending_values, freshMatcher]
  rw [pending]
  constructor
  · intro satisfies pair present
    obtain ⟨rawPair, stored, rfl⟩ := List.mem_map.mp present
    obtain ⟨⟨lhs, l⟩, ⟨rhs, r⟩⟩ := prepared.equations rawPair stored
    have leftRead := RuntimeRowArena.decode_eq l
    have rightRead := RuntimeRowArena.decode_eq r
    change (decode (termSlice arena) names draft.width.val (NativeEquation.viewFields rawPair.1)).bind σ =
      (decode (termSlice arena) names draft.width.val (NativeEquation.viewFields rawPair.2)).bind σ
    rw [leftRead, rightRead]
    exact (Runtime.Term.eq_sat_exact σ l r).mp (satisfies _ (List.mem_map.mpr ⟨rawPair, stored, rfl⟩))
  · intro satisfies pair present
    obtain ⟨rawPair, stored, rfl⟩ := List.mem_map.mp present
    obtain ⟨⟨lhs, l⟩, ⟨rhs, r⟩⟩ := prepared.equations rawPair stored
    apply (Runtime.Term.eq_sat_exact σ l r).mpr
    have selected := satisfies
      (decode (termSlice arena) names draft.width.val (NativeEquation.viewFields rawPair.1),
        decode (termSlice arena) names draft.width.val (NativeEquation.viewFields rawPair.2))
      (List.mem_map.mpr ⟨rawPair, stored, rfl⟩)
    simp only [RuntimeRowArena.decode_eq l, RuntimeRowArena.decode_eq r] at selected
    exact selected

private theorem solved_width (arena : Arena) (names : Nat → Sym) (injective : Function.Injective names)
    (before solved : Matching) (beforeReady : NativeMemo.Ready arena.nodes.deref names before)
    (room : Runtime.Term.Room (NativeMatcher.state before) 1#usize) (remaining : Usize)
    (matched : rwlog_native_answers.rwlog_term.unify.Unification.resume NativeMemo.live before arena.nodes.deref 1#usize =
      .ok (.Solved, solved, remaining)) :
    NativeMatcherArena.width before = (bankView solved.bindings).val.length := by
  have verified := NativeMemo.live_resume_correct _ names injective before 1#usize beforeReady.valid
    ⟨beforeReady.well, room⟩
  rw [matched, WP.spec_ok] at verified
  obtain ⟨checked, rfl, stored⟩ := verified
  simpa [NativeMatcherArena.width, bankView, alloc.vec.Vec.deref, NativeMatcher.state, NativeMemo.admit, NativeMatcher.eraseState]
    using stored.2.2.1.1.symm

private theorem readback_denotation {start readArena ending afterArena : Arena} {names : Nat → Sym}
    {left right : Answer} {draft : NativeDraft} {initial reading finished : Readback} {bank : Registers} {row : Answer}
    (prepared : Prepared start names left right draft)
    (extension : PrefixAt (termSlice start) (termSlice readArena))
    (trace : ReadTrace initial readArena reading ending)
    (terms : initial.terms = draft.terms)
    (cursor : NativeRowReadback.CursorAt initial.terms initial.cursor (activeOutput initial readArena) bank)
    (width : draft.width.val = (bankView bank).val.length)
    (θ : Nat → Pat)
    (solution : Runtime.Term.Model (termSlice readArena) names (bankView bank).val.length (bankView bank).val θ)
    (sound : (NativeEquation.Draft.decoded start names draft).equations.Unifies θ)
    (principal : ∀ σ : Assignment, (NativeEquation.Draft.decoded start names draft).equations.Unifies σ →
      ∀ x, (θ x).bind σ = σ x)
    (room : NativeReadbackArena.Room ending)
    (returned : Readback.step reading ending = .ok (.Ok (some row), finished, afterArena)) :
    AnswerJob.step ⟨.Solve (.Read reading)⟩ ending = .ok (.Ok (.Ready (some row)), afterArena) ∧
      ∀ M σ, meaning M (termSlice afterArena) names (rowFields row) σ ↔
        meaning M (termSlice start) names (rowFields left) σ ∧ meaning M (termSlice start) names (rowFields right) σ := by
  obtain ⟨step, extended, completed⟩ := NativeRowReadback.answer_job_readback trace cursor room row returned
  rw [terms] at completed
  let store := (activeOutput finished afterArena).reifier.store
  have allSteps := extension.trans extended
  have draftEq := decoded_stable allSteps prepared
  have typedColumns (pair : Usize × NativeView) (member : pair ∈ draft.terms.columns.val) :
      ∃ pattern, TermAt (NativeReifier.nodes store) names (bankView bank).val.length
        (NativeMatcher.view pair.2) pattern :=
    width ▸ stable_at allSteps (prepared.columns pair member)
  have typedGuards (view : NativeView) (member : view ∈ draft.terms.constraints.val) :
      ∃ pattern, TermAt (NativeReifier.nodes store) names (bankView bank).val.length
        (NativeMatcher.view view) pattern :=
    width ▸ stable_at allSteps (prepared.guards view member)
  refine ⟨step, fun M σ => ?_⟩
  have ready := completed.denotation M names width typedColumns typedGuards θ (RwLogAnswers.model_stable extended solution)
    (draftEq ▸ sound) (draftEq ▸ principal) σ
  change meaning M (termSlice afterArena) names (rowFields row) σ ↔
    (NativeEquation.Draft.decoded afterArena names draft).ValidInterp M σ at ready
  rw [← draftEq] at ready
  exact ready.trans (prepared.exact M σ)

theorem bound_row (start matchArena ending afterArena : Arena) (names : Nat → Sym)
    (injective : Function.Injective names) (left right : Answer) (draft : NativeDraft)
    (prepared : Prepared start names left right draft)
    (registers : Registers) (allocation : NativeEquationAllocation.Trace start draft (alloc.vec.Vec.new _) registers)
    (initial before solved : Matching) (remaining : Usize)
    (allocated : AnswerJob.step ⟨.Solve (.Allocate (draft, registers))⟩ start =
      .ok (.Ok (.Pending ⟨.Solve (.Match (draft.terms, initial))⟩), start))
    (matching : NativeMatcherArena.Trace start.nodes.deref initial matchArena.nodes.deref before)
    (matchRoom : Runtime.Term.Room (NativeMatcher.state before) 1#usize)
    (matched : rwlog_native_answers.rwlog_term.unify.Unification.resume NativeMemo.live before matchArena.nodes.deref 1#usize =
      .ok (.Solved, solved, remaining))
    (issued : NativeReadbackArena.Issued matchArena) (reading finished : Readback) (row : Answer)
    (trace : ReadTrace (NativeEquation.initialReadback draft.terms solved.bindings) matchArena reading ending)
    (readRoom : NativeReadbackArena.Room ending)
    (returned : Readback.step reading ending = .ok (.Ok (some row), finished, afterArena)) :
    AnswerJob.step ⟨.Solve (.Match (draft.terms, before))⟩ matchArena =
      .ok (.Ok (.Pending ⟨.Solve (.Read (NativeEquation.initialReadback draft.terms solved.bindings))⟩), matchArena) ∧
    AnswerJob.step ⟨.Solve (.Read reading)⟩ ending = .ok (.Ok (.Ready (some row)), afterArena) ∧
    ∀ M σ, meaning M (termSlice afterArena) names (rowFields row) σ ↔
      meaning M (termSlice start) names (rowFields left) σ ∧ meaning M (termSlice start) names (rowFields right) σ := by
  obtain ⟨initialized, complete, absent⟩ := NativeEquationAllocation.trace_match_exact allocation rfl initial allocated
  have unused := no_registers registers absent
  have initialWidth : (NativeMatcher.bindings registers).val.length = draft.width.val := by
    simp [NativeReifier.binding_values, complete]
  have typed : ∀ pair ∈ draft.equations.val, Runtime.Term.WellEquation (termSlice start) names
      (NativeMatcher.bindings registers).val.length (NativeMatcher.equation pair) := by
    rw [initialWidth]
    exact prepared.equations
  have ready := NativeMemo.new_matcher_ready start.nodes.deref names registers draft.equations 0#usize unused typed
    (by simp) (by simp)
  rw [initialized, WP.spec_ok] at ready
  obtain ⟨valid, well, _⟩ := ready
  have beforeReady : NativeMemo.Ready start.nodes.deref names initial := ⟨valid, well⟩
  obtain ⟨matchReady, widthHeld, _⟩ := NativeMatcherArena.trace_exact names injective matching beforeReady
  have width := (binding_width initialized complete).symm.trans
    (widthHeld.trans (solved_width matchArena names injective before solved matchReady matchRoom remaining matched))
  obtain ⟨rb, stepped, θ, model, sound, principal⟩ :=
    NativeMatcherArena.answer_match_principal start.nodes.deref matchArena draft.terms names injective initial before solved
      remaining beforeReady matching matchRoom matched
  have handoff := NativeEquation.step_match_solved matchArena draft.terms before solved remaining matched
  rw [handoff] at stepped
  have identity : rb = NativeEquation.initialReadback draft.terms solved.bindings := by simpa using stepped.symm
  subst rb
  rw [NativeMatcher.readback_bindings_agree] at model
  refine ⟨handoff, readback_denotation prepared matching.prefix trace rfl
    (NativeRowReadback.initial_bound matchArena draft.terms solved.bindings issued) width θ model
    ((matcher_initial_meaning prepared complete unused initialized θ).mp sound)
    (fun σ accepts => principal σ ((matcher_initial_meaning prepared complete unused initialized σ).mpr accepts))
    readRoom returned⟩

theorem unbound_row (start ending afterArena : Arena) (names : Nat → Sym) (left right : Answer) (draft : NativeDraft)
    (prepared : Prepared start names left right draft) (noEquations : draft.equations.val = [])
    (issued : NativeReadbackArena.Issued start) (reading finished : Readback) (row : Answer)
    (trace : ReadTrace (initialUnbound draft.terms draft.width) start reading ending)
    (room : NativeReadbackArena.Room ending)
    (returned : Readback.step reading ending = .ok (.Ok (some row), finished, afterArena)) :
    AnswerJob.step ⟨.Solve (.Read reading)⟩ ending = .ok (.Ok (.Ready (some row)), afterArena) ∧
    ∀ M σ, meaning M (termSlice afterArena) names (rowFields row) σ ↔
      meaning M (termSlice start) names (rowFields left) σ ∧ meaning M (termSlice start) names (rowFields right) σ := by
  let bank := bankView (blankBank draft.width)
  have width : draft.width.val = bank.val.length := by simp [bank, NativeReifier.blank_bank_values]
  have unused : ∀ index, Runtime.Term.slot bank.val index = none := by
    intro index
    simp [bank, Runtime.Term.slot, NativeReifier.blank_bank_values]
  have model := Runtime.Term.Model.empty (termSlice start) names bank.val.length bank.val unused
  refine readback_denotation prepared (PrefixAt.refl _) trace rfl
    (NativeRowReadback.initial_unbound start draft.terms draft.width issued) width .var model ?_ ?_ room returned
  · simp [NativeEquation.Draft.decoded, noEquations, Eqns.Unifies]
  · intro σ _ slot
    rfl

/-- A successful continuation of the selected native job. The phase index
records whether the actual Select step entered unbound readback or
allocated a bank for the retained matching equations. -/
inductive Completion (start afterArena : Arena) (row : Answer) : Phase → Prop where
  | unbound {initial reading finished : Readback} {ending : Arena}
      (issued : NativeReadbackArena.Issued start)
      (readback : ReadTrace initial start reading ending)
      (readRoom : NativeReadbackArena.Room ending)
      (returned : Readback.step reading ending = .ok (.Ok (some row), finished, afterArena)) :
      Completion start afterArena row (.Solve (.Read initial))
  | bound {draft : NativeDraft} {registers : Registers} {initial before solved : Matching}
      {matchArena ending : Arena} {remaining : Usize} {reading finished : Readback}
      (allocation : NativeEquationAllocation.Trace start draft (alloc.vec.Vec.new _) registers)
      (allocated : AnswerJob.step ⟨.Solve (.Allocate (draft, registers))⟩ start =
        .ok (.Ok (.Pending ⟨.Solve (.Match (draft.terms, initial))⟩), start))
      (matching : NativeMatcherArena.Trace start.nodes.deref initial matchArena.nodes.deref before)
      (matchRoom : Runtime.Term.Room (NativeMatcher.state before) 1#usize)
      (matched : rwlog_native_answers.rwlog_term.unify.Unification.resume NativeMemo.live before matchArena.nodes.deref 1#usize =
        .ok (.Solved, solved, remaining))
      (issued : NativeReadbackArena.Issued matchArena)
      (readback : ReadTrace (NativeEquation.initialReadback draft.terms solved.bindings) matchArena reading ending)
      (readRoom : NativeReadbackArena.Room ending)
      (returned : Readback.step reading ending = .ok (.Ok (some row), finished, afterArena)) :
      Completion start afterArena row (.Solve (.Allocate (draft, alloc.vec.Vec.new _)))

/-- Both actual join branches preserve the original operand relations.
The successful native trace supplies the row used by query publication. -/
theorem verified_joined_row (start : Arena) (names : Nat → Sym) (injective : Function.Injective names)
    (left right : Answer) (job : AnswerJob) (target : Phase) (row : Answer) (query : rwlog_engine.Query)
    (capturedLeft : RuntimeRowArena.Captured (termSlice start) names (rowFields left))
    (capturedRight : RuntimeRowArena.Captured (termSlice start) names (rowFields right))
    (started : AnswerJob.start_join left right = .ok job)
    (selected : ∃ position draft, job.phase = .Select (NativeJoinJob.selection left right position draft) ∧
      NativeJoinJob.Trace left right position draft target)
    (completed : Completion start query.engine.plan.arena row target) :
    (∃ reading : Readback, ∃ ending : Arena,
      AnswerJob.step ⟨.Solve (.Read reading)⟩ ending =
        .ok (.Ok (.Ready (some row)), query.engine.plan.arena)) ∧
    ∀ M σ, NativeObservation.answerDenotation M names query row σ ↔
      meaning M (termSlice start) names (rowFields left) σ ∧ meaning M (termSlice start) names (rowFields right) σ := by
  obtain ⟨draft, prepared, installed⟩ :=
    NativeJoinJob.prepared start names left right job target capturedLeft capturedRight started selected
  cases completed with
  | @unbound initial reading finished ending issued readback room returned =>
    by_cases empty : draft.equations.val = []
    · simp only [empty, ↓reduceIte] at installed
      have same := solve.SolvePhase.Read.inj (Phase.Solve.inj installed)
      subst initial
      obtain ⟨stepped, exactRow⟩ := unbound_row start ending query.engine.plan.arena names left right draft prepared
        empty issued reading finished row readback room returned
      exact ⟨⟨reading, ending, stepped⟩, exactRow⟩
    · simp [empty] at installed
  | @bound actual registers initial before solved matchArena ending remaining reading finished
      allocation allocated matching matchRoom matched issued readback readRoom returned =>
    by_cases empty : draft.equations.val = []
    · simp [empty] at installed
    · simp only [empty, ↓reduceIte] at installed
      have same : actual = draft := congrArg Prod.fst (solve.SolvePhase.Allocate.inj (Phase.Solve.inj installed))
      subst actual
      obtain ⟨_, stepped, exactRow⟩ := bound_row start matchArena ending query.engine.plan.arena names injective
        left right draft prepared registers allocation initial before solved remaining allocated matching matchRoom matched
        issued reading finished row readback readRoom returned
      exact ⟨⟨reading, ending, stepped⟩, exactRow⟩

end RwLogVerified.NativeJoinSolve
