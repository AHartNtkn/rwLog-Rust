import RwLogVerified.DirectTerm.MatchStep

/-! Finite matching follows from decreasing unbound slots, normalized
equation work, phase order, and ranked root or occurrence work. -/

namespace RwLogVerified.Runtime.Term

open Aeneas Aeneas.Std Result RwLog rwlog_certificate.rwlog_term
open direct (Unifier)

noncomputable section

structure RankedMatch (nodes : Slice Node) (names : Nat → Sym)
    (state : KernelState) (θ : Nat → Pat) (rank : View → Nat) : Prop where
  correct : KernelWell nodes names state θ
  expanded : RankedEnv nodes names state.bindings.val.length state.bindings.val θ
  ranks : Ranks nodes names state.bindings.deref rank

def phaseOrder : Phase → Nat
  | .Pending => 4
  | .Left _ _ => 3
  | .Right _ _ _ => 2
  | .Occurs _ _ => 1
  | .Done _ => 0

def phaseWork (rank : View → Nat) (state : KernelState) : Nat :=
  match state.phase with
  | .Left left _ => rank left
  | .Right _ _ right => rank right
  | .Occurs _ _ => scanWork rank state
  | _ => 0

abbrev MatchMeasure := Nat × Nat × Nat × Nat

def MatchLess : MatchMeasure → MatchMeasure → Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))

def measure (nodes : Slice Node) (names : Nat → Sym) (state : KernelState)
    (θ : Nat → Pat) (rank : View → Nat) : MatchMeasure :=
  (state.bindings.val.countP Option.isNone, matchWeight nodes names θ state state.phase,
    phaseOrder state.phase, phaseWork rank state)

theorem match_less_wellFounded : WellFounded MatchLess :=
  (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel))).wf

private theorem measure_equations {nodes : Slice Node} {names : Nat → Sym} {before after : KernelState}
    {θ : Nat → Pat} {rank : View → Nat} (bindings : after.bindings = before.bindings)
    (work : matchWeight nodes names θ after after.phase < matchWeight nodes names θ before before.phase) :
    MatchLess (measure nodes names after θ rank) (measure nodes names before θ rank) := by
  unfold measure
  rw [bindings]
  exact .right _ (.left _ _ work)

private theorem measure_phase {nodes : Slice Node} {names : Nat → Sym} {before after : KernelState}
    {θ : Nat → Pat} {rank : View → Nat} (bindings : after.bindings = before.bindings)
    (work : matchWeight nodes names θ after after.phase = matchWeight nodes names θ before before.phase)
    (phase : phaseOrder after.phase < phaseOrder before.phase) :
    MatchLess (measure nodes names after θ rank) (measure nodes names before θ rank) := by
  unfold measure
  rw [bindings, work]
  exact .right _ (.right _ (.left _ _ phase))

private theorem measure_work {nodes : Slice Node} {names : Nat → Sym} {before after : KernelState}
    {θ : Nat → Pat} {rank : View → Nat} (bindings : after.bindings = before.bindings)
    (work : matchWeight nodes names θ after after.phase = matchWeight nodes names θ before before.phase)
    (phase : phaseOrder after.phase = phaseOrder before.phase)
    (smaller : phaseWork rank after < phaseWork rank before) :
    MatchLess (measure nodes names after θ rank) (measure nodes names before θ rank) := by
  unfold measure
  rw [bindings, work, phase]
  exact .right _ (.right _ (.right _ smaller))

private theorem RankedMatch.retained {nodes : Slice Node} {names : Nat → Sym} {before after : KernelState}
    {θ : Nat → Pat} {rank : View → Nat} (old : RankedMatch nodes names before θ rank)
    (step : StepAt nodes names before after) (same : after.bindings = before.bindings) :
    RankedMatch nodes names after θ rank := by
  obtain ⟨next, well⟩ := step.well
  have equal : next = θ := model_unique (by simpa only [same] using well.model) old.correct.model
  exact ⟨equal ▸ well, same.symm ▸ old.expanded, same.symm ▸ old.ranks⟩

theorem initial_rank {nodes : Slice Node} {names : Nat → Sym} {state : KernelState}
    (well : KernelWell nodes names state Term.var)
    (empty : ∀ x, slot state.bindings.val x = none) :
    ∃ rank, RankedMatch nodes names state Term.var rank := by
  have expanded := RankedEnv.empty (nodes := nodes) (symbol := names) (width := state.bindings.val.length) empty
  have forSlice : RankedEnv nodes names state.bindings.deref.val.length state.bindings.deref.val Term.var := by
    simpa only [deref_list] using expanded
  obtain ⟨rank, ranks⟩ := ranked_views forSlice
  exact ⟨rank, well, expanded, ranks⟩

private theorem walked {nodes : Slice Node} {names : Nat → Sym} {state : KernelState}
    {θ : Nat → Pat} {rank : View → Nat} (old : RankedMatch nodes names state θ rank)
    {current next : View} (valid : ValidView nodes names state.bindings.val.length current)
    (edge : Link nodes state.bindings.deref current next) :
    rank next < rank current ∧ viewWeight nodes names state.bindings.val.length θ current =
      viewWeight nodes names state.bindings.val.length θ next := by
  obtain ⟨oldTerm, oldRead⟩ := valid
  have oldAt : TermAt nodes names state.bindings.deref.val.length current oldTerm := by
    simpa only [deref_list] using oldRead
  have ranked := old.ranks current ⟨oldTerm, oldAt⟩
  obtain ⟨_, _, nextTerm, _, nextAt, _⟩ := ranked.hop_lt edge
  have modeled : Model nodes names state.bindings.deref.val.length state.bindings.deref.val θ := by
    simpa only [deref_list] using old.correct.model
  exact ⟨rank_hop old.ranks ⟨oldTerm, oldAt⟩ edge,
    by simpa only [deref_list] using view_weight_link modeled edge oldAt nextAt⟩

inductive MatchAdvance (nodes : Slice Node) (names : Nat → Sym)
    (before : KernelState) (θ : Nat → Pat) (rank : View → Nat) : KernelState → Prop where
  | solved {after : KernelState} : after.phase = .Done .Solved → MatchAdvance nodes names before θ rank after
  | rejected {after : KernelState} : after.phase = .Done .NoSolution → MatchAdvance nodes names before θ rank after
  | next {after : KernelState} {next : Nat → Pat} {nextRank : View → Nat} :
      RankedMatch nodes names after next nextRank →
      MatchLess (measure nodes names after next nextRank) (measure nodes names before θ rank) →
      MatchAdvance nodes names before θ rank after

set_option maxHeartbeats 750000 in
theorem measured_match_transition {nodes : Slice Node} {names : Nat → Sym}
    {before after : KernelState} {θ : Nat → Pat} {rank : View → Nat}
    (old : RankedMatch nodes names before θ rank) (actual : MatchStepAt rank nodes names before θ after)
    (reported : StepAt nodes names before after) (live : ∀ status, before.phase ≠ .Done status) :
    MatchAdvance nodes names before θ rank after := by
  cases active : before.phase with
  | Done status => exact (live status active).elim
  | Pending =>
    rw [MatchStepAt, active] at actual
    rcases actual with ⟨_, pending, _, rfl⟩ | ⟨left, right, pending, initial, rfl⟩
    · exact .solved rfl
    · refine .next (old.retained reported rfl) (measure_phase rfl ?_ (by simp [active, phaseOrder]))
      rw [active]
      exact match_pop_weight before pending left right initial
  | Left left right =>
    rw [MatchStepAt, active] at actual
    rcases actual with ⟨next, edge, rfl⟩ | ⟨head, _, rfl⟩
    · have proper := old.correct.phase
      rw [active] at proper
      obtain ⟨smaller, weight⟩ := walked old proper.2.2.1 edge
      refine .next (old.retained reported rfl)
        (measure_work rfl ?_ (by simp [active, phaseOrder]) (by simpa [active, phaseWork] using smaller))
      simp [matchWeight, activeWeight, equationWeight, active, weight]
    · refine .next (old.retained reported rfl) (measure_phase rfl ?_ (by simp [active, phaseOrder]))
      simp [matchWeight, activeWeight, active]
  | Right left head right =>
    rw [MatchStepAt, active] at actual
    rcases actual with ⟨next, edge, rfl⟩ | ⟨rightHead, a, b, intermediate, phase, ready, rawL, rawR, comparison, rfl⟩
    · have proper := old.correct.phase
      rw [active] at proper
      obtain ⟨smaller, weight⟩ := walked old proper.2.2.1.2 edge
      refine .next (old.retained reported rfl)
        (measure_work rfl ?_ (by simp [active, phaseOrder]) (by simpa [active, phaseWork] using smaller))
      simp [matchWeight, activeWeight, equationWeight, active, weight]
    · have work := compared_work rawL rawR comparison
      cases comparison with
      | equal same =>
        refine .next (old.retained reported rfl) (measure_equations rfl ?_)
        simpa [matchWeight, activeWeight, active] using work
      | assign _ _ _ _ _ _ =>
        refine .next (old.retained reported rfl) (measure_phase rfl ?_ (by simp [active, phaseOrder]))
        simpa [matchWeight, activeWeight, active] using work
      | decompose l r a b c d placed =>
        refine .next (old.retained reported rfl) (measure_equations rfl ?_)
        simpa [matchWeight, activeWeight, active] using work
      | conflict impossible => exact .rejected rfl
  | Occurs target rhs =>
    rw [MatchStepAt, active] at actual
    obtain ⟨term, intermediate, phase, raw, effect, work, rfl⟩ := actual
    cases phase with
    | Pending =>
      obtain ⟨_, _, written, _, _, absent⟩ := effect
      have phaseAt := old.correct.phase
      rw [active] at phaseAt
      obtain ⟨_, _, inside, free, _, _⟩ := phaseAt
      let next := fun v => (θ v).bind (Term.single target.val (term.bind θ))
      have less := unbound_slots_decrease before.bindings.val target.val rhs inside free
      rw [← written] at less
      have expanded := old.expanded.insert inside free raw absent
      rw [← written, ← reported.width] at expanded
      have modeled := old.correct.model.insert inside free raw absent
      rw [← written, ← reported.width] at modeled
      obtain ⟨witness, afterWell⟩ := reported.well
      have exactWitness : witness = next := model_unique afterWell.model modeled
      rw [exactWitness] at afterWell
      have proxy : RankedEnv nodes names intermediate.bindings.deref.val.length
          intermediate.bindings.deref.val next := by simpa only [deref_list] using expanded
      obtain ⟨nextRank, ranks⟩ := ranked_views proxy
      exact .next ⟨afterWell, expanded, ranks⟩ (.left _ _ less)
    | Occurs other view =>
      obtain ⟨samePending, _, rfl, rfl, bindings, _⟩ := effect
      refine .next (old.retained reported bindings)
        (measure_work bindings ?_ (by simp [active, phaseOrder]) ?_)
      · simp [matchWeight, activeWeight, active, samePending, bindings]
      · simpa [phaseWork, active, SmallerScan, scanWork] using work
    | Done status =>
      cases status with
      | NoSolution => exact .rejected rfl
      | Solved | Pending | Malformed => exact effect.2.2.elim
    | Left _ _ | Right _ _ _ => exact effect.2.2.elim

/-- A physical Rust transition together with its mathematical meaning. -/
def NativeEdge (nodes : Slice Node) (names : Nat → Sym) (before after : KernelState) : Prop :=
  direct.Kernel.step before nodes = .ok after ∧ StepAt nodes names before after

private theorem result_exact {A : Type} {computation : Result A} {post : A → Prop}
    (checked : computation ⦃ post ⦄) : ∃ output, computation = .ok output ∧ post output := by
  cases computation with
  | ret output => exact ⟨output, rfl, (WP.spec_ok _).mp checked⟩
  | vis effect k => exact ((WP.spec_vis effect k).mp checked).elim
  | div => exact (WP.spec_div.mp checked).elim

/-- A well-formed, representably sized native match cannot remain pending
forever. Every credit in the witness is an actual extracted Rust step. -/
theorem kernel_terminates (nodes : Slice Node) (names : Nat → Sym) (distinct : Function.Injective names)
    (start : KernelState) (θ : Nat → Pat) (rank : View → Nat)
    (ready : RankedMatch nodes names start θ rank)
    (space : ∀ n state, Trace (NativeEdge nodes names) start n state → Room state) :
    ∃ n final status, Trace (NativeEdge nodes names) start n final ∧ final.phase = .Done status ∧
      (status = .Solved ∨ status = .NoSolution) := by
  let Claim : MatchMeasure → Prop := fun bound =>
    ∀ n current θ rank, measure nodes names current θ rank = bound →
      Trace (NativeEdge nodes names) start n current → RankedMatch nodes names current θ rank →
      ∃ credits final status, Trace (NativeEdge nodes names) start credits final ∧ final.phase = .Done status ∧
        (status = .Solved ∨ status = .NoSolution)
  have decrease : ∀ bound, Claim bound := by
    intro bound
    refine match_less_wellFounded.induction bound ?_
    intro bound ih n current subst rank measured trace represented
    by_cases ended : ∃ status, current.phase = .Done status
    · obtain ⟨status, finished⟩ := ended
      have condition := represented.correct.phase
      rw [finished] at condition
      have normal : status = .Solved ∨ status = .NoSolution := by
        cases status
        · exact .inl rfl
        · exact .inr rfl
        · exact condition.elim
        · exact condition.elim
      exact ⟨n, current, status, trace, finished, normal⟩
    · have room := space n current trace
      have mathematical := step_spec nodes names distinct current subst represented.correct room.1 room.2
      have physical := match_step_receipt nodes names distinct current subst represented.correct rank
        represented.ranks room.1 room.2
      obtain ⟨next, taken, model, exactStep⟩ := result_exact (WP.spec_and mathematical physical)
      have oneMore := trace.extend (show NativeEdge nodes names current next from ⟨taken, model⟩)
      have classified := measured_match_transition represented exactStep model (fun x seen => ended ⟨x, seen⟩)
      cases classified with
      | solved finished => exact ⟨n + 1, next, .Solved, oneMore, finished, .inl rfl⟩
      | rejected finished => exact ⟨n + 1, next, .NoSolution, oneMore, finished, .inr rfl⟩
      | next nextRanked smaller =>
        rw [measured] at smaller
        exact ih _ smaller (n + 1) next _ _ rfl oneMore nextRanked
  exact decrease _ 0 start θ rank rfl (.root) ready

inductive NativeRun (nodes : Slice Node) (start : Unifier) : Nat → Unifier → Prop where
  | start : NativeRun nodes start 0 start
  | step {n : Nat} {before after : Unifier} {status : Status} :
      NativeRun nodes start n before →
      Unifier.step before nodes = .ok (status, after) →
      NativeRun nodes start (n + 1) after

theorem unifier_step_of_kernel {nodes : Slice Node} {width : Usize} {before after : KernelState}
    (loaded : before.bindings.val.length = width.val) (called : direct.Kernel.step before nodes = .ok after) :
    Unifier.step ⟨width, before⟩ nodes = .ok (StatusOf after.phase, ⟨width, after⟩) := by
  have dense : before.bindings.len = width := UScalar.eq_of_val_eq loaded
  cases returned : after.phase <;> simp [Unifier.step, dense, called, returned, StatusOf]

private theorem native_trace {nodes : Slice Node} {names : Nat → Sym} {width : Usize} {start final : KernelState}
    {n : Nat} (trace : Trace (NativeEdge nodes names) start n final)
    (loaded : start.bindings.val.length = width.val) :
    NativeRun nodes ⟨width, start⟩ n ⟨width, final⟩ ∧ final.bindings.val.length = width.val ∧
      ∀ {W : Type} (σ : Nat → Term W), Meaning nodes names start σ ↔ Meaning nodes names final σ := by
  induction trace with
  | root => exact ⟨NativeRun.start, loaded, fun _ => Iff.rfl⟩
  | extend _ actual ih =>
    obtain ⟨prior, widthAt, sound⟩ := ih
    exact ⟨prior.step (unifier_step_of_kernel widthAt actual.1),
      actual.2.width.trans widthAt, fun σ => (sound σ).trans (actual.2.exactSolutions σ)⟩

/-- From a fully allocated, well-typed equation system the protected
unifier reaches a solved or rejected status with that exact decision. -/
theorem unifier_terminates_traced (nodes : Slice Node) (names : Nat → Sym) (distinct : Function.Injective names)
    (width : Usize) (equations : List Equation) (start : Unifier)
    (typed : InitialEquations nodes names width equations) (boot : BootAt equations width start)
    (loaded : start.state.bindings.val.length = width.val)
    (space : ∀ n state, Trace (NativeEdge nodes names) start.state n state → Room state) :
    ∃ n final status, NativeRun nodes start n final ∧ final.state.phase = .Done status ∧
      (status = .Solved ∨ status = .NoSolution) ∧ DecisionAt nodes names width equations final status ∧
      final.width = width ∧ final.state.bindings.val.length = width.val ∧
      ∃ rank, RankedMatch nodes names start.state Term.var rank ∧
        Trace (NativeEdge nodes names) start.state n final.state := by
  have initialized := allocated_at nodes names width equations typed start boot loaded
  obtain ⟨widthAt, dense, ⟨θ, well⟩, equivalent⟩ := initialized
  have blank := boot.2.2.1
  have fixed : θ = Term.var := model_unique well.model (Model.empty nodes names _ _ blank)
  obtain ⟨rank, ranked⟩ := initial_rank (fixed ▸ well) blank
  obtain ⟨cost, final, status, steps, finished, settled⟩ :=
    kernel_terminates nodes names distinct start.state Term.var rank ranked space
  have progress := native_trace steps dense
  have starting : start = (⟨width, start.state⟩ : Unifier) := by cases start; simp_all
  have finalWell : ∃ θ, KernelWell nodes names final θ := by
    cases steps with
    | root => exact ⟨θ, well⟩
    | extend _ taken => exact taken.2.well
  have finalAt : SolutionsAt nodes names width equations ⟨width, final⟩ :=
    ⟨rfl, progress.2.1, finalWell, fun σ => (equivalent σ).trans (progress.2.2 σ)⟩
  have choice := decision_of_state nodes names width equations ⟨width, final⟩ finalAt
  change DecisionAt nodes names width equations ⟨width, final⟩ (StatusOf final.phase) at choice
  rw [finished] at choice
  exact ⟨cost, ⟨width, final⟩, status, starting.symm ▸ progress.1, finished, settled,
    choice, rfl, progress.2.1, rank, ranked, steps⟩

theorem unifier_terminates (nodes : Slice Node) (names : Nat → Sym) (distinct : Function.Injective names)
    (width : Usize) (equations : List Equation) (start : Unifier)
    (typed : InitialEquations nodes names width equations) (boot : BootAt equations width start)
    (loaded : start.state.bindings.val.length = width.val)
    (space : ∀ n state, Trace (NativeEdge nodes names) start.state n state → Room state) :
    ∃ n final status, NativeRun nodes start n final ∧ final.state.phase = .Done status ∧
      (status = .Solved ∨ status = .NoSolution) ∧ DecisionAt nodes names width equations final status := by
  obtain ⟨n, final, status, run, done, normal, decision, _⟩ :=
    unifier_terminates_traced nodes names distinct width equations start typed boot loaded space
  exact ⟨n, final, status, run, done, normal, decision⟩


theorem NativeRun.append {nodes : Slice Node} {start boundary final : Unifier} {n m : Nat}
    (first : NativeRun nodes start n boundary) (second : NativeRun nodes boundary m final) :
    NativeRun nodes start (n + m) final := by
  induction second with
  | start => simpa using first
  | step _ stepAt ih => simpa only [Nat.add_assoc] using ih.step stepAt

/-- Actual pending calls used to allocate the initial empty bank. -/
abbrev PendingAlloc (nodes : Slice Node) :=
  Relation.ReflTransGen (fun before after : Unifier => Unifier.step before nodes = .ok (.Pending, after))

/-- Dense initialization completes after one native step per remaining slot. -/
theorem allocation_terminates (nodes : Slice Node) (width : Usize) (equations : List Equation)
    (start : Unifier) (boot : BootAt equations width start) :
    ∃ loaded, NativeRun nodes start (width.val - start.state.bindings.val.length) loaded ∧
      BootAt equations width loaded ∧ loaded.state.bindings.val.length = width.val ∧
      PendingAlloc nodes start loaded := by
  let remaining (state : Unifier) := width.val - state.state.bindings.val.length
  let Claim := fun n => ∀ state, BootAt equations width state → n = remaining state →
    ∃ loaded, NativeRun nodes state n loaded ∧ BootAt equations width loaded ∧
      loaded.state.bindings.val.length = width.val ∧ PendingAlloc nodes state loaded
  have loop : ∀ n, Claim n := by
    intro n
    induction n with
    | zero =>
      intro state atBoot hzero
      have below := atBoot.2.1
      dsimp [remaining] at hzero
      exact ⟨state, .start, atBoot, by omega, .refl⟩
    | succ n ih =>
      intro state atBoot hmore
      dsimp [remaining] at hmore
      have short : state.state.bindings.val.length < width.val := by omega
      obtain ⟨⟨status, next⟩, taken, rfl, nextBoot, added⟩ :=
        result_exact (allocate_spec nodes state equations width atBoot short)
      have increment : next.state.bindings.val.length = state.state.bindings.val.length + 1 := by
        simp [added]
      have lower : n = remaining next := by
        dsimp [remaining]
        omega
      obtain ⟨loaded, later, loadedBoot, full, pending⟩ := ih next nextBoot lower
      have first : NativeRun nodes state 1 next := NativeRun.start.step taken
      have complete := first.append later
      rw [Nat.add_comm] at complete
      have pulse : PendingAlloc nodes state next := Relation.ReflTransGen.single taken
      exact ⟨loaded, complete, loadedBoot, full, pulse.trans pending⟩
  exact loop _ start boot rfl

/-- Preserve the allocation calls and the ranked dense kernel trace of the
same finite Rust unification run. -/
theorem boot_terminates_traced (nodes : Slice Node) (names : Nat → Sym) (distinct : Function.Injective names)
    (width : Usize) (equations : List Equation) (start : Unifier)
    (typed : InitialEquations nodes names width equations) (boot : BootAt equations width start)
    (space : ∀ n state, NativeRun nodes start n state →
      state.state.bindings.val.length = width.val → Room state.state) :
    ∃ n loaded final status,
      NativeRun nodes start (width.val - start.state.bindings.val.length + n) final ∧
      PendingAlloc nodes start loaded ∧
      loaded.width = width ∧ loaded.state.bindings.val.length = width.val ∧ loaded.state.phase = .Pending ∧
      final.width = width ∧ final.state.bindings.val.length = width.val ∧ final.state.phase = .Done status ∧
      (status = .Solved ∨ status = .NoSolution) ∧ DecisionAt nodes names width equations final status ∧
      ∃ rank, RankedMatch nodes names loaded.state Term.var rank ∧
        Trace (NativeEdge nodes names) loaded.state n final.state ∧
        ∀ i state, Trace (NativeEdge nodes names) loaded.state i state → Room state := by
  obtain ⟨loaded, allocated, ready, full, pending⟩ := allocation_terminates nodes width equations start boot
  have bounded : ∀ n state, Trace (NativeEdge nodes names) loaded.state n state → Room state := by
    intro n later traced
    have physical := native_trace traced full
    have identity : loaded = (⟨width, loaded.state⟩ : Unifier) := by
      cases loaded
      simp_all [BootAt]
    rw [← identity] at physical
    exact space _ _ (allocated.append physical.1) physical.2.1
  obtain ⟨n, final, status, run, finished, classified, decision, finalWidth, dense, rank, ranked, trace⟩ :=
    unifier_terminates_traced nodes names distinct width equations loaded typed ready full bounded
  exact ⟨n, loaded, final, status, allocated.append run, pending, ready.1, full, ready.2.2.2.2.2.2,
    finalWidth, dense, finished, classified, decision, rank, ranked, trace, bounded⟩

/-- Starting from the actual Rust constructor, the unifier has a finite
native run ending in either a most-general solution or exact rejection.
The room condition concerns only its two bounded machine stacks. -/
theorem new_terminates (nodes : Slice Node) (names : Nat → Sym) (distinct : Function.Injective names)
    (width : Usize) (equations : alloc.vec.Vec Equation) (start : Unifier)
    (typed : InitialEquations nodes names width equations.val)
    (created : Unifier.new width equations = .ok start)
    (space : ∀ n state, NativeRun nodes start n state →
      state.state.bindings.val.length = width.val → Room state.state) :
    ∃ n final status, NativeRun nodes start n final ∧ final.state.phase = .Done status ∧
      (status = .Solved ∨ status = .NoSolution) ∧ DecisionAt nodes names width equations.val final status := by
  have boot := new_spec width equations
  rw [created] at boot
  obtain ⟨_, _, final, status, run, _, _, _, _, _, _, finished, classified, decided, _⟩ :=
    boot_terminates_traced nodes names distinct width equations.val start typed ((WP.spec_ok _).mp boot) space
  exact ⟨_, final, status, run, finished, classified, decided⟩

end

end RwLogVerified.Runtime.Term
