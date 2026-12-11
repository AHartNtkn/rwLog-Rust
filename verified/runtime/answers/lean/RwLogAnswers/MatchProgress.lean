import RwLogAnswers.MatchStep

/-! Finite service of the held matching phase uses separate measures for
register writes, normalized equations, phase changes and one-credit walks. -/

namespace RwLogAnswers

open Aeneas Aeneas.Std Result rwlog_term RwLog
open RwLogVerified.Runtime.Term RwLogAnswers.OccursBudget

noncomputable section

local instance : DecidableEq View := Classical.decEq _

def AllViews (nodes : Slice Node) (symbol : Nat → Sym) (width : Nat) (allowed : Finset View) : Prop :=
  ∀ v, v ∈ allowed ↔ ValidView nodes symbol width v

theorem all_captured_views (nodes : Slice Node) (symbol : Nat → Sym) (env : Slice (Option View))
    {θ : Nat → Pat} (expanded : RankedEnv nodes symbol env.val.length env.val θ) :
    ∃ (allowed : Finset View) (rank : View → Nat),
      CapturedViews nodes env symbol allowed rank ∧ AllViews nodes symbol env.val.length allowed := by
  let offsets := Finset.range (Usize.max + 1)
  have inside (v : View) : v.offset.val ∈ offsets := by
    exact Finset.mem_range.mpr (by scalar_tac)
  obtain ⟨allowed, rank, capture, _, membership⟩ :=
    capture_views nodes env symbol offsets (fun _ v _ => inside v) expanded
  exact ⟨allowed, rank, capture, fun v => (membership v).trans (and_iff_left (inside v))⟩

def PhaseProgress {M : Type} (members : M → Set View) (nodes : Slice Node)
    (allowed : Finset View) (before : KernelState M) (since : Nat) : Prop :=
  match before.phase with
  | .Pending | .Done _ => since = 0
  | .Left l _ =>
      ∃ start, start ∈ allowed ∧ RootPath nodes before.bindings.deref start since l
  | .Right _ _ r =>
      ∃ start, start ∈ allowed ∧ RootPath nodes before.bindings.deref start since r
  | .Occurs target rhs =>
      rhs ∈ allowed ∧ PendingScan nodes before.bindings.deref target rhs since before.occurs.val (members before.memo)

structure MatchProgress {M : Type} (members : M → Set View) (nodes : Slice Node) (symbol : Nat → Sym)
    (allowed : Finset View) (state : KernelState M) (θ : Nat → Pat) (rank : View → Nat) (since : Nat) : Prop where
  correct : KernelWell members nodes symbol state θ
  ranked : RankedEnv nodes symbol state.bindings.val.length state.bindings.val θ
  captured : CapturedViews nodes state.bindings.deref symbol allowed rank
  all : AllViews nodes symbol state.bindings.val.length allowed
  cursor : PhaseProgress members nodes allowed state since

def phaseOrder : Phase → Nat
  | .Pending => 4
  | .Left _ _ => 3
  | .Right _ _ _ => 2
  | .Occurs _ _ => 1
  | .Done _ => 0

abbrev MatchMeasure := Nat × Nat × Nat × Nat

def MatchLess : MatchMeasure → MatchMeasure → Prop :=
  Prod.Lex (· < ·) <| Prod.Lex (· < ·) <| Prod.Lex (· < ·) (· < ·)

def matchMeasure {M : Type} (nodes : Slice Node) (symbol : Nat → Sym) (allowed : Finset View)
    (state : KernelState M) (θ : Nat → Pat) (since : Nat) : MatchMeasure :=
  (state.bindings.val.countP Option.isNone, matchWeight nodes symbol θ state state.phase,
    phaseOrder state.phase, (1 + 4 * allowed.card) - since)

theorem match_less_wellFounded : WellFounded MatchLess :=
  (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel))).wf

private theorem measure_bind {M : Type} {nodes : Slice Node} {symbol : Nat → Sym} {allowed : Finset View}
    {before after : KernelState M} {θ next : Nat → Pat} {since later : Nat}
    (free : after.bindings.val.countP Option.isNone < before.bindings.val.countP Option.isNone) :
    MatchLess (matchMeasure nodes symbol allowed after next later) (matchMeasure nodes symbol allowed before θ since) :=
  .left _ _ free

private theorem measure_equations {M : Type} {nodes : Slice Node} {symbol : Nat → Sym} {allowed : Finset View}
    {before after : KernelState M} {θ : Nat → Pat} {since later : Nat}
    (bindings : after.bindings = before.bindings)
    (work : matchWeight nodes symbol θ after after.phase < matchWeight nodes symbol θ before before.phase) :
    MatchLess (matchMeasure nodes symbol allowed after θ later) (matchMeasure nodes symbol allowed before θ since) := by
  unfold matchMeasure
  rw [bindings]
  exact .right _ (.left _ _ work)

private theorem measure_phase {M : Type} {nodes : Slice Node} {symbol : Nat → Sym} {allowed : Finset View}
    {before after : KernelState M} {θ : Nat → Pat} {since later : Nat}
    (bindings : after.bindings = before.bindings)
    (work : matchWeight nodes symbol θ after after.phase = matchWeight nodes symbol θ before before.phase)
    (phase : phaseOrder after.phase < phaseOrder before.phase) :
    MatchLess (matchMeasure nodes symbol allowed after θ later) (matchMeasure nodes symbol allowed before θ since) := by
  unfold matchMeasure
  rw [bindings, work]
  exact .right _ (.right _ (.left _ _ phase))

private theorem measure_walk {M : Type} {nodes : Slice Node} {symbol : Nat → Sym} {allowed : Finset View}
    {before after : KernelState M} {θ : Nat → Pat} {since : Nat}
    (bindings : after.bindings = before.bindings)
    (work : matchWeight nodes symbol θ after after.phase = matchWeight nodes symbol θ before before.phase)
    (phase : phaseOrder after.phase = phaseOrder before.phase)
    (within : since + 1 ≤ 1 + 4 * allowed.card) :
    MatchLess (matchMeasure nodes symbol allowed after θ (since + 1))
      (matchMeasure nodes symbol allowed before θ since) := by
  unfold matchMeasure
  rw [bindings, work, phase]
  exact .right _ (.right _ (.right _ (by omega)))

private theorem unchanged_well {M : Type} {members : M → Set View} {nodes : Slice Node} {symbol : Nat → Sym}
    {before after : KernelState M} {θ : Nat → Pat} (old : KernelWell members nodes symbol before θ)
    (reported : StepAt members nodes symbol before after) (same : after.bindings = before.bindings) :
    KernelWell members nodes symbol after θ := by
  obtain ⟨next, ready⟩ := reported.well
  have equal : next = θ := by
    apply model_unique _ old.model
    simpa only [same] using ready.model
  exact equal ▸ ready

private theorem unchanged_matches {M : Type} {members : M → Set View} {nodes : Slice Node} {symbol : Nat → Sym}
    {allowed : Finset View} {before after : KernelState M} {θ : Nat → Pat} {rank : View → Nat}
    {since later : Nat} (old : MatchProgress members nodes symbol allowed before θ rank since)
    (reported : StepAt members nodes symbol before after) (same : after.bindings = before.bindings)
    (cursor : PhaseProgress members nodes allowed after later) :
    MatchProgress members nodes symbol allowed after θ rank later := by
  refine ⟨unchanged_well old.correct reported same, ?_, ?_, ?_, cursor⟩ <;>
    simp only [same]
  · exact old.ranked
  · exact old.captured
  · exact old.all

theorem joined_match_start {M : Type} {members : M → Set View} {nodes : Slice Node} {symbol : Nat → Sym}
    {before : KernelState M} (modeled : KernelWell members nodes symbol before Term.var)
    (empty : ∀ x, slot before.bindings.val x = none) (pending : before.phase = .Pending) :
    ∃ (allowed : Finset View) (rank : View → Nat), MatchProgress members nodes symbol allowed before Term.var rank 0 := by
  have ranked := RankedEnv.empty (nodes := nodes) (symbol := symbol) (width := before.bindings.val.length) empty
  have onSlice : RankedEnv nodes symbol before.bindings.deref.val.length before.bindings.deref.val Term.var := by
    simpa only [deref_list] using ranked
  obtain ⟨allowed, rank, captured, all⟩ := all_captured_views nodes symbol before.bindings.deref onSlice
  exact ⟨allowed, rank, modeled, ranked, captured, by simpa only [deref_list] using all, by simp [PhaseProgress, pending]⟩

inductive MatchAdvance {M : Type} (members : M → Set View) (nodes : Slice Node) (symbol : Nat → Sym)
    (allowed : Finset View) (before : KernelState M) (θ : Nat → Pat) (since : Nat) :
    KernelState M → Prop where
  | solved {after : KernelState M} : after.phase = .Done .Solved →
      MatchAdvance members nodes symbol allowed before θ since after
  | rejected {after : KernelState M} : after.phase = .Done .NoSolution →
      MatchAdvance members nodes symbol allowed before θ since after
  | next {after : KernelState M} {next : Nat → Pat} {rank : View → Nat} {later : Nat} :
      MatchProgress members nodes symbol allowed after next rank later →
      MatchLess (matchMeasure nodes symbol allowed after next later)
        (matchMeasure nodes symbol allowed before θ since) →
      MatchAdvance members nodes symbol allowed before θ since after

private theorem walked {M : Type} {members : M → Set View} {nodes : Slice Node} {symbol : Nat → Sym}
    {allowed : Finset View} {before : KernelState M} {θ : Nat → Pat} {rank : View → Nat} {since : Nat}
    (old : MatchProgress members nodes symbol allowed before θ rank since)
    {origin current next : View} (admitted : origin ∈ allowed)
    (path : RootPath nodes before.bindings.deref origin since current)
    (edge : Link nodes before.bindings.deref current next) :
    RootPath nodes before.bindings.deref origin (since + 1) next ∧ since + 1 ≤ 1 + 4 * allowed.card ∧
      viewWeight nodes symbol before.bindings.val.length θ current =
        viewWeight nodes symbol before.bindings.val.length θ next := by
  have currentAdmitted := (root_path_captured old.captured path admitted).1
  have nextAdmitted := old.captured.hop current next currentAdmitted edge
  have moved := path.next edge
  have credits := root_path_credit_bound old.captured moved admitted
  obtain ⟨term, _, raw, _⟩ := old.captured.ranked current currentAdmitted
  obtain ⟨nextTerm, _, nextRaw, _⟩ := old.captured.ranked next nextAdmitted
  have model : Model nodes symbol before.bindings.deref.val.length before.bindings.deref.val θ := by
    simpa only [deref_list] using old.correct.model
  have weight := view_weight_link model edge raw nextRaw
  exact ⟨moved, by omega, by simpa only [deref_list] using weight⟩

set_option maxHeartbeats 700000 in
theorem measured_match_transition {M : Type} {members : M → Set View} {nodes : Slice Node} {symbol : Nat → Sym}
    {allowed : Finset View} {before after : KernelState M} {θ : Nat → Pat} {rank : View → Nat} {since : Nat}
    (old : MatchProgress members nodes symbol allowed before θ rank since)
    (actual : MatchStepAt members nodes symbol before θ after)
    (reported : StepAt members nodes symbol before after)
    (live : ∀ status, before.phase ≠ .Done status) :
    MatchAdvance members nodes symbol allowed before θ since after := by
  have cursor := old.cursor
  cases active : before.phase with
  | Done status => exact (live status active).elim
  | Pending =>
    rw [MatchStepAt, active] at actual
    rcases actual with ⟨empty, pending, _, rfl⟩ | ⟨left, right, pending, split, rfl⟩
    · exact .solved rfl
    · have inScope := old.correct.pending (left, right) (by simp [split])
      have admitted := (old.all left).mpr inScope.1
      have next : PhaseProgress members nodes allowed { before with phase := .Left left right, pending } 0 :=
        ⟨left, admitted, .root⟩
      refine .next (unchanged_matches old reported rfl next) (measure_phase rfl ?_ (by simp [active, phaseOrder]))
      rw [active]
      exact match_pop_weight before pending left right split
  | Left left right =>
    rw [MatchStepAt, active] at actual
    rcases actual with ⟨next, edge, rfl⟩ | ⟨head, ready, rfl⟩
    · rw [PhaseProgress, active] at cursor
      obtain ⟨origin, root, path⟩ := cursor
      obtain ⟨moved, within, weight⟩ := walked old root path edge
      have nextCursor : PhaseProgress members nodes allowed { before with phase := .Left next right } (since + 1) :=
        ⟨origin, root, moved⟩
      refine .next (unchanged_matches old reported rfl nextCursor)
        (measure_walk rfl ?_ (by simp [phaseOrder, active]) within)
      simp [matchWeight, activeWeight, equationWeight, active, weight]
    · have phase := old.correct.phase
      rw [active] at phase
      have admitted := (old.all right).mpr phase.2.2.2
      have nextCursor : PhaseProgress members nodes allowed { before with phase := .Right left head right } 0 :=
        ⟨right, admitted, .root⟩
      refine .next (unchanged_matches old reported rfl nextCursor)
        (measure_phase rfl ?_ (by simp [active, phaseOrder]))
      simp [matchWeight, activeWeight, active]
  | Right left head right =>
    rw [MatchStepAt, active] at actual
    rcases actual with ⟨next, edge, rfl⟩ | ⟨rightHead, a, b, intermediate, phase, ready, rawL, rawR, comparison, rfl⟩
    · rw [PhaseProgress, active] at cursor
      obtain ⟨origin, root, path⟩ := cursor
      obtain ⟨moved, within, weight⟩ := walked old root path edge
      have nextCursor : PhaseProgress members nodes allowed { before with phase := .Right left head next } (since + 1) :=
        ⟨origin, root, moved⟩
      refine .next (unchanged_matches old reported rfl nextCursor)
        (measure_walk rfl ?_ (by simp [phaseOrder, active]) within)
      simp [matchWeight, activeWeight, equationWeight, active, weight]
    · have work := compared_work rawL rawR comparison
      have phaseAt := old.correct.phase
      rw [active] at phaseAt
      cases comparison with
      | equal same =>
        refine .next (unchanged_matches old reported rfl rfl)
          (measure_equations rfl ?_)
        simpa [matchWeight, activeWeight, active] using work
      | @assign target rhs term scratch raw _ _ _ _ single =>
        have admitted := (old.all rhs).mpr ⟨term, raw⟩
        have first : PendingScan nodes before.bindings.deref target rhs 0 scratch.val (members before.memo) := by
          rw [single, phaseAt.2.1]
          exact .start
        have nextCursor : PhaseProgress members nodes allowed
            { before with phase := .Occurs target rhs, occurs := scratch } 0 := ⟨admitted, first⟩
        refine .next (unchanged_matches old reported rfl nextCursor)
          (measure_phase rfl ?_ (by simp [active, phaseOrder]))
        simpa [matchWeight, activeWeight, active] using work
      | decompose l r a b c d placed =>
        refine .next (unchanged_matches old reported rfl rfl)
          (measure_equations rfl ?_)
        simpa [matchWeight, activeWeight, active] using work
      | conflict impossible => exact .rejected rfl
  | Occurs target rhs =>
    rw [MatchStepAt, active] at actual
    obtain ⟨term, intermediate, phase, raw, effect, receipt, rfl⟩ := actual
    rcases receipt.outcome with completed | rejected | continuing
    · subst phase
      obtain ⟨samePending, _, written, _, _, absent⟩ := effect
      have phaseAt := old.correct.phase
      rw [active] at phaseAt
      obtain ⟨other, original, inside, free, distinct, invariant⟩ := phaseAt
      let next := fun v => (θ v).bind (Term.single target.val (term.bind θ))
      have less := unbound_slots_decrease before.bindings.val target.val rhs inside free
      rw [← written] at less
      have regRank := old.ranked.insert inside free raw absent
      rw [← written, ← reported.width] at regRank
      have modeled := old.correct.model.insert inside free raw absent
      rw [← written, ← reported.width] at modeled
      obtain ⟨witness, afterWell⟩ := reported.well
      have exactWitness : witness = next := model_unique afterWell.model modeled
      rw [exactWitness] at afterWell
      have onSlice : RankedEnv nodes symbol intermediate.bindings.deref.val.length
          intermediate.bindings.deref.val next := by simpa only [deref_list] using regRank
      obtain ⟨otherAllowed, newRank, captured, all⟩ := all_captured_views nodes symbol intermediate.bindings.deref onSlice
      have width : intermediate.bindings.val.length = before.bindings.val.length := reported.width
      have originalSupport : AllViews nodes symbol intermediate.bindings.val.length allowed := by rw [width]; exact old.all
      have newSupport : AllViews nodes symbol intermediate.bindings.val.length otherAllowed := by
        simpa only [deref_list] using all
      have sameSupport : otherAllowed = allowed := by
        ext v
        exact (newSupport v).trans (originalSupport v).symm
      subst otherAllowed
      exact .next ⟨afterWell, regRank, captured, newSupport, rfl⟩ (measure_bind less)
    · exact .rejected rejected
    · subst phase
      rw [PhaseProgress, active] at cursor
      obtain ⟨notEmpty, prior⟩ := cursor
      obtain ⟨samePending, _, _, _, bindings, stillValid⟩ := effect
      have nextTrace := PendingScan.next prior receipt
      have bound := nextTrace.bound old.captured notEmpty
      have nextCursor : PhaseProgress members nodes allowed
          { intermediate with phase := .Occurs target rhs } (since + 1) := by
        simp only [PhaseProgress, bindings]
        exact ⟨notEmpty, nextTrace⟩
      refine .next (unchanged_matches old reported bindings nextCursor)
        (measure_walk bindings ?_ (by simp [active]) bound)
      simp [matchWeight, activeWeight, active, samePending, bindings]

end

end RwLogAnswers
