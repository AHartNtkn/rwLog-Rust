import RwLogVerified.ConflictTrail

/-!
# Scoped conflict explanations and a verified backjump decision

A checked slot contributes its original premise mask. Each selected
support must still be active after replay. The latest support determines
which suffix can be skipped for this exclusion at the requested grade.
-/

open Aeneas Aeneas.Std Result rwlog_core RwLog alloc.vec

set_option maxRecDepth 2048

namespace RwLogVerified.FailureConflict

open ConflictTrail (Active Coordinate Event Support activeAt StateAt LastActive TraversalAt)
open FailureSession (Pins pins)
open RwLog.Optimized.FailureReplay (Assignment Mask)
open RwLog.Optimized (levelPairs)

def coordinateId : Coordinate → Fin 2
  | .Input => 0
  | .Output => 1

abbrev pin (mask : Pins) (side : Coordinate) : Option U32 := pins mask (coordinateId side)

private theorem read_input_spec (mask : Pins) :
    Array.index_usize mask 0#usize ⦃ out => out = pin mask .Input ⦄ := by
  have hl := mask.property
  exact Array.index_usize_spec mask 0#usize (by scalar_tac)

private theorem read_output_spec (mask : Pins) :
    Array.index_usize mask 1#usize ⦃ out => out = pin mask .Output ⦄ := by
  have hl := mask.property
  exact Array.index_usize_spec mask 1#usize (by scalar_tac)

structure SupportAt (key : Option U32) (active chosen : Option Support) : Prop where
  atom : chosen.map (·.atom) = key
  retained : ∀ s, chosen = some s → active = some s

def MissingAt (key : Option U32) (active : Option Support) : Prop :=
  key ≠ none ∧ active = none

def DifferentAt (key : Option U32) (active : Option Support) : Prop :=
  ∃ wanted support, key = some wanted ∧ active = some support ∧ support.atom ≠ wanted

private def PremiseAt (key : Option U32) (active : Option Support) :
    failure_conflict.Premise → Prop
  | .Satisfied chosen => SupportAt key active chosen
  | .Missing => MissingAt key active
  | .Different => DifferentAt key active

private theorem resolve_spec (key : Option U32) (active : Option Support) :
    failure_conflict.resolve key active ⦃ PremiseAt key active ⦄ := by
  unfold failure_conflict.resolve
  cases key with
  | none => exact (WP.spec_ok _).mpr ⟨rfl, by simp⟩
  | some wanted =>
    cases active with
    | none => exact (WP.spec_ok _).mpr ⟨by simp, rfl⟩
    | some decision =>
      dsimp only
      split
      · rename_i he
        exact (WP.spec_ok _).mpr ⟨congrArg some he, fun _ h => h⟩
      · rename_i he
        exact (WP.spec_ok _).mpr ⟨wanted, decision, rfl, rfl, he⟩

def supportLevel : Option Support → Nat
  | none => 0
  | some decision => decision.level.val

private theorem level_spec (s : Option Support) :
    failure_conflict.level s ⦃ out => out.val = supportLevel s ⦄ := by
  cases s <;> simp [failure_conflict.level, supportLevel]

private theorem max_level_spec (left right : Usize) :
    (if left < right then ok right else ok left) ⦃ latest =>
      latest.val = max left.val right.val ⦄ := by
  split
  · rename_i h
    exact (WP.spec_ok _).mpr (Nat.max_eq_right (by scalar_tac)).symm
  · rename_i h
    exact (WP.spec_ok _).mpr (Nat.max_eq_left (by scalar_tac)).symm

private theorem jump_level_spec (input output : Option Support) :
    failure_conflict.jump_level input output ⦃ latest target =>
      latest.val = max (supportLevel input) (supportLevel output) ∧
      target.val = latest.val - 1 ⦄ := by
  unfold failure_conflict.jump_level
  step with level_spec input as ⟨left, hl⟩
  step with level_spec output as ⟨right, hr⟩
  step with max_level_spec left right as ⟨latest, hx⟩
  have hm : latest.val = max (supportLevel input) (supportLevel output) := by rw [hx, hl, hr]
  split
  · rename_i hzero
    exact (WP.spec_ok _).mpr ⟨hm, by scalar_tac⟩
  · step with Usize.sub_spec (x := latest) (y := 1#usize) (by scalar_tac) as ⟨target, ht, _⟩
    exact ⟨hm, by scalar_tac⟩

def cited (report : failure_conflict.Explanation) : Coordinate → Option Support
  | .Input => report.input
  | .Output => report.output

structure Explained (entry : failure_session.Evidence) (active : Active) (slot grade : Usize)
    (out : failure_conflict.Explanation) : Prop where
  slot_eq : out.slot = slot
  grade_eq : out.grade = grade
  mask_eq : out.premises = entry.mask
  supports : ∀ side, SupportAt (pin entry.mask side) (activeAt active side) (cited out side)
  latest : out.latest.val = max (supportLevel out.input) (supportLevel out.output)
  target : out.target.val = out.latest.val - 1

def ExplainAt (entry : failure_session.Evidence) (active : Active) (slot grade : Usize) :
    failure_conflict.Outcome → Prop
  | .Conflict report => Explained entry active slot grade report
  | .Refused (.MissingPremise side) => MissingAt (pin entry.mask side) (activeAt active side)
  | .Refused (.DifferentPremise side) => DifferentAt (pin entry.mask side) (activeAt active side)
  | _ => False

private theorem explain_spec (entry : failure_session.Evidence) (active : Active) (slot grade : Usize) :
    failure_conflict.explain entry active slot grade ⦃ ExplainAt entry active slot grade ⦄ := by
  unfold failure_conflict.explain
  step with read_input_spec entry.mask as ⟨input, hi⟩
  step with read_output_spec entry.mask as ⟨output, ho⟩
  step with resolve_spec input active.input as ⟨first, hfirst⟩
  cases first with
  | Missing =>
    refine (WP.spec_ok _).mpr ?_
    change MissingAt (pin entry.mask .Input) active.input
    simpa only [PremiseAt, hi] using hfirst
  | Different =>
    refine (WP.spec_ok _).mpr ?_
    change DifferentAt (pin entry.mask .Input) active.input
    simpa only [PremiseAt, hi] using hfirst
  | Satisfied inputSupport =>
    step with resolve_spec output active.output as ⟨second, hsecond⟩
    cases second with
    | Missing =>
      refine (WP.spec_ok _).mpr ?_
      change MissingAt (pin entry.mask .Output) active.output
      simpa only [PremiseAt, ho] using hsecond
    | Different =>
      refine (WP.spec_ok _).mpr ?_
      change DifferentAt (pin entry.mask .Output) active.output
      simpa only [PremiseAt, ho] using hsecond
    | Satisfied outputSupport =>
      step with jump_level_spec inputSupport outputSupport as ⟨latest, target, hlatest, htarget⟩
      refine ⟨rfl, rfl, rfl, ?_, hlatest, htarget⟩
      intro side
      cases side
      · simpa only [PremiseAt, hi, activeAt, cited] using hfirst
      · simpa only [PremiseAt, ho, activeAt, cited] using hsecond

private theorem clause_at_spec (source : source_failures.SourceFailures) (slot : Usize) :
    source.clause_at slot ⦃ out => out = source.lemmas.lemmas.val[slot.val]? ⦄ := by
  unfold source_failures.SourceFailures.clause_at failure_store.FailureStore.clause_at
  dsimp only
  split
  · rename_i hlt
    have hi : slot.val < source.lemmas.lemmas.val.length := by scalar_tac
    step with Vec.index_usize_spec source.lemmas.lemmas slot hi as ⟨entry, he⟩
    simp [he, List.getElem?_eq_getElem hi]
  · rename_i hge
    have hi : source.lemmas.lemmas.val.length ≤ slot.val := by scalar_tac
    simp [WP.spec_ok, List.getElem?_eq_none hi]

def EarlyAt (source : source_failures.SourceFailures) (slot grade fuel : Usize)
    (out : failure_conflict.Report) : Prop :=
  out.examined.val = 0 ∧
    match out.outcome with
    | .Refused .WorkLimit => fuel.val = 0 ∧ out.charged.val = 0
    | .Refused .UnknownLemma => source.lemmas.lemmas.val[slot.val]? = none ∧ out.charged.val = 1
    | .Refused .GradeBeyondLemma => out.charged.val = 1 ∧
        ∃ entry, source.lemmas.lemmas.val[slot.val]? = some entry ∧ entry.grade.val < grade.val
    | _ => False

def ReplayOutcome (entry : failure_session.Evidence) (traversal : failure_conflict.Traversal)
    (slot grade : Usize) (outcome : failure_conflict.Outcome) : Prop :=
  match traversal.replay with
  | .Complete active => ExplainAt entry active slot grade outcome
  | .Invalid label => outcome = .Refused (.InvalidTrail traversal.examined label)
  | .WorkLimit => outcome = .Refused .WorkLimit

structure AnalyzeAt (source : source_failures.SourceFailures) (slot grade : Usize) (trail : Slice Event)
    (fuel : Usize) (out : failure_conflict.Report) : Prop where
  budget : out.charged.val ≤ fuel.val
  route : EarlyAt source slot grade fuel out ∨
    ∃ entry allowance traversal,
      source.lemmas.lemmas.val[slot.val]? = some entry ∧ grade.val ≤ entry.grade.val ∧
      allowance.val = fuel.val - 1 ∧ TraversalAt trail allowance traversal ∧ out.examined = traversal.examined ∧
      out.charged.val = 1 + out.examined.val ∧ ReplayOutcome entry traversal slot grade out.outcome

private theorem replay_outcome_spec (entry : failure_session.Evidence) (traversal : failure_conflict.Traversal)
    (slot grade : Usize) :
    (match traversal.replay with
    | .Complete active => failure_conflict.explain entry active slot grade
    | .Invalid label => ok (failure_conflict.Outcome.Refused (.InvalidTrail traversal.examined label))
    | .WorkLimit => ok (failure_conflict.Outcome.Refused .WorkLimit))
    ⦃ ReplayOutcome entry traversal slot grade ⦄ := by
  cases hr : traversal.replay with
  | Complete active =>
    refine WP.spec_mono (explain_spec entry active slot grade) ?_
    intro out h
    simpa only [ReplayOutcome, hr] using h
  | Invalid label => exact (WP.spec_ok _).mpr (by simp [ReplayOutcome, hr])
  | WorkLimit => exact (WP.spec_ok _).mpr (by simp [ReplayOutcome, hr])

/-- The extracted checker uses one admitted slot and a paid finite
traversal. A refusal identifies the relevant missing check without
asserting a conflict. -/
theorem analyze_spec (source : source_failures.SourceFailures) (slot grade : Usize) (trail : Slice Event)
    (fuel : Usize) :
    failure_conflict.analyze source slot grade trail fuel ⦃ AnalyzeAt source slot grade trail fuel ⦄ := by
  unfold failure_conflict.analyze
  split
  · rename_i hzero
    rw [failure_conflict.immediate, WP.spec_ok]
    exact ⟨Nat.zero_le _, Or.inl ⟨rfl, congrArg (fun (n : Usize) => n.val) hzero, rfl⟩⟩
  · rename_i hn
    have hp : 0 < fuel.val := by scalar_tac
    step with clause_at_spec source slot as ⟨found, hfound⟩
    cases found with
    | none =>
      dsimp only
      rw [failure_conflict.immediate, WP.spec_ok]
      exact ⟨hp, Or.inl ⟨rfl, hfound.symm, rfl⟩⟩
    | some entry =>
      dsimp only
      split
      · rename_i hgrade
        rw [failure_conflict.immediate, WP.spec_ok]
        exact ⟨hp, Or.inl ⟨rfl, rfl, entry, hfound.symm, hgrade⟩⟩
      · rename_i hgrade
        have hg : grade.val ≤ entry.grade.val := by scalar_tac
        step with Usize.sub_spec (x := fuel) (y := 1#usize) (by scalar_tac) as ⟨allowance, ha, _⟩
        step with ConflictTrail.replay_spec trail allowance as ⟨traversal, ht⟩
        step with replay_outcome_spec entry traversal slot grade as ⟨outcome, hout⟩
        have hused := ht.paid
        step with Usize.add_spec (x := 1#usize) (y := traversal.examined) (by scalar_tac) as ⟨paid, hpaid⟩
        exact ⟨by scalar_tac, Or.inr ⟨entry, allowance, traversal, hfound.symm, hg,
          by scalar_tac, ht, rfl, by scalar_tac, hout⟩⟩

def CompletionFits (trail : List Event) (count : Nat) (values : Assignment 2 U32) : Prop :=
  ∀ side support, LastActive trail count side support → values (coordinateId side) = support.atom

variable {nm : Option Nat → Sym} {names : Nat → Name}

/-- Every completion of the learned premises is absent at the proved
grade. Each selected support remains active in every prefix from the
reported decision level through the current end of the trail. -/
structure ConflictAt (nm : Option Nat → Sym) (P : Program) (q : Rel) (trail : List Event)
    (out : failure_conflict.Explanation) : Prop where
  covered : SourceFailures.Excludes nm P q out.premises out.grade
  latest_le : out.latest.val ≤ trail.length
  target : out.target.val = out.latest.val - 1
  exact_latest : ∀ count, out.latest.val ≤ count ↔
    ∀ side support, cited out side = some support → support.level.val ≤ count
  retained : ∀ count, out.latest.val ≤ count → count ≤ trail.length →
    ∀ side support, cited out side = some support → LastActive trail count side support
  prefix_covered : ∀ count, out.latest.val ≤ count → count ≤ trail.length →
    ∀ values, CompletionFits trail count values →
      FailureReplaySource.observe (FailureCapture.atomName nm) values ∉ levelPairs P out.grade.val q

private theorem supports_of_explained {entry : failure_session.Evidence} {active : Active} {slot grade : Usize}
    {out : failure_conflict.Explanation} (h : Explained entry active slot grade out) (side : Coordinate) :
    (cited out side).map (·.atom) = pin out.premises side := by
  rw [h.mask_eq]
  exact (h.supports side).atom

private theorem latest_exact {out : failure_conflict.Explanation} (h :
    out.latest.val = max (supportLevel out.input) (supportLevel out.output)) (count : Nat) :
    out.latest.val ≤ count ↔ ∀ side support, cited out side = some support → support.level.val ≤ count := by
  rw [h, max_le_iff]
  constructor
  · rintro ⟨hi, ho⟩ side support he
    cases side
    · simp only [cited] at he
      simpa [supportLevel, he] using hi
    · simp only [cited] at he
      simpa [supportLevel, he] using ho
  · intro hs
    constructor
    · cases hi : out.input with
      | none => exact Nat.zero_le _
      | some s => exact hs .Input s hi
    · cases ho : out.output with
      | none => exact Nat.zero_le _
      | some s => exact hs .Output s ho

private theorem accepts_from_supports {entry : failure_session.Evidence} {active : Active} {slot grade : Usize}
    {out : failure_conflict.Explanation} (h : Explained entry active slot grade out) {values : Assignment 2 U32}
    (hm : ∀ side support, cited out side = some support → values (coordinateId side) = support.atom) :
    Mask.Accepts (pins out.premises) values := by
  have hside : ∀ side atom, pin out.premises side = some atom → values (coordinateId side) = atom := by
    intro side atom ha
    have hraw := supports_of_explained h side
    cases hs : cited out side with
    | none =>
      rw [hs, Option.map_none, ha] at hraw
      contradiction
    | some support =>
      rw [hs, Option.map_some, ha] at hraw
      exact (hm side support hs).trans (Option.some.inj hraw)
  intro i
  fin_cases i
  · exact hside .Input
  · exact hside .Output

private theorem explain_sound (hnm : Function.Injective nm) {P : Program} {q : Rel}
    {source : source_failures.SourceFailures} (hs : SourceFailures.At nm names P q source)
    {slot grade : Usize} {entry : failure_session.Evidence} (he : source.lemmas.lemmas.val[slot.val]? = some entry)
    (hg : grade.val ≤ entry.grade.val) {trail : List Event} {active : Active}
    (htrail : StateAt trail trail.length active)
    {out : failure_conflict.Explanation} (h : Explained entry active slot grade out) :
    ConflictAt nm P q trail out := by
  have hex : SourceFailures.Excludes nm P q out.premises out.grade := by
    rw [h.mask_eq, h.grade_eq]
    exact SourceFailures.selected_clause_excludes hnm hs slot grade he hg
  have hlive : ∀ side support, cited out side = some support → LastActive trail trail.length side support :=
    fun side support heq => (htrail side support).mp ((h.supports side).retained support heq)
  have hlatest := latest_exact h.latest
  have hwithin : out.latest.val ≤ trail.length := (hlatest _).mpr fun side support hc => (hlive side support hc).within
  have hkeep : ∀ count, out.latest.val ≤ count → count ≤ trail.length →
      ∀ side support, cited out side = some support → LastActive trail count side support :=
    fun count hlo hup side support hc => (hlive side support hc).trim ((hlatest _).mp hlo side support hc) hup
  refine ⟨hex, hwithin, h.target, hlatest, hkeep, ?_⟩
  intro count hlo hup values hf hp
  have ha := accepts_from_supports h (fun side support hc => hf side support (hkeep count hlo hup side support hc))
  have hboth : FailureReplaySource.observe (FailureCapture.atomName nm) values ∈
      levelPairs P out.grade.val q ∩ {pair | ∃ v, Mask.Accepts (pins out.premises) v ∧
        FailureReplaySource.observe (FailureCapture.atomName nm) v = pair} := ⟨hp, values, ha, rfl⟩
  unfold SourceFailures.Excludes at hex
  rw [hex] at hboth
  exact hboth

/-- A conflict report from an owned source scope certifies the refused
branch and the last relevant decision, including evidence across every
skipped level. The earlier target is a continuation position. -/
theorem analyze_source_spec (hnm : Function.Injective nm) (P : Program) (q : Rel)
    (source : source_failures.SourceFailures) (hs : SourceFailures.At nm names P q source)
    (slot grade : Usize) (trail : Slice Event) (fuel : Usize) :
    failure_conflict.analyze source slot grade trail fuel ⦃ out =>
      AnalyzeAt source slot grade trail fuel out ∧
        ∀ explanation, out.outcome = .Conflict explanation → ConflictAt nm P q trail.val explanation ⦄ := by
  refine WP.spec_mono (analyze_spec source slot grade trail fuel) ?_
  intro out h
  refine ⟨h, fun explanation he => ?_⟩
  rcases h.route with early | ⟨entry, _, traversal, hentry, hgrade, _, htrail, _, _, hresult⟩
  · have hr := early.2
    rw [he] at hr
    exact hr.elim
  · cases hr : traversal.replay with
    | Invalid label | WorkLimit =>
      rw [ReplayOutcome, hr, he] at hresult
      contradiction
    | Complete active =>
      have hactive := htrail.route
      rw [hr] at hactive
      rw [ReplayOutcome, hr, he] at hresult
      exact explain_sound hnm hs hentry hgrade (hactive.1 ▸ hactive.2) hresult

end RwLogVerified.FailureConflict
