import RwLog.Optimized.Graded

/-!
# Checked failure replay for finite positive joins

A compiled snapshot lists every rule alternative and every pair of rows
from that alternative's two finite positive relations. Each alternative
owns its join coordinates. A row binds some public parameters and gives
concrete values for all its private join coordinates. Unbound parameters
remain symbolic. Each candidate adds the grades of its positive rows and the alternative's
unfolded calls.

A replay certificate supplies one contradiction per candidate and one marker
per rule alternative. Replay checks the certificate against the existing
snapshot without constructing new candidates. Bounded re-evaluation may
search the existing candidates for a new contradiction or return a witness.
-/

namespace RwLog.Optimized.FailureReplay

abbrev Mask (arity : Nat) (Value : Type) := Fin arity → Option Value
abbrev Assignment (arity : Nat) (Value : Type) := Fin arity → Value

def Mask.Accepts {p : Nat} {V : Type} (m : Mask p V) (v : Assignment p V) : Prop :=
  ∀ i x, m i = some x → v i = x

def Mask.Implies {p : Nat} {V : Type} (strong weak : Mask p V) : Prop :=
  ∀ i x, weak i = some x → strong i = some x

def Mask.drop {p : Nat} {V : Type} (m : Mask p V) (i : Fin p) : Mask p V :=
  Function.update m i none

theorem Mask.implies_drop {p : Nat} {V : Type} (m : Mask p V) (i : Fin p) :
    Mask.Implies m (Mask.drop m i) := by
  intro j x h
  by_cases he : j = i
  · subst j
    simp [Mask.drop] at h
  · simpa [Mask.drop, Function.update_of_ne he] using h

theorem Mask.accepts_weaker {p : Nat} {V : Type} {strong weak : Mask p V} {v : Assignment p V}
    (h : Mask.Implies strong weak) (hv : Mask.Accepts strong v) : Mask.Accepts weak v :=
  fun i x hx => hv i x (h i x hx)

def Mask.checkImplies {p : Nat} {V : Type} [DecidableEq V] (strong weak : Mask p V) : Bool :=
  (List.finRange p).all fun i =>
    match weak i with
    | none => true
    | some x => decide (strong i = some x)

theorem Mask.checkImplies_correct {p : Nat} {V : Type} [DecidableEq V] (strong weak : Mask p V) :
    Mask.checkImplies strong weak = true ↔ Mask.Implies strong weak := by
  simp only [Mask.checkImplies, List.all_eq_true, List.mem_finRange, true_implies, Mask.Implies]
  constructor
  · intro h i x hx
    simpa only [hx, decide_eq_true_eq] using h i
  · intro h i
    cases hw : weak i with
    | none => rfl
    | some x => exact decide_eq_true (h i x hw)

structure Fact (parameters locals : Nat) (Value : Type) where
  bindings : Mask parameters Value
  joinValues : Assignment locals Value
  grade : Nat

structure Alternative (parameters : Nat) (Value : Type) where
  locals : Nat
  unfoldedCalls : Nat
  left : List (Fact parameters locals Value)
  right : List (Fact parameters locals Value)

structure Candidate (parameters : Nat) (Value : Type) where
  locals : Nat
  unfoldedCalls : Nat
  left : Fact parameters locals Value
  right : Fact parameters locals Value

def Candidate.grade {p : Nat} {V : Type} (c : Candidate p V) : Nat :=
  c.left.grade + c.right.grade + c.unfoldedCalls

def Candidate.Holds {p : Nat} {V : Type} (c : Candidate p V) (budget : Nat)
    (values : Assignment p V) : Prop :=
  c.grade ≤ budget ∧ (∀ i, c.left.joinValues i = c.right.joinValues i) ∧
    Mask.Accepts c.left.bindings values ∧ Mask.Accepts c.right.bindings values

def Candidate.Possible {p : Nat} {V : Type} (c : Candidate p V) (budget : Nat) (m : Mask p V) : Prop :=
  ∃ values, Mask.Accepts m values ∧ c.Holds budget values

inductive Entry (parameters : Nat) (Value : Type) where
  | alternative
  | candidate (row : Candidate parameters Value)

def Entry.Holds {p : Nat} {V : Type} (e : Entry p V) (budget : Nat) (v : Assignment p V) : Prop :=
  match e with
  | .alternative => False
  | .candidate row => row.Holds budget v

def HoldsIn {p : Nat} {V : Type} (entries : List (Entry p V)) (budget : Nat)
    (values : Assignment p V) : Prop :=
  ∃ e ∈ entries, e.Holds budget values

def PossibleIn {p : Nat} {V : Type} (entries : List (Entry p V)) (budget : Nat) (m : Mask p V) : Prop :=
  ∃ values, Mask.Accepts m values ∧ HoldsIn entries budget values

structure Snapshot (parameters : Nat) (Value : Type) where
  snapshotId : Nat
  entries : List (Entry parameters Value)

def Alternative.entries {p : Nat} {V : Type} (alt : Alternative p V) : List (Entry p V) :=
  .alternative :: alt.left.flatMap (fun l =>
    alt.right.map (fun r => .candidate ⟨alt.locals, alt.unfoldedCalls, l, r⟩))

/-- Freeze the Cartesian join coverage before learning starts. The marker
anchors a certificate even when an alternative has no candidates. -/
def Snapshot.compile {p : Nat} {V : Type} (snapshotId : Nat) (rules : List (Alternative p V)) :
    Snapshot p V :=
  ⟨snapshotId, rules.flatMap Alternative.entries⟩

def Alternative.Holds {p : Nat} {V : Type} (alt : Alternative p V) (budget : Nat)
    (v : Assignment p V) : Prop :=
  ∃ l ∈ alt.left, ∃ r ∈ alt.right, (Candidate.mk alt.locals alt.unfoldedCalls l r).Holds budget v

theorem Snapshot.compile_correct {p : Nat} {V : Type} (snapshotId : Nat)
    (rules : List (Alternative p V)) (budget : Nat) (v : Assignment p V) :
    HoldsIn (Snapshot.compile snapshotId rules).entries budget v ↔
      ∃ alt ∈ rules, alt.Holds budget v := by
  simp only [HoldsIn, Snapshot.compile, List.mem_flatMap, Alternative.entries, List.mem_cons,
    Alternative.Holds]
  constructor
  · rintro ⟨e, ⟨alt, ha, he | ⟨l, hl, hmem⟩⟩, hp⟩
    · subst e
      exact hp.elim
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hmem
      exact ⟨alt, ha, l, hl, r, hr, hp⟩
  · rintro ⟨alt, ha, l, hl, r, hr, hp⟩
    exact ⟨.candidate ⟨alt.locals, alt.unfoldedCalls, l, r⟩, ⟨alt, ha, Or.inr ⟨l, hl, List.mem_map_of_mem hr⟩⟩, hp⟩

inductive Reason (parameters : Nat) where
  | gradeLimit
  | joinMismatch (position : Nat)
  | incompatibleFacts (position : Fin parameters)
  | leftDemand (position : Fin parameters)
  | rightDemand (position : Fin parameters)
  deriving DecidableEq, Repr

inductive ProofEntry (parameters : Nat) where
  | alternative
  | reject (reason : Reason parameters)
  deriving DecidableEq, Repr

abbrev Certificate (parameters : Nat) := List (ProofEntry parameters)

private def conflicts {V : Type} [DecidableEq V] (a b : Option V) : Bool :=
  match a, b with
  | some x, some y => decide (x ≠ y)
  | _, _ => false

private theorem conflicts_sound {p : Nat} {V : Type} [DecidableEq V]
    {a b : Mask p V} (i : Fin p) {v : Assignment p V}
    (ha : Mask.Accepts a v) (hb : Mask.Accepts b v) :
    conflicts (a i) (b i) = false := by
  cases h₁ : a i with
  | none => rfl
  | some x =>
    cases h₂ : b i with
    | none => rfl
    | some y =>
      have he : x = y := (ha i x h₁).symm.trans (hb i y h₂)
      simp [conflicts, he]

def checkReason {p : Nat} {V : Type} [DecidableEq V] (m : Mask p V) (budget : Nat)
    (c : Candidate p V) : Reason p → Bool
  | .gradeLimit => decide (budget < c.grade)
  | .joinMismatch j =>
    if hj : j < c.locals then decide (c.left.joinValues ⟨j, hj⟩ ≠ c.right.joinValues ⟨j, hj⟩)
    else false
  | .incompatibleFacts i => conflicts (c.left.bindings i) (c.right.bindings i)
  | .leftDemand i => conflicts (c.left.bindings i) (m i)
  | .rightDemand i => conflicts (c.right.bindings i) (m i)

theorem checkReason_sound {p : Nat} {V : Type} [DecidableEq V] {m : Mask p V} {budget : Nat}
    {c : Candidate p V} {reason : Reason p} (h : checkReason m budget c reason = true) :
    ¬ c.Possible budget m := by
  rintro ⟨v, hm, hg, hj, hl, hr⟩
  cases reason with
  | gradeLimit =>
    change decide (budget < c.grade) = true at h
    exact Nat.not_lt_of_ge hg (of_decide_eq_true h)
  | joinMismatch j =>
    change (if hj : j < c.locals then
      decide (c.left.joinValues ⟨j, hj⟩ ≠ c.right.joinValues ⟨j, hj⟩) else false) = true at h
    split at h
    · rename_i hi
      exact (of_decide_eq_true h) (hj ⟨j, hi⟩)
    · contradiction
  | incompatibleFacts i =>
    rw [checkReason, conflicts_sound i hl hr] at h
    contradiction
  | leftDemand i =>
    rw [checkReason, conflicts_sound i hl hm] at h
    contradiction
  | rightDemand i =>
    rw [checkReason, conflicts_sound i hr hm] at h
    contradiction

def checkEntry {p : Nat} {V : Type} [DecidableEq V] (m : Mask p V) (budget : Nat) :
    Entry p V → ProofEntry p → Bool
  | .alternative, .alternative => true
  | .candidate c, .reject r => checkReason m budget c r
  | _, _ => false

private theorem checkEntry_sound {p : Nat} {V : Type} [DecidableEq V] {m : Mask p V} {budget : Nat}
    {e : Entry p V} {verified : ProofEntry p} (h : checkEntry m budget e verified = true)
    {v : Assignment p V} (hm : Mask.Accepts m v) : ¬ e.Holds budget v := by
  cases e with
  | alternative => exact id
  | candidate c =>
    cases verified with
    | alternative => contradiction
    | reject r =>
      exact fun hr => checkReason_sound h ⟨v, hm, hr⟩

private theorem possible_tail_iff {p : Nat} {V : Type} [DecidableEq V] {m : Mask p V} {budget : Nat}
    {e : Entry p V} {es : List (Entry p V)} {c : ProofEntry p}
    (h : checkEntry m budget e c = true) :
    PossibleIn (e :: es) budget m ↔ PossibleIn es budget m := by
  simp only [PossibleIn, HoldsIn, List.mem_cons]
  constructor
  · rintro ⟨v, hm, row, rfl | hr, hv⟩
    · exact (checkEntry_sound h hm hv).elim
    · exact ⟨v, hm, row, hr, hv⟩
  · rintro ⟨v, hm, row, hr, hv⟩
    exact ⟨v, hm, row, Or.inr hr, hv⟩

inductive ReplayStatus (parameters : Nat) (Value : Type) where
  | rejected
  | invalid
  | suspended (entries : List (Entry parameters Value)) (certificate : Certificate parameters)

structure ReplayResult (parameters : Nat) (Value : Type) where
  status : ReplayStatus parameters Value
  charged : Nat

/-- Replay uses one unit per compared entry or observed length mismatch.
A suspended result retains the exact unexamined suffix and may be resumed. -/
def replay {p : Nat} {V : Type} [DecidableEq V] (m : Mask p V) (budget : Nat) :
    Nat → List (Entry p V) → Certificate p → ReplayResult p V
  | _, [], [] => ⟨.rejected, 0⟩
  | 0, entries, proof => ⟨.suspended entries proof, 0⟩
  | fuel + 1, e :: es, c :: cs =>
    if checkEntry m budget e c then
      let rest := replay m budget fuel es cs
      ⟨rest.status, rest.charged + 1⟩
    else ⟨.invalid, 1⟩
  | _ + 1, _, _ => ⟨.invalid, 1⟩

theorem replay_bound {p : Nat} {V : Type} [DecidableEq V] (m : Mask p V) (budget fuel : Nat)
    (entries : List (Entry p V)) (proof : Certificate p) :
    (replay m budget fuel entries proof).charged ≤ fuel := by
  induction fuel generalizing entries proof with
  | zero => cases entries <;> cases proof <;> simp [replay]
  | succ fuel ih =>
    cases entries <;> cases proof <;> simp [replay]
    split
    · exact Nat.succ_le_succ (ih _ _)
    · exact Nat.succ_le_succ (Nat.zero_le _)

def ReplayStatus.Correct {p : Nat} {V : Type} (m : Mask p V) (budget : Nat)
    (entries : List (Entry p V)) : ReplayStatus p V → Prop
  | .rejected => ¬ PossibleIn entries budget m
  | .invalid => True
  | .suspended remaining _ => PossibleIn entries budget m ↔ PossibleIn remaining budget m

/-- A checked rejection excludes all candidate rows. A paused continuation
has exactly the witness obligation of the original snapshot. -/
theorem replay_correct {p : Nat} {V : Type} [DecidableEq V] (m : Mask p V) (budget fuel : Nat)
    (entries : List (Entry p V)) (proof : Certificate p) :
    ReplayStatus.Correct m budget entries (replay m budget fuel entries proof).status := by
  induction fuel generalizing entries proof with
  | zero => cases entries <;> cases proof <;> simp [replay, ReplayStatus.Correct, PossibleIn, HoldsIn]
  | succ fuel ih =>
    cases entries with
    | nil => cases proof <;> simp [replay, ReplayStatus.Correct, PossibleIn, HoldsIn]
    | cons e es =>
      cases proof with
      | nil => trivial
      | cons c cs =>
        unfold replay
        by_cases h : checkEntry m budget e c = true
        · rw [ite_eq_left h]
          have ho := ih es cs
          cases status : (replay m budget fuel es cs).status with
          | invalid => trivial
          | rejected =>
            have htail : ¬ PossibleIn es budget m := by simpa only [status, ReplayStatus.Correct] using ho
            exact fun hpos => htail ((possible_tail_iff h).1 hpos)
          | suspended rem cert =>
            exact (possible_tail_iff h).trans (by simpa only [status, ReplayStatus.Correct] using ho)
        · rw [ite_eq_right h]
          trivial

/-- Continue from the unexamined suffix. A prior terminal status costs
nothing to observe again. -/
def resumeReplay {p : Nat} {V : Type} [DecidableEq V] (m : Mask p V) (budget fuel : Nat) :
    ReplayStatus p V → ReplayResult p V
  | .suspended entries proof => replay m budget fuel entries proof
  | status => ⟨status, 0⟩

theorem resumeReplay_bound {p : Nat} {V : Type} [DecidableEq V] (m : Mask p V) (budget fuel : Nat)
    (status : ReplayStatus p V) : (resumeReplay m budget fuel status).charged ≤ fuel := by
  cases status with
  | rejected | invalid => exact Nat.zero_le _
  | suspended remaining proof => exact replay_bound m budget fuel _ _

theorem resumeReplay_correct {p : Nat} {V : Type} [DecidableEq V] (m : Mask p V) (budget fuel : Nat)
    {entries : List (Entry p V)} {status : ReplayStatus p V}
    (prior : status.Correct m budget entries) :
    (resumeReplay m budget fuel status).status.Correct m budget entries := by
  cases status with
  | rejected | invalid => exact prior
  | suspended remaining proof =>
    have hold : PossibleIn entries budget m ↔ PossibleIn remaining budget m := prior
    have hnext := replay_correct m budget fuel remaining proof
    unfold resumeReplay
    cases he : (replay m budget fuel remaining proof).status with
    | rejected =>
      have hnone : ¬ PossibleIn remaining budget m := by
        simpa only [he, ReplayStatus.Correct] using hnext
      exact fun h => hnone (hold.1 h)
    | invalid => trivial
    | suspended next rest =>
      exact hold.trans (by simpa only [he, ReplayStatus.Correct] using hnext)

section Reevaluate

variable {p : Nat} {V : Type}

/-- Every contradiction that can occur for this finite positive row. -/
private def Candidate.reasons (c : Candidate p V) : List (Reason p) :=
  [.gradeLimit] ++ (List.finRange c.locals).map (fun j => .joinMismatch j.val) ++
    (List.finRange p).map Reason.incompatibleFacts ++ (List.finRange p).map Reason.leftDemand ++
    (List.finRange p).map Reason.rightDemand

private theorem reason_mem (c : Candidate p V) (r : Reason p)
    (h : match r with | .joinMismatch j => j < c.locals | _ => True) :
    r ∈ c.reasons := by
  cases r with
  | gradeLimit => simp [Candidate.reasons]
  | joinMismatch j =>
    simp only [Candidate.reasons, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map.2 ⟨⟨j, h⟩, List.mem_finRange _, rfl⟩))))
  | incompatibleFacts i =>
    simp only [Candidate.reasons, List.mem_append]
    exact Or.inl (Or.inl (Or.inr (List.mem_map_of_mem (List.mem_finRange i))))
  | leftDemand i =>
    simp only [Candidate.reasons, List.mem_append]
    exact Or.inl (Or.inr (List.mem_map_of_mem (List.mem_finRange i)))
  | rightDemand i =>
    simp only [Candidate.reasons, List.mem_append]
    exact Or.inr (List.mem_map_of_mem (List.mem_finRange i))

variable [DecidableEq V]

private def chosenValue [Inhabited V] (m l r : Option V) : V :=
  m.getD (l.getD (r.getD default))

private theorem chosenValue_spec [Inhabited V] (m l r : Option V)
    (hlr : conflicts l r = false) (hlm : conflicts l m = false) (hrm : conflicts r m = false) :
    (∀ x, m = some x → chosenValue m l r = x) ∧
      (∀ x, l = some x → chosenValue m l r = x) ∧
      (∀ x, r = some x → chosenValue m l r = x) := by
  cases m <;> cases l <;> cases r <;> simp_all [conflicts, chosenValue]

private def candidateWitness [Inhabited V] (m : Mask p V) (c : Candidate p V) :
    Assignment p V :=
  fun i => chosenValue (m i) (c.left.bindings i) (c.right.bindings i)

private theorem candidateWitness_correct [Inhabited V] (m : Mask p V) (budget : Nat)
    (c : Candidate p V) (h : ∀ r ∈ c.reasons, checkReason m budget c r = false) :
    Mask.Accepts m (candidateWitness m c) ∧ c.Holds budget (candidateWitness m c) := by
  have hgrade := h .gradeLimit (reason_mem c _ trivial)
  have hj (i : Fin c.locals) :
      c.left.joinValues i = c.right.joinValues i := by
    have hj := h (.joinMismatch i.val) (reason_mem c _ i.isLt)
    simpa [checkReason, i.isLt] using hj
  have hchosen (i : Fin p) := chosenValue_spec (m i) (c.left.bindings i) (c.right.bindings i)
    (h (.incompatibleFacts i) (reason_mem c _ trivial))
    (h (.leftDemand i) (reason_mem c _ trivial))
    (h (.rightDemand i) (reason_mem c _ trivial))
  refine ⟨fun i => (hchosen i).1, ?_, hj, fun i => (hchosen i).2.1, fun i => (hchosen i).2.2⟩
  simpa [checkReason, Nat.not_lt] using hgrade

/-- The total number of elementary checks in a complete candidate probe. -/
def Entry.probeBudget : Entry p V → Nat
  | .alternative => 1
  | .candidate c => 1 + c.locals + p + p + p

omit [DecidableEq V] in
theorem all_candidate_checks_cost (c : Candidate p V) :
    c.reasons.length = (Entry.candidate c).probeBudget := by
  simp [Candidate.reasons, Entry.probeBudget]
  omega

private def inspect [Inhabited V] (m : Mask p V) (budget : Nat) (e : Entry p V) :
    ProofEntry p ⊕ Assignment p V :=
  match e with
  | .alternative => .inl .alternative
  | .candidate c =>
    match c.reasons.find? (checkReason m budget c) with
    | some reason => .inl (.reject reason)
    | none => .inr (candidateWitness m c)

private theorem inspect_correct [Inhabited V] (m : Mask p V) (budget : Nat) (e : Entry p V) :
    match inspect m budget e with
    | .inl proof => checkEntry m budget e proof = true
    | .inr v => Mask.Accepts m v ∧ e.Holds budget v := by
  cases e with
  | alternative => rfl
  | candidate c =>
    unfold inspect
    dsimp only
    cases hf : c.reasons.find? (checkReason m budget c) with
    | some r =>
      change checkReason m budget c r = true
      exact List.find?_some hf
    | none =>
      apply candidateWitness_correct
      intro r hr
      exact Bool.eq_false_of_not_eq_true (List.find?_eq_none.1 hf r hr)

def Covers (m : Mask p V) (budget : Nat) (entries : List (Entry p V))
    (proof : Certificate p) : Prop :=
  List.Forall₂ (fun row tok => checkEntry m budget row tok = true) entries proof

theorem Covers.sound {m : Mask p V} {budget : Nat} {entries : List (Entry p V)}
    {proof : Certificate p} (h : Covers m budget entries proof) : ¬ PossibleIn entries budget m := by
  induction h with
  | nil => simp [PossibleIn, HoldsIn]
  | cons hc _ ih => exact fun hpos => ih ((possible_tail_iff hc).1 hpos)

theorem Covers.replay_rejected {m : Mask p V} {budget fuel : Nat} {entries : List (Entry p V)}
    {proof : Certificate p} (h : Covers m budget entries proof) (hfuel : entries.length ≤ fuel) :
    (replay m budget fuel entries proof).status = .rejected := by
  induction h generalizing fuel with
  | nil => simp [replay]
  | cons hc _ ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ fuel =>
      have hrest := ih (Nat.le_of_succ_le_succ hfuel)
      simp [replay, hc, hrest]

theorem Covers.replay_charged {m : Mask p V} {budget fuel : Nat} {entries : List (Entry p V)}
    {proof : Certificate p} (h : Covers m budget entries proof) (hfuel : entries.length ≤ fuel) :
    (replay m budget fuel entries proof).charged = entries.length := by
  induction h generalizing fuel with
  | nil => simp [replay]
  | cons hc _ ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ fuel =>
      have hr := ih (Nat.le_of_succ_le_succ hfuel)
      simp [replay, hc, hr]

inductive EvalStatus (parameters : Nat) (Value : Type) where
  | rejected (proof : Certificate parameters)
  | witness (values : Assignment parameters Value)
  | suspended (checked : Certificate parameters) (remaining : List (Entry parameters Value))

structure EvalResult (parameters : Nat) (Value : Type) where
  status : EvalStatus parameters Value
  charged : Nat

private def EvalStatus.prepend (proof : ProofEntry p) : EvalStatus p V → EvalStatus p V
  | .rejected proofs => .rejected (proof :: proofs)
  | .witness v => .witness v
  | .suspended checked remaining => .suspended (proof :: checked) remaining

/-- Re-evaluation spends enough credit to check every reason of the next
row. On suspension the checked prefix and unexamined suffix are retained. -/
def reevaluate [Inhabited V] (m : Mask p V) (budget : Nat) (fuel : Nat) :
    List (Entry p V) → EvalResult p V
  | [] => ⟨.rejected [], 0⟩
  | e :: es =>
    if e.probeBudget ≤ fuel then
      match inspect m budget e with
      | .inl proof =>
        let rest := reevaluate m budget (fuel - e.probeBudget) es
        ⟨rest.status.prepend proof, e.probeBudget + rest.charged⟩
      | .inr v => ⟨.witness v, e.probeBudget⟩
    else ⟨.suspended [] (e :: es), 0⟩

theorem reevaluate_bound [Inhabited V] (m : Mask p V) (budget fuel : Nat) (entries : List (Entry p V)) :
    (reevaluate m budget fuel entries).charged ≤ fuel := by
  induction entries generalizing fuel with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    unfold reevaluate
    by_cases h : e.probeBudget ≤ fuel
    · rw [ite_eq_left h]
      cases inspect m budget e with
      | inl proof =>
        have ht := ih (fuel - e.probeBudget)
        change e.probeBudget + (reevaluate m budget (fuel - e.probeBudget) es).charged ≤ fuel
        omega
      | inr v => exact h
    · rw [ite_eq_right h]
      exact Nat.zero_le _

def EvalStatus.Correct (m : Mask p V) (budget : Nat) (entries : List (Entry p V)) :
    EvalStatus p V → Prop
  | .rejected proof => Covers m budget entries proof
  | .witness v => Mask.Accepts m v ∧ HoldsIn entries budget v
  | .suspended checked remaining => ∃ done, entries = done ++ remaining ∧ Covers m budget done checked

private theorem EvalStatus.prepend_correct {m : Mask p V} {budget : Nat} {e : Entry p V}
    {entries : List (Entry p V)} {t : EvalStatus p V} {proof : ProofEntry p}
    (hc : checkEntry m budget e proof = true) (h : EvalStatus.Correct m budget entries t) :
    EvalStatus.Correct m budget (e :: entries) (t.prepend proof) := by
  cases t with
  | rejected ps => exact List.Forall₂.cons hc h
  | witness v =>
    obtain ⟨hm, row, hr, hv⟩ := h
    exact ⟨hm, row, List.mem_cons_of_mem _ hr, hv⟩
  | suspended ps remaining =>
    obtain ⟨done, he, hp⟩ := h
    exact ⟨e :: done, congrArg (List.cons e) he, List.Forall₂.cons hc hp⟩

/-- Re-evaluation returns a replayable certificate, an actual row witness,
or a continuation whose checked prefix already has valid reasons. -/
theorem reevaluate_correct [Inhabited V] (m : Mask p V) (budget fuel : Nat)
    (entries : List (Entry p V)) :
    EvalStatus.Correct m budget entries (reevaluate m budget fuel entries).status := by
  induction entries generalizing fuel with
  | nil => exact List.Forall₂.nil
  | cons e es ih =>
    unfold reevaluate
    by_cases h : e.probeBudget ≤ fuel
    · rw [ite_eq_left h]
      have hc := inspect_correct m budget e
      cases result : inspect m budget e with
      | inl proof =>
        have hp : checkEntry m budget e proof = true := by simpa only [result] using hc
        exact EvalStatus.prepend_correct hp (ih (fuel - e.probeBudget))
      | inr v =>
        have hp : Mask.Accepts m v ∧ e.Holds budget v := by simpa only [result] using hc
        exact ⟨hp.1, e, List.mem_cons_self .., hp.2⟩
    · rw [ite_eq_right h]
      exact ⟨[], rfl, List.Forall₂.nil⟩

private theorem Covers.append {m : Mask p V} {budget : Nat} {first last : List (Entry p V)}
    {a b : Certificate p} (ha : Covers m budget first a) (hb : Covers m budget last b) :
    Covers m budget (first ++ last) (a ++ b) := by
  induction ha with
  | nil => exact hb
  | cons h _ ih => exact List.Forall₂.cons h ih

private def EvalStatus.prependCertificate (checked : Certificate p) : EvalStatus p V → EvalStatus p V
  | .rejected proof => .rejected (checked ++ proof)
  | .witness v => .witness v
  | .suspended next remaining => .suspended (checked ++ next) remaining

private theorem EvalStatus.prependCertificate_correct {m : Mask p V} {budget : Nat}
    {earlier later : List (Entry p V)} {checked : Certificate p} {status : EvalStatus p V}
    (he : Covers m budget earlier checked) (hl : status.Correct m budget later) :
    (status.prependCertificate checked).Correct m budget (earlier ++ later) := by
  cases status with
  | rejected proof => exact he.append hl
  | witness v =>
    obtain ⟨hv, e, hem, hr⟩ := hl
    exact ⟨hv, e, List.mem_append_right _ hem, hr⟩
  | suspended next remaining =>
    obtain ⟨done, h, hs⟩ := hl
    refine ⟨earlier ++ done, ?_, he.append hs⟩
    rw [List.append_assoc, ← h]

/-- Continue a bounded re-evaluation, retaining the already checked reasons
as a prefix of any future certificate. -/
def resumeEvaluation [Inhabited V] (m : Mask p V) (budget fuel : Nat) :
    EvalStatus p V → EvalResult p V
  | .suspended checked remaining =>
    let rest := reevaluate m budget fuel remaining
    ⟨rest.status.prependCertificate checked, rest.charged⟩
  | terminal => ⟨terminal, 0⟩

theorem resumeEvaluation_bound [Inhabited V] (m : Mask p V) (budget fuel : Nat) (st : EvalStatus p V) :
    (resumeEvaluation m budget fuel st).charged ≤ fuel := by
  cases st with
  | rejected | witness => exact Nat.zero_le _
  | suspended checked rest => exact reevaluate_bound m budget fuel rest

theorem resumeEvaluation_correct [Inhabited V] (m : Mask p V) (budget fuel : Nat)
    {entries : List (Entry p V)} {st : EvalStatus p V} (h : st.Correct m budget entries) :
    (resumeEvaluation m budget fuel st).status.Correct m budget entries := by
  cases st with
  | rejected | witness => exact h
  | suspended checked remaining =>
    obtain ⟨earlier, he, hcov⟩ := h
    subst entries
    exact EvalStatus.prependCertificate_correct hcov (reevaluate_correct m budget fuel remaining)

end Reevaluate

section Learning

variable {p : Nat} {V : Type} [DecidableEq V]

theorem replay_covers (m : Mask p V) (budget fuel : Nat) (entries : List (Entry p V))
    (proof : Certificate p) (h : (replay m budget fuel entries proof).status = .rejected) :
    Covers m budget entries proof := by
  induction fuel generalizing entries proof with
  | zero =>
    cases entries <;> cases proof <;> simp [replay] at h
    exact List.Forall₂.nil
  | succ fuel ih =>
    cases entries with
    | nil =>
      cases proof <;> simp [replay] at h
      exact List.Forall₂.nil
    | cons e es =>
      cases proof with
      | nil => simp [replay] at h
      | cons c cs =>
        by_cases hc : checkEntry m budget e c = true
        · have htail : (replay m budget fuel es cs).status = .rejected := by
            simpa [replay, hc] using h
          exact List.Forall₂.cons hc (ih es cs htail)
        · simp [replay, hc] at h

/-- A learned exclusion is scoped to one immutable compiled snapshot and one
source grade. Its certificate records coverage of every entry of that snapshot. -/
structure Exclusion (snapshot : Snapshot p V) where
  mask : Mask p V
  grade : Nat
  certificate : Certificate p
  checked : Covers mask grade snapshot.entries certificate

/-- Check an untrusted certificate before installing any negative fact. -/
def learn (snapshot : Snapshot p V) (m : Mask p V) (budget fuel : Nat)
    (proof : Certificate p) : Option (Exclusion snapshot) × Nat :=
  let report := replay m budget fuel snapshot.entries proof
  match h : report.status with
  | .rejected => (some ⟨m, budget, proof, replay_covers m budget fuel _ _ h⟩, report.charged)
  | .invalid | .suspended .. => (none, report.charged)

theorem learn_bound (snapshot : Snapshot p V) (m : Mask p V) (budget fuel : Nat)
    (proof : Certificate p) : (learn snapshot m budget fuel proof).2 ≤ fuel := by
  unfold learn
  dsimp only
  split <;> exact replay_bound m budget fuel _ _

def checkReuse {snapshot : Snapshot p V} (exclusion : Exclusion snapshot) (m : Mask p V)
    (requested : Nat) : Bool :=
  decide (requested ≤ exclusion.grade) && Mask.checkImplies m exclusion.mask

theorem checkReuse_exact {snapshot : Snapshot p V} (exclusion : Exclusion snapshot)
    (m : Mask p V) (requested : Nat) :
    checkReuse exclusion m requested = true ↔
      requested ≤ exclusion.grade ∧ Mask.Implies m exclusion.mask := by
  simp only [checkReuse, Bool.and_eq_true_iff, decide_eq_true_eq, Mask.checkImplies_correct]

omit [DecidableEq V] in
theorem HoldsIn.raiseGrade {entries : List (Entry p V)} {m n : Nat} {v : Assignment p V}
    (hle : m ≤ n) (h : HoldsIn entries m v) : HoldsIn entries n v := by
  obtain ⟨e, he, hw⟩ := h
  refine ⟨e, he, ?_⟩
  cases e with
  | alternative => exact hw
  | candidate c => exact ⟨hw.1.trans hle, hw.2⟩

theorem checkReuse_sound {snapshot : Snapshot p V} {exclusion : Exclusion snapshot}
    {m : Mask p V} {requested : Nat} (h : checkReuse exclusion m requested = true) :
    ¬ PossibleIn snapshot.entries requested m := by
  obtain ⟨hg, hm⟩ := (checkReuse_exact exclusion m requested).1 h
  intro hw
  obtain ⟨v, hv, hp⟩ := hw
  exact exclusion.checked.sound ⟨v, Mask.accepts_weaker hm hv, hp.raiseGrade hg⟩

theorem checkReuse_rejects_larger {snapshot : Snapshot p V} (exclusion : Exclusion snapshot)
    (m : Mask p V) {requested : Nat} (h : exclusion.grade < requested) :
    checkReuse exclusion m requested = false := by
  simp [checkReuse, Nat.not_le_of_gt h]

/-- The compiled finite plan is related to this source query by a checked
bounded meaning theorem on its public scoped interface. -/
structure SourceBridge (snapshot : Snapshot p V) (P : Program) (q : Rel)
    (observe : Assignment p V → GTerm × GTerm) : Prop where
  exactAt : ∀ budget values, HoldsIn snapshot.entries budget values ↔
    observe values ∈ levelPairs P budget q

/-- Reusing a learned result excludes a source answer only within its
certified grade and for a demand implying the certified mask. -/
theorem checkReuse_source {snapshot : Snapshot p V} {P : Program} {q : Rel}
    {observe : Assignment p V → GTerm × GTerm} (bridge : SourceBridge snapshot P q observe)
    {exclusion : Exclusion snapshot} {m : Mask p V} {requested : Nat}
    (h : checkReuse exclusion m requested = true) :
    ∀ v, Mask.Accepts m v → observe v ∉ levelPairs P requested q := by
  intro v hv hm
  exact checkReuse_sound h ⟨v, hv, (bridge.exactAt _ _).2 hm⟩

theorem checkReuse_source_empty {snapshot : Snapshot p V} {P : Program} {q : Rel}
    {observe : Assignment p V → GTerm × GTerm} (bridge : SourceBridge snapshot P q observe)
    {exclusion : Exclusion snapshot} {m : Mask p V} {requested : Nat}
    (h : checkReuse exclusion m requested = true) :
    levelPairs P requested q ∩ {pair | ∃ v, Mask.Accepts m v ∧ observe v = pair} = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro pair ⟨hpair, v, hv, rfl⟩
  exact checkReuse_source bridge h v hv hpair

inductive AttemptStatus (parameters : Nat) (Value : Type) where
  | reused
  | relearned
  | witness (values : Assignment parameters Value)
  | replayPaused (entries : List (Entry parameters Value)) (proof : Certificate parameters)
  | evaluationPaused (checked : Certificate parameters) (entries : List (Entry parameters Value))

structure AttemptResult (snapshot : Snapshot p V) where
  exclusion : Exclusion snapshot
  status : AttemptStatus p V
  charged : Nat

/-- Try removing one premise. If the old certificate cannot be transported,
bounded re-evaluation attempts a fresh checked certificate. A witness or
suspension retains the previous learned mask. -/
def tryDrop [Inhabited V] {snapshot : Snapshot p V} (exclusion : Exclusion snapshot)
    (position : Fin p) (fuel : Nat) : AttemptResult snapshot :=
  let weaker := exclusion.mask.drop position
  let verification := replay weaker exclusion.grade fuel snapshot.entries exclusion.certificate
  match h : verification.status with
  | .rejected =>
    ⟨⟨weaker, exclusion.grade, exclusion.certificate, replay_covers _ _ _ _ _ h⟩, .reused,
      verification.charged⟩
  | .suspended remaining cert => ⟨exclusion, .replayPaused remaining cert, verification.charged⟩
  | .invalid =>
    let next := reevaluate weaker exclusion.grade (fuel - verification.charged) snapshot.entries
    let charge := verification.charged + next.charged
    match hnext : next.status with
    | .rejected cert =>
      have hcorrect := reevaluate_correct weaker exclusion.grade (fuel - verification.charged) snapshot.entries
      have hchecked : Covers weaker exclusion.grade snapshot.entries cert := by
        change EvalStatus.Correct weaker exclusion.grade snapshot.entries next.status at hcorrect
        rw [hnext] at hcorrect
        exact hcorrect
      ⟨⟨weaker, exclusion.grade, cert, hchecked⟩, .relearned, charge⟩
    | .witness v => ⟨exclusion, .witness v, charge⟩
    | .suspended checked remaining => ⟨exclusion, .evaluationPaused checked remaining, charge⟩

theorem tryDrop_bound [Inhabited V] {snapshot : Snapshot p V} (exclusion : Exclusion snapshot)
    (position : Fin p) (fuel : Nat) : (tryDrop exclusion position fuel).charged ≤ fuel := by
  unfold tryDrop
  dsimp only
  have hr := replay_bound (exclusion.mask.drop position) exclusion.grade fuel snapshot.entries exclusion.certificate
  split
  next => exact hr
  next => exact hr
  next =>
    have he := reevaluate_bound (exclusion.mask.drop position) exclusion.grade
      (fuel - (replay (exclusion.mask.drop position) exclusion.grade fuel snapshot.entries exclusion.certificate).charged)
      snapshot.entries
    split <;> change _ + _ ≤ fuel <;> omega

theorem tryDrop_weaker [Inhabited V] {snapshot : Snapshot p V} (exclusion : Exclusion snapshot)
    (position : Fin p) (fuel : Nat) :
    Mask.Implies exclusion.mask (tryDrop exclusion position fuel).exclusion.mask ∧
      (tryDrop exclusion position fuel).exclusion.grade = exclusion.grade := by
  unfold tryDrop
  dsimp only
  split
  next => exact ⟨Mask.implies_drop _ _, rfl⟩
  next => exact ⟨fun _ _ h => h, rfl⟩
  next => split
          next => exact ⟨Mask.implies_drop _ _, rfl⟩
          next => exact ⟨fun _ _ h => h, rfl⟩
          next => exact ⟨fun _ _ h => h, rfl⟩

structure MinimizeResult (snapshot : Snapshot p V) where
  exclusion : Exclusion snapshot
  charged : Nat

/-- Test a finite list of candidate premise removals, charging the proposal
as well as all successful or unsuccessful checking of it. -/
def minimize [Inhabited V] {snapshot : Snapshot p V} :
    List (Fin p) → Nat → Exclusion snapshot → MinimizeResult snapshot
  | [], _, initial => ⟨initial, 0⟩
  | _, 0, initial => ⟨initial, 0⟩
  | i :: rest, fuel + 1, initial =>
    let tested := tryDrop initial i fuel
    let later := minimize rest (fuel - tested.charged) tested.exclusion
    ⟨later.exclusion, 1 + tested.charged + later.charged⟩

theorem minimize_bound [Inhabited V] {snapshot : Snapshot p V} (indices : List (Fin p))
    (fuel : Nat) (initial : Exclusion snapshot) : (minimize indices fuel initial).charged ≤ fuel := by
  induction indices generalizing fuel initial with
  | nil => simp [minimize]
  | cons i rest ih =>
    cases fuel with
    | zero => simp [minimize]
    | succ fuel =>
      let tested := tryDrop initial i fuel
      have ht : tested.charged ≤ fuel := tryDrop_bound initial i fuel
      have hl := ih (fuel - tested.charged) tested.exclusion
      change 1 + tested.charged + (minimize rest (fuel - tested.charged) tested.exclusion).charged ≤ fuel + 1
      omega

theorem minimize_weaker [Inhabited V] {snapshot : Snapshot p V} (indices : List (Fin p))
    (fuel : Nat) (initial : Exclusion snapshot) :
    Mask.Implies initial.mask (minimize indices fuel initial).exclusion.mask ∧
      (minimize indices fuel initial).exclusion.grade = initial.grade := by
  induction indices generalizing fuel initial with
  | nil => exact ⟨fun _ _ h => h, rfl⟩
  | cons i rest ih =>
    cases fuel with
    | zero => exact ⟨fun _ _ h => h, rfl⟩
    | succ fuel =>
      let tested := tryDrop initial i fuel
      have ht := tryDrop_weaker initial i fuel
      have hl := ih (fuel - tested.charged) tested.exclusion
      exact ⟨fun j x h => ht.1 j x (hl.1 j x h), hl.2.trans ht.2⟩

end Learning

section Transport

variable {p q : Nat} {V : Type}

/-- Move public parameters along a checked permutation of their scoped slots. -/
def Mask.rename (slots : Fin p ≃ Fin q) (m : Mask p V) : Mask q V :=
  m ∘ slots.symm

theorem Mask.accepts_rename (slots : Fin p ≃ Fin q) (m : Mask p V) (v : Assignment q V) :
    (m.rename slots).Accepts v ↔ m.Accepts (v ∘ slots) := by
  constructor
  · intro h i x hx
    apply h (slots i) x
    simpa [Mask.rename] using hx
  · intro h i x hx
    simpa using h (slots.symm i) x hx

private def Fact.rename (slots : Fin p ≃ Fin q) {locals : Nat} (fact : Fact p locals V) :
    Fact q locals V :=
  ⟨fact.bindings.rename slots, fact.joinValues, fact.grade⟩

private def Candidate.rename (slots : Fin p ≃ Fin q) (c : Candidate p V) : Candidate q V :=
  ⟨c.locals, c.unfoldedCalls, c.left.rename slots, c.right.rename slots⟩

private def Reason.rename (slots : Fin p ≃ Fin q) : Reason p → Reason q
  | .gradeLimit => .gradeLimit
  | .joinMismatch j => .joinMismatch j
  | .incompatibleFacts i => .incompatibleFacts (slots i)
  | .leftDemand i => .leftDemand (slots i)
  | .rightDemand i => .rightDemand (slots i)

private def Entry.rename (slots : Fin p ≃ Fin q) : Entry p V → Entry q V
  | .alternative => .alternative
  | .candidate c => .candidate (c.rename slots)

private def ProofEntry.rename (slots : Fin p ≃ Fin q) : ProofEntry p → ProofEntry q
  | .alternative => .alternative
  | .reject r => .reject (r.rename slots)

def Snapshot.rename (slots : Fin p ≃ Fin q) (snapshot : Snapshot p V) : Snapshot q V :=
  ⟨snapshot.snapshotId, snapshot.entries.map (Entry.rename slots)⟩

variable [DecidableEq V]

private theorem checkEntry_rename (slots : Fin p ≃ Fin q) (m : Mask p V) (budget : Nat)
    (e : Entry p V) (token : ProofEntry p) :
    checkEntry (m.rename slots) budget (e.rename slots) (token.rename slots) =
      checkEntry m budget e token := by
  cases e with
  | alternative => cases token <;> rfl
  | candidate c =>
    cases token with
    | alternative => rfl
    | reject r =>
      cases r with
      | gradeLimit | joinMismatch => rfl
      | incompatibleFacts | leftDemand | rightDemand =>
        simp [Entry.rename, ProofEntry.rename, Reason.rename, Candidate.rename,
          Fact.rename, Mask.rename, checkEntry, checkReason]

theorem Covers.rename (slots : Fin p ≃ Fin q) {m : Mask p V} {budget : Nat}
    {entries : List (Entry p V)} {proof : Certificate p} (h : Covers m budget entries proof) :
    Covers (m.rename slots) budget (entries.map (Entry.rename slots))
      (proof.map (ProofEntry.rename slots)) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons h _ ih => exact List.Forall₂.cons ((checkEntry_rename slots _ _ _ _).trans h) ih

/-- Transport retained reasons and the learned interface together. Private
join coordinates stay local to their original alternatives. -/
def Exclusion.rename (slots : Fin p ≃ Fin q) {snapshot : Snapshot p V}
    (exclusion : Exclusion snapshot) : Exclusion (snapshot.rename slots) :=
  ⟨exclusion.mask.rename slots, exclusion.grade, exclusion.certificate.map (ProofEntry.rename slots),
    exclusion.checked.rename slots⟩

end Transport

section Accounting

structure Allowance where
  initial : Nat
  numerator : Nat
  denominator : Nat
  positive : 0 < denominator

/-- The separate learning credit is initial credit plus a rational share of
the ordinary work actually performed. -/
def Allowance.credit (policy : Allowance) (ordinary : Nat) : Nat :=
  policy.initial + ordinary * policy.numerator / policy.denominator

structure Account (policy : Allowance) where
  ordinary : Nat
  speculative : Nat
  within : speculative ≤ policy.credit ordinary

def Account.available {policy : Allowance} (a : Account policy) : Nat :=
  policy.credit a.ordinary - a.speculative

def Account.spend {policy : Allowance} (a : Account policy) (charged : Nat)
    (bound : charged ≤ a.available) : Account policy :=
  ⟨a.ordinary, a.speculative + charged, by
    have prior := a.within
    unfold Account.available at bound
    omega⟩

def Account.chargeOrdinary {policy : Allowance} (a : Account policy) (work : Nat) : Account policy :=
  ⟨a.ordinary + work, a.speculative, a.within.trans (by
    apply Nat.add_le_add_left
    apply Nat.div_le_div_right
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _))⟩

variable {p : Nat} {V : Type} [DecidableEq V]

/-- An index probe pays for the grade comparison and at most one comparison
per public slot. Insufficient credit leaves the reuse question unresolved. -/
def Account.probe {policy : Allowance} (account : Account policy)
    {snapshot : Snapshot p V} (exclusion : Exclusion snapshot) (m : Mask p V) (requested : Nat) :
    Option Bool × Account policy :=
  if h : p + 1 ≤ account.available then
    (some (checkReuse exclusion m requested), account.spend (p + 1) h)
  else (none, account)

theorem Account.probe_sound {policy : Allowance} (account : Account policy)
    {snapshot : Snapshot p V} (exclusion : Exclusion snapshot) (m : Mask p V) (requested : Nat)
    (h : (account.probe exclusion m requested).1 = some true) :
    ¬ PossibleIn snapshot.entries requested m := by
  unfold Account.probe at h
  split at h
  · exact checkReuse_sound (Option.some.inj h)
  · contradiction

/-- Charge the whole weakening attempt, including failed replay and the
fallback work, before making the resulting exclusion available. -/
def Account.minimize [Inhabited V] {policy : Allowance} (account : Account policy)
    {snapshot : Snapshot p V} (exclusion : Exclusion snapshot) (positions : List (Fin p)) :
    Exclusion snapshot × Account policy :=
  let report := FailureReplay.minimize positions account.available exclusion
  (report.exclusion, account.spend report.charged
    (minimize_bound positions account.available exclusion))

def Account.learn {policy : Allowance} (account : Account policy) (snapshot : Snapshot p V)
    (m : Mask p V) (grade : Nat) (proof : Certificate p) : Option (Exclusion snapshot) × Account policy :=
  let report := FailureReplay.learn snapshot m grade account.available proof
  (report.1, account.spend report.2 (learn_bound snapshot m grade account.available proof))

/-- Slot-based watchers need only wake reuse probes when a retained premise
can change. The demand's requested grade is checked independently. -/
def Exclusion.watched {snapshot : Snapshot p V} (exclusion : Exclusion snapshot) : List (Fin p) :=
  (List.finRange p).filter fun i => (exclusion.mask i).isSome

theorem Exclusion.reuse_congr {snapshot : Snapshot p V} (exclusion : Exclusion snapshot)
    (a b : Mask p V) (grade : Nat)
    (h : ∀ i ∈ exclusion.watched, a i = b i) :
    checkReuse exclusion a grade = checkReuse exclusion b grade := by
  unfold checkReuse Mask.checkImplies
  congr 1
  apply List.all_congr rfl
  intro i
  cases hm : exclusion.mask i with
  | none => rfl
  | some x =>
    have he := h i (List.mem_filter.2 ⟨List.mem_finRange i, by simp [hm]⟩)
    simp [he]

end Accounting

section Acceptance

private def noise : Fin 2 := ⟨0, by decide⟩
private def decisive : Fin 2 := ⟨1, by decide⟩
private def bothFalse : Mask 2 Bool := fun _ => some false
private def unconstrained : Mask 2 Bool := fun _ => none

private def testFact (binding : Mask 2 Bool) (joinValue : Bool) (grade : Nat := 1) :
    Fact 2 1 Bool :=
  ⟨binding, fun _ => joinValue, grade⟩

private def testSnapshot : Snapshot 2 Bool :=
  Snapshot.compile 0 [
    ⟨1, 0, [testFact (fun i => if i = noise then some true else none) false],
      [testFact unconstrained true]⟩,
    ⟨1, 0, [testFact (fun i => if i = decisive then some true else none) false, testFact unconstrained true],
      [testFact unconstrained false]⟩,
    ⟨1, 0, [testFact unconstrained false 3], [testFact unconstrained false]⟩
  ]

private def testProof : Certificate 2 :=
  [.alternative, .reject (.joinMismatch 0),
   .alternative, .reject (.leftDemand decisive), .reject (.joinMismatch 0),
   .alternative, .reject .gradeLimit]

private def fragileProof : Certificate 2 :=
  [.alternative, .reject (.leftDemand noise),
   .alternative, .reject (.leftDemand decisive), .reject (.joinMismatch 0),
   .alternative, .reject .gradeLimit]

private def testExclusion : Exclusion testSnapshot :=
  ⟨bothFalse, 2, testProof, replay_covers _ _ 7 _ _ rfl⟩

private def fragileExclusion : Exclusion testSnapshot :=
  ⟨bothFalse, 2, fragileProof, replay_covers _ _ 7 _ _ rfl⟩

private def dropNoise : AttemptResult testSnapshot :=
  tryDrop testExclusion noise 7

-- A failed join with incompatible private keys remains closed under a weaker public mask.
example : dropNoise.status = .reused := rfl
example : dropNoise.charged = 7 := rfl
example : dropNoise.exclusion.mask noise = none := rfl
example : dropNoise.exclusion.mask decisive = some false := rfl
example : dropNoise.exclusion.watched = [decisive] := rfl

-- Omitting a branch marker or a row reason cannot justify rejection.
example : (replay bothFalse 2 7 testSnapshot.entries testProof.dropLast).status = .invalid := rfl
example : (replay bothFalse 2 2 testSnapshot.entries testProof).charged = 2 := rfl

example : (resumeReplay bothFalse 2 5 (replay bothFalse 2 2 testSnapshot.entries testProof).status).status =
    .rejected := rfl
example : (resumeReplay bothFalse 2 5 (replay bothFalse 2 2 testSnapshot.entries testProof).status).charged =
    5 := rfl
example : (match (resumeEvaluation bothFalse 2 100 (reevaluate bothFalse 2 1 testSnapshot.entries).status).status with
    | .rejected cert => cert.length
    | _ => 0) = 7 := rfl

-- Either value of the irrelevant parameter can reuse the same exclusion.
example : checkReuse dropNoise.exclusion bothFalse 2 = true := rfl
example : checkReuse dropNoise.exclusion
    (fun i => if i = noise then some true else some false) 1 = true := rfl
example : checkReuse dropNoise.exclusion bothFalse 3 = false := rfl
example : checkReuse dropNoise.exclusion unconstrained 2 = false := rfl

-- A larger grade makes the last alternative possible and invalidates its old reason.
example : (replay bothFalse 4 7 testSnapshot.entries testProof).status = .invalid := rfl

-- Bounded fallback can replace a reason invalidated by weakening with the intrinsic join mismatch.
example : (tryDrop fragileExclusion noise 100).status = .relearned := rfl
example : (tryDrop fragileExclusion noise 100).exclusion.mask noise = none := rfl

-- Removing the decisive restriction exposes a real witness, so the old mask is retained.
example : (tryDrop dropNoise.exclusion decisive 40).exclusion.mask decisive = some false := rfl
example : (match (tryDrop dropNoise.exclusion decisive 40).status with
    | .witness args => args decisive
    | _ => false) = true := rfl
example : (tryDrop dropNoise.exclusion decisive 40).charged = 22 := rfl

-- Failed replay spends its credit, even when the fallback has to pause.
example : (tryDrop dropNoise.exclusion decisive 4).charged = 4 := rfl
example : (match (tryDrop dropNoise.exclusion decisive 4).status with
    | .evaluationPaused .. => true
    | _ => false) = true := rfl

private def testPolicy : Allowance := ⟨4, 1, 2, by decide⟩
private def testAccount : Account testPolicy := ⟨0, 0, by decide⟩

example : ((testAccount.minimize dropNoise.exclusion [decisive]).2).speculative = 4 := rfl
example : (((testAccount.minimize dropNoise.exclusion [decisive]).2).probe
    dropNoise.exclusion bothFalse 2).1 = none := rfl

end Acceptance

end RwLog.Optimized.FailureReplay
