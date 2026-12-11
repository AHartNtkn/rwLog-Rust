import RwLog.Runtime.DemandSemantics
import RwLog.Runtime.PlanSemantics

/-! Mandatory ground facts for the Rust plan's two metadata passes.
A call-blind cell can make no claim about a recursive target. A cell in
the second pass can use a separately certified target from the first. -/

namespace RwLog.Runtime.GroundSummary

open Optimized DemandSemantics DecodedPlan

def HoldsAt (row : Option Bindings) (σ : Assignment) : Prop :=
  match row with
  | none => False
  | some facts => Holds facts σ

def GroundAt (pattern : Pat) (term : GTerm) : Prop :=
  ∀ σ : Assignment, pattern.bind σ = term

theorem constant_of_no_variables (pattern : Pat) (closed : pattern.vars = [])
    (source : Assignment) : GroundAt pattern (pattern.bind source) := by
  intro other
  apply Term.bind_congr
  intro slot member
  simp [closed] at member

/-- Each live choice branch implies the common facts. A branch whose
earlier summary certifies emptiness contributes no obligations. -/
def ChoiceAt (first second result : Option Bindings) : Prop :=
  (∀ l, first = some l → ∃ facts, result = some facts ∧ facts ⊆ l) ∧
  (∀ r, second = some r → ∃ facts, result = some facts ∧ facts ⊆ r)

theorem choice_holds {first second result : Option Bindings} (proof : ChoiceAt first second result)
    {σ : Assignment} (side : HoldsAt first σ ∨ HoldsAt second σ) : HoldsAt result σ := by
  rcases side with valid | valid
  · cases first with
    | none => exact valid.elim
    | some left =>
      obtain ⟨facts, rfl, sub⟩ := proof.1 left rfl
      exact holds_subset sub valid
  · cases second with
    | none => exact valid.elim
    | some right =>
      obtain ⟨facts, rfl, sub⟩ := proof.2 right rfl
      exact holds_subset sub valid

/-- A conjunction combines two live summaries or establishes a clash. -/
def BothAt (first second result : Option Bindings) : Prop :=
  ∀ l r, first = some l → second = some r →
    match result with
    | none => Clash l r
    | some facts => Narrowed l r facts

theorem both_holds {first second result : Option Bindings} (proof : BothAt first second result)
    {σ : Assignment} (left : HoldsAt first σ) (right : HoldsAt second σ) : HoldsAt result σ := by
  cases first with
  | none => exact left.elim
  | some l =>
    cases second with
    | none => exact right.elim
    | some r =>
      have valid := proof l r rfl rfl
      cases result with
      | none => exact (clash_impossible valid left right).elim
      | some _ => exact narrowed_holds valid left right

/-- Only the body facts outside the hidden prefix can be exported. -/
def HideAt (count : Nat) (body result : Option Bindings) : Prop :=
  ∀ locals, body = some locals →
    ∃ facts, result = some facts ∧ ∀ slot term, (slot, term) ∈ facts → (slot + count, term) ∈ locals

theorem hide_holds {count : Nat} {body result : Option Bindings} (proof : HideAt count body result)
    {σ : Assignment} {locals : Fin count → GTerm} (active : HoldsAt body (σ.enter locals)) :
    HoldsAt result σ := by
  cases body with
  | none => exact active.elim
  | some inner =>
    obtain ⟨facts, rfl, fits⟩ := proof inner rfl
    rintro ⟨slot, term⟩ member
    have valid := active (slot + count, term) (fits slot term member)
    simpa only [Assignment.enter_outer] using valid

/-- A call exports only its target's public ports. Aliasing unequal
ground ports certifies that the call cannot satisfy the caller. -/
def CallAt (left right : Nat) (body result : Option Bindings) : Prop :=
  ∀ pins, body = some pins →
    match result with
    | none => left = right ∧ ∃ a b, (0, a) ∈ pins ∧ (1, b) ∈ pins ∧ a ≠ b
    | some facts => ∀ slot term, (slot, term) ∈ facts →
        (slot = left ∧ (0, term) ∈ pins) ∨ (slot = right ∧ (1, term) ∈ pins)

theorem call_holds {left right : Nat} {body result : Option Bindings} (proof : CallAt left right body result)
    {σ τ : Assignment} (l : τ 0 = σ left) (r : τ 1 = σ right)
    (active : HoldsAt body τ) : HoldsAt result σ := by
  cases body with
  | none => exact active.elim
  | some pins =>
    have valid := proof pins rfl
    cases result with
    | none =>
      obtain ⟨sameSlot, a, b, inA, inB, unequal⟩ := valid
      subst right
      exact (unequal ((active (0, a) inA).symm.trans
        (l.trans (r.symm.trans (active (1, b) inB))))).elim
    | some _ =>
      rintro ⟨slot, term⟩ member
      rcases valid slot term member with ⟨rfl, evidence⟩ | ⟨rfl, evidence⟩
      · exact l.symm.trans (active (0, term) evidence)
      · exact r.symm.trans (active (1, term) evidence)

variable (plan : DecodedPlan)

/-- One finite certificate records the decisions taken while climbing
the instruction tape. A call-blind summary is represented by `noFacts`,
so a recursive cycle cannot contribute its own proof premise. -/
inductive Certified : Nat → Option Bindings → Prop where
  | noFacts {pc : Nat} : Certified pc (some [])
  | empty {pc : Nat} : plan.nodes[pc]? = some .empty → Certified pc none
  | equationLeft {pc slot : Nat} {p : Pat} {ground : GTerm} :
      plan.nodes[pc]? = some (.equation (.var slot) p) →
      GroundAt p ground → Certified pc (some [(slot, ground)])
  | equationRight {pc slot : Nat} {p : Pat} {ground : GTerm} :
      plan.nodes[pc]? = some (.equation p (.var slot)) →
      GroundAt p ground → Certified pc (some [(slot, ground)])
  | impossibleEquation {pc : Nat} {p q : Pat} {first second : GTerm} :
      plan.nodes[pc]? = some (.equation p q) →
      GroundAt p first → GroundAt q second → first ≠ second → Certified pc none
  | choice {pc left right : Nat} {first second result : Option Bindings} :
      plan.nodes[pc]? = some (.choice left right) → Certified left first → Certified right second →
      ChoiceAt first second result → Certified pc result
  | both {pc left right : Nat} {first second result : Option Bindings} :
      plan.nodes[pc]? = some (.both left right) → Certified left first → Certified right second →
      BothAt first second result → Certified pc result
  | hide {pc count body : Nat} {input output : Option Bindings} :
      plan.nodes[pc]? = some (.hide count body) → Certified body input →
      HideAt count input output → Certified pc output
  | call {pc target left right : Nat} {input output : Option Bindings} :
      plan.nodes[pc]? = some (.call target left right) → Certified target input →
      CallAt left right input output → Certified pc output

private theorem same_instruction {pc : Nat} {first second : DecodedInstruction}
    (a : plan.nodes[pc]? = some first) (b : plan.nodes[pc]? = some second) : first = second :=
  Option.some.inj (a.symm.trans b)

theorem certified_sound {pc : Nat} {facts : Option Bindings} (certified : Certified plan pc facts)
    {M : Interp} {depth : Nat} {σ : Assignment} (derived : plan.DerivesWithin M depth pc σ) :
    HoldsAt facts σ := by
  induction certified generalizing depth σ with
  | noFacts => simp [HoldsAt, Holds]
  | empty read => cases derived <;> simp_all
  | equationLeft read ground =>
    cases derived with
    | equation other equality =>
      cases same_instruction plan read other
      intro cell member
      obtain rfl := List.mem_singleton.mp member
      exact equality.trans (ground σ)
    | _ => simp_all
  | equationRight read ground =>
    cases derived with
    | equation other equality =>
      cases same_instruction plan read other
      intro cell member
      obtain rfl := List.mem_singleton.mp member
      exact equality.symm.trans (ground σ)
    | _ => simp_all
  | impossibleEquation read groundL groundR unequal =>
    cases derived with
    | equation other equality =>
      cases same_instruction plan read other
      exact unequal ((groundL σ).symm.trans (equality.trans (groundR σ)))
    | _ => simp_all
  | choice read _ _ exactChoice coverL coverR =>
    cases derived with
    | choiceLeft other selected =>
      cases same_instruction plan read other
      exact choice_holds exactChoice (Or.inl (coverL selected))
    | choiceRight other selected =>
      cases same_instruction plan read other
      exact choice_holds exactChoice (Or.inr (coverR selected))
    | _ => simp_all
  | both read _ _ exactBoth coverL coverR =>
    cases derived with
    | both other left right =>
      cases same_instruction plan read other
      exact both_holds exactBoth (coverL left) (coverR right)
    | _ => simp_all
  | hide read _ exactHide cover =>
    cases derived with
    | hide other selected =>
      cases same_instruction plan read other
      exact hide_holds exactHide (cover selected)
    | _ => simp_all
  | call read _ exactCall cover =>
    cases derived with
    | call other left right selected =>
      cases same_instruction plan read other
      exact call_holds exactCall left right (cover selected)
    | _ => simp_all

end RwLog.Runtime.GroundSummary
