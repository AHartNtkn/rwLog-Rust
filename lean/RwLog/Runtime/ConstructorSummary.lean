import RwLog.Runtime.PlanSemantics

/-! A constructor/arity summary is a necessary condition on a producer.
It can reject a rigid mismatch without grounding the pattern's children. -/

namespace RwLog.Runtime.ConstructorSummary

open Optimized DecodedPlan

abbrev Shape := Sym × Nat
abbrev Facts := List (Nat × Shape)

/-- Rigid root and its exact curried argument count, when the head is a symbol. -/
def shapeOf {V : Type} : Term V → Option Shape
  | .var _ => none
  | .sym name => some (name, 0)
  | .app function _ => (shapeOf function).map fun (name, arity) => (name, arity + 1)

theorem shape_bind {V W : Type} (term : Term V) (assigned : V → Term W) {shape : Shape}
    (known : shapeOf term = some shape) : shapeOf (term.bind assigned) = some shape := by
  induction term generalizing shape with
  | var _ => cases known
  | sym _ => exact known
  | app f _ ih _ =>
    simp only [Term.bind_app, shapeOf] at known ⊢
    cases root : shapeOf f with
    | none => simp [root] at known
    | some fixed =>
      rw [root] at known
      simpa only [ih root] using known

def Holds (facts : Facts) (σ : Assignment) : Prop :=
  ∀ cell ∈ facts, shapeOf (σ cell.1) = some cell.2

def Satisfies (summary : Option Facts) (σ : Assignment) : Prop :=
  match summary with | none => False | some facts => Holds facts σ

theorem holds_subset {kept before : Facts} (subset : kept ⊆ before) {σ : Assignment}
    (holds : Holds before σ) : Holds kept σ :=
  fun cell present => holds cell (subset present)

def Clash (left right : Facts) : Prop :=
  ∃ slot a b, (slot, a) ∈ left ∧ (slot, b) ∈ right ∧ a ≠ b

theorem clash_refutes {left right : Facts} {σ : Assignment}
    (clash : Clash left right) (first : Holds left σ) (second : Holds right σ) : False := by
  obtain ⟨slot, a, b, l, r, distinct⟩ := clash
  exact distinct (Option.some.inj ((first (slot, a) l).symm.trans (second (slot, b) r)))

def Weakens (before after : Option Facts) : Prop :=
  ∀ facts, before = some facts → ∃ kept, after = some kept ∧ kept ⊆ facts

theorem weakens_holds {before after : Option Facts} {σ : Assignment}
    (keeps : Weakens before after) (holds : Satisfies before σ) : Satisfies after σ := by
  cases before with
  | none => exact holds.elim
  | some facts =>
    obtain ⟨kept, rfl, subset⟩ := keeps facts rfl
    exact holds_subset subset holds

def BothAt (left right out : Option Facts) : Prop :=
  ∀ ll rr, left = some ll → right = some rr →
    match out with
    | none => Clash ll rr
    | some kept => kept ⊆ ll ++ rr

theorem both_holds {left right out : Option Facts} {σ : Assignment}
    (read : BothAt left right out) (hL : Satisfies left σ) (hR : Satisfies right σ) :
    Satisfies out σ := by
  cases left with
  | none => exact hL.elim
  | some ll =>
    cases right with
    | none => exact hR.elim
    | some rr =>
      have merged := read ll rr rfl rfl
      cases out with
      | none => exact clash_refutes merged hL hR
      | some kept =>
        intro cell present
        rcases List.mem_append.mp (merged present) with first | second
        · exact hL cell first
        · exact hR cell second

def HideAt (count : Nat) (before after : Option Facts) : Prop :=
  ∀ locals, before = some locals → ∃ outer, after = some outer ∧
    ∀ slot shape, (slot, shape) ∈ outer → (slot + count, shape) ∈ locals

theorem hide_holds {count : Nat} {before after : Option Facts}
    {σ : Assignment} {locals : Fin count → GTerm}
    (mapped : HideAt count before after) (holds : Satisfies before (σ.enter locals)) :
    Satisfies after σ := by
  cases before with
  | none => exact holds.elim
  | some inside =>
    obtain ⟨outside, rfl, kept⟩ := mapped inside rfl
    rintro ⟨slot, shape⟩ found
    simpa only [Assignment.enter_outer] using holds (slot + count, shape) (kept slot shape found)

def CallAt (left right : Nat) (before after : Option Facts) : Prop :=
  ∀ body, before = some body →
    match after with
    | none => left = right ∧ ∃ a b, (0, a) ∈ body ∧ (1, b) ∈ body ∧ a ≠ b
    | some kept => ∀ slot shape, (slot, shape) ∈ kept →
        (slot = left ∧ (0, shape) ∈ body) ∨ (slot = right ∧ (1, shape) ∈ body)

theorem call_holds {left right : Nat} {before after : Option Facts}
    {σ τ : Assignment} (l : τ 0 = σ left) (r : τ 1 = σ right)
    (mapped : CallAt left right before after) (holds : Satisfies before τ) :
    Satisfies after σ := by
  cases before with
  | none => exact holds.elim
  | some body =>
    have exports := mapped body rfl
    cases after with
    | none =>
      obtain ⟨rfl, a, b, first, second, distinct⟩ := exports
      have congruent : shapeOf (τ 0) = shapeOf (τ 1) := congrArg shapeOf (l.trans r.symm)
      exact distinct (Option.some.inj ((holds (0, a) first).symm.trans
        (congruent.trans (holds (1, b) second))))
    | some kept =>
      rintro ⟨slot, shape⟩ found
      rcases exports slot shape found with ⟨rfl, port⟩ | ⟨rfl, port⟩
      · simpa only [l] using holds (0, shape) port
      · simpa only [r] using holds (1, shape) port

variable (plan : DecodedPlan)

/-- Finite derivation of a necessary constructor summary. Reading a
call-blind certificate in the anchored pass does not assume productivity
of recursive calls. -/
inductive Certified : Nat → Option Facts → Prop where
  | noFacts {pc} : Certified pc (some [])
  | empty {pc} : plan.nodes[pc]? = some .empty → Certified pc none
  | equationLeft {pc slot p root} :
      plan.nodes[pc]? = some (.equation (.var slot) p) → shapeOf p = some root →
      Certified pc (some [(slot, root)])
  | equationRight {pc slot p root} :
      plan.nodes[pc]? = some (.equation p (.var slot)) → shapeOf p = some root →
      Certified pc (some [(slot, root)])
  | impossibleEquation {pc p q first second} :
      plan.nodes[pc]? = some (.equation p q) → shapeOf p = some first → shapeOf q = some second →
      first ≠ second → Certified pc none
  | choice {pc left right l r out} :
      plan.nodes[pc]? = some (.choice left right) → Certified left l → Certified right r →
      Weakens l out → Weakens r out → Certified pc out
  | both {pc left right l r out} :
      plan.nodes[pc]? = some (.both left right) → Certified left l → Certified right r →
      BothAt l r out → Certified pc out
  | hide {pc count child input out} :
      plan.nodes[pc]? = some (.hide count child) → Certified child input →
      HideAt count input out → Certified pc out
  | call {pc target left right input out} :
      plan.nodes[pc]? = some (.call target left right) → Certified target input →
      CallAt left right input out → Certified pc out

private theorem same_instruction {pc : Nat} {a b : DecodedInstruction}
    (first : plan.nodes[pc]? = some a) (second : plan.nodes[pc]? = some b) : a = b :=
  Option.some.inj (first.symm.trans second)

theorem certified_sound {pc : Nat} {summary : Option Facts} (certified : Certified plan pc summary)
    {M : Interp} {depth : Nat} {σ : Assignment} (proved : plan.DerivesWithin M depth pc σ) :
    Satisfies summary σ := by
  induction certified generalizing depth σ with
  | noFacts => simp [Satisfies, Holds]
  | empty read => cases proved <;> simp_all
  | equationLeft read shape =>
    cases proved with
    | equation stored equal =>
      cases same_instruction plan read stored
      intro cell present
      obtain rfl := List.mem_singleton.mp present
      exact (congrArg shapeOf equal).trans (shape_bind _ _ shape)
    | _ => simp_all
  | equationRight read shape =>
    cases proved with
    | equation stored equal =>
      cases same_instruction plan read stored
      intro cell present
      obtain rfl := List.mem_singleton.mp present
      exact (congrArg shapeOf equal.symm).trans (shape_bind _ _ shape)
    | _ => simp_all
  | impossibleEquation read L R distinct =>
    cases proved with
    | equation stored equal =>
      cases same_instruction plan read stored
      exact distinct (Option.some.inj ((shape_bind _ _ L).symm.trans
        ((congrArg shapeOf equal).trans (shape_bind _ _ R))))
    | _ => simp_all
  | choice read _ _ acceptsL acceptsR coversL coversR =>
    cases proved with
    | choiceLeft stored found =>
      cases same_instruction plan read stored
      exact weakens_holds acceptsL (coversL found)
    | choiceRight stored found =>
      cases same_instruction plan read stored
      exact weakens_holds acceptsR (coversR found)
    | _ => simp_all
  | both read _ _ merge coversL coversR =>
    cases proved with
    | both stored l r =>
      cases same_instruction plan read stored
      exact both_holds merge (coversL l) (coversR r)
    | _ => simp_all
  | hide read _ hidden covers =>
    cases proved with
    | hide stored found =>
      cases same_instruction plan read stored
      exact hide_holds hidden (covers found)
    | _ => simp_all
  | call read _ copied covers =>
    cases proved with
    | call stored l r found =>
      cases same_instruction plan read stored
      exact call_holds l r copied (covers found)
    | _ => simp_all

/-- A certified root exclusion is an exact empty source result at the
pipeline's fixed interpretation. -/
theorem root_empty {P : Program} {q : Rel} (compiled : plan.SourceAt P q)
    (closed : Certified plan plan.root none) : P.pairs q = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro pair inside
  obtain ⟨span, derived, denotes⟩ := mem_pairs_iff_derives.1 inside
  obtain ⟨depth, cover⟩ := plan.root_symbolic_stage compiled derived
  obtain ⟨σ, _, _, actual⟩ := cover denotes
  exact certified_sound plan closed actual

end RwLog.Runtime.ConstructorSummary
