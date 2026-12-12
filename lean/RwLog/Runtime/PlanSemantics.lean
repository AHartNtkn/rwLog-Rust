import RwLog.Runtime.Inference

/-! The decoded instruction tape gives a logical view of the Rust graph.
A call points to one stored definition root. Its proof uses one fewer call
stage, while structural operators retain the current stage. -/

namespace RwLog.Runtime

open Optimized

/-- Term identifiers have already been decoded to scoped source patterns.
The other operands are indices from the Rust tape. -/
inductive DecodedInstruction where
  | empty
  | unit
  | equation (left right : Pat)
  | domain (constraint : Pat)
  | call (target left right : Nat)
  | choice (left right : Nat)
  | both (left right : Nat)
  | hide (count body : Nat)

structure DecodedPlan where
  nodes : Array DecodedInstruction
  root : Nat
  body : Name → Nat
  sorts : Sorts

namespace DecodedPlan

variable (plan : DecodedPlan)

/-- A finite source graph occupies the observed tape addresses. Recursive
edges are represented by their resolved definition root. -/
inductive Encoded : Nat → Graph → Prop where
  | empty {pc : Nat} : plan.nodes[pc]? = some .empty → Encoded pc .empty
  | unit {pc : Nat} : plan.nodes[pc]? = some .unit → Encoded pc .unit
  | equation {pc : Nat} {left right : Pat} :
      plan.nodes[pc]? = some (.equation left right) → Encoded pc (.equation left right)
  | domain {pc : Nat} {constraint : Pat} :
      plan.nodes[pc]? = some (.domain constraint) → Encoded pc (.domain constraint)
  | call {pc left right : Nat} {name : Name} :
      plan.nodes[pc]? = some (.call (plan.body name) left right) → Encoded pc (.call name left right)
  | choice {pc left right : Nat} {a b : Graph} :
      plan.nodes[pc]? = some (.choice left right) → Encoded left a → Encoded right b → Encoded pc (.choice a b)
  | both {pc left right : Nat} {a b : Graph} :
      plan.nodes[pc]? = some (.both left right) → Encoded left a → Encoded right b → Encoded pc (.both a b)
  | hide {pc count body : Nat} {g : Graph} :
      plan.nodes[pc]? = some (.hide count body) → Encoded body g → Encoded pc (.hide count g)

structure SourceAt (P : Program) (q : Rel) : Prop where
  sorts_eq : plan.sorts = P.sorts
  root : plan.Encoded plan.root (compileGraph q)
  bodies : ∀ name, plan.Encoded (plan.body name) (compileGraph (P.body name))

/-- Finite source proofs at actual tape addresses. The index bounds only
calls, letting a recursive edge use a proof at a strictly earlier stage. -/
inductive DerivesWithin (M : Interp) : Nat → Nat → Assignment → Prop where
  | unit {depth pc : Nat} {σ : Assignment} :
      plan.nodes[pc]? = some .unit → DerivesWithin M depth pc σ
  | equation {depth pc : Nat} {left right : Pat} {σ : Assignment} :
      plan.nodes[pc]? = some (.equation left right) → left.bind σ = right.bind σ → DerivesWithin M depth pc σ
  | domain {depth pc : Nat} {constraint : Pat} {σ : Assignment} :
      plan.nodes[pc]? = some (.domain constraint) → constraint.bind σ ∈ M → DerivesWithin M depth pc σ
  | choiceLeft {depth pc left right : Nat} {σ : Assignment} :
      plan.nodes[pc]? = some (.choice left right) → DerivesWithin M depth left σ → DerivesWithin M depth pc σ
  | choiceRight {depth pc left right : Nat} {σ : Assignment} :
      plan.nodes[pc]? = some (.choice left right) → DerivesWithin M depth right σ → DerivesWithin M depth pc σ
  | both {depth pc left right : Nat} {σ : Assignment} :
      plan.nodes[pc]? = some (.both left right) → DerivesWithin M depth left σ →
      DerivesWithin M depth right σ → DerivesWithin M depth pc σ
  | hide {depth pc count body : Nat} {σ : Assignment} {χ : Fin count → GTerm} :
      plan.nodes[pc]? = some (.hide count body) → DerivesWithin M depth body (σ.enter χ) →
      DerivesWithin M depth pc σ
  | call {depth pc target left right : Nat} {σ τ : Assignment} :
      plan.nodes[pc]? = some (.call target left right) → τ 0 = σ left → τ 1 = σ right →
      DerivesWithin M depth target τ → DerivesWithin M (depth + 1) pc σ

/-- Appending compiled instructions preserves every existing derivation,
including its call depth and assignment. -/
theorem DerivesWithin.extend {later : DecodedPlan} {M : Interp} {depth pc : Nat} {σ : Assignment}
    (derived : plan.DerivesWithin M depth pc σ) (kept : plan.nodes.toList <+: later.nodes.toList) :
    later.DerivesWithin M depth pc σ := by
  obtain ⟨suffix, appended⟩ := kept
  have read {address : Nat} {instruction : DecodedInstruction}
      (before : plan.nodes[address]? = some instruction) :
      later.nodes[address]? = some instruction := by
    have stored : plan.nodes.toList[address]? = some instruction := by simpa using before
    have found : later.nodes.toList[address]? = some instruction := by
      rw [← appended, List.getElem?_append_left (List.getElem?_eq_some_iff.mp stored).1, stored]
    simpa using found
  induction derived with
  | unit found => exact .unit (read found)
  | equation found same => exact .equation (read found) same
  | domain found member => exact .domain (read found) member
  | choiceLeft found _ left => exact .choiceLeft (read found) left
  | choiceRight found _ right => exact .choiceRight (read found) right
  | both found _ _ left right => exact .both (read found) left right
  | hide found _ body => exact .hide (read found) body
  | call found left right _ body => exact .call (read found) left right body

private theorem lookup_equal {pc : Nat} {first second : DecodedInstruction}
    (a : plan.nodes[pc]? = some first) (b : plan.nodes[pc]? = some second) : first = second :=
  Option.some.inj (a.symm.trans b)

private theorem derives_exact_of_calls (M : Interp) (depth : Nat) (ρ : Name → PRel)
    (calls : ∀ pc name left right σ, plan.nodes[pc]? = some (.call (plan.body name) left right) →
      (plan.DerivesWithin M depth pc σ ↔ (σ left, σ right) ∈ ρ name))
    {pc : Nat} {g : Graph} (encoded : plan.Encoded pc g) (σ : Assignment) :
    plan.DerivesWithin M depth pc σ ↔ g.holds M ρ σ := by
  induction encoded generalizing σ with
  | empty read =>
    constructor
    · intro h
      cases h <;> simp_all
    · exact False.elim
  | unit read => exact ⟨fun _ => trivial, fun _ => .unit read⟩
  | equation read =>
    constructor
    · intro h
      cases h with
      | equation other premise =>
        cases plan.lookup_equal read other
        exact premise
      | _ => simp_all
    · exact fun h => .equation read h
  | domain read =>
    constructor
    · intro h
      cases h with
      | domain other premise =>
        cases plan.lookup_equal read other
        exact premise
      | _ => simp_all
    · exact fun h => .domain read h
  | call read => exact calls _ _ _ _ _ read
  | choice read _ _ ihl ihr =>
    constructor
    · intro h
      cases h with
      | choiceLeft other premise =>
        cases plan.lookup_equal read other
        exact Or.inl ((ihl σ).mp premise)
      | choiceRight other premise =>
        cases plan.lookup_equal read other
        exact Or.inr ((ihr σ).mp premise)
      | _ => simp_all
    · rintro (hl | hr)
      · exact .choiceLeft read ((ihl σ).mpr hl)
      · exact .choiceRight read ((ihr σ).mpr hr)
  | both read _ _ ihl ihr =>
    constructor
    · intro h
      cases h with
      | both other first second =>
        cases plan.lookup_equal read other
        exact ⟨(ihl σ).mp first, (ihr σ).mp second⟩
      | _ => simp_all
    · rintro ⟨hl, hr⟩
      exact .both read ((ihl σ).mpr hl) ((ihr σ).mpr hr)
  | hide read _ ih =>
    constructor
    · intro h
      cases h with
      | @hide _ _ _ _ _ χ other premise =>
        cases plan.lookup_equal read other
        exact ⟨χ, (ih _).mp premise⟩
      | _ => simp_all
    · rintro ⟨χ, hg⟩
      exact .hide read ((ih _).mpr hg)

theorem derives_exact {P : Program}
    (bodies : ∀ name, plan.Encoded (plan.body name) (compileGraph (P.body name)))
    (M : Interp) (depth : Nat) {pc : Nat} {g : Graph} (encoded : plan.Encoded pc g) (σ : Assignment) :
    plan.DerivesWithin M depth pc σ ↔ g.holds M (Inference.callStage P M depth) σ := by
  induction depth generalizing pc g σ with
  | zero =>
    apply plan.derives_exact_of_calls M 0 _ _ encoded σ
    intro pc name left right assignment read
    constructor
    · intro h
      cases h <;> simp_all
    · exact False.elim
  | succ n ih =>
    apply plan.derives_exact_of_calls M (n + 1) _ _ encoded σ
    intro pc name left right assignment read
    change plan.DerivesWithin M (n + 1) pc assignment ↔
      (assignment left, assignment right) ∈ denoteAt M (Inference.callStage P M n) (P.body name)
    rw [← compileGraph_paired M (Inference.callStage P M n) (P.body name)]
    constructor
    · intro h
      cases h with
      | call other first second premise =>
        cases plan.lookup_equal read other
        exact ⟨_, first, second, (ih (bodies name) _).mp premise⟩
      | _ => simp_all
    · rintro ⟨values, first, second, holds⟩
      exact .call read first second ((ih (bodies name) values).mpr holds)

/-- A witnessed source assignment has a finite derivation at the encoded
instruction. This also applies in interpretations used for upper bounds. -/
theorem derives_of_source_holds {P : Program} {pc left right : Nat} {q : Rel}
    (bodies : ∀ name, plan.Encoded (plan.body name) (compileGraph (P.body name)))
    (encoded : plan.Encoded pc (compileWith left right q)) (M : Interp) {σ : Assignment}
    (held : (compileWith left right q).holds M (P.meaningAt M) σ) :
    ∃ depth, plan.DerivesWithin M depth pc σ := by
  have point : (σ left, σ right) ∈ P.semAt M q := (compileWith_holds ..).mp held
  obtain ⟨span, derived, witness⟩ := (mem_semAt_iff_derives M).mp point
  obtain ⟨depth, atStage⟩ := derived.derivesN
  refine ⟨depth, (plan.derives_exact bodies M depth encoded σ).mpr ?_⟩
  exact (compileWith_holds ..).mpr (Inference.derivesN_subset_callStage M atStage witness)

def pairsWithin (depth pc : Nat) : PRel :=
  {pair | ∃ σ, σ 0 = pair.1 ∧ σ 1 = pair.2 ∧ plan.DerivesWithin plan.sorts.interp depth pc σ}

theorem root_stage_exact {P : Program} {q : Rel} (compiled : plan.SourceAt P q) (depth : Nat) :
    plan.pairsWithin depth plan.root =
      (compileGraph q).pairsAt P.sorts.interp (Inference.callStage P P.sorts.interp depth) := by
  ext pair
  unfold pairsWithin Graph.pairsAt
  simp only [Set.mem_ofPred_eq, compiled.sorts_eq, plan.derives_exact compiled.bodies _ _ compiled.root]

theorem root_symbolic_stage {P : Program} {q : Rel} (compiled : plan.SourceAt P q)
    {span : Span} (derived : Derives P q span) :
    ∃ depth, span.denAt P.sorts.interp ⊆ plan.pairsWithin depth plan.root := by
  obtain ⟨depth, cover⟩ := Inference.derives_covered_by_graph_stage P.sorts.interp derived
  exact ⟨depth, (plan.root_stage_exact compiled depth).symm ▸ cover⟩

end DecodedPlan
end RwLog.Runtime
