import RwLog.Trusted.Semantics
import RwLog.Kernel.SolveFacts

/-!
# Scoped relational graphs

A graph denotes assignments of ground terms to interface slots. An
existential node introduces a finite prefix of local slots and shifts the
parent interface behind that prefix. Both children of a conjunction use the
same assignment. Choices retain their own local scopes.

Compilation preserves constructor equations, domain constraints, and named
calls. It introduces one shared intermediate slot for composition, exchanges
the interface slots for converse, and keeps each disjunction as a choice.
-/
namespace RwLog.Optimized

inductive Graph where
  | empty
  | unit
  | equation (left right : Pat)
  | domain (constraint : Pat)
  | call (name : Name) (left right : Nat)
  | choice (left right : Graph)
  | both (left right : Graph)
  | hide (count : Nat) (body : Graph)
  deriving DecidableEq, Repr

abbrev Assignment := Nat → GTerm

namespace Assignment

/-- Insert a finite local assignment before the slots of the parent scope. -/
def enter (outer : Assignment) {n : Nat} (localValues : Fin n → GTerm) : Assignment :=
  fun i => if hi : i < n then localValues ⟨i, hi⟩ else outer (i - n)

@[simp] theorem enter_outer (outer : Assignment) {n : Nat} (localValues : Fin n → GTerm)
    (i : Nat) : outer.enter localValues (i + n) = outer i := by
  have hi : ¬ i + n < n := by omega
  simp [enter, hi]

theorem enter_local (outer : Assignment) {n : Nat} (localValues : Fin n → GTerm)
    (i : Fin n) : outer.enter localValues i.val = localValues i := by
  simp [enter, i.isLt]

end Assignment

namespace Graph

/-- Satisfaction in one call environment. Local assignments may mention any
ground term, while domain atoms are interpreted by the source interpretation. -/
def holds (M : Interp) (ρ : Name → PRel) : Graph → Assignment → Prop
  | .empty, _ => False
  | .unit, _ => True
  | .equation left right, σ => left.bind σ = right.bind σ
  | .domain constraint, σ => constraint.bind σ ∈ M
  | .call name left right, σ => (σ left, σ right) ∈ ρ name
  | .choice left right, σ => holds M ρ left σ ∨ holds M ρ right σ
  | .both left right, σ => holds M ρ left σ ∧ holds M ρ right σ
  | .hide n body, σ => ∃ χ : Fin n → GTerm, holds M ρ body (σ.enter χ)

theorem holds_mono (M : Interp) {ρ τ : Name → PRel} (h : ρ ≤ τ) :
    ∀ (g : Graph) (σ : Assignment), g.holds M ρ σ → g.holds M τ σ
  | .empty, _, hg => hg
  | .unit, _, hg => hg
  | .equation _ _, _, hg => hg
  | .domain _, _, hg => hg
  | .call n _ _, _, hg => h n hg
  | .choice a b, σ, hg =>
    hg.elim (fun ha => Or.inl (holds_mono M h a σ ha)) (fun hb => Or.inr (holds_mono M h b σ hb))
  | .both a b, σ, hg => ⟨holds_mono M h a σ hg.1, holds_mono M h b σ hg.2⟩
  | .hide _ g, σ, ⟨χ, hg⟩ => ⟨χ, holds_mono M h g (σ.enter χ) hg⟩

/-- Free slots in first occurrence order. Leaving an existential node drops
its local slots and restores the parent numbering for the rest. -/
def freeSlots : Graph → List Nat
  | .empty | .unit => []
  | .equation left right => (left.vars ++ right.vars).eraseDups
  | .domain constraint => constraint.vars.eraseDups
  | .call _ left right => [left, right].eraseDups
  | .choice left right | .both left right =>
    (left.freeSlots ++ right.freeSlots).eraseDups
  | .hide n body =>
    body.freeSlots.filterMap fun i => if n ≤ i then some (i - n) else none

@[simp] theorem mem_freeSlots_hide {n i : Nat} {body : Graph} :
    i ∈ (.hide n body : Graph).freeSlots ↔ i + n ∈ body.freeSlots := by
  simp only [freeSlots, List.mem_filterMap]
  constructor
  · rintro ⟨j, hj, hslot⟩
    split at hslot
    · have : i + n = j := by
        injection hslot with he
        omega
      simpa only [this] using hj
    · cases hslot
  · intro hi
    exact ⟨i + n, hi, by simp [show n ≤ i + n by omega]⟩

/-- Agreement on the free slots suffices for every satisfaction decision
about this graph. Two satisfying executions may use the same private
witness even when the parent assignments differ on unused slots. -/
theorem holds_congr (M : Interp) (ρ : Name → PRel) (g : Graph) (σ τ : Assignment)
    (h : ∀ i ∈ g.freeSlots, σ i = τ i) :
    g.holds M ρ σ ↔ g.holds M ρ τ := by
  induction g generalizing σ τ with
  | empty => rfl
  | unit => rfl
  | equation left right =>
    change (left.bind σ = right.bind σ) ↔ (left.bind τ = right.bind τ)
    rw [Term.bind_congr (fun i hi => h i (by simp [freeSlots, hi])),
      Term.bind_congr (fun i hi => h i (by simp [freeSlots, hi]))]
  | domain constraint =>
    change constraint.bind σ ∈ M ↔ constraint.bind τ ∈ M
    rw [Term.bind_congr (fun i hi => h i (by simpa [freeSlots] using hi))]
  | call name left right =>
    change (σ left, σ right) ∈ ρ name ↔ (τ left, τ right) ∈ ρ name
    rw [h left (by simp [freeSlots]), h right (by simp [freeSlots])]
  | choice left right ihl ihr =>
    change (left.holds M ρ σ ∨ right.holds M ρ σ) ↔
      (left.holds M ρ τ ∨ right.holds M ρ τ)
    exact or_congr (ihl σ τ (fun i hi => h i (by simp [freeSlots, hi])))
      (ihr σ τ (fun i hi => h i (by simp [freeSlots, hi])))
  | both left right ihl ihr =>
    change (left.holds M ρ σ ∧ right.holds M ρ σ) ↔
      (left.holds M ρ τ ∧ right.holds M ρ τ)
    exact and_congr (ihl σ τ (fun i hi => h i (by simp [freeSlots, hi])))
      (ihr σ τ (fun i hi => h i (by simp [freeSlots, hi])))
  | hide n body ih =>
    change (∃ χ : Fin n → GTerm, body.holds M ρ (σ.enter χ)) ↔
      (∃ χ : Fin n → GTerm, body.holds M ρ (τ.enter χ))
    refine exists_congr (fun χ => ih (σ.enter χ) (τ.enter χ) ?_)
    intro i hi
    by_cases hl : i < n
    · simp [Assignment.enter, hl]
    · have hi' : i - n ∈ (.hide n body : Graph).freeSlots := by
        apply mem_freeSlots_hide.mpr
        rwa [Nat.sub_add_cancel (by omega)]
      simpa only [Assignment.enter, dite_eq_right hl] using h (i - n) hi'

/-- Project an assignment to the free slots, in the order used by the
graph's structural key. -/
def projectSlots (g : Graph) (σ : Assignment) : List GTerm :=
  g.freeSlots.map σ

theorem holds_of_projectSlots_eq (M : Interp) (ρ : Name → PRel) (g : Graph)
    {σ τ : Assignment} (h : g.projectSlots σ = g.projectSlots τ) :
    g.holds M ρ σ ↔ g.holds M ρ τ :=
  g.holds_congr M ρ σ τ (List.map_inj_left.mp h)

/-- Lift a map on an interface through a finite prefix of private slots. -/
def liftSlots (n : Nat) (f : Nat → Nat) (i : Nat) : Nat :=
  if i < n then i else f (i - n) + n

/-- Transport free slots through a map while preserving private witnesses.
The map may identify slots to impose an additional equality. -/
def renameFree (f : Nat → Nat) : Graph → Graph
  | .empty => .empty
  | .unit => .unit
  | .equation left right => .equation (left.rename f) (right.rename f)
  | .domain constraint => .domain (constraint.rename f)
  | .call n left right => .call n (f left) (f right)
  | .choice left right => .choice (renameFree f left) (renameFree f right)
  | .both left right => .both (renameFree f left) (renameFree f right)
  | .hide n body => .hide n (renameFree (liftSlots n f) body)

private theorem enter_liftSlots (σ : Assignment) (f : Nat → Nat) {n : Nat}
    (χ : Fin n → GTerm) :
    σ.enter χ ∘ liftSlots n f = Assignment.enter (σ ∘ f) χ := by
  funext i
  by_cases hi : i < n
  · simp [liftSlots, Assignment.enter, hi]
  · simp [liftSlots, hi, Assignment.enter, show ¬ f (i - n) + n < n by omega]

theorem holds_renameFree (M : Interp) (ρ : Name → PRel) (g : Graph) (σ : Assignment)
    (f : Nat → Nat) :
    (g.renameFree f).holds M ρ σ ↔ g.holds M ρ (σ ∘ f) := by
  induction g generalizing σ f with
  | empty => rfl
  | unit => rfl
  | equation => simp [renameFree, Graph.holds, Term.rename, Function.comp_def]
  | domain => simp [renameFree, Graph.holds, Term.rename, Function.comp_def]
  | call => rfl
  | choice left right ihl ihr => simp [renameFree, Graph.holds, ihl, ihr]
  | both left right ihl ihr => simp [renameFree, Graph.holds, ihl, ihr]
  | hide n body ih =>
    simp only [renameFree, Graph.holds, ih, enter_liftSlots]

/-- Transport replaces each observed slot by its image and leaves the local
slots of every existential private. -/
theorem mem_freeSlots_renameFree (g : Graph) (f : Nat → Nat) (i : Nat) :
    i ∈ (g.renameFree f).freeSlots ↔ ∃ j ∈ g.freeSlots, f j = i := by
  induction g generalizing f i with
  | empty | unit => simp [renameFree, freeSlots]
  | equation left right =>
    simp only [renameFree, freeSlots, List.mem_eraseDups, Term.vars_rename,
      ← List.map_append, List.mem_map]
  | domain constraint =>
    simp only [renameFree, freeSlots, List.mem_eraseDups, Term.vars_rename, List.mem_map]
  | call name left right =>
    simp only [renameFree, freeSlots, List.mem_eraseDups, List.mem_cons, List.not_mem_nil,
      or_false]
    grind
  | choice left right ihl ihr | both left right ihl ihr =>
    simp only [renameFree, freeSlots, List.mem_eraseDups, List.mem_append, ihl, ihr]
    grind
  | hide n body ih =>
    simp only [renameFree, mem_freeSlots_hide, ih]
    constructor
    · rintro ⟨k, hk, he⟩
      have hk' : n ≤ k := by
        by_contra! hl
        simp [liftSlots, hl] at he
        omega
      refine ⟨k - n, ?_, ?_⟩
      · simpa only [Nat.sub_add_cancel hk'] using hk
      · simp only [liftSlots, ite_eq_right (by omega : ¬ k < n), Nat.add_right_cancel_iff] at he
        exact he
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k + n, hk, by simp [liftSlots, show ¬ k + n < n by omega]⟩

/-- Restrict an assignment to the slots named by a graph's interface. Any
other free slot is existentially projected from the observed relation. -/
def assignmentsAt {I : Type} (g : Graph) (M : Interp) (ρ : Name → PRel)
    (slot : I → Nat) : Set (I → GTerm) :=
  {values | ∃ σ, (∀ i, σ (slot i) = values i) ∧ g.holds M ρ σ}

/-- The binary observation on interface slots 0 and 1. -/
def pairsAt (g : Graph) (M : Interp) (ρ : Name → PRel) : PRel :=
  {p | ∃ σ, σ 0 = p.1 ∧ σ 1 = p.2 ∧ g.holds M ρ σ}

theorem pairsAt_mono (g : Graph) (M : Interp) {ρ τ : Name → PRel} (h : ρ ≤ τ) :
    g.pairsAt M ρ ⊆ g.pairsAt M τ :=
  fun _ ⟨σ, hl, hr, hg⟩ => ⟨σ, hl, hr, holds_mono M h g σ hg⟩

end Graph

/-- One local slot for each source variable mentioned by the span. All
three parts of the span use the same map, preserving repeated variables. -/
private def spanVariables (s : Span) : List Nat :=
  (s.l.vars ++ s.r.vars ++ s.c.flatMap Term.vars).eraseDups

private def compileConstraints (slots : List Nat) : Store → Graph
  | [] => .unit
  | t :: ts => .both (.domain (t.rename slots.idxOf)) (compileConstraints slots ts)

private theorem compileConstraints_holds (M : Interp) (ρ : Name → PRel) (σ : Assignment)
    (slots : List Nat) (cs : Store) :
    (compileConstraints slots cs).holds M ρ σ ↔
      ∀ t ∈ cs, t.bind (fun i => σ (slots.idxOf i)) ∈ M := by
  induction cs with
  | nil => simp [compileConstraints, Graph.holds]
  | cons c cs ih => simp [compileConstraints, Graph.holds, Term.rename, ih]

private def compileSpan (left right : Nat) (s : Span) : Graph :=
  let slots := spanVariables s
  let n := slots.length
  .hide n (.both (.equation (.var (left + n)) (s.l.rename slots.idxOf))
    (.both (.equation (.var (right + n)) (s.r.rename slots.idxOf))
      (compileConstraints slots s.c)))

private theorem compileSpan_holds (M : Interp) (ρ : Name → PRel) (σ : Assignment)
    (left right : Nat) (s : Span) :
    (compileSpan left right s).holds M ρ σ ↔ (σ left, σ right) ∈ s.denAt M := by
  simp only [compileSpan, Graph.holds, compileConstraints_holds, Term.rename, Term.bind_bind,
    Term.bind_var, Assignment.enter_outer]
  constructor
  · rintro ⟨χ, hl, hr, hc⟩
    exact ⟨fun i => σ.enter χ ((spanVariables s).idxOf i), hl, hr, hc⟩
  · rintro ⟨τ, hl, hr, hc⟩
    let χ : Fin (spanVariables s).length → GTerm := fun j => τ ((spanVariables s).get j)
    have hlocal (t : Pat) (ht : ∀ i ∈ t.vars,
        i ∈ s.l.vars ++ s.r.vars ++ s.c.flatMap Term.vars) :
        t.bind (fun i => σ.enter χ ((spanVariables s).idxOf i)) = t.bind τ := by
      apply Term.bind_congr
      intro i hi
      have hm : i ∈ spanVariables s := List.mem_eraseDups.mpr (ht i hi)
      have hb : (spanVariables s).idxOf i < (spanVariables s).length := List.idxOf_lt_length_of_mem hm
      have henter := Assignment.enter_local σ χ ⟨(spanVariables s).idxOf i, hb⟩
      simpa only [χ, List.get_eq_getElem, List.getElem_idxOf hb] using henter
    refine ⟨χ, ?_, ?_, ?_⟩
    · rw [hlocal s.l (fun i hi => by simp [hi])]
      exact hl
    · rw [hlocal s.r (fun i hi => by simp [hi])]
      exact hr
    · intro t ht
      rw [hlocal t (fun i hi => List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, hi⟩))]
      exact hc t ht

/-- Compile into a graph whose two distinguished slots are determined by the
surrounding interface. These slots may coincide, as in a diagonal demand. -/
def compileWith (left right : Nat) : Rel → Graph
  | .zero => .empty
  | .span s => compileSpan left right s
  | .or a b => .choice (compileWith left right a) (compileWith left right b)
  | .and a b => .both (compileWith left right a) (compileWith left right b)
  | .seq a b => .hide 1 (.both (compileWith (left + 1) 0 a) (compileWith 0 (right + 1) b))
  | .conv a => compileWith right left a
  | .call n => .call n left right

/-- The span layout consumed by indexed graph implementations. -/
theorem compileWith_span_eq (left right : Nat) (s : Span) :
    let slots := (s.l.vars ++ s.r.vars ++ s.c.flatMap Term.vars).eraseDups
    let n := slots.length
    compileWith left right (.span s) =
      .hide n (.both (.equation (.var (left + n)) (s.l.rename slots.idxOf))
        (.both (.equation (.var (right + n)) (s.r.rename slots.idxOf))
          (s.c.foldr (fun c tail => .both (.domain (c.rename slots.idxOf)) tail) .unit))) := by
  have constraints (slots : List Nat) (cs : Store) :
      compileConstraints slots cs =
        cs.foldr (fun c tail => .both (.domain (c.rename slots.idxOf)) tail) .unit := by
    induction cs with
    | nil => rfl
    | cons c cs ih => simp only [compileConstraints, List.foldr_cons, ih]
  simp only [compileWith, compileSpan, spanVariables, constraints]

theorem compileWith_holds (M : Interp) (ρ : Name → PRel) (q : Rel)
    (left right : Nat) (σ : Assignment) :
    (compileWith left right q).holds M ρ σ ↔ (σ left, σ right) ∈ denoteAt M ρ q := by
  induction q generalizing left right σ with
  | zero => simp [compileWith, Graph.holds, denoteAt]
  | span s => exact compileSpan_holds M ρ σ left right s
  | or a b iha ihb =>
    simp [compileWith, Graph.holds, denoteAt, iha, ihb]
  | and a b iha ihb =>
    simp [compileWith, Graph.holds, denoteAt, iha, ihb]
  | seq a b iha ihb =>
    simp only [compileWith, Graph.holds, iha, ihb, denoteAt, PRel.comp,
      Set.mem_ofPred_eq, Assignment.enter_outer]
    constructor
    · rintro ⟨χ, ha, hb⟩
      exact ⟨σ.enter χ 0, ha, hb⟩
    · rintro ⟨m, ha, hb⟩
      refine ⟨fun _ => m, ?_, ?_⟩
      · simpa [Assignment.enter] using ha
      · simpa [Assignment.enter] using hb
  | conv a ih =>
    simp [compileWith, denoteAt, PRel.inv, ih]
  | call n => rfl

/-- Compile a binary query at the public interface. -/
def compileGraph (q : Rel) : Graph := compileWith 0 1 q

theorem compileGraph_paired (M : Interp) (ρ : Name → PRel) (q : Rel) :
    (compileGraph q).pairsAt M ρ = denoteAt M ρ q := by
  ext p
  change (∃ σ : Assignment, σ 0 = p.1 ∧ σ 1 = p.2 ∧
    (compileWith 0 1 q).holds M ρ σ) ↔ p ∈ denoteAt M ρ q
  constructor
  · rintro ⟨σ, hl, hr, hq⟩
    have h := (compileWith_holds M ρ q 0 1 σ).1 hq
    rwa [hl, hr, Prod.mk.eta] at h
  · intro h
    let σ : Assignment := fun i => if i = 0 then p.1 else p.2
    refine ⟨σ, by simp [σ], by simp [σ], (compileWith_holds M ρ q 0 1 σ).2 ?_⟩
    simpa [σ] using h

/-- Compiled definitions retain their ordered name lookup and sort
interpretation. Calls in the graph refer back to this definition table. -/
structure GraphProgram where
  defs : List (Name × Graph)
  sorts : Sorts

namespace GraphProgram

def body (P : GraphProgram) (n : Name) : Graph :=
  (P.defs.lookup n).getD .empty

def stepAt (P : GraphProgram) (M : Interp) : (Name → PRel) →o (Name → PRel) where
  toFun ρ n := (P.body n).pairsAt M ρ
  monotone' _ _ h n := (P.body n).pairsAt_mono M h

def meaningAt (P : GraphProgram) (M : Interp) : Name → PRel :=
  OrderHom.lfp (P.stepAt M)

def pairs (P : GraphProgram) (q : Graph) : PRel :=
  q.pairsAt P.sorts.interp (P.meaningAt P.sorts.interp)

end GraphProgram

def compileProgramGraph (P : Program) : GraphProgram :=
  ⟨P.defs.map fun (n, q) => (n, compileGraph q), P.sorts⟩

private theorem lookup_compileGraph (n : Name) :
    ∀ (ds : List (Name × Rel)),
      (ds.map fun (name, q) => (name, compileGraph q)).lookup n =
        (ds.lookup n).map compileGraph
  | [] => rfl
  | (name, q) :: ds => by
    simp only [List.map_cons, List.lookup_cons]
    split <;> simp [lookup_compileGraph n ds]

@[simp] theorem compileProgramGraph_body (P : Program) (n : Name) :
    (compileProgramGraph P).body n = compileGraph (P.body n) := by
  unfold compileProgramGraph GraphProgram.body ProgramOf.body
  dsimp
  rw [lookup_compileGraph]
  cases P.defs.lookup n <;> rfl

/-- The graph and source programs have the same recursive unfolding operator. -/
theorem compileProgramGraph_stepAt (P : Program) (M : Interp) :
    (compileProgramGraph P).stepAt M = P.stepAt M := by
  apply OrderHom.ext
  funext ρ n
  change ((compileProgramGraph P).body n).pairsAt M ρ = denoteAt M ρ (P.body n)
  rw [compileProgramGraph_body, compileGraph_paired]

/-- Compiled recursive calls retain the original least fixed point. -/
theorem compileProgramGraph_meaningAt (P : Program) (M : Interp) :
    (compileProgramGraph P).meaningAt M = P.meaningAt M :=
  congrArg OrderHom.lfp (compileProgramGraph_stepAt P M)

/-- Compiling the entire ordered definition table and query preserves their
ground-pair denotation in the source program's sort interpretation. -/
theorem compileProgramGraph_pairs (P : Program) (q : Rel) :
    (compileProgramGraph P).pairs (compileGraph q) = P.pairs q := by
  change (compileGraph q).pairsAt P.sorts.interp ((compileProgramGraph P).meaningAt P.sorts.interp) =
    denoteAt P.sorts.interp (P.meaningAt P.sorts.interp) q
  rw [compileProgramGraph_meaningAt, compileGraph_paired]

end RwLog.Optimized
