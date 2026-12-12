import RwLog.Optimized.Graph

/-! Meaning of the Rust ground demand keys at one immutable source snapshot.
These relations specify accepted translations and exact restrictions. -/

namespace RwLog.Runtime.DemandSemantics

open Optimized

abbrev Bindings := List (Nat × GTerm)

def Holds (key : Bindings) (assignment : Assignment) : Prop :=
  ∀ binding ∈ key, assignment binding.1 = binding.2

theorem holds_subset {first second : Bindings} (sub : first ⊆ second) {σ : Assignment}
    (present : Holds second σ) : Holds first σ :=
  fun cell member => present cell (sub member)

/-- The capacity may omit optional facts. The result preserves every
requested binding and adds only facts from the supplied proved summary. -/
structure Narrowed (requested optional result : Bindings) : Prop where
  preserves : requested ⊆ result
  evidence : result ⊆ requested ++ optional

theorem narrowed_holds {requested optional result : Bindings} {σ : Assignment}
    (narrowed : Narrowed requested optional result)
    (requires : Holds requested σ) (extra : Holds optional σ) : Holds result σ := by
  intro cell found
  rcases List.mem_append.mp (narrowed.evidence found) with incoming | inferred
  · exact requires cell incoming
  · exact extra cell inferred

/-- Distinct, decoded ground terms required at the same slot certify an
empty intersection. The checked Rust arena must identify terms exactly. -/
def Clash (first second : Bindings) : Prop :=
  ∃ slot left right, (slot, left) ∈ first ∧ (slot, right) ∈ second ∧ left ≠ right

theorem clash_impossible {first second : Bindings} (conflict : Clash first second)
    {σ : Assignment} (left : Holds first σ) (right : Holds second σ) : False := by
  obtain ⟨slot, first, second, inFirst, inSecond, unequal⟩ := conflict
  exact unequal ((left (slot, first) inFirst).symm.trans (right (slot, second) inSecond))

/-- Incoming constraints are propagated to both alternatives, with the
same assignment in each retained branch. -/
theorem choice_restricted (requested : Bindings) (first second : Assignment → Prop) (σ : Assignment) :
    (Holds requested σ ∧ (first σ ∨ second σ)) ↔
      (Holds requested σ ∧ first σ) ∨ (Holds requested σ ∧ second σ) := by
  constructor
  · rintro ⟨demand, left | right⟩
    · exact Or.inl ⟨demand, left⟩
    · exact Or.inr ⟨demand, right⟩
  · rintro (⟨demand, left⟩ | ⟨demand, right⟩)
    · exact ⟨demand, Or.inl left⟩
    · exact ⟨demand, Or.inr right⟩

/-- Each branch can demand ground facts the other branch already requires.
Filtering or dropping optional facts on capacity does not change the join. -/
theorem both_restricted {requested leftFacts rightFacts leftKey rightKey : Bindings}
    (leftNarrow : Narrowed requested rightFacts leftKey)
    (rightNarrow : Narrowed requested leftFacts rightKey)
    {first second : Assignment → Prop}
    (mandatoryL : ∀ σ, first σ → Holds leftFacts σ)
    (mandatoryR : ∀ σ, second σ → Holds rightFacts σ) (σ : Assignment) :
    (Holds requested σ ∧ first σ ∧ second σ) ↔
      (Holds leftKey σ ∧ first σ) ∧ (Holds rightKey σ ∧ second σ) := by
  constructor
  · rintro ⟨demand, left, right⟩
    exact ⟨⟨narrowed_holds leftNarrow demand (mandatoryR σ right), left⟩,
      ⟨narrowed_holds rightNarrow demand (mandatoryL σ left), right⟩⟩
  · rintro ⟨⟨demand, left⟩, ⟨_, right⟩⟩
    exact ⟨holds_subset leftNarrow.preserves demand, left, right⟩

/-- Relevance filtering may remove optional bindings. It preserves their
sound implication at any assignment satisfying the producing branch. -/
theorem filtered_mandatory {all kept : Bindings} {valid : Assignment → Prop}
    (sub : kept ⊆ all) (mandatory : ∀ σ, valid σ → Holds all σ) :
    ∀ σ, valid σ → Holds kept σ :=
  fun σ present => holds_subset sub (mandatory σ present)

/-- Each retained hidden-body binding is an incoming slot shifted past the
private prefix. Checked shift overflow is outside this successful case. -/
def Shifted (count : Nat) (incoming body : Bindings) : Prop :=
  ∀ slot term, (slot, term) ∈ body ↔ ∃ parent, (parent, term) ∈ incoming ∧ slot = parent + count

theorem shifted_holds {count : Nat} {incoming body : Bindings} (shift : Shifted count incoming body)
    (σ : Assignment) (locals : Fin count → GTerm) :
    Holds body (σ.enter locals) ↔ Holds incoming σ := by
  constructor
  · intro child
    rintro ⟨slot, term⟩ parent
    have stored := child (slot + count, term) ((shift _ _).mpr ⟨slot, parent, rfl⟩)
    simpa only [Assignment.enter_outer] using stored
  · intro parent
    rintro ⟨slot, term⟩ child
    obtain ⟨outer, stored, rfl⟩ := (shift _ _).mp child
    simpa only [Assignment.enter_outer] using parent (outer, term) stored

theorem hide_restricted {count : Nat} {incoming bodyKey : Bindings} (shift : Shifted count incoming bodyKey)
    (body : Assignment → Prop) (σ : Assignment) :
    (Holds incoming σ ∧ ∃ locals : Fin count → GTerm, body (σ.enter locals)) ↔
      ∃ locals : Fin count → GTerm, Holds bodyKey (σ.enter locals) ∧ body (σ.enter locals) := by
  constructor
  · rintro ⟨demand, locals, valid⟩
    exact ⟨locals, (shifted_holds shift σ locals).mpr demand, valid⟩
  · rintro ⟨locals, demand, valid⟩
    exact ⟨(shifted_holds shift σ locals).mp demand, locals, valid⟩

/-- Caller pins can only constrain the callee at ports zero and one.
Both formal coordinates may refer to the same external slot. -/
def ProjectsCall (caller callee : Bindings) (left right : Nat) : Prop :=
  ∀ slot term, (slot, term) ∈ callee ↔
    (slot = 0 ∧ (left, term) ∈ caller) ∨ (slot = 1 ∧ (right, term) ∈ caller)

theorem projects_holds {caller callee : Bindings} {left right : Nat} {σ τ : Assignment}
    (projects : ProjectsCall caller callee left right) (demand : Holds caller σ)
    (portL : τ 0 = σ left) (portR : τ 1 = σ right) : Holds callee τ := by
  rintro ⟨slot, term⟩ present
  rcases (projects slot term).mp present with ⟨rfl, fromLeft⟩ | ⟨rfl, fromRight⟩
  · exact portL.trans (demand (left, term) fromLeft)
  · exact portR.trans (demand (right, term) fromRight)

theorem call_restricted {caller callee : Bindings} {left right : Nat} (projects : ProjectsCall caller callee left right)
    (body : Assignment → Prop) (σ : Assignment) :
    (Holds caller σ ∧ ∃ τ, τ 0 = σ left ∧ τ 1 = σ right ∧ body τ) ↔
      ∃ τ, τ 0 = σ left ∧ τ 1 = σ right ∧ Holds callee τ ∧ body τ ∧ Holds caller σ := by
  constructor
  · rintro ⟨demand, τ, portL, portR, valid⟩
    exact ⟨τ, portL, portR, projects_holds projects demand portL portR, valid, demand⟩
  · rintro ⟨τ, portL, portR, _, valid, demand⟩
    exact ⟨demand, τ, portL, portR, valid⟩

end RwLog.Runtime.DemandSemantics
