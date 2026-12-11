import RwLog.Optimized.Table
import RwLog.Trusted.Semantics
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Prod

/-!
# Deterministic bottom-up tree automata

An automaton reads the source's symbols and binary applications. Each
tracked symbol has a transition and all other symbols share one transition.
Applications use both child states. Finite reachability starts with
realizable symbol classes and processes newly enabled ordered child pairs.
-/

namespace RwLog.Optimized.TreeAutomata

/-- Choose a concrete representative of the untracked class. -/
def freshSymbol (tracked : Finset Sym) : Sym :=
  String.ofList (List.replicate (tracked.sup String.length + 1) 'x')

@[simp] theorem freshSymbol_not_mem (tracked : Finset Sym) :
    freshSymbol tracked ∉ tracked := by
  intro h
  have hlen : (freshSymbol tracked).length ≤ tracked.sup String.length := Finset.le_sup h
  simp only [freshSymbol, String.length_ofList, List.length_replicate] at hlen
  omega

structure Automaton (State : Type) where
  tracked : Finset Sym
  atom : Option {name // name ∈ tracked} → State
  apply : State → State → State
  accepting : State → Bool

namespace Automaton

variable {State : Type} (a : Automaton State)

/-- Membership in the finite key set determines the exact symbol class. -/
def symbolClass (name : Sym) : Option {name // name ∈ a.tracked} :=
  if h : name ∈ a.tracked then some ⟨name, h⟩ else none

def symbol (name : Sym) : State :=
  a.atom (a.symbolClass name)

theorem symbol_tracked {name : Sym} (h : name ∈ a.tracked) :
    a.symbol name = a.atom (some ⟨name, h⟩) := by simp [symbol, symbolClass, h]

theorem symbol_untracked {name : Sym} (h : name ∉ a.tracked) :
    a.symbol name = a.atom none := by simp [symbol, symbolClass, h]

def run (a : Automaton State) : GTerm → State
  | .var impossible => nomatch impossible
  | .sym name => a.symbol name
  | .app left right => a.apply (run a left) (run a right)

def accepts (term : GTerm) : Bool :=
  a.accepting (a.run term)

def language : Set GTerm :=
  {term | a.accepts term = true}

section Finite

variable [DecidableEq State]

def seeds : Finset State :=
  insert (a.atom none) (a.tracked.attach.image fun name => a.atom (some name))

theorem mem_seeds (state : State) : state ∈ a.seeds ↔ ∃ name, a.symbol name = state := by
  unfold seeds
  constructor
  · intro hm
    rcases Finset.mem_insert.mp hm with rfl | ht
    · exact ⟨freshSymbol a.tracked, a.symbol_untracked (freshSymbol_not_mem _)⟩
    · obtain ⟨name, _, rfl⟩ := Finset.mem_image.mp ht
      exact ⟨name.val, a.symbol_tracked name.property⟩
  · rintro ⟨name, rfl⟩
    by_cases h : name ∈ a.tracked
    · rw [a.symbol_tracked h]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨name, h⟩, by simp, rfl⟩)
    · rw [a.symbol_untracked h]
      exact Finset.mem_insert_self _ _

/-- A pair is new when its first child is new or when only its second child
is new. Processed and pending generations give disjoint cases. -/
def deltaPairs (old fresh : Finset State) : Finset (State × State) :=
  (fresh ×ˢ (old ∪ fresh)) ∪ (old ×ˢ fresh)

theorem allPairs_eq (old fresh : Finset State) :
    (old ∪ fresh) ×ˢ (old ∪ fresh) = (old ×ˢ old) ∪ deltaPairs old fresh := by
  ext pair
  simp only [deltaPairs, Finset.mem_product, Finset.mem_union]
  tauto

theorem deltaPairs_disjoint {old fresh : Finset State} (h : Disjoint old fresh) :
    Disjoint (fresh ×ˢ (old ∪ fresh)) (old ×ˢ fresh) := by
  refine Finset.disjoint_left.mpr ?_
  intro pair hf ho
  exact (Finset.disjoint_left.mp h) (Finset.mem_product.mp ho).1 (Finset.mem_product.mp hf).1

/-- Compute consequences of the new ordered child-state pairs. -/
def transfer : SemiNaive State where
  full known := (known ×ˢ known).image fun pair => a.apply pair.1 pair.2
  delta old fresh := (deltaPairs old fresh).image fun pair => a.apply pair.1 pair.2
  mono := by
    intro old fresh h
    apply Finset.image_mono
    intro pair hp
    obtain ⟨hl, hr⟩ := Finset.mem_product.mp hp
    exact Finset.mem_product.mpr ⟨h hl, h hr⟩
  exact_delta old fresh := by rw [allPairs_eq, Finset.image_union]

theorem mem_transfer (states : Finset State) (state : State) :
    state ∈ a.transfer.full states ↔ ∃ left ∈ states, ∃ right ∈ states, a.apply left right = state := by
  constructor
  · intro h
    obtain ⟨⟨left, right⟩, hp, he⟩ := Finset.mem_image.mp h
    obtain ⟨hl, hr⟩ := Finset.mem_product.mp hp
    exact ⟨left, hl, right, hr, he⟩
  · rintro ⟨left, hl, right, hr, rfl⟩
    exact Finset.mem_image.mpr ⟨(left, right), Finset.mem_product.mpr ⟨hl, hr⟩, rfl⟩

private theorem oldPairs_disjoint_deltaPairs {old fresh : Finset State}
    (h : Disjoint old fresh) : Disjoint (old ×ˢ old) (deltaPairs old fresh) := by
  refine Finset.disjoint_left.mpr ?_
  intro pair hp hd
  obtain ⟨hl, hr⟩ := Finset.mem_product.mp hp
  rcases Finset.mem_union.mp hd with hf | hf
  · exact (Finset.disjoint_left.mp h) hl (Finset.mem_product.mp hf).1
  · exact (Finset.disjoint_left.mp h) hr (Finset.mem_product.mp hf).2

/-- Count application transitions attempted by each nonempty generation.
Set union, image deduplication and symbol lookup have separate costs. -/
def applicationAttempts (a : Automaton State) : Nat → Table State → Nat
  | 0, _ => 0
  | n + 1, table =>
    if table.pending = ∅ then 0
    else (deltaPairs table.processed table.pending).card +
      applicationAttempts a n (table.advance a.transfer)

private theorem applicationAttempts_telescope (fuel : Nat) (table : Table State)
    (hi : Table.Invariant a.transfer a.seeds table) :
    a.applicationAttempts fuel table + table.processed.card ^ 2 =
      (table.run a.transfer fuel).processed.card ^ 2 := by
  induction fuel generalizing table with
  | zero => simp [applicationAttempts, Table.run]
  | succ fuel ih =>
    by_cases done : table.pending = ∅
    · simp [applicationAttempts, Table.run, done]
    · simp only [applicationAttempts, Table.run, done, ite_false]
      have hcard := congrArg Finset.card (allPairs_eq table.processed table.pending)
      rw [Finset.card_product, Finset.card_union_of_disjoint (oldPairs_disjoint_deltaPairs hi.disjoint),
        Finset.card_product] at hcard
      have hstep : (deltaPairs table.processed table.pending).card + table.processed.card ^ 2 =
          (table.advance a.transfer).processed.card ^ 2 := by
        simpa only [Table.advance, Table.known, pow_two, Nat.add_comm] using hcard.symm
      have hrest := ih _ hi.advance
      omega

variable [Fintype State]

private theorem carrier_closed : Table.Closed a.transfer a.seeds Finset.univ :=
  ⟨Finset.subset_univ _, Finset.subset_univ _⟩

def reachable : Finset State :=
  (Table.saturate a.transfer a.seeds Finset.univ).known

theorem mem_reachable (state : State) :
    state ∈ a.reachable ↔ ∃ term, a.run term = state := by
  unfold reachable
  refine Table.mem_saturate_iff a.carrier_closed (fun q => ∃ t, a.run t = q) ?_ ?_ ?_ state
  · intro q h
    obtain ⟨name, he⟩ := (a.mem_seeds q).mp h
    exact ⟨.sym name, he⟩
  · intro states hs q hq
    obtain ⟨left, hl, right, hr, rfl⟩ := (a.mem_transfer states q).mp hq
    obtain ⟨l, rfl⟩ := hs left hl
    obtain ⟨r, rfl⟩ := hs right hr
    exact ⟨.app l r, rfl⟩
  · rintro closed h q ⟨term, rfl⟩
    induction term with
    | var impossible => nomatch impossible
    | sym name =>
      exact h.1 ((a.mem_seeds (a.symbol name)).mpr ⟨name, rfl⟩)
    | app left right hl hr =>
      exact h.2 ((a.mem_transfer closed _).mpr ⟨a.run left, hl, a.run right, hr, rfl⟩)

theorem reachable_card_le : a.reachable.card ≤ Fintype.card State :=
  Finset.card_le_univ _

/-- A completed run attempts each ordered pair of reachable states once. -/
theorem saturation_applicationAttempts :
    a.applicationAttempts (Fintype.card State) (Table.initial a.transfer a.seeds) =
      a.reachable.card ^ 2 := by
  have done := Table.saturate_done a.carrier_closed
  have ht := a.applicationAttempts_telescope (Fintype.card State) (Table.initial a.transfer a.seeds)
    (Table.initial_invariant _ _)
  change a.applicationAttempts (Fintype.card State) (Table.initial a.transfer a.seeds) +
    (Table.initial a.transfer a.seeds).processed.card ^ 2 =
      (Table.saturate a.transfer a.seeds Finset.univ).processed.card ^ 2 at ht
  have hreachable : a.reachable = (Table.saturate a.transfer a.seeds Finset.univ).processed := by
    simp [reachable, Table.known, done]
  simpa [hreachable, Table.initial] using ht

theorem saturation_applicationAttempts_le :
    a.applicationAttempts (Fintype.card State) (Table.initial a.transfer a.seeds) ≤
      (Fintype.card State) ^ 2 := by
  rw [a.saturation_applicationAttempts]
  exact Nat.pow_le_pow_left a.reachable_card_le 2

end Finite

end Automaton

end RwLog.Optimized.TreeAutomata
