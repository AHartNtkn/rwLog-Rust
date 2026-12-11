import RwLog.Optimized.Table
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Independent finite transition systems

A transition updates one local state. Its guard depends only on that
state. The executable computes each local closure and stores one
finite factor per coordinate.
-/

namespace RwLog.Optimized.IndependentClosure

open Relation

variable {State : Type} [DecidableEq State] {width : Nat}

structure Local (State : Type) [DecidableEq State] where
  carrier : Finset State
  seed : Finset State
  next : State → Finset State
  seed_subset : seed ⊆ carrier
  next_subset : ∀ s ∈ carrier, next s ⊆ carrier

def Local.reached (system : Local State) : Finset State :=
  (Table.saturate (SemiNaive.unary system.next) system.seed system.carrier).known

theorem Local.reached_exact (system : Local State) (state : State) :
    state ∈ system.reached ↔ SemiNaive.Reach system.next system.seed state := by
  apply SemiNaive.unary_saturate_iff_reach
  refine ⟨system.seed_subset, ?_⟩
  intro next h
  obtain ⟨before, hb, hn⟩ := Finset.mem_biUnion.mp h
  exact system.next_subset before hb hn

def Step (systems : Fin width → Local State) (before after : Fin width → State) : Prop :=
  ∃ i value, value ∈ (systems i).next (before i) ∧ after = Function.update before i value

/-- A change at one coordinate preserves every other guard, and the two
local updates give the same state in either order. -/
theorem independent_updates (systems : Fin width → Local State) (before : Fin width → State)
    {i j : Fin width} (different : i ≠ j) (a b : State) :
    ((a ∈ (systems i).next (Function.update before j b i)) ↔ a ∈ (systems i).next (before i)) ∧
    ((b ∈ (systems j).next (Function.update before i a j)) ↔ b ∈ (systems j).next (before j)) ∧
    Function.update (Function.update before i a) j b =
      Function.update (Function.update before j b) i a := by
  refine ⟨by simp [different], by simp [Ne.symm different], ?_⟩
  funext k
  by_cases hi : k = i
  · subst k
    simp [different]
  · by_cases hj : k = j
    · subst k
      simp [Ne.symm different]
    · simp [hi, hj]

def Reaches (systems : Fin width → Local State) (state : Fin width → State) : Prop :=
  ∃ initial, (∀ i, initial i ∈ (systems i).seed) ∧ ReflTransGen (Step systems) initial state

private theorem local_path (system : Local State) (state : State) :
    SemiNaive.Reach system.next system.seed state ↔
      ∃ initial ∈ system.seed, ReflTransGen (fun a b => b ∈ system.next a) initial state := by
  constructor
  · intro h
    induction h with
    | seed hs => exact ⟨_, hs, .refl⟩
    | step _ hn ih =>
      obtain ⟨initial, hi, path⟩ := ih
      exact ⟨initial, hi, path.tail hn⟩
  · rintro ⟨initial, hi, path⟩
    induction path with
    | refl => exact .seed hi
    | tail _ hn ih => exact .step ih hn

private theorem project_path {systems : Fin width → Local State} {a b : Fin width → State}
    (path : ReflTransGen (Step systems) a b) (i : Fin width) :
    ReflTransGen (fun x y => y ∈ (systems i).next x) (a i) (b i) := by
  refine path.lift' (fun state => state i) ?_
  rintro before after ⟨j, value, hnext, rfl⟩
  change ReflTransGen _ (before i) ((Function.update before j value) i)
  by_cases h : i = j
  · subst j
    simpa only [Function.update_self] using ReflTransGen.single hnext
  · rw [Function.update_of_ne h]

private theorem lift_path {systems : Fin width → Local State} (i : Fin width)
    (current : Fin width → State) {last : State}
    (path : ReflTransGen (fun a b => b ∈ (systems i).next a) (current i) last) :
    ReflTransGen (Step systems) current (Function.update current i last) := by
  have h := path.lift (p := Step systems) (Function.update current i) (by
    intro before after hstep
    change Step systems (Function.update current i before) (Function.update current i after)
    refine ⟨i, after, ?_, ?_⟩
    · simpa only [Function.update_self] using hstep
    · simp)
  change ReflTransGen (Step systems) (Function.update current i (current i))
    (Function.update current i last) at h
  simpa only [Function.update_eq_self] using h

private theorem assemble_paths {systems : Fin width → Local State} {initial final : Fin width → State}
    (path : ∀ i, ReflTransGen (fun a b => b ∈ (systems i).next a) (initial i) (final i)) :
    ReflTransGen (Step systems) initial final := by
  have next (done : Finset (Fin width)) :
      ∃ state, ReflTransGen (Step systems) initial state ∧
        ∀ i, state i = if i ∈ done then final i else initial i := by
    induction done using Finset.induction_on with
    | empty => exact ⟨initial, .refl, by simp⟩
    | @insert i done hi ih =>
      obtain ⟨state, hs, hstate⟩ := ih
      have he : state i = initial i := by simpa [hi] using hstate i
      have hp : ReflTransGen (fun a b => b ∈ (systems i).next a) (state i) (final i) := he ▸ path i
      refine ⟨Function.update state i (final i), hs.trans (lift_path i state hp), ?_⟩
      intro j
      by_cases hj : j = i
      · subst j
        simp
      · simp [Finset.mem_insert, hj, hstate]
  obtain ⟨state, hs, hstate⟩ := next Finset.univ
  have he : state = final := funext fun i => by simpa using hstate i
  exact he ▸ hs

theorem reaches_iff_factors (systems : Fin width → Local State) (state : Fin width → State) :
    Reaches systems state ↔ ∀ i, state i ∈ (systems i).reached := by
  constructor
  · rintro ⟨initial, hi, path⟩ i
    exact ((systems i).reached_exact _).mpr ((local_path _ _).mpr ⟨_, hi i, project_path path i⟩)
  · intro h
    have paths : ∀ i, ∃ initial ∈ (systems i).seed,
        ReflTransGen (fun a b => b ∈ (systems i).next a) initial (state i) :=
      fun i => (local_path _ _).mp (((systems i).reached_exact _).mp (h i))
    choose initial hi path using paths
    exact ⟨initial, hi, assemble_paths path⟩

def compile (systems : Fin width → Local State) : Vector (Finset State) width :=
  Vector.ofFn fun i => (systems i).reached

def accepts (report : Vector (Finset State) width) (state : Fin width → State) : Bool :=
  (List.finRange width).all fun i => decide (state i ∈ report[i])

theorem accepts_compile (systems : Fin width → Local State) (state : Fin width → State) :
    accepts (compile systems) state = true ↔ Reaches systems state := by
  simp [accepts, compile, reaches_iff_factors]

def storedStates (report : Vector (Finset State) width) : Nat :=
  ∑ i : Fin width, report[i].card

def setBit : Local Bool where
  carrier := {false, true}
  seed := {false}
  next := fun bit => if bit then ∅ else {true}
  seed_subset := by simp
  next_subset := by
    intro bit _
    cases bit <;> simp

theorem setBit_reached (bit : Bool) : bit ∈ setBit.reached := by
  apply (setBit.reached_exact bit).mpr
  cases bit
  · exact .seed (by decide)
  · exact .step (.seed (f := false) (by decide)) (by decide)

theorem all_boolean_endpoints (state : Fin width → Bool) :
    Reaches (fun _ => setBit) state :=
  (reaches_iff_factors _ _).mpr fun i => setBit_reached (state i)

theorem boolean_endpoint_count (width : Nat) : Fintype.card (Fin width → Bool) = 2 ^ width := by
  rw [Fintype.card_pi_const, Fintype.card_bool]

theorem boolean_storedStates (width : Nat) :
    storedStates (compile (width := width) fun _ => setBit) = 2 * width := by
  have h : setBit.reached = {false, true} := by
    ext bit
    cases bit <;> simp [setBit_reached]
  simp [storedStates, compile, h, Nat.mul_comm]

#guard accepts (compile (width := 8) fun _ => setBit) (fun i => i.val % 2 == 0)
#guard storedStates (compile (width := 48) fun _ => setBit) == 96

end RwLog.Optimized.IndependentClosure
