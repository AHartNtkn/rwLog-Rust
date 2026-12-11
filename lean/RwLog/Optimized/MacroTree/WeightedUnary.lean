import RwLog.Optimized.MacroTree.Discover
import RwLog.Optimized.MacroTree.UnarySource.Compile

/-! Exact unbounded equivalence for unary input rules with fixed unary output increments. -/

namespace RwLog.Optimized.MacroTree

structure WeightedUnary (states : Nat) where
  start : Fin states
  base : Fin states → Nat
  weight : Fin states → Nat
  next : Fin states → Fin states

namespace WeightedUnary

variable {states other : Nat}

def stateAt (machine : WeightedUnary states) (initial : Fin states) : Nat → Fin states
  | 0 => initial
  | n + 1 => machine.next (stateAt machine initial n)

private theorem stateAt_shift (machine : WeightedUnary states) (initial : Fin states) (n : Nat) :
    machine.stateAt (machine.next initial) n = machine.stateAt initial (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [stateAt, ih]

def lengthAt (machine : WeightedUnary states) (initial : Fin states) : Nat → Nat
  | 0 => machine.base initial
  | n + 1 => machine.weight initial + lengthAt machine (machine.next initial) n

theorem lengthAt_step (machine : WeightedUnary states) (initial : Fin states) (n : Nat) :
    machine.lengthAt initial (n + 1) + machine.base (machine.stateAt initial n) =
      machine.lengthAt initial n + machine.weight (machine.stateAt initial n) +
        machine.base (machine.next (machine.stateAt initial n)) := by
  induction n generalizing initial with
  | zero => simp [lengthAt, stateAt, Nat.add_comm, Nat.add_assoc]
  | succ n ih =>
    rw [← machine.stateAt_shift initial n]
    simp only [lengthAt]
    have same := ih (machine.next initial)
    simp only [lengthAt] at same
    omega

private def jointNext (left : WeightedUnary states) (right : WeightedUnary other)
    (state : Fin states × Fin other) : Fin states × Fin other := (left.next state.1, right.next state.2)

private def jointStart (left : WeightedUnary states) (right : WeightedUnary other) : Fin states × Fin other :=
  (left.start, right.start)

private def jointAt (left : WeightedUnary states) (right : WeightedUnary other) (n : Nat) : Fin states × Fin other :=
  (left.stateAt left.start n, right.stateAt right.start n)

private def reachable (left : WeightedUnary states) (right : WeightedUnary other) : Finset (Fin states × Fin other) :=
  Table.discover (SemiNaive.unary (fun state => {jointNext left right state})) {jointStart left right}

private theorem reachable_exact (left : WeightedUnary states) (right : WeightedUnary other) (state : Fin states × Fin other) :
    state ∈ reachable left right ↔ ∃ n, jointAt left right n = state := by
  let next := fun state => ({jointNext left right state} : Finset (Fin states × Fin other))
  let start := ({jointStart left right} : Finset (Fin states × Fin other))
  have closed : Table.Closed (SemiNaive.unary next) start Finset.univ := ⟨Finset.subset_univ _, Finset.subset_univ _⟩
  change state ∈ Table.discover (SemiNaive.unary next) start ↔ _
  rw [Table.discover_eq_saturate (SemiNaive.unary next) start Finset.univ closed, SemiNaive.unary_saturate_iff_reach closed]
  constructor
  · intro path
    induction path with
    | seed found => exact ⟨0, (Finset.mem_singleton.mp found).symm⟩
    | step _ found ih =>
      obtain ⟨n, rfl⟩ := ih
      exact ⟨n + 1, (Finset.mem_singleton.mp found).symm⟩
  · rintro ⟨n, rfl⟩
    induction n with
    | zero => exact .seed (Finset.mem_singleton_self _)
    | succ n ih => exact .step ih (Finset.mem_singleton_self _)

private def equalChanges (left : WeightedUnary states) (right : WeightedUnary other) (state : Fin states × Fin other) : Prop :=
  left.weight state.1 + left.base (left.next state.1) + right.base state.2 =
    right.weight state.2 + right.base (right.next state.2) + left.base state.1

private instance (left : WeightedUnary states) (right : WeightedUnary other) (state : Fin states × Fin other) :
    Decidable (equalChanges left right state) := by
  unfold equalChanges
  infer_instance

/-- Compare initial output lengths and the successive change at each reached pair of states. -/
def equivalent (left : WeightedUnary states) (right : WeightedUnary other) : Bool :=
  decide (left.base left.start = right.base right.start ∧ ∀ state ∈ reachable left right, equalChanges left right state)

theorem equivalent_exact (left : WeightedUnary states) (right : WeightedUnary other) :
    left.equivalent right = true ↔ ∀ n, left.lengthAt left.start n = right.lengthAt right.start n := by
  rw [equivalent, decide_eq_true_eq]
  constructor
  · rintro ⟨initial, each⟩ n
    induction n with
    | zero => exact initial
    | succ n ih =>
      have both := each (jointAt left right n) ((reachable_exact left right _).mpr ⟨n, rfl⟩)
      dsimp [equalChanges, jointAt] at both
      have a := lengthAt_step left left.start n
      have b := lengthAt_step right right.start n
      omega
  · intro all
    refine ⟨all 0, fun state allowed => ?_⟩
    obtain ⟨n, rfl⟩ := (reachable_exact left right state).mp allowed
    have a := lengthAt_step left left.start n
    have b := lengthAt_step right right.start n
    have now := all n
    have later := all (n + 1)
    dsimp [equalChanges, jointAt]
    omega

open Recurrence (Signature encode tower)

def topDown (machine : WeightedUnary states) (output : Signature) : Machine UnarySource.arity states 0 where
  start := machine.start
  rule
    | false, state => tower output.successor (machine.base state) (.sym output.zero)
    | true, state => tower output.successor (machine.weight state) (.var (.call (machine.next state) (0 : Fin 1) Fin.elim0))

private theorem tower_substitute {V W : Type} (symbol : Sym) (n : Nat) (tail : Term V) (values : V → Term W) :
    (tower symbol n tail).bind values = tower symbol n (tail.bind values) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tower, Term.bind, ih]

private theorem tower_encode (output : Signature) (first second : Nat) :
    tower output.successor first (encode output second) = encode output (first + second) := by
  induction first with
  | zero => simp [tower]
  | succ first ih =>
    rw [Nat.succ_add]
    exact congrArg (Term.app (.sym output.successor)) ih

theorem topDown_length (machine : WeightedUnary states) (output : Signature) (state : Fin states) (depth : Nat) :
    (machine.topDown output).evaluate (UnarySource.chain depth) state Fin.elim0 = encode output (machine.lengthAt state depth) := by
  induction depth generalizing state with
  | zero =>
    have step := Machine.evaluate_node (machine.topDown output) false Fin.elim0 state Fin.elim0
    rw [UnarySource.chain, step]
    simp only [topDown, lengthAt, tower_substitute, Term.bind, encode]
  | succ depth ih =>
    simp only [UnarySource.chain, Machine.evaluate_node, topDown, lengthAt, tower_substitute, Term.bind]
    have valuesNone : (fun i : Fin 0 => (Fin.elim0 i : Term (Fin 0)).bind (Fin.elim0 : Fin 0 → GTerm)) = Fin.elim0 :=
      funext fun i => i.elim0
    rw [valuesNone]
    change tower output.successor (machine.weight state)
      ((machine.topDown output).evaluate (UnarySource.chain depth) (machine.next state) Fin.elim0) = _
    rw [ih (machine.next state), tower_encode]

theorem equivalent_topDown_exact (left : WeightedUnary states) (right : WeightedUnary other) (output : Signature) :
    left.equivalent right = true ↔ ∀ input : Tree UnarySource.arity,
      (left.topDown output).evaluate input left.start Fin.elim0 = (right.topDown output).evaluate input right.start Fin.elim0 := by
  rw [equivalent_exact]
  constructor
  · intro lengths input
    obtain ⟨n, rfl⟩ := UnarySource.chain_complete input
    rw [topDown_length, topDown_length, lengths]
  · intro agrees n
    have same := agrees (UnarySource.chain n)
    rw [topDown_length, topDown_length] at same
    exact Recurrence.encode_injective output same

private def uniform : WeightedUnary 1 where
  start := 0
  base _ := 5
  weight _ := 2
  next _ := 0

private def alternating : WeightedUnary 2 where
  start := 0
  base state := if state = 0 then 5 else 7
  weight state := if state = 0 then 0 else 4
  next state := if state = 0 then 1 else 0

#guard uniform.equivalent alternating
#guard !(uniform.equivalent { alternating with weight := fun _ => 1 })

end WeightedUnary

end RwLog.Optimized.MacroTree
