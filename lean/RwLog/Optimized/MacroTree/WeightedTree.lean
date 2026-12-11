import RwLog.Optimized.MacroTreeEmpty

/-!
# Signed weight on ranked input trees

Keep up to two distinct witnessed weights per automaton state. The
transition depends only on child states, so changing one child weight
translates the total by the same nonzero difference. Saturation therefore
preserves whether an accepting state can have nonzero total weight.
-/

namespace RwLog.Optimized.MacroTree
open scoped BigOperators

structure WeightedTree {Label : Type} (arity : Label → Nat) (State : Type) where
  automaton : BottomUp arity State
  localWeight : (label : Label) → (Fin (arity label) → State) → Int

namespace WeightedTree

variable {Label State : Type} {arity : Label → Nat}
variable (machine : WeightedTree arity State)

def combine (label : Label) (children : Fin (arity label) → State × Int) : State × Int :=
  let states := fun i => (children i).1
  (machine.automaton.transition label states,
    machine.localWeight label states + ∑ i, (children i).2)

def evaluate (tree : Tree arity) : State × Int := tree.fold machine.combine

@[simp] theorem evaluate_node (label : Label) (children : Fin (arity label) → Tree arity) :
    machine.evaluate (.node label children) = machine.combine label (fun i => machine.evaluate (children i)) := by
  simp only [evaluate, Tree.fold_node]

@[simp] theorem evaluate_state (tree : Tree arity) : (machine.evaluate tree).1 = machine.automaton.run tree := by
  induction tree with
  | node label children ih =>
    simp only [evaluate_node, combine, BottomUp.run, Tree.fold_node] at ih ⊢
    exact congrArg (machine.automaton.transition label) (funext ih)

@[simp] theorem evaluate_weight_node (label : Label) (children : Fin (arity label) → Tree arity) :
    (machine.evaluate (.node label children)).2 =
      machine.localWeight label (fun i => machine.automaton.run (children i)) +
        ∑ i, (machine.evaluate (children i)).2 := by
  simp only [evaluate_node, combine, evaluate_state]

private def tuples {A : Type} (entries : List A) : (n : Nat) → List (Fin n → A)
  | 0 => [Fin.elim0]
  | n + 1 => entries.flatMap fun a => (tuples entries n).map (Fin.cons a)

private theorem mem_tuples {A : Type} (entries : List A) (n : Nat) (values : Fin n → A) :
    values ∈ tuples entries n ↔ ∀ i, values i ∈ entries := by
  induction n with
  | zero =>
    have equal : values = Fin.elim0 := funext fun i => i.elim0
    subst values
    simp [tuples]
  | succ n ih =>
    simp only [tuples, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨a, ha, rest, hm, rfl⟩
      exact Fin.cases (by simpa using ha) (fun i => by simpa using (ih rest).mp hm i)
    · intro all
      exact ⟨values 0, all 0, Fin.tail values,
        (ih _).mpr fun i => all i.succ, Fin.cons_self_tail values⟩

private theorem tuples_length {A : Type} (entries : List A) (n : Nat) :
    (tuples entries n).length = entries.length ^ n := by
  induction n with
  | zero => simp [tuples]
  | succ n ih =>
    simp only [tuples, List.length_flatMap, List.length_map, ih, List.map_const', List.sum_replicate_nat]
    rw [Nat.pow_succ, Nat.mul_comm]

abbrev Records (State : Type) := List (State × Int)

def candidates (symbols : List Label) (records : Records State) : Records State :=
  symbols.flatMap fun label => (tuples records (arity label)).map (machine.combine label)

theorem mem_candidates (symbols : List Label) (records : Records State) (fact : State × Int) :
    fact ∈ machine.candidates symbols records ↔ ∃ label ∈ symbols, ∃ children : Fin (arity label) → State × Int,
      (∀ i, children i ∈ records) ∧ machine.combine label children = fact := by
  simp only [candidates, List.mem_flatMap, List.mem_map, mem_tuples]

/-- One generation tries all retained child choices, including the empty
tuple for each nullary constructor. -/
theorem candidates_length (symbols : List Label) (records : Records State) :
    (machine.candidates symbols records).length =
      (symbols.map (fun label => records.length ^ arity label)).sum := by
  simp only [candidates, List.length_flatMap, List.length_map, tuples_length]

variable [DecidableEq State]

def weightsAt (records : Records State) (state : State) : Finset (State × Int) :=
  records.toFinset.filter (fun fact => fact.1 = state)

@[simp] theorem mem_weightsAt {records : Records State} {state : State} {fact : State × Int} :
    fact ∈ weightsAt records state ↔ fact ∈ records ∧ fact.1 = state := by
  simp only [weightsAt, Finset.mem_filter, List.mem_toFinset]

def Covers (records : Records State) (fact : State × Int) : Prop :=
  fact ∈ records ∨ 2 ≤ (weightsAt records fact.1).card

private theorem covers_mono {old new : Records State} (h : old ⊆ new) {fact : State × Int} :
    Covers old fact → Covers new fact := by
  rintro (hit | two)
  · exact Or.inl (h hit)
  · exact Or.inr (two.trans (Finset.card_le_card fun a ha =>
      mem_weightsAt.mpr ⟨h (mem_weightsAt.mp ha).1, (mem_weightsAt.mp ha).2⟩))

private theorem hasTwo {records : Records State} {state : State}
    (h : 2 ≤ (weightsAt records state).card) :
    ∃ a b : Int, (state, a) ∈ records ∧ (state, b) ∈ records ∧ a ≠ b := by
  obtain ⟨⟨q, a⟩, ha, ⟨r, b⟩, hb, hd⟩ := Finset.one_lt_card.mp h
  obtain ⟨qa, rfl⟩ := mem_weightsAt.mp ha
  obtain ⟨rb, rfl⟩ := mem_weightsAt.mp hb
  exact ⟨a, b, qa, rb, fun equal => hd (Prod.ext rfl equal)⟩

private theorem covered_two {records : Records State} {state : State} {a b : Int}
    (ha : Covers records (state, a)) (hb : Covers records (state, b)) (hd : a ≠ b) :
    2 ≤ (weightsAt records state).card := by
  rcases ha with aHit | two
  · rcases hb with bHit | two
    · exact Finset.one_lt_card.mpr ⟨(state, a), mem_weightsAt.mpr ⟨aHit, rfl⟩,
        (state, b), mem_weightsAt.mpr ⟨bHit, rfl⟩, fun h => hd (congrArg Prod.snd h)⟩
    · exact two
  · exact two

/-- Every state owns at most two distinct signed weights. -/
def WellSized (records : Records State) : Prop :=
  records.Nodup ∧ ∀ state, (weightsAt records state).card ≤ 2

def admit (records : Records State) (fact : State × Int) : Records State :=
  if fact ∈ records ∨ 2 ≤ (weightsAt records fact.1).card then records else fact :: records

private theorem admit_sublist (records : Records State) (fact : State × Int) :
    List.Sublist records (admit records fact) := by
  unfold admit
  split
  · exact List.Sublist.refl _
  · exact (List.Sublist.refl _).cons _

private theorem admit_covers (records : Records State) (fact : State × Int) :
    Covers (admit records fact) fact := by
  unfold admit
  split
  · assumption
  · exact Or.inl (List.mem_cons_self ..)

private theorem admit_sized {records : Records State} (size : WellSized records) (fact : State × Int) :
    WellSized (admit records fact) := by
  unfold admit
  split
  · exact size
  · rename_i declined
    have fresh : fact ∉ records := fun h => declined (Or.inl h)
    have below : (weightsAt records fact.1).card < 2 := Nat.lt_of_not_ge (fun h => declined (Or.inr h))
    refine ⟨List.nodup_cons.mpr ⟨fresh, size.1⟩, fun q => ?_⟩
    unfold weightsAt
    rw [List.toFinset_cons, Finset.filter_insert]
    by_cases key : fact.1 = q
    · subst q
      rw [ite_eq_left rfl]
      exact (Finset.card_insert_le _ _).trans (by unfold weightsAt at below; omega)
    · rw [ite_eq_right key]
      exact size.2 q

def admitAll : Records State → Records State → Records State
  | [], records => records
  | fact :: rest, records => admitAll rest (admit records fact)

private theorem admitAll_sublist (facts records : Records State) :
    List.Sublist records (admitAll facts records) := by
  induction facts generalizing records with
  | nil => exact List.Sublist.refl _
  | cons fact rest ih => exact (admit_sublist records fact).trans (ih (admit records fact))

private theorem admitAll_sized (facts : Records State) {records : Records State} (size : WellSized records) :
    WellSized (admitAll facts records) := by
  induction facts generalizing records with
  | nil => exact size
  | cons fact rest ih => exact ih (admit_sized size fact)

private theorem admitAll_covers (facts records : Records State) {fact : State × Int} (h : fact ∈ facts) :
    Covers (admitAll facts records) fact := by
  induction facts generalizing records with
  | nil => contradiction
  | cons first rest ih =>
    rcases List.mem_cons.mp h with rfl | later
    · exact covers_mono (admitAll_sublist rest (admit records fact)).subset (admit_covers records fact)
    · exact ih (admit records first) later

def Sound (records : Records State) : Prop :=
  ∀ fact ∈ records, ∃ tree, machine.evaluate tree = fact

omit [DecidableEq State] in
private theorem candidates_sound (symbols : List Label) {records : Records State} (sound : machine.Sound records) :
    machine.Sound (machine.candidates symbols records) := by
  intro fact h
  obtain ⟨label, _, values, hvalues, rfl⟩ := (machine.mem_candidates symbols records fact).mp h
  have witnesses (i) : ∃ tree, machine.evaluate tree = values i := sound _ (hvalues i)
  choose children equal using witnesses
  exact ⟨.node label children, (machine.evaluate_node label children).trans
    (congrArg (machine.combine label) (funext equal))⟩

private theorem admitAll_sound {facts records : Records State}
    (incoming : machine.Sound facts) (old : machine.Sound records) : machine.Sound (admitAll facts records) := by
  induction facts generalizing records with
  | nil => exact old
  | cons fact rest ih =>
    apply ih (fun a h => incoming a (List.mem_cons_of_mem _ h))
    unfold admit
    split
    · exact old
    · intro a h
      rcases List.mem_cons.mp h with rfl | previous
      · exact incoming a (List.mem_cons_self ..)
      · exact old a previous

def advance (symbols : List Label) (records : Records State) : Records State :=
  admitAll (machine.candidates symbols records) records

def Closed (symbols : List Label) (records : Records State) : Prop :=
  ∀ fact ∈ machine.candidates symbols records, Covers records fact

private theorem closed_of_sameLength (symbols : List Label) (records : Records State)
    (h : (machine.advance symbols records).length = records.length) : machine.Closed symbols records := by
  have equal := (admitAll_sublist (machine.candidates symbols records) records).eq_of_length h.symm
  intro fact hf
  have covered := admitAll_covers (machine.candidates symbols records) records hf
  exact equal.symm ▸ covered

def saturate (symbols : List Label) : Nat → Records State → Records State
  | 0, records => records
  | n + 1, records =>
    let next := machine.advance symbols records
    if next.length = records.length then records else saturate symbols n next

private theorem saturate_sound (symbols : List Label) (fuel : Nat) {records : Records State}
    (old : machine.Sound records) : machine.Sound (machine.saturate symbols fuel records) := by
  induction fuel generalizing records with
  | zero => exact old
  | succ n ih =>
    rw [saturate]
    split
    · exact old
    · exact ih (machine.admitAll_sound (machine.candidates_sound symbols old) old)

variable [Fintype State]

/-- The number of retained facts bounds all strict growth rounds. -/
theorem records_bound {records : Records State} (size : WellSized records) :
    records.length ≤ 2 * Fintype.card State := by
  rw [← List.toFinset_card_of_nodup size.1, Finset.card_eq_sum_card_fiberwise
    (f := Prod.fst) (t := Finset.univ) (fun x _ => Finset.mem_univ x.1)]
  calc
    (∑ q : State, (weightsAt records q).card) ≤ ∑ _q : State, 2 := Finset.sum_le_sum fun q _ => size.2 q
    _ = 2 * Fintype.card State := by simp [Nat.mul_comm]

private theorem saturate_closed (symbols : List Label) (fuel : Nat) {records : Records State}
    (size : WellSized records) (enough : 2 * Fintype.card State ≤ records.length + fuel) :
    machine.Closed symbols (machine.saturate symbols fuel records) := by
  induction fuel generalizing records with
  | zero =>
    have after := records_bound (admitAll_sized (machine.candidates symbols records) size)
    have longer : records.length ≤ (machine.advance symbols records).length :=
      (admitAll_sublist (machine.candidates symbols records) records).length_le
    exact machine.closed_of_sameLength symbols records (by unfold advance at longer ⊢; omega)
  | succ n ih =>
    rw [saturate]
    split
    · rename_i same
      exact machine.closed_of_sameLength symbols records same
    · rename_i grew
      have longer : records.length ≤ (machine.advance symbols records).length :=
        (admitAll_sublist (machine.candidates symbols records) records).length_le
      have different : (machine.advance symbols records).length ≠ records.length := grew
      have remaining : 2 * Fintype.card State ≤ (machine.advance symbols records).length + n := by omega
      exact ih (admitAll_sized (machine.candidates symbols records) size) remaining

omit [Fintype State] in
private theorem saturate_sized (symbols : List Label) (fuel : Nat) {records : Records State}
    (size : WellSized records) : WellSized (machine.saturate symbols fuel records) := by
  induction fuel generalizing records with
  | zero => exact size
  | succ n ih =>
    rw [saturate]
    split
    · exact size
    · exact ih (admitAll_sized (machine.candidates symbols records) size)

def retained (symbols : List Label) : Records State :=
  machine.saturate symbols (2 * Fintype.card State) []

omit [Fintype State] in
private theorem empty_sized : WellSized ([] : Records State) := by
  simp [WellSized, weightsAt]

theorem retained_sized (symbols : List Label) : WellSized (machine.retained symbols) :=
  machine.saturate_sized symbols _ empty_sized

theorem retained_sound (symbols : List Label) : machine.Sound (machine.retained symbols) :=
  machine.saturate_sound symbols _ (by simp [Sound])

theorem retained_closed (symbols : List Label) : machine.Closed symbols (machine.retained symbols) :=
  machine.saturate_closed symbols _ empty_sized (by simp)


omit [DecidableEq State] [Fintype State] in
private theorem sum_update {n : Nat} (weights : Fin n → Int) (slot : Fin n) (w : Int) :
    (∑ i, Function.update weights slot w i) = w + ∑ i ∈ Finset.univ.erase slot, weights i := by
  rw [← Finset.add_sum_erase Finset.univ (Function.update weights slot w) (Finset.mem_univ slot),
    Function.update_self]
  exact congrArg (w + ·) (Finset.sum_congr rfl fun i hi =>
    Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _)

omit [Fintype State] in
private theorem combine_covered {symbols : List Label} {records : Records State}
    (closed : machine.Closed symbols records) (label : Label) (symbol : label ∈ symbols)
    (children : Fin (arity label) → State × Int) (covered : ∀ i, Covers records (children i)) :
    Covers records (machine.combine label children) := by
  by_cases all : ∀ i, children i ∈ records
  · exact closed _ ((machine.mem_candidates symbols records _).mpr ⟨label, symbol, children, all, rfl⟩)
  · obtain ⟨slot, missing⟩ := not_forall.mp all
    obtain ⟨a, b, ha, hb, diff⟩ := hasTwo ((covered slot).resolve_left missing)
    have existsStored (i) : ∃ w : Int, ((children i).1, w) ∈ records := by
      rcases covered i with present | two
      · exact ⟨(children i).2, present⟩
      · obtain ⟨first, _, witness, _, _⟩ := hasTwo two
        exact ⟨first, witness⟩
    choose stored hstored using existsStored
    let alternative (w : Int) (i : Fin (arity label)) : State × Int :=
      ((children i).1, Function.update stored slot w i)
    have alternativeCovered (w : Int) (hw : ((children slot).1, w) ∈ records) :
        Covers records (machine.combine label (alternative w)) := by
      apply closed
      refine (machine.mem_candidates symbols records _).mpr ⟨label, symbol, alternative w, fun i => ?_, rfl⟩
      by_cases atSlot : i = slot
      · subst i
        simpa only [alternative, Function.update_self] using hw
      · simpa only [alternative, Function.update_of_ne atSlot] using hstored i
    have resultsDiffer : (machine.combine label (alternative a)).2 ≠ (machine.combine label (alternative b)).2 := by
      simp only [combine, alternative, sum_update]
      omega
    exact Or.inr (covered_two (alternativeCovered a ha) (alternativeCovered b hb) resultsDiffer)

omit [Fintype State] in
theorem closed_covers {symbols : List Label} {records : Records State}
    (complete : ∀ label, label ∈ symbols) (closed : machine.Closed symbols records) (tree : Tree arity) :
    Covers records (machine.evaluate tree) := by
  induction tree with
  | node label children ih =>
    rw [evaluate_node]
    exact machine.combine_covered closed label (complete label) (fun i => machine.evaluate (children i)) ih

theorem retained_covers (symbols : List Label) (complete : ∀ label, label ∈ symbols) (tree : Tree arity) :
    Covers (machine.retained symbols) (machine.evaluate tree) :=
  machine.closed_covers complete (machine.retained_closed symbols) tree

def hasNonzero (symbols : List Label) : Bool :=
  (machine.retained symbols).any (fun fact => machine.automaton.accepting fact.1 && decide (fact.2 ≠ 0))

theorem hasNonzero_exact (symbols : List Label) (complete : ∀ label, label ∈ symbols) :
    machine.hasNonzero symbols = true ↔ ∃ tree : Tree arity,
      machine.automaton.accepts tree = true ∧ (machine.evaluate tree).2 ≠ 0 := by
  rw [hasNonzero, List.any_eq_true]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨fact, member, accepted, nonzero⟩
    obtain ⟨tree, equal⟩ := machine.retained_sound symbols fact member
    refine ⟨tree, ?_, by rw [equal]; exact nonzero⟩
    exact (congrArg machine.automaton.accepting ((machine.evaluate_state tree).symm)).trans
      (by rw [equal]; exact accepted)
  · rintro ⟨tree, accepted, nonzero⟩
    have rootAccepted : machine.automaton.accepting (machine.evaluate tree).1 = true := by
      rw [evaluate_state]
      exact accepted
    rcases machine.retained_covers symbols complete tree with hit | two
    · exact ⟨machine.evaluate tree, hit, rootAccepted, nonzero⟩
    · obtain ⟨a, b, ha, hb, diff⟩ := hasTwo two
      by_cases aZero : a = 0
      · exact ⟨((machine.evaluate tree).1, b), hb, rootAccepted, fun bZero => diff (aZero.trans bZero.symm)⟩
      · exact ⟨((machine.evaluate tree).1, a), ha, rootAccepted, aZero⟩

theorem all_accepted_zero_exact (symbols : List Label) (complete : ∀ label, label ∈ symbols) :
    machine.hasNonzero symbols = false ↔ ∀ tree : Tree arity,
      machine.automaton.accepts tree = true → (machine.evaluate tree).2 = 0 := by
  rw [← Bool.not_eq_true, machine.hasNonzero_exact symbols complete]
  constructor
  · intro none tree accepts
    by_contra different
    exact none ⟨tree, accepts, different⟩
  · rintro all ⟨tree, accepts, different⟩
    exact different (all tree accepts)

private def exampleRank (symbol : Fin 3) : Nat := if symbol = 2 then 2 else 0

private def exampleSymbols : List (Fin 3) := List.finRange 3

private def exampleWeight (symbol : Fin 3) {A : Type} (_children : Fin (exampleRank symbol) → A) : Int :=
  if symbol = 0 then 1 else if symbol = 1 then -1 else 0

private def anyFork : WeightedTree exampleRank Bool where
  automaton := ⟨fun symbol _ => decide (symbol = 2), id⟩
  localWeight := fun symbol children => exampleWeight symbol children

private def balancedFork : WeightedTree exampleRank (Fin 4) where
  automaton :=
    { transition := fun symbol children =>
        if fork : symbol = 2 then
          let l := children ⟨0, by rw [fork]; decide⟩
          let r := children ⟨1, by rw [fork]; decide⟩
          if (l = 0 ∧ r = 1) ∨ (l = 2 ∧ r = 2) then 2 else 3
        else if symbol = 0 then 0 else 1
      accepting := fun state => decide (state = 2) }
  localWeight := fun symbol children => exampleWeight symbol children

private def positiveLeaf : Tree exampleRank := .node 0 Fin.elim0
private def negativeLeaf : Tree exampleRank := .node 1 Fin.elim0
private def fork (l r : Tree exampleRank) : Tree exampleRank := .node 2 (fun i => if i.val = 0 then l else r)

private def balancedTree : Tree exampleRank :=
  fork (fork positiveLeaf negativeLeaf) (fork positiveLeaf negativeLeaf)

private def unbalancedTree : Tree exampleRank :=
  fork (fork positiveLeaf positiveLeaf) (fork positiveLeaf negativeLeaf)

#guard balancedFork.automaton.accepts balancedTree
#guard !(balancedFork.automaton.accepts unbalancedTree)
#guard (balancedFork.evaluate balancedTree).2 == 0
#guard (anyFork.evaluate unbalancedTree).2 == 2
#guard anyFork.hasNonzero exampleSymbols
#guard !(balancedFork.hasNonzero exampleSymbols)

end WeightedTree
end RwLog.Optimized.MacroTree
