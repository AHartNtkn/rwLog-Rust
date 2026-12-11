import RwLog.Trusted.Semantics
import Mathlib.Data.List.Dedup

/-!
# Finite synthesis with syntax provenance

The fragment is a finite prefix of arithmetic program syntax over a fixed
set of available atoms. A behavior class stores a grammar of all programs
having its output vector. Constructor steps combine grammars and output
vectors directly, before extracting any witness terms. Observations include
the argument and every environment value.

Revision refines each existing grammar using only the additional observations
and keeps the existing prefix of its output vector. Certified transfer to a
source-defined evaluator requires an exact relation theorem on the fragment.
-/

namespace RwLog.Optimized.Synthesis

inductive Atom (slots : Nat) where
  | zero
  | argument
  | environment (index : Fin slots)
  deriving DecidableEq, Repr

inductive Syntax (slots : Nat) where
  | atom (a : Atom slots)
  | add (left right : Syntax slots)
  deriving DecidableEq, Repr

structure Observation (slots : Nat) where
  argument : Nat
  environment : Vector Nat slots
  deriving DecidableEq, Repr

structure Example (slots : Nat) where
  observation : Observation slots
  expected : Nat
  deriving DecidableEq, Repr

namespace Syntax

def eval {n : Nat} (o : Observation n) : Syntax n → Nat
  | .atom .zero => 0
  | .atom .argument => o.argument
  | .atom (.environment i) => o.environment.get i
  | .add a b => eval o a + eval o b

/-- Which programs belong to a prefix of the grammar. A depth-zero program
is an available atom. At one more level, both operands use the prior prefix. -/
def Allowed {n : Nat} (atoms : List (Atom n)) : Nat → Syntax n → Prop
  | _, .atom a => a ∈ atoms
  | 0, .add _ _ => False
  | k + 1, .add a b => Allowed atoms k a ∧ Allowed atoms k b

end Syntax

def behavior {n : Nat} (observations : List (Observation n)) (program : Syntax n) : List Nat :=
  observations.map (fun o => program.eval o)

theorem behavior_append {n : Nat} (before after : List (Observation n)) (program : Syntax n) :
    behavior (before ++ after) program = behavior before program ++ behavior after program := by
  simp [behavior]

theorem behavior_add {n : Nat} (observations : List (Observation n)) (a b : Syntax n) :
    behavior observations (.add a b) =
      List.zipWith Nat.add (behavior observations a) (behavior observations b) := by
  induction observations with
  | nil => rfl
  | cons o observations ih =>
    change (a.eval o + b.eval o) :: behavior observations (.add a b) =
      (a.eval o + b.eval o) :: List.zipWith Nat.add (behavior observations a) (behavior observations b)
    rw [ih]

inductive Provenance (slots : Nat) where
  | atom (a : Atom slots)
  | add (left right : Provenance slots)
  | union (left right : Provenance slots)

namespace Provenance

def Contains {n : Nat} : Provenance n → Syntax n → Prop
  | .atom a, program => program = .atom a
  | .add a b, program => ∃ l r, Contains a l ∧ Contains b r ∧ program = .add l r
  | .union a b, program => Contains a program ∨ Contains b program

/-- Explicit syntax enumeration is separate from constructing and refining
a provenance grammar. -/
def enumerate {n : Nat} : Provenance n → List (Syntax n)
  | .atom a => [.atom a]
  | .add a b => a.enumerate.flatMap (fun l => b.enumerate.map (Syntax.add l))
  | .union a b => a.enumerate ++ b.enumerate

@[simp] theorem mem_enumerate {n : Nat} (grammar : Provenance n) (program : Syntax n) :
    program ∈ grammar.enumerate ↔ grammar.Contains program := by
  induction grammar generalizing program with
  | atom a => simp [enumerate, Contains]
  | add a b ihA ihB =>
    simp only [enumerate, List.mem_flatMap, List.mem_map, Contains, ihA, ihB]
    exact ⟨fun ⟨l, hl, r, hr, he⟩ => ⟨l, r, hl, hr, he.symm⟩,
      fun ⟨l, r, hl, hr, he⟩ => ⟨l, hl, r, hr, he.symm⟩⟩
  | union a b ihA ihB => simp only [enumerate, Contains, List.mem_append, ihA, ihB]

end Provenance

structure Bucket (slots : Nat) where
  results : List Nat
  programs : Provenance slots

abbrev Table (slots : Nat) := List (Bucket slots)

def Bucket.Realizes {n : Nat} (row : Bucket n) (results : List Nat) (program : Syntax n) : Prop :=
  results = row.results ∧ row.programs.Contains program

def Table.Realizes {n : Nat} (table : Table n) (results : List Nat) (program : Syntax n) : Prop :=
  ∃ row ∈ table, row.Realizes results program

def Table.Exact {n : Nat} (observations : List (Observation n)) (allowed : Syntax n → Prop)
    (table : Table n) : Prop :=
  ∀ results program, Table.Realizes table results program ↔ allowed program ∧ results = behavior observations program

namespace Bucket

private def merge {n : Nat} (row old : Bucket n) : Bucket n :=
  ⟨old.results, .union row.programs old.programs⟩

private theorem merge_realizes {n : Nat} (row old : Bucket n) (h : row.results = old.results)
    (results : List Nat) (program : Syntax n) :
    (row.merge old).Realizes results program ↔ row.Realizes results program ∨ old.Realizes results program := by
  simp only [Realizes, merge, Provenance.Contains, h]
  exact and_or_left

private def add {n : Nat} (a b : Bucket n) : Bucket n :=
  ⟨List.zipWith Nat.add a.results b.results, .add a.programs b.programs⟩

private def atom {n : Nat} (observations : List (Observation n)) (a : Atom n) : Bucket n :=
  ⟨behavior observations (.atom a), .atom a⟩

end Bucket

namespace Table

private def insert {n : Nat} (row : Bucket n) : Table n → Table n
  | [] => [row]
  | old :: rest =>
    if row.results = old.results then row.merge old :: rest
    else old :: insert row rest

private theorem realizes_cons {n : Nat} (row : Bucket n) (rest : Table n) (k : List Nat) (p : Syntax n) :
    Realizes (row :: rest) k p ↔ row.Realizes k p ∨ Realizes rest k p := by
  simp only [Realizes, List.mem_cons]
  constructor
  · rintro ⟨c, hc | hc, hp⟩
    · subst c
      exact Or.inl hp
    · exact Or.inr ⟨c, hc, hp⟩
  · intro h
    exact h.elim
      (fun h => ⟨row, Or.inl rfl, h⟩)
      (fun ⟨c, hc, hp⟩ => ⟨c, Or.inr hc, hp⟩)

@[simp] private theorem realizes_nil {n : Nat} (k : List Nat) (p : Syntax n) :
    ¬ Realizes ([] : Table n) k p := by simp [Realizes]

private theorem realizes_insert {n : Nat} (row : Bucket n) (table : Table n) (k : List Nat) (p : Syntax n) :
    Realizes (insert row table) k p ↔ row.Realizes k p ∨ Realizes table k p := by
  induction table with
  | nil => simp [insert, realizes_cons]
  | cons old rest ih =>
    unfold insert
    by_cases h : row.results = old.results
    · simp only [h, ite_true, realizes_cons, Bucket.merge_realizes row old h, or_assoc]
    · rw [ite_eq_right h, realizes_cons, ih, realizes_cons]
      exact or_left_comm

/-- Merge rows by output vector, retaining every syntax grammar reaching
that vector. -/
def group {n : Nat} (rows : List (Bucket n)) : Table n :=
  rows.foldr insert []

@[simp] theorem realizes_group {n : Nat} (rows : List (Bucket n)) (k : List Nat) (p : Syntax n) :
    Realizes (group rows) k p ↔ Realizes rows k p := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    change Realizes (insert row (group rest)) k p ↔ Realizes (row :: rest) k p
    rw [realizes_insert, ih, realizes_cons]

private theorem mem_key_insert {n : Nat} (row : Bucket n) (table : Table n) (k : List Nat) :
    k ∈ (insert row table).map Bucket.results ↔ k = row.results ∨ k ∈ table.map Bucket.results := by
  induction table with
  | nil => simp [insert]
  | cons old rest ih =>
    unfold insert
    by_cases h : row.results = old.results
    · simp [h, Bucket.merge]
    · rw [ite_eq_right h]
      simp only [List.map_cons, List.mem_cons, ih]
      exact or_left_comm

private theorem nodup_insert {n : Nat} (row : Bucket n) (table : Table n)
    (h : (table.map Bucket.results).Nodup) : ((insert row table).map Bucket.results).Nodup := by
  induction table with
  | nil => simp [insert]
  | cons old rest ih =>
    unfold insert
    by_cases he : row.results = old.results
    · simpa [he, Bucket.merge] using h
    · rw [ite_eq_right he]
      obtain ⟨hf, ht⟩ := List.nodup_cons.1 h
      exact List.nodup_cons.2 ⟨fun hm => (mem_key_insert row rest old.results).1 hm |>.elim
        (fun he' => he he'.symm) hf, ih ht⟩

theorem keys_group_nodup {n : Nat} (rows : List (Bucket n)) :
    ((group rows).map Bucket.results).Nodup := by
  induction rows with
  | nil => exact List.nodup_nil
  | cons row rest ih => exact nodup_insert row (group rest) ih

private theorem realizes_append {n : Nat} (a b : Table n) (k : List Nat) (p : Syntax n) :
    Realizes (a ++ b) k p ↔ Realizes a k p ∨ Realizes b k p := by
  simp only [Realizes, List.mem_append]
  exact ⟨fun ⟨r, hm, hp⟩ => hm.elim (fun h => Or.inl ⟨r, h, hp⟩) (fun h => Or.inr ⟨r, h, hp⟩),
    fun h => h.elim (fun ⟨r, hm, hp⟩ => ⟨r, Or.inl hm, hp⟩)
      (fun ⟨r, hm, hp⟩ => ⟨r, Or.inr hm, hp⟩)⟩

private def constructorRows {n : Nat} (left right : Table n) : Table n :=
  left.flatMap fun a => right.map (fun b => a.add b)

private theorem realizes_constructorRows {n : Nat} (left right : Table n) (k : List Nat) (p : Syntax n) :
    Realizes (constructorRows left right) k p ↔
      ∃ kl kr a b, Realizes left kl a ∧ Realizes right kr b ∧ k = List.zipWith Nat.add kl kr ∧ p = .add a b := by
  unfold constructorRows Realizes Bucket.Realizes
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨left, hL, right, hR, rfl⟩, hk, l, r, hl, hr, hp⟩
    exact ⟨left.results, right.results, l, r, ⟨left, hL, rfl, hl⟩, ⟨right, hR, rfl, hr⟩, hk, hp⟩
  · rintro ⟨kl, kr, l, r, ⟨left, hL, rfl, hl⟩, ⟨right, hR, rfl, hr⟩, hk, hp⟩
    exact ⟨left.add right, ⟨left, hL, right, hR, rfl⟩, hk, l, r, hl, hr, hp⟩

private theorem constructorRows_exact {n : Nat} {left right : Table n} {observations : List (Observation n)}
    {A B : Syntax n → Prop} (ha : Exact observations A left) (hb : Exact observations B right) :
    Exact observations (fun p => ∃ a b, A a ∧ B b ∧ p = .add a b) (constructorRows left right) := by
  intro k p
  rw [realizes_constructorRows]
  constructor
  · rintro ⟨kl, kr, l, r, hl, hr, hk, rfl⟩
    obtain ⟨hL, rfl⟩ := (ha _ _).1 hl
    obtain ⟨hR, rfl⟩ := (hb _ _).1 hr
    rw [← behavior_add] at hk
    exact ⟨⟨l, r, hL, hR, rfl⟩, hk⟩
  · rintro ⟨⟨l, r, hl, hr, rfl⟩, hk⟩
    exact ⟨_, _, l, r, (ha _ _).2 ⟨hl, rfl⟩, (hb _ _).2 ⟨hr, rfl⟩,
      hk.trans (behavior_add _ _ _), rfl⟩

private def atomRows {n : Nat} (observations : List (Observation n)) (atoms : List (Atom n)) : Table n :=
  atoms.map (Bucket.atom observations)

private theorem atomRows_exact {n : Nat} (observations : List (Observation n)) (atoms : List (Atom n)) :
    Exact observations (fun p => ∃ a ∈ atoms, p = Syntax.atom a) (atomRows observations atoms) := by
  intro k p
  unfold Realizes atomRows
  simp only [List.mem_map]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hk, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, hk⟩
  · rintro ⟨⟨a, ha, rfl⟩, hk⟩
    exact ⟨Bucket.atom observations a, ⟨a, ha, rfl⟩, hk, rfl⟩

/-- Build the grammar prefix by choosing each constructor jointly for all
observations. Binary constructors operate on behavior classes and provenance
references, without expanding their child programs. -/
def build {n : Nat} (observations : List (Observation n)) (atoms : List (Atom n)) :
    Nat → Table n
  | 0 => group (atomRows observations atoms)
  | k + 1 =>
    let tables := build observations atoms k
    group (atomRows observations atoms ++ constructorRows tables tables)

theorem keys_build_nodup {n : Nat} (observations : List (Observation n)) (atoms : List (Atom n))
    (depth : Nat) : ((build observations atoms depth).map Bucket.results).Nodup := by
  cases depth <;> exact keys_group_nodup _

theorem build_exact {n : Nat} (observations : List (Observation n)) (atoms : List (Atom n))
    (depth : Nat) : Exact observations (Syntax.Allowed atoms depth) (build observations atoms depth) := by
  induction depth with
  | zero =>
    intro k p
    rw [build, realizes_group, atomRows_exact]
    cases p <;> simp [Syntax.Allowed]
  | succ depth ih =>
    intro k p
    rw [build, realizes_group, realizes_append, atomRows_exact, constructorRows_exact ih ih, ← or_and_right]
    cases p <;> simp [Syntax.Allowed]

/-- Classify a retained grammar at new observations. Union and constructor
nodes are refined structurally without enumerating the syntax witnesses. -/
def classify {n : Nat} (observations : List (Observation n)) : Provenance n → Table n
  | .atom a => [Bucket.atom observations a]
  | .add a b => group (constructorRows (classify observations a) (classify observations b))
  | .union a b => group (classify observations a ++ classify observations b)

theorem classify_exact {n : Nat} (observations : List (Observation n)) (grammar : Provenance n) :
    Exact observations grammar.Contains (classify observations grammar) := by
  induction grammar with
  | atom a =>
    intro k p
    simp only [classify, realizes_cons, realizes_nil, or_false, Bucket.Realizes, Bucket.atom, Provenance.Contains]
    constructor
    · rintro ⟨hk, rfl⟩
      exact ⟨rfl, hk⟩
    · rintro ⟨rfl, hk⟩
      exact ⟨hk, rfl⟩
  | add a b ihA ihB =>
    intro k p
    rw [classify, realizes_group]
    exact constructorRows_exact ihA ihB k p
  | union a b ihA ihB =>
    intro k p
    rw [classify, realizes_group, realizes_append, ihA, ihB, ← or_and_right]
    rfl

/-- Preserve the existing cached results and extend each class using only
the new observations. An optional restriction on that suffix can remove
an entire refined class by one predicate check. -/
def extendWith {n : Nat} (table : Table n) (added : List (Observation n))
    (accept : List Nat → Bool) : Table n :=
  group (table.flatMap fun old =>
    ((classify added old.programs).filter (fun new => accept new.results)).map
      (fun new => ⟨old.results ++ new.results, new.programs⟩))

theorem realizes_extendWith {n : Nat} (table : Table n) (added : List (Observation n))
    (accept : List Nat → Bool) (k : List Nat) (p : Syntax n) :
    Realizes (extendWith table added accept) k p ↔
      ∃ earlier, Realizes table earlier p ∧ accept (behavior added p) = true ∧
        k = earlier ++ behavior added p := by
  unfold extendWith
  rw [realizes_group]
  constructor
  · rintro ⟨row, hm, hk, hp⟩
    obtain ⟨old, hold, hm⟩ := List.mem_flatMap.1 hm
    obtain ⟨addedRow, hadded, rfl⟩ := List.mem_map.1 hm
    obtain ⟨hmem, haccept⟩ := List.mem_filter.1 hadded
    have hlook : Realizes (classify added old.programs) addedRow.results p :=
      ⟨addedRow, hmem, rfl, hp⟩
    obtain ⟨hprogram, hnew⟩ := (classify_exact added old.programs _ _).1 hlook
    exact ⟨old.results, ⟨old, hold, rfl, hprogram⟩, by simpa only [hnew] using haccept,
      by simpa only [hnew] using hk⟩
  · rintro ⟨earlier, ⟨old, hold, rfl, hp⟩, haccept, hk⟩
    obtain ⟨addedRow, hmem, hres, hprogram⟩ :=
      (classify_exact added old.programs (behavior added p) p).2 ⟨hp, rfl⟩
    let row : Bucket n := ⟨old.results ++ addedRow.results, addedRow.programs⟩
    have hm : row ∈ table.flatMap (fun old =>
        ((classify added old.programs).filter (fun new => accept new.results)).map
          (fun new => ⟨old.results ++ new.results, new.programs⟩)) := by
      apply List.mem_flatMap.2
      exact ⟨old, hold, List.mem_map_of_mem (List.mem_filter.2 ⟨hmem, hres ▸ haccept⟩)⟩
    exact ⟨row, hm, by simpa only [row, ← hres] using hk, hprogram⟩

theorem extendWith_exact {n : Nat} {table : Table n} {before : List (Observation n)}
    {allowed : Syntax n → Prop} (h : Exact before allowed table)
    (added : List (Observation n)) (accept : List Nat → Bool) :
    Exact (before ++ added) (fun p => allowed p ∧ accept (behavior added p) = true)
      (extendWith table added accept) := by
  intro k p
  rw [realizes_extendWith, behavior_append]
  constructor
  · rintro ⟨old, hold, hnew, hk⟩
    obtain ⟨hp, rfl⟩ := (h _ _).1 hold
    exact ⟨⟨hp, hnew⟩, hk⟩
  · rintro ⟨⟨hp, hnew⟩, hk⟩
    exact ⟨_, (h _ _).2 ⟨hp, rfl⟩, hnew, hk⟩

theorem keys_extendWith_nodup {n : Nat} (table : Table n) (added : List (Observation n))
    (accept : List Nat → Bool) :
    ((extendWith table added accept).map Bucket.results).Nodup :=
  keys_group_nodup _

/-- Retain the exact class for a requested output vector. -/
def restrict {n : Nat} (table : Table n) (results : List Nat) : Table n :=
  table.filter fun row => decide (row.results = results)

theorem realizes_restrict {n : Nat} (table : Table n) (wanted k : List Nat) (p : Syntax n) :
    Realizes (restrict table wanted) k p ↔ Realizes table k p ∧ k = wanted := by
  unfold restrict Realizes Bucket.Realizes
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨row, ⟨hm, hw⟩, hk, hp⟩
    exact ⟨⟨row, hm, hk, hp⟩, hk.trans hw⟩
  · rintro ⟨⟨row, hm, hk, hp⟩, hw⟩
    exact ⟨row, ⟨hm, hk.symm.trans hw⟩, hk, hp⟩

theorem keys_restrict_nodup {n : Nat} (table : Table n) (results : List Nat)
    (h : (table.map Bucket.results).Nodup) :
    ((restrict table results).map Bucket.results).Nodup := by
  have hs : List.Sublist (restrict table results) table := List.filter_sublist
  exact (hs.map Bucket.results).nodup h

/-- Enumerate distinct source syntax only when it is requested. Repeated
proofs of the same term are removed after reading the provenance grammar. -/
def witnesses {n : Nat} (table : Table n) : List (Syntax n) :=
  (table.flatMap fun row => row.programs.enumerate).dedup

theorem mem_witnesses {n : Nat} (table : Table n) (program : Syntax n) :
    program ∈ witnesses table ↔ ∃ k, Realizes table k program := by
  simp only [witnesses, List.mem_dedup, List.mem_flatMap, Provenance.mem_enumerate]
  exact ⟨fun ⟨row, hm, h⟩ => ⟨row.results, row, hm, rfl, h⟩,
    fun ⟨_, row, hm, _, h⟩ => ⟨row, hm, h⟩⟩

theorem witnesses_nodup {n : Nat} (table : Table n) : (witnesses table).Nodup :=
  List.nodup_dedup _

end Table

theorem Syntax.finite_prefix {n : Nat} (atoms : List (Atom n)) (depth : Nat) :
    {program : Syntax n | Syntax.Allowed atoms depth program}.Finite := by
  let table := Table.build [] atoms depth
  have h : {program : Syntax n | Syntax.Allowed atoms depth program} =
      {program | program ∈ Table.witnesses table} := by
    ext program
    change Syntax.Allowed atoms depth program ↔ program ∈ Table.witnesses table
    rw [Table.mem_witnesses]
    constructor
    · intro hp
      exact ⟨[], (Table.build_exact [] atoms depth [] program).2 ⟨hp, rfl⟩⟩
    · rintro ⟨key, hk⟩
      exact ((Table.build_exact [] atoms depth key program).1 hk).1
  rw [h]
  exact (Table.witnesses table).finite_toSet

def exampleInputs {n : Nat} (examples : List (Example n)) : List (Observation n) :=
  examples.map Example.observation

def exampleOutputs {n : Nat} (examples : List (Example n)) : List Nat :=
  examples.map Example.expected

def Satisfies {n : Nat} (examples : List (Example n)) (program : Syntax n) : Prop :=
  ∀ ex ∈ examples, program.eval ex.observation = ex.expected

theorem satisfies_iff_behavior {n : Nat} (examples : List (Example n)) (program : Syntax n) :
    Satisfies examples program ↔ behavior (exampleInputs examples) program = exampleOutputs examples := by
  induction examples with
  | nil => simp [Satisfies, behavior, exampleInputs, exampleOutputs]
  | cons ex rest ih =>
    simp only [Satisfies, List.forall_mem_cons] at ih ⊢
    simp only [behavior, exampleInputs, exampleOutputs, List.map_cons, List.cons.injEq] at ih ⊢
    rw [ih]

theorem satisfies_append {n : Nat} (before after : List (Example n)) (program : Syntax n) :
    Satisfies (before ++ after) program ↔ Satisfies before program ∧ Satisfies after program := by
  simp only [Satisfies, List.mem_append]
  exact ⟨fun h => ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩,
    fun ⟨hb, ha⟩ e he => he.elim (hb e) (ha e)⟩

structure Demand (slots : Nat) where
  atoms : List (Atom slots)
  depth : Nat
  examples : List (Example slots)

def Demand.addExamples {n : Nat} (d : Demand n) (added : List (Example n)) : Demand n :=
  { d with examples := d.examples ++ added }

def Demand.Accepts {n : Nat} (d : Demand n) (program : Syntax n) : Prop :=
  Syntax.Allowed d.atoms d.depth program ∧ Satisfies d.examples program

structure State {n : Nat} (d : Demand n) where
  classes : Table n
  exactClasses : Table.Exact (exampleInputs d.examples) d.Accepts classes

namespace State

/-- Solve a finite prefix against joint examples of one shared program. -/
def start {n : Nat} (d : Demand n) : State d where
  classes := Table.restrict (Table.build (exampleInputs d.examples) d.atoms d.depth)
    (exampleOutputs d.examples)
  exactClasses := by
    intro k p
    rw [Table.realizes_restrict, Table.build_exact]
    constructor
    · rintro ⟨⟨ha, hk⟩, hw⟩
      exact ⟨⟨ha, (satisfies_iff_behavior _ _).2 (hk.symm.trans hw)⟩, hk⟩
    · rintro ⟨⟨ha, hs⟩, hk⟩
      exact ⟨⟨ha, hk⟩, hk.trans ((satisfies_iff_behavior _ _).1 hs)⟩

/-- Apply additional examples without rebuilding the grammar or recomputing
the old observations. A rejected program cannot reappear under refinement. -/
def revise {n : Nat} {d : Demand n} (state : State d) (added : List (Example n)) :
    State (d.addExamples added) where
  classes := Table.extendWith state.classes (exampleInputs added)
    (fun results => decide (results = exampleOutputs added))
  exactClasses := by
    intro k p
    rw [Table.extendWith_exact state.exactClasses]
    dsimp only
    rw [decide_eq_true_eq, ← satisfies_iff_behavior]
    simp only [Demand.Accepts, Demand.addExamples, exampleInputs, List.map_append, satisfies_append, and_assoc]

theorem start_keys_nodup {n : Nat} (d : Demand n) :
    ((start d).classes.map Bucket.results).Nodup :=
  Table.keys_restrict_nodup _ _ (Table.keys_build_nodup _ _ _)

theorem revise_keys_nodup {n : Nat} {d : Demand n} (state : State d) (added : List (Example n)) :
    ((state.revise added).classes.map Bucket.results).Nodup :=
  Table.keys_extendWith_nodup state.classes (exampleInputs added)
    (fun results => decide (results = exampleOutputs added))

theorem mem_witnesses {n : Nat} {d : Demand n} (state : State d) (p : Syntax n) :
    p ∈ Table.witnesses state.classes ↔ d.Accepts p := by
  rw [Table.mem_witnesses]
  constructor
  · rintro ⟨k, hk⟩
    exact ((state.exactClasses k p).1 hk).1
  · intro hp
    exact ⟨_, (state.exactClasses _ _).2 ⟨hp, rfl⟩⟩

theorem revise_witnesses {n : Nat} {d : Demand n} (state : State d) (added : List (Example n))
    (program : Syntax n) :
    program ∈ Table.witnesses (state.revise added).classes ↔
      program ∈ Table.witnesses state.classes ∧ Satisfies added program := by
  simp only [mem_witnesses, Demand.Accepts, Demand.addExamples, satisfies_append, and_assoc]

/-- Observe the retained grammar at new argument/environment points without
imposing an output restriction. -/
def observe {n : Nat} {d : Demand n} (state : State d) (added : List (Observation n)) : Table n :=
  Table.extendWith state.classes added (fun _ => true)

theorem observe_exact {n : Nat} {d : Demand n} (state : State d) (added : List (Observation n)) :
    Table.Exact (exampleInputs d.examples ++ added) d.Accepts (state.observe added) := by
  intro k p
  rw [observe, Table.extendWith_exact state.exactClasses]
  simp

end State

section ContextReuse

variable {n : Nat}

/-- Read one observed result using the full argument and environment key. -/
def lookupObservation (wanted : Observation n) : List (Observation n) → List Nat → Option Nat
  | o :: known, result :: results =>
    if wanted = o then some result else lookupObservation wanted known results
  | _, _ => none

theorem lookupObservation_behavior (wanted : Observation n) (known : List (Observation n))
    (program : Syntax n) :
    lookupObservation wanted known (behavior known program) =
      if wanted ∈ known then some (program.eval wanted) else none := by
  induction known with
  | nil => simp [lookupObservation]
  | cons o known ih =>
    change lookupObservation wanted (o :: known) (program.eval o :: behavior known program) = _
    rw [lookupObservation]
    by_cases h : wanted = o
    · subst wanted
      simp
    · rw [ite_eq_right h, ih]
      simp [h]

def lookupObservations (known : List (Observation n)) (results : List Nat) :
    List (Observation n) → Option (List Nat)
  | [] => some []
  | o :: rest => do
    let first ← lookupObservation o known results
    let suffix ← lookupObservations known results rest
    pure (first :: suffix)

theorem lookupObservations_behavior (wanted known : List (Observation n)) (program : Syntax n) :
    lookupObservations known (behavior known program) wanted =
      if wanted.all (fun o => known.contains o) then some (behavior wanted program) else none := by
  induction wanted with
  | nil => rfl
  | cons o rest ih =>
    rw [lookupObservations, lookupObservation_behavior, ih]
    by_cases h : o ∈ known
    · have hcontains : known.contains o = true := List.contains_iff_mem.2 h
      rw [ite_eq_left h]
      simp only [List.all_cons, hcontains, Bool.true_and]
      cases rest.all (fun o => known.contains o) <;> rfl
    · have hcontains : known.contains o = false :=
        Bool.eq_false_of_not_eq_true (fun htrue => h (List.contains_iff_mem.1 htrue))
      rw [ite_eq_right h]
      simp only [List.all_cons, hcontains, Bool.false_and, Bool.false_eq_true, ite_false]
      rfl

/-- A surrounding computation supplies the subprogram's actual call sites
and combines their output values. Sites can change the argument, the
environment, or both. -/
structure Context (slots : Nat) where
  calls : List (Observation slots)
  finish : List Nat → Nat

def Context.eval (context : Context n) (program : Syntax n) : Nat :=
  context.finish (behavior context.calls program)

def Context.cached (context : Context n) (known : List (Observation n)) (results : List Nat) : Option Nat :=
  (lookupObservations known results context.calls).map context.finish

theorem Context.cached_behavior (context : Context n) (known : List (Observation n)) (program : Syntax n) :
    context.cached known (behavior known program) =
      if context.calls.all (fun o => known.contains o) then some (context.eval program) else none := by
  rw [Context.cached, lookupObservations_behavior]
  cases context.calls.all (fun o => known.contains o) <;> rfl

theorem Context.cached_sound (context : Context n) {known : List (Observation n)}
    {table : Table n} {allowed : Syntax n → Prop} (h : Table.Exact known allowed table)
    {k : List Nat} {program : Syntax n} (hm : Table.Realizes table k program)
    {value : Nat} (hv : context.cached known k = some value) : context.eval program = value := by
  obtain ⟨_, rfl⟩ := (h _ _).1 hm
  rw [context.cached_behavior] at hv
  split at hv
  · exact Option.some.inj hv
  · contradiction

def Context.missing (context : Context n) (known : List (Observation n)) : List (Observation n) :=
  (context.calls.filter fun o => !(known.contains o)).dedup

def Context.preparedInputs (context : Context n) (known : List (Observation n)) : List (Observation n) :=
  known ++ context.missing known

theorem Context.mem_missing (context : Context n) (known : List (Observation n)) (o : Observation n) :
    o ∈ context.missing known ↔ o ∈ context.calls ∧ o ∉ known := by
  simp [Context.missing]

theorem Context.call_mem_preparedInputs (context : Context n) (known : List (Observation n))
    (o : Observation n) (ho : o ∈ context.calls) : o ∈ context.preparedInputs known := by
  by_cases h : o ∈ known
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ ((context.mem_missing known o).2 ⟨ho, h⟩)

/-- Extend the stored argument/environment signature only at missing points.
An already-covered context reads the existing classes directly. -/
def Context.prepare {d : Demand n} (context : Context n) (state : State d) : Table n :=
  let missing := context.missing (exampleInputs d.examples)
  if missing.isEmpty then state.classes else state.observe missing

theorem Context.prepare_exact {d : Demand n} (context : Context n) (state : State d) :
    Table.Exact (context.preparedInputs (exampleInputs d.examples)) d.Accepts (context.prepare state) := by
  unfold Context.prepare Context.preparedInputs
  dsimp only
  split
  · rename_i hempty
    rw [List.isEmpty_iff.1 hempty, List.append_nil]
    exact state.exactClasses
  · exact state.observe_exact _

theorem Context.prepared_cached {d : Demand n} (context : Context n) (state : State d)
    {k : List Nat} {program : Syntax n} (hm : Table.Realizes (context.prepare state) k program) :
    context.cached (context.preparedInputs (exampleInputs d.examples)) k = some (context.eval program) := by
  obtain ⟨_, rfl⟩ := (context.prepare_exact state _ _).1 hm
  rw [context.cached_behavior]
  have hall :
      context.calls.all (fun o => (context.preparedInputs (exampleInputs d.examples)).contains o) = true := by
    apply List.all_eq_true.2
    intro o hm
    exact List.contains_iff_mem.2 (context.call_mem_preparedInputs _ o hm)
  rw [ite_eq_left hall]

end ContextReuse

section Source

variable {n : Nat}

def numeral : Nat → GTerm
  | 0 => .sym "z"
  | m + 1 => .app (.sym "s") (numeral m)

theorem numeral_injective : Function.Injective numeral := by
  intro a b h
  induction a generalizing b with
  | zero =>
    cases b
    · rfl
    · cases h
  | succ a ih =>
    cases b with
    | zero => cases h
    | succ b => exact congrArg Nat.succ (ih (Term.app.inj h).2)

def Atom.encode : Atom n → GTerm
  | .zero => .sym "zero"
  | .argument => .sym "arg"
  | .environment i => .app (.sym "env") (numeral i.val)

def Syntax.encode : Syntax n → GTerm
  | .atom a => a.encode
  | .add left right => .app (.app (.sym "add") left.encode) right.encode

theorem Syntax.encode_injective : Function.Injective (@Syntax.encode n) := by
  intro a b h
  induction a generalizing b with
  | atom a =>
    cases b with
    | atom b =>
      cases a <;> cases b <;> simp [Syntax.encode, Atom.encode, numeral_injective.eq_iff, Fin.ext_iff] at h ⊢
      exact h
    | add l r => cases a <;> simp [Syntax.encode, Atom.encode] at h
  | add l r ihL ihR =>
    cases b with
    | atom b => cases b <;> simp [Syntax.encode, Atom.encode] at h
    | add a b =>
      simp only [Syntax.encode, Term.app.injEq, true_and] at h
      rw [ihL h.1, ihR h.2]

def Observation.encode (o : Observation n) : GTerm :=
  Term.mk "example" [numeral o.argument, Term.mk "environment" (o.environment.toList.map numeral)]

def evaluationInput (program : GTerm) (o : Observation n) : GTerm :=
  Term.mk "run" [program, o.encode]

/-- Certificate relating the terminating finite-fragment interpreter to a
source evaluation relation in the fixed program interpretation. -/
structure SourceEvaluator (d : Demand n) (P : Program) (q : Rel) : Prop where
  exactEval : ∀ p, Syntax.Allowed d.atoms d.depth p → ∀ (o : Observation n) (result : Nat),
    (evaluationInput p.encode o, numeral result) ∈ P.pairs q ↔ p.eval o = result

def SourceSatisfies (P : Program) (q : Rel) (examples : List (Example n)) (program : GTerm) : Prop :=
  ∀ ex ∈ examples, (evaluationInput program ex.observation, numeral ex.expected) ∈ P.pairs q

def sourceGrammar (d : Demand n) : Set GTerm :=
  {term | ∃ p, Syntax.Allowed d.atoms d.depth p ∧ p.encode = term}

theorem sourceGrammar_finite (d : Demand n) : (sourceGrammar d).Finite := by
  change ((Syntax.encode) '' {p : Syntax n | Syntax.Allowed d.atoms d.depth p}).Finite
  exact (Syntax.finite_prefix d.atoms d.depth).image Syntax.encode

/-- Emit all source syntax terms, including distinct terms in one behavior class. -/
def State.sourceWitnesses {d : Demand n} (state : State d) : List GTerm :=
  (Table.witnesses state.classes).map Syntax.encode

/-- For a fixed finite demand, its source bridge only needs the tests
at the actual example points and their requested outputs. -/
theorem State.sourceWitnesses_exact_of_examples {d : Demand n} (state : State d) {P : Program} {q : Rel}
    (checks : ∀ p, Syntax.Allowed d.atoms d.depth p → ∀ ex ∈ d.examples,
      (evaluationInput p.encode ex.observation, numeral ex.expected) ∈ P.pairs q ↔
        p.eval ex.observation = ex.expected) (term : GTerm) :
    term ∈ state.sourceWitnesses ↔ term ∈ sourceGrammar d ∧ SourceSatisfies P q d.examples term := by
  rw [State.sourceWitnesses, List.mem_map]
  constructor
  · rintro ⟨program, hp, rfl⟩
    obtain ⟨ha, hs⟩ := (state.mem_witnesses program).1 hp
    exact ⟨⟨program, ha, rfl⟩, fun ex he =>
      (checks program ha ex he).2 (hs ex he)⟩
  · rintro ⟨⟨program, ha, rfl⟩, hs⟩
    have hm : Satisfies d.examples program := fun ex he =>
      (checks program ha ex he).1 (hs ex he)
    exact ⟨program, (state.mem_witnesses program).2 ⟨ha, hm⟩, rfl⟩

theorem State.sourceWitnesses_exact {d : Demand n} (state : State d) {P : Program} {q : Rel}
    (source : SourceEvaluator d P q) (term : GTerm) :
    term ∈ state.sourceWitnesses ↔ term ∈ sourceGrammar d ∧ SourceSatisfies P q d.examples term :=
  state.sourceWitnesses_exact_of_examples
    (fun program allowed ex _ => source.exactEval program allowed ex.observation ex.expected) term

theorem State.sourceRevision_exact {d : Demand n} (state : State d) (added : List (Example n))
    {P : Program} {q : Rel} (source : SourceEvaluator d P q) (term : GTerm) :
    term ∈ (state.revise added).sourceWitnesses ↔
      term ∈ state.sourceWitnesses ∧ SourceSatisfies P q added term := by
  have hr : SourceEvaluator (d.addExamples added) P q := ⟨source.exactEval⟩
  rw [(state.revise added).sourceWitnesses_exact hr, state.sourceWitnesses_exact source]
  change (term ∈ sourceGrammar d ∧ SourceSatisfies P q (d.examples ++ added) term) ↔
      (term ∈ sourceGrammar d ∧ SourceSatisfies P q d.examples term) ∧ SourceSatisfies P q added term
  have splitExamples : SourceSatisfies P q (d.examples ++ added) term ↔
      SourceSatisfies P q d.examples term ∧ SourceSatisfies P q added term := by
    exact ⟨fun h => ⟨fun ex he => h ex (List.mem_append_left _ he),
      fun ex he => h ex (List.mem_append_right _ he)⟩,
      fun ⟨before, after⟩ ex he => (List.mem_append.1 he).elim (before ex) (after ex)⟩
  rw [splitExamples]
  exact and_assoc.symm

end Source

section Acceptance

private def point (argument : Nat) : Observation 0 := ⟨argument, ⟨#[], rfl⟩⟩
private def zero : Syntax 0 := .atom .zero
private def identity : Syntax 0 := .atom .argument

-- ACASE21. One behavior class still contains both source trees.
private def equalPrograms : Demand 0 := ⟨[.zero], 1, [⟨point 0, 0⟩]⟩
private def equalState := State.start equalPrograms

example : equalState.classes.map Bucket.results = [[0]] := by decide
example : equalState.sourceWitnesses = [zero.encode, (Syntax.add zero zero).encode] := by decide

-- ACASE22. The second example selects identity from the original class.
private def sharedAtZero : Demand 0 := ⟨[.zero, .argument], 0, [⟨point 0, 0⟩]⟩
private def sharedState := State.start sharedAtZero
private def moreExamples : List (Example 0) := [⟨point 1, 1⟩]
private def revisedState := sharedState.revise moreExamples

example : sharedState.classes.map Bucket.results = [[0]] := by decide
example : Table.witnesses sharedState.classes = [zero, identity] := by decide
example : Table.witnesses revisedState.classes = [identity] := by decide
example : revisedState.classes.map Bucket.results = [[0, 1]] := by decide

-- ACASE23. A surrounding computation calls the same shared program at
-- argument 1. The original signature has no answer for that call.
private def surrounding : Context 0 := ⟨[point 1], fun output => 10 + output.headD 0⟩
private def observedContexts := surrounding.prepare sharedState

example : surrounding.cached [point 0] [0] = none := by decide
example : Table.witnesses (Table.restrict observedContexts [0, 0]) = [zero] := by decide
example : Table.witnesses (Table.restrict observedContexts [0, 1]) = [identity] := by decide
example : surrounding.cached [point 0, point 1] [0, 0] = some 10 := by decide
example : surrounding.cached [point 0, point 1] [0, 1] = some 11 := by decide

private def sharedCalls : Context 0 := ⟨[point 0, point 1, point 1], List.sum⟩

example : sharedCalls.preparedInputs [point 0] = [point 0, point 1] := by decide
example : sharedCalls.cached [point 0, point 1] [0, 1] = some 2 := by decide

private def envPoint (value : Nat) : Observation 1 := ⟨0, ⟨#[value], rfl⟩⟩
private def envDemand : Demand 1 := ⟨[.zero, .environment 0], 0, [⟨envPoint 0, 0⟩]⟩
private def envRevision := (State.start envDemand).revise [⟨envPoint 1, 1⟩]

-- The same argument with a different environment also requires a new observation.
example : lookupObservation (envPoint 1) [envPoint 0] [0] = none := by decide
example : Table.witnesses envRevision.classes = [.atom (.environment 0)] := by decide

-- The finite acceptance grammar also has an exact evaluator written as
-- a source relation. Its checked denotation transfers the witness tests
-- to the same source interpretation used by the operational runtime.
private def sourceProgram : Program := ⟨[], []⟩

private def sourceInput (code : Pat) : Pat :=
  Term.mk "run" [code, Term.mk "example" [.var 0, .sym "environment"]]

private def sourceZero : Span := ⟨sourceInput (.sym "zero"), .sym "z", []⟩
private def sourceIdentity : Span := ⟨sourceInput (.sym "arg"), .var 0, []⟩
private def sourceAddZero : Span := ⟨sourceInput (.app (.app (.sym "add") (.sym "zero")) (.sym "zero")), .sym "z", []⟩

private def sourceQuery : Rel := .or (.span sourceZero) (.or (.span sourceIdentity) (.span sourceAddZero))

private theorem noEnv (o : Observation 0) : o.environment.toList = [] :=
  List.eq_nil_of_length_eq_zero (by simp)

private theorem evaluationInput_noEnv (o : Observation 0) (term : GTerm) :
    evaluationInput term o = Term.mk "run" [term, Term.mk "example" [numeral o.argument, .sym "environment"]] := by
  simp [evaluationInput, Observation.encode, noEnv, Term.mk]

private theorem input_eq_parts {o : Observation 0} {code : GTerm} {pat : Pat} {σ : Nat → GTerm}
    (h : evaluationInput code o = (sourceInput pat).bind σ) : code = pat.bind σ ∧ numeral o.argument = σ 0 := by
  rw [evaluationInput_noEnv] at h
  simpa [sourceInput, Term.mk, Term.bind] using h

private theorem sourceInput_den (o : Observation 0) (code : GTerm) (pat rhs : Pat) (result : Nat) :
    (evaluationInput code o, numeral result) ∈ Span.denAt sourceProgram.sorts.interp ⟨sourceInput pat, rhs, []⟩ ↔
      ∃ σ : Nat → GTerm, code = pat.bind σ ∧ numeral o.argument = σ 0 ∧ numeral result = rhs.bind σ := by
  constructor
  · rintro ⟨σ, hl, hr, _⟩
    have h := input_eq_parts hl
    exact ⟨σ, h.1, h.2, hr⟩
  · rintro ⟨σ, hc, ha, hr⟩
    refine ⟨σ, ?_, hr, by simp⟩
    simp [evaluationInput_noEnv, sourceInput, Term.mk, Term.bind, hc, ha]

private theorem source_den_unfold (o : Observation 0) (code : GTerm) (result : Nat) :
    (evaluationInput code o, numeral result) ∈ sourceProgram.pairs sourceQuery ↔
      (code = zero.encode ∧ result = 0) ∨
      (code = identity.encode ∧ result = o.argument) ∨
      (code = (Syntax.add zero zero).encode ∧ result = 0) := by
  change (_ ∈ Span.denAt _ sourceZero ∨ _ ∈ Span.denAt _ sourceIdentity ∨ _ ∈ Span.denAt _ sourceAddZero) ↔ _
  have zeroBranch : (evaluationInput code o, numeral result) ∈ Span.denAt sourceProgram.sorts.interp sourceZero ↔
      code = zero.encode ∧ result = 0 := by
    rw [sourceZero, sourceInput_den]
    simp only [zero, Syntax.encode, Atom.encode, Term.bind, ← numeral_injective.eq_iff (b := 0)]
    constructor
    · rintro ⟨σ, hc, ha, hr⟩
      exact ⟨hc, hr⟩
    · intro h
      exact ⟨fun _ => numeral o.argument, h.1, rfl, h.2⟩
  have ident : (evaluationInput code o, numeral result) ∈ Span.denAt sourceProgram.sorts.interp sourceIdentity ↔
      code = identity.encode ∧ result = o.argument := by
    rw [sourceIdentity, sourceInput_den]
    constructor
    · rintro ⟨σ, hc, ha, hr⟩
      exact ⟨hc, numeral_injective (hr.trans ha.symm)⟩
    · intro h
      exact ⟨fun _ => numeral o.argument, h.1, rfl, congrArg numeral h.2⟩
  have addZero : (evaluationInput code o, numeral result) ∈ Span.denAt sourceProgram.sorts.interp sourceAddZero ↔
      code = (Syntax.add zero zero).encode ∧ result = 0 := by
    rw [sourceAddZero, sourceInput_den]
    constructor
    · rintro ⟨σ, hc, ha, hr⟩
      exact ⟨hc, numeral_injective hr⟩
    · intro h
      exact ⟨fun _ => numeral o.argument, h.1, rfl, congrArg numeral h.2⟩
  rw [zeroBranch, ident, addZero]

private theorem allowed_equalPrograms (program : Syntax 0) (h : Syntax.Allowed equalPrograms.atoms equalPrograms.depth program) :
    program = zero ∨ program = .add zero zero := by
  cases program with
  | atom a =>
    change a ∈ [Atom.zero] at h
    exact Or.inl (congrArg Syntax.atom (List.mem_singleton.1 h))
  | add a b =>
    change Syntax.Allowed [.zero] 0 a ∧ Syntax.Allowed [.zero] 0 b at h
    have depthZero (p : Syntax 0) (hp : Syntax.Allowed [.zero] 0 p) : p = zero := by
      cases p with
      | atom x => exact congrArg Syntax.atom (List.mem_singleton.1 hp)
      | add l r => exact hp.elim
    exact Or.inr (by rw [depthZero a h.1, depthZero b h.2])

private theorem sourceCert : SourceEvaluator equalPrograms sourceProgram sourceQuery := by
  constructor
  intro p hp o r
  rw [source_den_unfold]
  rcases allowed_equalPrograms p hp with rfl | rfl <;>
    simp [zero, identity, Syntax.encode, Atom.encode, Syntax.eval, eq_comm]

example (p : GTerm) : p ∈ (State.start equalPrograms).sourceWitnesses ↔
    p ∈ sourceGrammar equalPrograms ∧ SourceSatisfies sourceProgram sourceQuery equalPrograms.examples p :=
  (State.start equalPrograms).sourceWitnesses_exact sourceCert p

private theorem allowed_sharedAtZero (program : Syntax 0)
    (h : Syntax.Allowed sharedAtZero.atoms sharedAtZero.depth program) :
    program = zero ∨ program = identity := by
  cases program with
  | add a b => exact h.elim
  | atom a =>
    change a ∈ [Atom.zero, Atom.argument] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    exact h.elim (fun h => Or.inl (congrArg Syntax.atom h)) (fun h => Or.inr (congrArg Syntax.atom h))

private theorem sourceCertShared : SourceEvaluator sharedAtZero sourceProgram sourceQuery := by
  constructor
  intro p hp o r
  rw [source_den_unfold]
  rcases allowed_sharedAtZero p hp with rfl | rfl <;>
    simp [zero, identity, Syntax.encode, Atom.encode, Syntax.eval, eq_comm]

example (term : GTerm) :
    term ∈ revisedState.sourceWitnesses ↔ term ∈ sharedState.sourceWitnesses ∧
      SourceSatisfies sourceProgram sourceQuery moreExamples term :=
  sharedState.sourceRevision_exact moreExamples sourceCertShared term

end Acceptance

end RwLog.Optimized.Synthesis
