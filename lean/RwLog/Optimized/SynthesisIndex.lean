import RwLog.Optimized.Synthesis

/-!
# Indexed reading of packed synthesis witnesses

Compile counts on the packed choice and product nodes once. A cursor
reads one numeric position without materializing the other syntax
witnesses or re-evaluating their behavior signatures.
-/

namespace RwLog.Optimized.SynthesisIndex

open Synthesis (Syntax Provenance Bucket Table)

structure Index (slots : Nat) where
  count : Nat
  read : Nat → Option (Syntax slots)

variable {slots : Nat}

def singleton (program : Syntax slots) : Index slots :=
  ⟨1, fun i => if i = 0 then some program else none⟩

def append (left right : Index slots) : Index slots :=
  ⟨left.count + right.count, fun i =>
    if i < left.count then left.read i else right.read (i - left.count)⟩

def product (left right : Index slots) : Index slots :=
  ⟨left.count * right.count, fun i =>
    if i < left.count * right.count then do
      let l ← left.read (i / right.count)
      let r ← right.read (i % right.count)
      some (.add l r)
    else none⟩

def index : Provenance slots → Index slots
  | .atom a => singleton (.atom a)
  | .union left right => append (index left) (index right)
  | .add left right => product (index left) (index right)

def Index.Covers (idx : Index slots) (program : Syntax slots) : Prop :=
  ∃ i, idx.read i = some program

def Index.ExactCount (idx : Index slots) : Prop :=
  ∀ i, (idx.read i).isSome = true ↔ i < idx.count

private theorem append_hits (left right : Index slots) (bound : left.ExactCount)
    (program : Syntax slots) :
    (append left right).Covers program ↔ left.Covers program ∨ right.Covers program := by
  constructor
  · rintro ⟨i, read⟩
    change (if i < left.count then left.read i else right.read (i - left.count)) = _ at read
    split at read
    · exact Or.inl ⟨_, read⟩
    · exact Or.inr ⟨_, read⟩
  · rintro (⟨i, read⟩ | ⟨i, read⟩)
    · have hi := (bound i).mp (by simp [read])
      exact ⟨i, by simp [append, hi, read]⟩
    · refine ⟨left.count + i, ?_⟩
      have hn : ¬ left.count + i < left.count := by omega
      simp [append, hn, read]

private theorem append_count (left right : Index slots) (hl : left.ExactCount) (hr : right.ExactCount) :
    (append left right).ExactCount := by
  intro i
  unfold append
  dsimp only
  split
  · rw [hl]
    omega
  · rw [hr]
    omega

private theorem product_count (left right : Index slots) (hl : left.ExactCount) (hr : right.ExactCount) :
    (product left right).ExactCount := by
  intro i
  unfold product
  dsimp only
  split
  · rename_i inside
    have positive : 0 < right.count := by
      by_contra! zero
      have hizero : right.count = 0 := by omega
      simp [hizero] at inside
    have hi : i / right.count < left.count := (Nat.div_lt_iff_lt_mul positive).mpr inside
    have first := (hl _).mpr hi
    have second := (hr _).mpr (Nat.mod_lt i positive)
    cases hl : left.read (i / right.count) <;> cases hr : right.read (i % right.count) <;>
      simp_all
  · simp_all

private theorem product_hits (left right : Index slots) (hl : left.ExactCount) (hr : right.ExactCount)
    (program : Syntax slots) :
    (product left right).Covers program ↔
      ∃ a b, left.Covers a ∧ right.Covers b ∧ program = .add a b := by
  constructor
  · rintro ⟨i, read⟩
    change (if i < left.count * right.count then _ else none) = _ at read
    split at read
    · obtain ⟨a, ha, rest⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b, hb, he⟩ := Option.bind_eq_some_iff.mp rest
      exact ⟨a, b, ⟨_, ha⟩, ⟨_, hb⟩, (Option.some.inj he).symm⟩
    · contradiction
  · rintro ⟨a, b, ⟨i, ha⟩, ⟨j, hb⟩, rfl⟩
    have hi := (hl i).mp (by simp [ha])
    have hj := (hr j).mp (by simp [hb])
    have hp : 0 < right.count := by omega
    let chosen := i * right.count + j
    have hd : chosen / right.count = i := by
      change (i * right.count + j) / right.count = i
      rw [Nat.mul_comm i right.count, Nat.mul_add_div hp, Nat.div_eq_of_lt hj, Nat.add_zero]
    have hm : chosen % right.count = j := by
      simp [chosen, Nat.add_mod, Nat.mod_eq_of_lt hj]
    have hchosen : chosen < left.count * right.count :=
      (Nat.div_lt_iff_lt_mul hp).mp (by rwa [hd])
    exact ⟨chosen, by simp [product, hchosen, hd, hm, ha, hb]⟩

theorem index_exact (grammar : Provenance slots) :
    (index grammar).ExactCount ∧
      ∀ program, (index grammar).Covers program ↔ grammar.Contains program := by
  induction grammar with
  | atom a =>
    constructor
    · intro i
      cases i <;> simp [index, singleton]
    · intro program
      change (∃ i, (if i = 0 then some (.atom a) else none) = some program) ↔ program = .atom a
      constructor
      · rintro ⟨i, read⟩
        split at read
        · exact (Option.some.inj read).symm
        · contradiction
      · rintro rfl
        exact ⟨0, rfl⟩
  | add left right hl hr =>
    exact ⟨product_count _ _ hl.1 hr.1, fun p => by
      simpa only [index, Provenance.Contains, hl.2, hr.2] using
        product_hits (index left) (index right) hl.1 hr.1 p⟩
  | union left right hl hr =>
    exact ⟨append_count _ _ hl.1 hr.1, fun p => by
      simpa only [index, Provenance.Contains, hl.2, hr.2] using
        append_hits (index left) (index right) hl.1 p⟩

def tableIndex : Table slots → Index slots
  | [] => ⟨0, fun _ => none⟩
  | row :: rows => append (index row.programs) (tableIndex rows)

theorem tableIndex_exact (rows : Table slots) :
    (tableIndex rows).ExactCount ∧
      ∀ program, (tableIndex rows).Covers program ↔ program ∈ rows.witnesses := by
  induction rows with
  | nil => simp [tableIndex, Index.ExactCount, Index.Covers, Table.witnesses]
  | cons row rows ih =>
    have first := index_exact row.programs
    refine ⟨append_count _ _ first.1 ih.1, ?_⟩
    intro program
    rw [tableIndex, append_hits _ _ first.1, first.2, ih.2]
    simp [Table.witnesses]

theorem stateIndex_source_exact {d : Synthesis.Demand slots} (state : Synthesis.State d)
    {P : Program} {q : Rel} (source : Synthesis.SourceEvaluator d P q) (term : GTerm) :
    (∃ program, (tableIndex state.classes).Covers program ∧ program.encode = term) ↔
      term ∈ Synthesis.sourceGrammar d ∧ Synthesis.SourceSatisfies P q d.examples term := by
  rw [← state.sourceWitnesses_exact source term]
  simp only [(tableIndex_exact state.classes).2, Synthesis.State.sourceWitnesses, List.mem_map]

inductive Step (slots : Nat) where
  | done
  | emits (program : Syntax slots) (next : Nat)

def advance (idx : Index slots) (i : Nat) : Step slots :=
  match idx.read i with
  | none => .done
  | some program => .emits program (i + 1)

theorem advance_done {idx : Index slots} (exactCount : idx.ExactCount) (i : Nat) :
    advance idx i = .done ↔ idx.count ≤ i := by
  unfold advance
  cases h : idx.read i with
  | none =>
    have hnot : ¬ i < idx.count := fun hi => by simpa [h] using (exactCount i).mpr hi
    simp [Nat.le_of_not_gt hnot]
  | some program =>
    have hi := (exactCount i).mp (by simp [h])
    simp [Nat.not_le_of_lt hi]

theorem advance_emits (idx : Index slots) (i next : Nat) (program : Syntax slots) :
    advance idx i = .emits program next ↔ idx.read i = some program ∧ next = i + 1 := by
  unfold advance
  cases h : idx.read i <;> simp [eq_comm]

private def choices : Provenance 0 := .union (.atom .zero) (.atom .argument)

private def doubled : Nat → Provenance 0
  | 0 => choices
  | k + 1 => let child := doubled k; .add child child

#guard (index (doubled 6)).count == 2 ^ 64
#guard ((index (doubled 6)).read (2 ^ 64 - 1)).isSome
#guard ((index (doubled 6)).read (2 ^ 64)).isNone

end RwLog.Optimized.SynthesisIndex
