import Aeneas
import RwLogVerified.FailureReplaySource

/-!
# Ordinary ordered readout of a captured atomic join

The compiled table contains a Cartesian enumeration of atom rows with
one private join key and two public endpoints. This reference readout
visits every entry in order. Its denotation is the grade-bounded source
relation of the recognized query.
-/

open Aeneas Aeneas.Std RwLog RwLog.Optimized

namespace RwLogVerified.FailureService

open FailureReplaySource (branch branches compile observe pin decodePair)
open RwLog.Optimized.FailureReplay

abbrev Pair := U32 × U32

def atomic (x leftKey rightKey y : U32) : Candidate 2 U32 :=
  ⟨1, 0, ⟨pin 0 x, fun _ => leftKey, 1⟩, ⟨pin 1 y, fun _ => rightKey, 1⟩⟩

inductive Atomic : Entry 2 U32 → Prop where
  | marker : Atomic .alternative
  | candidate (x leftKey rightKey y : U32) : Atomic (.candidate (atomic x leftKey rightKey y))

private theorem branches_atomic {encode : Sym → Option U32} {q : Rel} {alts : List (Alternative 2 U32)}
    (h : branches encode q = some alts) :
    ∀ alt ∈ alts, ∃ left right, alt = branch left right := by
  induction q generalizing alts with
  | zero =>
    simp [branches] at h
    subst alts
    simp
  | or a b ihA ihB =>
    simp only [branches, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨left, hl, right, hr, rfl⟩ := h
    intro alt ha
    exact (List.mem_append.mp ha).elim (ihA hl alt) (ihB hr alt)
  | seq a b =>
    simp only [branches, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨left, _, right, _, rfl⟩ := h
    rintro _ ha
    exact ⟨left, right, List.mem_singleton.mp ha⟩
  | and | conv | call | span => contradiction

/-- Shape of every entry in any correctly compiled table. -/
theorem compile_atomic {encode : Sym → Option U32} {q : Rel} (id : Nat)
    {snapshot : Snapshot 2 U32} (h : compile encode id q = some snapshot) :
    ∀ row ∈ snapshot.entries, Atomic row := by
  obtain ⟨alts, ha, rfl⟩ := Option.map_eq_some_iff.mp h
  intro row hr
  obtain ⟨alt, halt, hentry⟩ := List.mem_flatMap.mp hr
  obtain ⟨left, right, rfl⟩ := branches_atomic ha alt halt
  simp only [Alternative.entries, List.mem_cons, List.mem_flatMap, branch] at hentry
  rcases hentry with rfl | ⟨l, hl, hrow⟩
  · exact .marker
  · obtain ⟨⟨x, a⟩, _, rfl⟩ := List.mem_map.mp hl
    obtain ⟨r, hR, rfl⟩ := List.mem_map.mp hrow
    obtain ⟨⟨b, y⟩, _, rfl⟩ := List.mem_map.mp hR
    exact .candidate x a b y

def valuesOf (pair : Pair) : Assignment 2 U32 :=
  fun i => if i = 0 then pair.1 else pair.2

@[simp] theorem values_input (pair : Pair) : valuesOf pair 0 = pair.1 := rfl
@[simp] theorem values_output (pair : Pair) : valuesOf pair 1 = pair.2 := rfl

def rowAnswer (grade : Nat) : Entry 2 U32 → Option Pair
  | .alternative => none
  | .candidate candidate => do
    let x ← candidate.left.bindings 0
    let y ← candidate.right.bindings 1
    if grade < 2 then
      none
    else
      if h : 0 < candidate.locals then
        if candidate.left.joinValues ⟨0, h⟩ = candidate.right.joinValues ⟨0, h⟩ then some (x, y)
        else none
      else none

@[simp] theorem rowAnswer_atomic (grade : Nat) (x a b y : U32) :
    rowAnswer grade (.candidate (atomic x a b y)) =
      if grade < 2 then none else if a = b then some (x, y) else none := by
  simp [rowAnswer, atomic, pin]
  rfl

private theorem accepts_pin (v : Assignment 2 U32) (side : Fin 2) (atom : U32) :
    Mask.Accepts (pin side atom) v ↔ v side = atom := by
  constructor
  · intro h
    exact h side atom (by simp [pin])
  · intro h i x hx
    by_cases he : i = side
    · subst i
      simpa [pin, h] using hx
    · simp [pin, he] at hx

theorem rowAnswer_iff {row : Entry 2 U32} (shape : Atomic row) (grade : Nat) (v : Assignment 2 U32) :
    rowAnswer grade row = some (v 0, v 1) ↔ row.Holds grade v := by
  cases shape with
  | marker => simp [rowAnswer, Entry.Holds]
  | candidate x a b y =>
    rw [rowAnswer_atomic]
    simp only [Entry.Holds, Candidate.Holds, Candidate.grade, atomic, Nat.reduceAdd, accepts_pin,
      forall_const]
    by_cases hg : grade < 2
    · simp [hg, Nat.not_le_of_gt hg]
    · have hgrade : 2 ≤ grade := Nat.le_of_not_gt hg
      by_cases he : a = b <;> simp [hg, hgrade, he, eq_comm]

def ordinaryAnswers (entries : List (Entry 2 U32)) (grade : Nat) : List Pair :=
  entries.filterMap (rowAnswer grade)

def emittedPairs (label : U32 → Sym) (answers : List Pair) : PRel :=
  {pair | ∃ result ∈ answers, decodePair label result = pair}

def Admissible (entries : List (Entry 2 U32)) (grade : Nat) (mask : Mask 2 U32) : Prop :=
  ¬ PossibleIn entries grade mask

/-- A covered entry cannot emit even if its ordinary local join check is
skipped. This also covers a grade-bounded impossible ground assignment. -/
theorem excluded_row_empty {entries : List (Entry 2 U32)} {grade : Nat} {mask : Mask 2 U32}
    (hex : Admissible entries grade mask) {entry : Entry 2 U32} (hm : entry ∈ entries)
    (hshape : Atomic entry) {result : Pair} (ha : Mask.Accepts mask (valuesOf result)) :
    rowAnswer grade entry ≠ some result := by
  intro hr
  have hrow := (rowAnswer_iff hshape grade (valuesOf result)).mp (by simpa using hr)
  exact hex ⟨valuesOf result, ha, entry, hm, hrow⟩

theorem excluded_all_empty {entries : List (Entry 2 U32)} {grade : Nat} {mask : Mask 2 U32}
    (hex : Admissible entries grade mask) (hAll : ∀ row ∈ entries, Atomic row)
    (hfree : ∀ v, Mask.Accepts mask v) {part : List (Entry 2 U32)} (hpart : ∀ row ∈ part, row ∈ entries) :
    ordinaryAnswers part grade = [] := by
  unfold ordinaryAnswers
  apply List.filterMap_eq_nil_iff.mpr
  intro row hm
  cases h : rowAnswer grade row with
  | none => rfl
  | some result =>
    exact (excluded_row_empty hex (hpart row hm) (hAll row (hpart row hm)) (hfree (valuesOf result)) h).elim

/-- The exact ordered finite readout yields every grade-bounded source pair
in the represented fragment. Any multiplicity comes from source rows. -/
theorem compile_answers_exact {encode : Sym → Option U32} {label : U32 → Sym}
    (keys : ∀ sym key, encode sym = some key → label key = sym) (hinj : Function.Injective label)
    (P : Program) (q : Rel) (id grade : Nat) {snapshot : Snapshot 2 U32}
    (h : compile encode id q = some snapshot) :
    emittedPairs label (ordinaryAnswers snapshot.entries grade) = levelPairs P grade q := by
  have hShape := compile_atomic id h
  have bridge := FailureReplaySource.compile_sourceBridge keys hinj P q id h
  ext pair
  constructor
  · rintro ⟨result, hm, rfl⟩
    obtain ⟨entry, he, hr⟩ := List.mem_filterMap.mp hm
    have hv := (rowAnswer_iff (hShape entry he) grade (valuesOf result)).mp (by simpa using hr)
    exact (bridge.exactAt grade (valuesOf result)).mp ⟨entry, he, hv⟩
  · intro hp
    have hfull : pair ∈ P.pairs q := by
      rw [← iUnion_levelPairs P q]
      exact Set.mem_iUnion.mpr ⟨grade, hp⟩
    obtain ⟨v, rfl⟩ := FailureReplaySource.compile_observe keys P q id h hfull
    obtain ⟨entry, he, hr⟩ := (bridge.exactAt grade v).mpr hp
    exact ⟨(v 0, v 1), List.mem_filterMap.mpr ⟨entry, he, (rowAnswer_iff (hShape entry he) grade v).mpr hr⟩, rfl⟩

end RwLogVerified.FailureService
