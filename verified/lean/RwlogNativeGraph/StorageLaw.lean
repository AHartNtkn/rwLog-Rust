module
public import RwlogNativeGraph.StorageModel
@[expose] public section

open Aeneas Aeneas.Std
open alloc.vec (Vec)

namespace native_storage.Model

variable {K V : Type} [DecidableEq K]

theorem lookup_set (entries : List (K × V)) (key read : K) (value : V) :
    lookup read (set key value entries) = if key = read then some value else lookup read entries := by
  induction entries with
  | nil => simp [lookup, set]
  | cons next rest ih =>
    obtain ⟨prior, old⟩ := next
    by_cases writePrior : prior = key
    · subst prior
      simp only [set, ite_true, lookup]
      split <;> simp_all
    · by_cases readPrior : prior = read
      · subst prior
        have distinct : key ≠ read := Ne.symm writePrior
        simp [lookup, set, distinct, writePrior]
      · simp [set, lookup, writePrior, readPrior, ih]

theorem set_length_le (entries : List (K × V)) (key : K) (value : V) :
    (set key value entries).length ≤ entries.length + 1 := by
  induction entries with
  | nil => simp [set]
  | cons next rest ih =>
    obtain ⟨prior, old⟩ := next
    by_cases writePrior : prior = key <;> simp [set, writePrior, ih]

theorem insert_exact (before : Index K V) (key : K) (value : V)
    (room : before.entries.val.length < Usize.max) :
    ∃ after, insert before key value = .ok ((), after) ∧
      ∀ read, lookup read after.entries.val =
        if key = read then some value else lookup read before.entries.val := by
  have fits := (set_length_le before.entries.val key value).trans (by omega : _ ≤ Usize.max)
  refine ⟨⟨Vec.from _ fits⟩, by simp [insert, fits], fun read => ?_⟩
  change lookup read (Vec.from (set key value before.entries.val) fits).val = _
  rw [Vec.from_val]
  exact lookup_set before.entries.val key read value

theorem set_length (entries : List (K × V)) (key : K) (value : V) :
    (set key value entries).length = entries.length + (if (lookup key entries).isSome then 0 else 1) := by
  induction entries with
  | nil => simp [set, lookup]
  | cons next rest ih =>
    obtain ⟨prior, old⟩ := next
    by_cases writePrior : prior = key
    · simp [set, lookup, writePrior]
    · simp [set, lookup, writePrior, ih]
      omega

/-- The actual map entry operation preserves existing IDs and allocates only on a miss. -/
theorem getOrInsert_exact (before : Index K V) (key : K) (fresh : V)
    (room : before.entries.val.length < Usize.max) :
    ∃ current after, getOrInsert before key fresh = .ok (current, after) ∧
      current = (lookup key before.entries.val).getD fresh ∧
      after.entries.val.length = before.entries.val.length +
        (if (lookup key before.entries.val).isSome then 0 else 1) ∧
      ∀ read, lookup read after.entries.val =
        if key = read then some current else lookup read before.entries.val := by
  cases found : lookup key before.entries.val with
  | some value =>
    refine ⟨value, before, by simp [getOrInsert, found], by simp, by simp, ?_⟩
    intro read
    by_cases eq : key = read
    · simpa [eq] using found
    · simp [eq]
  | none =>
    have fits := (set_length_le before.entries.val key fresh).trans (by omega : _ ≤ Usize.max)
    let after : Index K V := ⟨Vec.from _ fits⟩
    have exactEntries : after.entries.val = set key fresh before.entries.val := Vec.from_val _ _
    refine ⟨fresh, after, by simp [getOrInsert, found, insert, fits, after],
      by simp, ?_, ?_⟩
    · rw [exactEntries, set_length, found]
    · intro read
      rw [exactEntries]
      exact lookup_set before.entries.val key read fresh

end native_storage.Model
