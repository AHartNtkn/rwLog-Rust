import RwLogVerified.SynthesisBuckets.Restrict

namespace RwLogVerified.SynthesisBuckets

open RwLog.Optimized.Synthesis (Table Syntax)

private theorem keys_insert {slots : Nat} (row : Bucket slots) (table : Table slots) (k : List Nat) :
    k ∈ (insertBucket row table).map RwLog.Optimized.Synthesis.Bucket.results ↔
    k = row.results ∨ k ∈ table.map RwLog.Optimized.Synthesis.Bucket.results := by
  induction table with
  | nil => simp [insertBucket]
  | cons old rest ih =>
    unfold insertBucket
    by_cases he : row.results = old.results
    · simp [he, mergeBucket]
    · rw [ite_eq_right he]
      simp only [List.map_cons, List.mem_cons, ih]
      exact or_left_comm

private theorem keys_insert_nodup {slots : Nat} (row : Bucket slots) (table : Table slots)
    (h : (table.map RwLog.Optimized.Synthesis.Bucket.results).Nodup) :
    ((insertBucket row table).map RwLog.Optimized.Synthesis.Bucket.results).Nodup := by
  induction table with
  | nil => simp [insertBucket]
  | cons old rest ih =>
    unfold insertBucket
    by_cases he : row.results = old.results
    · simpa [he, mergeBucket] using h
    · rw [ite_eq_right he]
      obtain ⟨hhead, htail⟩ := List.nodup_cons.1 h
      exact List.nodup_cons.2
        ⟨fun hm => ((keys_insert row rest old.results).1 hm).elim (fun h' => he h'.symm) hhead,
          ih htail⟩

theorem group_keys_nodup {slots : Nat} (rows : Table slots) :
    ((groupModel rows).map RwLog.Optimized.Synthesis.Bucket.results).Nodup := by
  induction rows with
  | nil => exact List.nodup_nil
  | cons row rest ih => exact keys_insert_nodup row (groupModel rest) ih

/-- A program remains in the result precisely when it was present in the
original provenance, independent of whether other programs share its key. -/
theorem group_witnesses {slots : Nat} (rows : Table slots) (p : Syntax slots) :
    p ∈ (groupModel rows).witnesses ↔ p ∈ rows.witnesses := by
  simp [Table.mem_witnesses, group_realizes]

end RwLogVerified.SynthesisBuckets
