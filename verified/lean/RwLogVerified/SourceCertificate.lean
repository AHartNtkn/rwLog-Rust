import RwlogCertificate.Funs
import RwlogSourceCertificate.Funs

open Aeneas Aeneas.Std Result

namespace RwLogVerified.SourceCertificate

theorem spelling_read {spelling : String} {bytes : Slice U8}
    (read : alloc.string.String.as_bytes spelling = .ok bytes) : bytes.val = spellingBytes spelling := by
  unfold alloc.string.String.as_bytes at read
  split at read
  · cases Result.ok_injective read
    exact Slice.from_val _ _
  · simp at read

theorem spelling_bytes_injective : Function.Injective spellingBytes := by
  intro left right equal
  apply String.toByteArray_inj.mp
  apply ByteArray.ext
  apply Array.toList_inj.mp
  have restored := congrArg (List.map (fun byte : U8 => UInt8.ofBitVec byte.bv)) equal
  simp [spellingBytes, List.map_map, Function.comp_def] at restored
  exact congrArg Array.toList restored

/-- A successful checked spelling is the exact raw String at the claimed ID. -/
theorem spelled_at {symbols : Slice String} {id : Usize} {raw : String}
    (accepted : rwlog_certificate.source.spelled symbols id raw = .ok true) :
    symbols.val[id.val]? = some raw := by
  unfold rwlog_certificate.source.spelled at accepted
  have read : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice String) symbols id =
      .ok symbols.val[id.val]? := rfl
  rw [read, Std.bind_ok] at accepted
  cases storedAt : symbols.val[id.val]? with
  | none => rw [storedAt] at accepted; simp at accepted
  | some stored =>
    rw [storedAt] at accepted
    by_cases rawFits : (spellingBytes raw).length ≤ Usize.max
    · by_cases storedFits : (spellingBytes stored).length ≤ Usize.max
      · simp only [alloc.string.String.as_bytes, rawFits, storedFits, dite_eq_left, Std.bind_ok] at accepted
        have exactCompare := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8
          (Slice.from (spellingBytes raw) rawFits) (Slice.from (spellingBytes stored) storedFits)
          (by intro x y; simp [WP.spec_ok])
        rw [accepted, WP.spec_ok] at exactCompare
        have same := congrArg Slice.val (exactCompare.mp rfl)
        have sameSpelling := spelling_bytes_injective (by simpa using same)
        rw [sameSpelling]
      · simp [alloc.string.String.as_bytes, rawFits, storedFits] at accepted
    · simp [alloc.string.String.as_bytes, rawFits] at accepted

open rwlog_certificate

abbrev Node := rwlog_certificate.rwlog_term.view.Node
abbrev TermRecord := U8 × Usize × Usize

/-- The shared wire shape keeps the original input variable number. -/
def termRecord : Node → TermRecord
  | .Var slot => (0#u8, slot, 0#usize)
  | .Sym symbol => (1#u8, symbol, 0#usize)
  | .App fn arg => (2#u8, fn, arg)

def RecordsBetween (nodes : Slice Node) (records : Slice TermRecord) (first stop : Nat) : Prop :=
  ∀ i, first ≤ i → i < stop →
    ∃ node, nodes.val[i]? = some node ∧ records.val[i]? = some (termRecord node)

private theorem source_term_matcher (node : Node) (record : TermRecord) :
    source_term_record_matches node record ⦃ accepted => accepted = true ↔ record = termRecord node ⦄ := by
  obtain ⟨tag, first, second⟩ := record
  cases node <;>
    simp [source_term_record_matches, termRecord, source.VARIABLE, source.SYMBOL,
      source.APPLICATION] <;> repeat' split <;> simp_all [WP.spec_ok]

private theorem source_term_record_loop (nodes : Slice Node) (records : Slice TermRecord)
    (lengths : records.val.length ≤ nodes.val.length) (initial : Usize) (inside : initial.val ≤ records.val.length) :
    check_source_term_records_loop nodes records initial ⦃ accepted =>
      accepted = true ↔ RecordsBetween nodes records initial.val records.val.length ⦄ := by
  unfold check_source_term_records_loop
  apply loop.spec_decr_nat (fun i : Usize => records.val.length - i.val)
    (fun i => initial.val ≤ i.val ∧ i.val ≤ records.val.length ∧
      RecordsBetween nodes records initial.val i.val)
  · intro i ⟨begins, atMost, scanned⟩
    unfold check_source_term_records_loop.body
    dsimp only
    split
    · have atRecord : i.val < records.val.length := by scalar_tac
      have atNode : i.val < nodes.val.length := by omega
      step with Slice.index_usize_spec nodes i atNode as ⟨node, selectedNode⟩
      step with Slice.index_usize_spec records i atRecord as ⟨record, selectedRecord⟩
      have nodeAt : nodes.val[i.val]? = some node := by simp [selectedNode]
      have recordAt : records.val[i.val]? = some record := by simp [selectedRecord]
      refine WP.spec_bind (source_term_matcher node record) fun valid matched => ?_
      cases valid with
      | false =>
        have rejected : ¬ RecordsBetween nodes records initial.val records.val.length := by
          intro anyway
          obtain ⟨prior, found, same⟩ := anyway i.val begins atRecord
          have earlier := Option.some.inj (nodeAt.symm.trans found)
          subst prior
          exact Bool.false_ne_true (matched.mpr (Option.some.inj (recordAt.symm.trans same)))
        exact (WP.spec_ok _).mpr (by simp [rejected])
      | true =>
        simp only [ite_true]
        step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨next, nextVal⟩
        refine ⟨by omega, by omega, ?_, by omega⟩
        intro j lo hi
        by_cases earlier : j < i.val
        · exact scanned j lo earlier
        · have equal : j = i.val := by omega
          subst j
          exact ⟨node, nodeAt, recordAt.trans (congrArg some (matched.mp rfl))⟩
    · have atEnd : i.val = records.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (by simpa [atEnd] using scanned)
  · exact ⟨le_rfl, inside, fun _ lo hi => (Nat.not_lt_of_ge lo hi).elim⟩

/-- Every checked source slot has the identical raw-slot record in the witness
arena prefix. Dense span slots use a separate renaming witness. -/
theorem check_source_term_records_spec (nodes : Slice Node) (records : Slice TermRecord) :
    check_source_term_records nodes records ⦃ accepted => accepted = true ↔
      records.val.length ≤ nodes.val.length ∧ RecordsBetween nodes records 0 records.val.length ⦄ := by
  unfold check_source_term_records
  dsimp only
  split
  · have impossible : ¬ records.val.length ≤ nodes.val.length := by scalar_tac
    simp [WP.spec_ok, impossible]
  · have lengths : records.val.length ≤ nodes.val.length := by scalar_tac
    simpa only [lengths, true_and, show (0#usize).val = 0 from rfl] using
      source_term_record_loop nodes records lengths 0#usize (Nat.zero_le _)

end RwLogVerified.SourceCertificate
