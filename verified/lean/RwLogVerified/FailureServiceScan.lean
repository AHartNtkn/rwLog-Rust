import RwLogVerified.FailureServiceRows

/-!
# Exact paid prefixes of the captured join

Each ordinary scan reads one entry per unit. A learned row omission has
an empty ordinary output, so resuming appends exactly the same output
prefix whether or not a checked exclusion was installed.
-/

open Aeneas Aeneas.Std Result ControlFlow rwlog_core alloc.vec

set_option maxRecDepth 2048

namespace RwLogVerified.FailureService

open RwLog.Optimized.FailureReplay (Entry)
open FailureSession (Pins)
open FailureReplay (EntryAt)

def Prefix (entries : List (Entry 2 U32)) (grade position : Nat) : List Pair :=
  ordinaryAnswers (entries.take position) grade

structure BatchAt (entries : List (Entry 2 U32)) (grade : Usize) (before : Nat)
    (fuel : Usize) (out : failure_service.Batch) (after : Nat) : Prop where
  position : before ≤ after ∧ after ≤ entries.length
  ordered : Prefix entries grade.val before ++ out.answers.val = Prefix entries grade.val after
  paid : out.charged.val ≤ fuel.val
  stop : match out.stop with
    | .Complete => after = entries.length
    | .Paused => after < entries.length ∧ out.charged = fuel
    | .UnsupportedRow => False
  work :
    (out.charged = out.rows_read ∧ out.rows_skipped.val ≤ out.rows_read.val ∧
      after = before + out.rows_read.val) ∨
    (out.charged.val = 1 ∧ out.rows_read.val = 0 ∧ out.rows_skipped.val = after - before ∧ before < after)

private structure Scanning (entries : List (Entry 2 U32)) (grade : Usize) (before : Nat) (fuel : Usize)
    (position : Usize) (answers : Vec Pair) (read skipped : Usize) : Prop where
  within : position.val ≤ entries.length
  advanceCount : position.val = before + read.val
  ordered : Prefix entries grade.val before ++ answers.val = Prefix entries grade.val position.val
  paid : read.val ≤ fuel.val
  skipCount : skipped.val ≤ read.val
  answerCount : answers.val.length ≤ read.val

private theorem take_next (entries : List (Entry 2 U32)) (grade pos : Nat) (hpos : pos < entries.length) :
    Prefix entries grade (pos + 1) =
      Prefix entries grade pos ++ (rowAnswer grade entries[pos]).toList := by
  unfold Prefix ordinaryAnswers
  rw [List.take_succ_eq_append_getElem hpos, List.filterMap_append]
  cases he : rowAnswer grade entries[pos] <;> simp [he]

private theorem scan_next {entries : List (Entry 2 U32)} {grade : Usize} {start : Nat}
    {fuel position examined skipped next read omissions : Usize}
    {answers out : Vec Pair} (h : Scanning entries grade start fuel position answers examined skipped)
    (hin : position.val < entries.length) (hpos : next.val = position.val + 1)
    (hread : read.val = examined.val + 1) (hpaid : read.val ≤ fuel.val)
    (hskip : omissions.val ≤ read.val)
    (hout : out.val = answers.val ++ (rowAnswer grade.val entries[position.val]).toList) :
    Scanning entries grade start fuel next out read omissions := by
  have hnum := h.advanceCount
  refine ⟨by omega, by omega, ?_, hpaid, hskip, ?_⟩
  · rw [hout, ← List.append_assoc, h.ordered, hpos, take_next entries grade.val position.val hin]
  · have hcount := h.answerCount
    have hlen : (rowAnswer grade.val entries[position.val]).toList.length ≤ 1 := by
      cases rowAnswer grade.val entries[position.val] <;> simp
    simp only [hout, List.length_append]
    omega

private theorem scanned_batch {entries : List (Entry 2 U32)} {grade : Usize} {start : Nat} {fuel : Usize}
    {position read skipped : Usize} {answers : Vec Pair}
    (h : Scanning entries grade start fuel position answers read skipped) (stop : failure_service.Stop)
    (hstop : match stop with
      | .Complete => position.val = entries.length
      | .Paused => position.val < entries.length ∧ read = fuel
      | .UnsupportedRow => False) :
    BatchAt entries grade start fuel ⟨stop, answers, read, read, skipped⟩ position.val := by
  have hp := h.advanceCount
  exact ⟨⟨by omega, h.within⟩, h.ordered, h.paid, hstop, Or.inl ⟨rfl, h.skipCount, h.advanceCount⟩⟩

/-- The actual row loop preserves the ordinary ordered prefix and charges
every row it visits, including candidate rows with a learned exclusion. -/
theorem scan_spec (entries : Slice failure_replay.Entry) (model : List (Entry 2 U32))
    (hrows : List.Forall₂ EntryAt entries.val model) (hshape : ∀ e ∈ model, Atomic e)
    (grade position fuel : Usize) (exclude : Option Pins)
    (hp : position.val ≤ model.length) (hskip : Permits model grade.val exclude) :
    failure_service.scan entries grade exclude position fuel ⦃ out next =>
      BatchAt model grade position.val fuel out next.val ⦄ := by
  unfold failure_service.scan failure_service.scan_loop
  let start := position.val
  apply loop.spec_decr_nat (fun state : Usize × Vec Pair × Usize × Usize => model.length - state.1.val)
    (fun state => Scanning model grade start fuel state.1 state.2.1 state.2.2.1 state.2.2.2)
  · rintro ⟨pos, answers, read, skipped⟩ h
    unfold failure_service.scan_loop.body
    dsimp only at h ⊢
    have hlength := hrows.length_eq
    split
    · rename_i hmore
      have hi : pos.val < entries.val.length := by scalar_tac
      have hm : pos.val < model.length := hlength ▸ hi
      split
      · rename_i hfuel
        simp only [failure_service.batch, bind_ok, WP.spec_ok]
        exact scanned_batch h .Paused ⟨hm, hfuel⟩
      · rename_i hcredit
        step with Slice.index_usize_spec entries pos hi as ⟨entry, hentry⟩
        let e := model[pos.val]
        have hat : EntryAt entry e := by
          simpa only [List.get_eq_getElem, ← hentry] using hrows.get hi hm
        have hem : e ∈ model := List.getElem_mem hm
        step with read_row_spec entry e hat grade exclude hem (hshape e hem) hskip as ⟨result, hresult⟩
        have hread := h.paid
        step with Usize.add_spec (x := read) (y := 1#usize) (by scalar_tac) as ⟨readNext, hreadNext⟩
        have hr : readNext.val = read.val + 1 := by scalar_tac
        have hpaid : readNext.val ≤ fuel.val := by scalar_tac
        have hsk := h.skipCount
        cases result with
        | Unsupported => exact hresult.elim
        | Empty =>
          step with Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
          have hn : next.val = pos.val + 1 := by scalar_tac
          refine ⟨scan_next h hm hn hr hpaid (by omega) ?_, ?_⟩
          · change rowAnswer grade.val e = none at hresult
            simp [show model[pos.val] = e from rfl, hresult]
          · omega
        | Covered =>
          step with Usize.add_spec (x := skipped) (y := 1#usize) (by scalar_tac) as ⟨skipNext, hskipNext⟩
          step with Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
          have hn : next.val = pos.val + 1 := by scalar_tac
          have hsn : skipNext.val = skipped.val + 1 := by scalar_tac
          refine ⟨scan_next h hm hn hr hpaid (by omega) ?_, ?_⟩
          · have hnone := hresult.1
            change rowAnswer grade.val e = none at hnone
            simp [show model[pos.val] = e from rfl, hnone]
          · omega
        | Pair pair =>
          have hs := h.answerCount
          step with Vec.push_spec answers pair (by scalar_tac) as ⟨out, hout⟩
          step with Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
          have hn : next.val = pos.val + 1 := by scalar_tac
          refine ⟨scan_next h hm hn hr hpaid (by omega) ?_, ?_⟩
          · change rowAnswer grade.val e = some pair at hresult
            simpa only [show model[pos.val] = e from rfl, hresult, Option.toList_some] using hout
          · omega
    · rename_i hnone
      have hbounded := h.within
      have hend : pos.val = model.length := by scalar_tac
      simp only [failure_service.batch, bind_ok, WP.spec_ok]
      exact scanned_batch h .Complete hend
  · exact ⟨hp, by simp [start], by simp [start, Vec.new], Nat.zero_le _, Nat.le_refl _, Nat.le_refl _⟩

end RwLogVerified.FailureService
