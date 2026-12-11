import RwLogVerified.RuntimeAgenda

/-! Exact row and reader effects of the Rust methods called by the scheduler.
Rows and routes are parametric because the vector methods move or preserve them. -/

open Aeneas Aeneas.Std Result alloc.vec rwlog_agenda

namespace RwLogVerified.RuntimeDelivery

abbrev Fallible := core.result.Result
abbrev Reader := delivery.Reader

def RegisterAt {Route : Type} (before : Vec (Reader Route)) (retained : Usize)
    (route : Route) (debt : Usize)
    (out : Fallible delivery.Registered delivery.DeliveryError × Vec (Reader Route)) : Prop :=
  match out.1 with
  | .Err error =>
    error = .Capacity ∧ out.2.val = before.val ∧
      (Usize.max < debt.val + retained.val ∨ before.val.length = Usize.max)
  | .Ok record =>
    record.reader.val = before.val.length ∧
    record.debt.val = debt.val + retained.val ∧
    record.queued = decide (0 < retained.val) ∧
    out.2.val = before.val ++ [⟨route, 0#usize, record.queued⟩]

private theorem vector_room {α : Type} (rows : Vec α)
    (notMax : Vec.len rows ≠ core.num.Usize.MAX) : rows.val.length < Usize.max := by
  have bound := rows.property
  have smaller : (Vec.len rows).val ≠ core.num.Usize.MAX.val :=
    fun eq => notMax (UScalar.val_eq_imp _ _ eq)
  change rows.val.length ≤ Usize.max at bound
  change rows.val.length ≠ Usize.max at smaller
  omega

/-- A late reader begins at zero and owes every retained row, with no
write to an existing reader. -/
theorem register_spec {Route : Type} (readers : Vec (Reader Route)) (retained : Usize)
    (route : Route) (debt : Usize) :
    delivery.register readers retained route debt ⦃ out =>
      RegisterAt readers retained route debt out ⦄ := by
  unfold delivery.register
  simp only [lift, Std.bind_ok]
  have checked := Usize.checked_add_bv_spec debt retained
  cases added : debt.checked_add retained with
  | none =>
    rw [added] at checked
    rw [WP.spec_ok]
    exact ⟨rfl, rfl, Or.inl checked⟩
  | some next =>
    rw [added] at checked
    change (if Vec.len readers = core.num.Usize.MAX then _ else _) ⦃
      out => RegisterAt readers retained route debt out ⦄
    split
    · rename_i maxLength
      rw [WP.spec_ok]
      exact ⟨rfl, rfl, Or.inr (congrArg UScalar.val maxLength)⟩
    · rename_i notMax
      step with Vec.push_spec readers ⟨route, 0#usize, decide (retained > 0#usize)⟩
        (vector_room readers notMax) as ⟨updated, appended⟩
      exact ⟨rfl, checked.2.1, rfl, appended⟩

def PublicationAt {Row : Type} (before : Vec Row) (leaf : Option Usize) (readers : Usize)
    (row : Row) (debt : Outstanding)
    (out : Fallible delivery.Committed delivery.DeliveryError × Vec Row × Option Usize) : Prop :=
  match out.1 with
  | .Err error =>
    out.2.1.val = before.val ∧ out.2.2 = leaf ∧
      (match error with
       | .Invalid => debt.publications.val = 0
       | .Capacity => leaf = none ∧
           (Usize.max < debt.deliveries.val + readers.val ∨ before.val.length = Usize.max))
  | .Ok committed =>
    committed.updated.publications.val + 1 = debt.publications.val ∧
    committed.updated = { debt with
      publications := committed.updated.publications
      deliveries := committed.updated.deliveries } ∧
    match committed.publication with
    | .Duplicate =>
      leaf.isSome = true ∧ committed.updated.deliveries = debt.deliveries ∧
      out.2.1.val = before.val ∧ out.2.2 = leaf
    | .Appended index limit =>
      leaf = none ∧ index.val = before.val.length ∧ limit = readers ∧
      committed.updated.deliveries.val = debt.deliveries.val + readers.val ∧
      out.2.1.val = before.val ++ [row] ∧ out.2.2 = some index

/-- A fresh publication keeps the immutable row prefix, appends one row, and
records exactly one delivery obligation per pre-existing reader. -/
theorem commit_publication_spec {Row : Type} (rows : Vec Row) (leaf : Option Usize)
    (readers : Usize) (row : Row) (debt : Outstanding) :
    delivery.commit_publication rows leaf readers row debt ⦃ out =>
      PublicationAt rows leaf readers row debt out ⦄ := by
  unfold delivery.commit_publication
  simp only [lift, Std.bind_ok]
  have checked := Usize.checked_sub_bv_spec debt.publications 1#usize
  cases removed : debt.publications.checked_sub 1#usize with
  | none =>
    rw [removed] at checked
    rw [WP.spec_ok]
    exact ⟨rfl, rfl, by scalar_tac⟩
  | some publications =>
    rw [removed] at checked
    have paid : publications.val + 1 = debt.publications.val := by
      have within : 1 ≤ debt.publications.val := checked.1
      have diff : publications.val = debt.publications.val - 1 := checked.2.1
      omega
    cases leaf with
    | some index =>
      rw [WP.spec_ok]
      exact ⟨paid, rfl, rfl, rfl, rfl, rfl⟩
    | none =>
      have checkedAdd := Usize.checked_add_bv_spec debt.deliveries readers
      cases added : debt.deliveries.checked_add readers with
      | none =>
        rw [added] at checkedAdd
        rw [WP.spec_ok]
        exact ⟨rfl, rfl, rfl, Or.inl checkedAdd⟩
      | some deliveries =>
        rw [added] at checkedAdd
        change (if Vec.len rows = core.num.Usize.MAX then _ else _) ⦃
          out => PublicationAt rows none readers row debt out ⦄
        split
        · rename_i full
          rw [WP.spec_ok]
          exact ⟨rfl, rfl, rfl, Or.inr (congrArg UScalar.val full)⟩
        · rename_i notFull
          step with Vec.push_spec rows row (vector_room rows notFull) as ⟨updated, appended⟩
          exact ⟨paid, rfl, rfl, rfl, rfl, checkedAdd.2.1, appended, rfl⟩

def WakeAt {Route : Type} (before : Vec (Reader Route)) (rows next limit : Usize)
    (out : Fallible delivery.Woken delivery.DeliveryError × Vec (Reader Route)) : Prop :=
  match out.1 with
  | .Err error =>
    error = .Invalid ∧ out.2.val = before.val ∧
      (limit.val ≤ next.val ∨ before.val.length < limit.val)
  | .Ok record =>
    next.val < limit.val ∧ limit.val ≤ before.val.length ∧
    (∃ old, before.val[next.val]? = some old ∧
      record.armed = (!old.queued && decide (old.next.val < rows.val)) ∧
      out.2.val = before.val.set next.val { old with
        queued := old.queued || decide (old.next.val < rows.val) }) ∧
    match record.successor with
    | none => limit.val ≤ next.val + 1
    | some after => after.val = next.val + 1 ∧ after.val < limit.val

def wakeCount (armed : Bool) (successor : Option Usize) : Nat :=
  (if armed then 1 else 0) + (if successor.isSome then 1 else 0)

theorem wake_ticket_count_spec (armed : Bool) (successor : Option Usize) :
    delivery.wake_ticket_count armed successor ⦃ needed => needed.val = wakeCount armed successor ⦄ := by
  cases armed <;> cases successor <;>
    simp only [delivery.wake_ticket_count, core.option.Option.is_some, Bool.false_eq_true, ite_false,
      ite_true, Std.bind_ok, wakeCount, Option.isSome_some, Option.isSome_none] <;>
    step <;> scalar_tac

def CheckedWakeAt {Route : Type} (before : Vec (Reader Route)) (rows next limit : Usize) (ticket : U64)
    (out : Fallible delivery.Woken delivery.DeliveryError × Vec (Reader Route)) : Prop :=
  match out.1 with
  | .Err .Capacity => out.2.val = before.val ∧ U64.max < ticket.val + 2
  | .Err .Invalid => WakeAt before rows next limit out
  | .Ok record => WakeAt before rows next limit out ∧ ticket.val + wakeCount record.armed record.successor ≤ U64.max

/-- All tickets required by one wake are accounted for before its
reader flag is written. A refused wake preserves the original cursor. -/
theorem wake_reader_checked_spec {Route : Type} (readers : Vec (Reader Route))
    (rows next limit : Usize) (ticket : U64) :
    delivery.wake_reader_checked readers rows next limit ticket ⦃ out =>
      CheckedWakeAt readers rows next limit ticket out ⦄ := by
  unfold delivery.wake_reader_checked
  split
  · rw [WP.spec_ok]
    exact ⟨rfl, rfl, Or.inl (by scalar_tac)⟩
  · rename_i beforeLimit
    change (if limit > Vec.len readers then _ else _) ⦃
      out => CheckedWakeAt readers rows next limit ticket out ⦄
    split
    · rw [WP.spec_ok]
      exact ⟨rfl, rfl, Or.inr (by scalar_tac)⟩
    · rename_i within
      have inBounds : next.val < readers.val.length := by scalar_tac
      step with RwLogVerified.RuntimeAgenda.resume_prefix_spec next limit as ⟨successor, remains⟩
      step with Vec.index_mut_usize_spec readers next inBounds as ⟨old, write, atOld, writeEq⟩
      have read : readers.val[next.val]? = some old := List.getElem?_eq_some_iff.mpr ⟨inBounds, atOld.symm⟩
      have calculate :
          (if old.next < rows then ok (decide (¬ old.queued = true)) else ok false) ⦃ result =>
            result = (!old.queued && decide (old.next.val < rows.val)) ⦄ := by
        by_cases unread : old.next < rows
        · have inside : old.next.val < rows.val := by scalar_tac
          cases old.queued <;> simp [unread, inside, WP.spec_ok]
        · have after : ¬ old.next.val < rows.val := by scalar_tac
          simp [unread, after, WP.spec_ok]
      step with calculate as ⟨armed, agrees⟩
      step with wake_ticket_count_spec armed successor as ⟨needed, counted⟩
      have addition := U64.checked_add_bv_spec ticket needed
      simp only [lift, Std.bind_ok]
      cases available : ticket.checked_add needed with
      | none =>
        rw [available] at addition
        change (if (none : Option U64).isNone then _ else _) ⦃ out =>
          CheckedWakeAt readers rows next limit ticket out ⦄
        simp only [Option.isNone_none, ite_true, WP.spec_ok]
        have maximum : wakeCount armed successor ≤ 2 := by
          cases armed <;> cases successor <;> simp [wakeCount]
        refine ⟨?_, by omega⟩
        rw [writeEq, Vec.set_val_eq, atOld, List.set_getElem_self inBounds]
      | some after =>
        rw [available] at addition
        change (if (some after).isNone then _ else _) ⦃ out =>
          CheckedWakeAt readers rows next limit ticket out ⦄
        simp only [Option.isNone_some, Bool.false_eq_true, ite_false, WP.spec_ok]
        refine ⟨⟨by scalar_tac, by scalar_tac, ⟨old, read, agrees, ?_⟩, remains⟩, ?_⟩
        · have flags : (old.queued || armed) = (old.queued || decide (old.next.val < rows.val)) := by
            rw [agrees]
            cases old.queued <;> rfl
          rw [writeEq, Vec.set_val_eq, flags]
        · exact counted ▸ addition.1

theorem wake_reader_spec {Route : Type} (readers : Vec (Reader Route)) (rows next limit : Usize) :
    delivery.wake_reader readers rows next limit ⦃ out =>
      WakeAt readers rows next limit out ⦄ := by
  unfold delivery.wake_reader
  refine WP.spec_mono (wake_reader_checked_spec readers rows next limit 0#u64) ?_
  rintro ⟨result, installed⟩ checked
  cases result with
  | Err error =>
    cases error with
    | Invalid => exact checked
    | Capacity =>
      have impossible : U64.max < 2 := checked.2
      have bound : 2 ≤ U64.max := by rw [U64.max_eq]; decide
      omega
  | Ok record => exact checked.1

def ConsumeAt {Route : Type} (before : Vec (Reader Route)) (rows index debt : Usize)
    (out : Fallible delivery.Consumed delivery.DeliveryError × Vec (Reader Route)) : Prop :=
  match out.1 with
  | .Err error => error = .Invalid ∧ out.2.val = before.val
  | .Ok read =>
    read.debt.val + 1 = debt.val ∧
    ∃ old, before.val[index.val]? = some old ∧ old.queued = true ∧
      old.next.val < rows.val ∧ read.position.row = old.next ∧
      read.position.next.val = old.next.val + 1 ∧
      (read.position.more = true ↔ old.next.val + 1 < rows.val) ∧
      out.2.val = before.val.set index.val { old with
        next := read.position.next
        queued := read.position.more }

/-- The emitted cursor is the unique next row of the existing reader.
A successful read discharges one unit of debt and preserves every other slot. -/
theorem consume_reader_spec {Route : Type} (readers : Vec (Reader Route)) (rows index debt : Usize) :
    delivery.consume_reader readers rows index debt ⦃ out =>
      ConsumeAt readers rows index debt out ⦄ := by
  unfold delivery.consume_reader
  change (if index ≥ Vec.len readers then _ else _) ⦃
    out => ConsumeAt readers rows index debt out ⦄
  split
  · rw [WP.spec_ok]
    exact ⟨rfl, rfl⟩
  · have inBounds : index.val < readers.val.length := by scalar_tac
    step with Vec.index_mut_usize_spec readers index inBounds as ⟨old, write, atOld, writeEq⟩
    have read : readers.val[index.val]? = some old := List.getElem?_eq_some_iff.mpr ⟨inBounds, atOld.symm⟩
    have unchanged : (write old).val = readers.val := by
      rw [writeEq, atOld]
      simpa only [Vec.set_val_eq] using (List.set_getElem_self inBounds)
    split
    · rename_i queued
      step with RwLogVerified.RuntimeAgenda.consume_cursor_spec old.next rows as ⟨position, pos⟩
      cases position with
      | none =>
        rw [WP.spec_ok]
        exact ⟨rfl, unchanged⟩
      | some position =>
        simp only [lift, Std.bind_ok]
        have checked := Usize.checked_sub_bv_spec debt 1#usize
        cases paid : debt.checked_sub 1#usize with
        | none =>
          rw [WP.spec_ok]
          exact ⟨rfl, unchanged⟩
        | some debt1 =>
          rw [paid] at checked
          rw [WP.spec_ok]
          have positive : 1 ≤ debt.val := checked.1
          have difference : debt1.val = debt.val - 1 := checked.2.1
          have changed : debt1.val + 1 = debt.val := by omega
          exact ⟨changed, old, read, queued, pos.1, pos.2.1, pos.2.2.1, pos.2.2.2,
            by rw [writeEq]; exact Vec.set_val_eq _ _ _⟩
    · rw [WP.spec_ok]
      exact ⟨rfl, unchanged⟩

def PayloadAt {Route Row : Type} (readers : Vec (Reader Route)) (rows : Slice Row) (index debt : Usize)
    (out : Fallible (delivery.Delivered Route Row) delivery.DeliveryError × Vec (Reader Route)) : Prop :=
  match out.1 with
  | .Err error => error = .Invalid ∧ out.2.val = readers.val
  | .Ok delivered =>
    ConsumeAt readers (Slice.len rows) index debt (.Ok delivered.consumed, out.2) ∧
      rows.val[delivered.consumed.position.row.val]? = some delivered.row ∧
      readers.val[index.val]?.map delivery.Reader.route = some delivered.route ∧
      out.2.val[index.val]?.map delivery.Reader.route = some delivered.route

/-- The live engine reads the exact retained row and its installed route
after advancing the native reader cursor. -/
theorem consume_payload_spec {Route Row : Type} (copy : core.marker.Copy Route)
    (clone : core.clone.Clone Row) (share : ∀ row, clone.clone row ⦃ retained => retained = row ⦄)
    (readers : Vec (Reader Route)) (rows : Slice Row) (index debt : Usize) :
    delivery.consume_payload copy clone readers rows index debt ⦃ out =>
      PayloadAt readers rows index debt out ⦄ := by
  unfold delivery.consume_payload
  step with consume_reader_spec readers (Slice.len rows) index debt as ⟨result, updated, checked⟩
  cases result with
  | Err error =>
    simpa [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, PayloadAt, ConsumeAt,
      WP.spec_ok] using checked
  | Ok record =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    have consumed := checked
    obtain ⟨_, old, stored, _, unread, exactRow, _, _, changed⟩ := consumed
    have beforeIn := (List.getElem?_eq_some_iff.mp stored).1
    have afterIn : index.val < updated.val.length := by rwa [changed, List.length_set]
    have atRow : record.position.row.val < rows.val.length := by
      rw [exactRow]
      exact unread
    step with Vec.index_usize_spec updated index afterIn as ⟨current, loaded⟩
    have updatedRead : updated.val[index.val]? = some current :=
      List.getElem?_eq_some_iff.mpr ⟨afterIn, loaded.symm⟩
    have still : current.route = old.route := by
      rw [changed, List.getElem?_set_self beforeIn] at updatedRead
      have equalRoutes := congrArg (fun reader : Reader Route => reader.route) (Option.some.inj updatedRead).symm
      exact equalRoutes
    step with Slice.index_usize_spec rows record.position.row atRow as ⟨payload, readPayload⟩
    step with share payload as ⟨retained, same⟩
    refine ⟨checked, List.getElem?_eq_some_iff.mpr ⟨atRow, readPayload.symm.trans same.symm⟩,
      ?_, by simp [updatedRead]⟩
    simp [stored, still]

end RwLogVerified.RuntimeDelivery
