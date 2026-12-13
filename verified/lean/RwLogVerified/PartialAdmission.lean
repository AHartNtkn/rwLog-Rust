import RwLogVerified.Publication
import RwLogVerified.TableCheck

/-! Bounded checking and publication of a sound partial root table. -/
namespace RwLogVerified.PartialAdmission

open Aeneas Aeneas.Std Result ControlFlow rwlog_certificate
open SourceCertificate (returnedBind)
open TableScan (DerivationsAt)

inductive Steps (scope : ground.Scope) (snapshot : table.TableClaim) :
    Nat → table.CheckState → table.CheckState → Prop where
  | nil (state) : Steps scope snapshot 0 state state
  | cons {count before next after}
      (ran : table.check_step scope snapshot before = .ok next)
      (remaining : Steps scope snapshot count next after) :
      Steps scope snapshot (count + 1) before after

/-- The native poll consumes at most the offered slots and preserves the
checker invariant on each executed transition. -/
theorem check_rows_preserves {scope : ground.Scope} {snapshot : table.TableClaim}
    {before after : table.CheckState} {slots : Usize} (known : TableCheck.At scope snapshot before)
    (executed : query.check_rows scope snapshot before slots = .ok after) :
    TableCheck.At scope snapshot after ∧ ∃ count ≤ slots.val, Steps scope snapshot count before after := by
  generalize budgetAt : slots.val = budget
  induction budget using Nat.strong_induction_on generalizing before slots with
  | h budget ih =>
    unfold query.check_rows query.check_rows_loop at executed
    rw [loop.eq_1] at executed
    obtain ⟨event, called, tail⟩ := returnedBind executed
    unfold query.check_rows_loop.body at called
    dsimp only at called
    by_cases available : slots > 0#usize
    · simp only [available, ite_true] at called
      obtain ⟨remaining, charged, afterCharge⟩ := returnedBind called
      have decrement := UScalar.sub_equiv slots 1#usize
      rw [charged] at decrement
      have positive : slots.val = remaining.val + 1 := decrement.2.1
      obtain ⟨next, ran, afterStep⟩ := returnedBind afterCharge
      have nextKnown := TableCheck.step_preserves known ran
      have stops (stopped : (ControlFlow.done next : ControlFlow (table.CheckState × Usize) table.CheckState) =
          event) : TableCheck.At scope snapshot after ∧
            ∃ count ≤ budget, Steps scope snapshot count before after := by
        obtain rfl := stopped.symm
        obtain rfl := (Result.ok_injective tail).symm
        exact ⟨nextKnown, 1, by omega, .cons ran (.nil _)⟩
      have resumes (continued : (ControlFlow.cont (next, remaining) :
          ControlFlow (table.CheckState × Usize) table.CheckState) = event) :
          TableCheck.At scope snapshot after ∧
            ∃ count ≤ budget, Steps scope snapshot count before after := by
        obtain rfl := continued.symm
        obtain ⟨afterKnown, count, within, path⟩ :=
          ih remaining.val (by omega) nextKnown tail rfl
        exact ⟨afterKnown, count + 1, by omega, .cons ran path⟩
      have retained (scan : table.Scan) (same : next.scan = scan) :
          {next with scan := scan} = next := by cases next; simp_all
      cases scanned : next.scan <;> rw [scanned] at afterStep <;> dsimp only at afterStep
      all_goals
        simp [bind_ok, retained _ scanned] at afterStep
        first | exact resumes afterStep | exact stops afterStep
    · simp only [available, ite_false] at called
      obtain rfl := (Result.ok_injective called).symm
      obtain rfl := (Result.ok_injective tail).symm
      exact ⟨known, 0, Nat.zero_le _, .nil _⟩

def rootEntry (root : Usize) : family.ClaimEntry :=
  ⟨root, .Table root, ⟨none, none⟩, none, false⟩

/-- A retained partial family is a singleton table node at the original root,
with sound derivations for all of its rows and at least one root row. -/
structure PartialAt (scope : ground.Scope) (claim : family.FamilyClaim) : Prop where
  entries : claim.entries.val = [rootEntry scope.input.root]
  table : ∃ snapshot, claim.table = some snapshot ∧ DerivationsAt scope snapshot ∧
    ∃ rows, TableLookup.selected snapshot (TableLookup.unbound scope.input.root) = some rows ∧
      rows.val ≠ []

structure Frame (before after : query.Query) : Prop where
  «protected» : after.protected = before.protected
  automaton : after.automaton = before.automaton
  family : after.family = before.family
  exact : after.exact = before.exact
  admission : after.admission = before.admission

private theorem push_readout {α : Type} {before after : alloc.vec.Vec α} {value : α}
    (pushed : before.push value = .ok after) : after.val = before.val ++ [value] := by
  unfold alloc.vec.Vec.push at pushed
  dsimp only at pushed
  split at pushed
  · obtain rfl := (Result.ok_injective pushed).symm
    rw [alloc.vec.Vec.from_val, List.concat_eq_append]
  · simp at pushed

/-- A successful partial publication retains the checked rows at their new
public family address and appends the matching ledger slot. -/
theorem publish_partial_at {scope : ground.Scope} {snapshot : table.TableClaim}
    {before after : query.Query} (scopeAt : query.Query.scope before = .ok scope)
    (checked : DerivationsAt scope snapshot)
    (executed : query.Query.publish_partial before snapshot = .ok after) :
    Frame before after ∧ (after = before ∨
      ∃ claim id, after.partial.val = before.partial.val ++ [claim] ∧
        claim.table = some (TableScan.eraseFacts snapshot) ∧ PartialAt scope claim ∧
        (id : Usize).val = (before.partial.val.length + 1) * scope.input.instructions.val.length ∧
        before.ledger.record_family id = .ok (some (), after.ledger)) := by
  simp only [query.Query.scope, gate.Query.input, machine.Reference.impl.input, bind_ok] at scopeAt
  have setting : scope = ⟨before.protected.reference.input, before.automaton⟩ :=
    (Result.ok_injective scopeAt).symm
  subst scope
  have unchanged (same : after = before) : Frame before after := by
    subst after
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  simp only [query.Query.publish_partial, gate.Query.input, machine.Reference.impl.input,
    bind_ok, TableScan.rows_eval] at executed
  cases selected : TableScan.selected snapshot
      (TableScan.unbound before.protected.reference.input.root) with
  | none =>
    rw [selected] at executed
    have same := (Result.ok_injective executed).symm
    exact ⟨unchanged same, .inl same⟩
  | some rows =>
    rw [selected] at executed
    obtain ⟨empty, tested, checkedRows⟩ := returnedBind executed
    cases empty with
    | true =>
      have same := (Result.ok_injective checkedRows).symm
      exact ⟨unchanged same, .inl same⟩
    | false =>
      have nonempty : rows.val ≠ [] := by
        have exactEmpty := core.slice.Slice.is_empty_spec rows
        rw [tested, WP.spec_ok] at exactEmpty
        intro noRows
        simp [Slice.length, noRows] at exactEmpty
      simp only [Bool.false_eq_true, ite_false, lift, bind_ok] at checkedRows
      let width := before.protected.reference.input.instructions.len
      cases slotAt : Usize.checked_add before.partial.len 1#usize with
      | none =>
        rw [slotAt] at checkedRows
        have same := (Result.ok_injective checkedRows).symm
        exact ⟨unchanged same, .inl same⟩
      | some slot =>
        rw [slotAt] at checkedRows
        dsimp only at checkedRows
        have addExact := Usize.checked_add_bv_spec before.partial.len 1#usize
        rw [slotAt] at addExact
        have slotValue : slot.val = before.partial.val.length + 1 := by
          have value := addExact.2.1
          scalar_tac
        cases idAt : Usize.checked_mul slot width with
        | none =>
          rw [show Usize.checked_mul slot before.protected.reference.input.instructions.len = none from idAt]
            at checkedRows
          have same := (Result.ok_injective checkedRows).symm
          exact ⟨unchanged same, .inl same⟩
        | some id =>
          rw [show Usize.checked_mul slot before.protected.reference.input.instructions.len = some id from idAt]
            at checkedRows
          have mulExact := Usize.checked_mul_bv_spec slot width
          rw [idAt] at mulExact
          have widthValue : width.val = before.protected.reference.input.instructions.val.length := by
            dsimp only [width]
            scalar_tac
          have idValue : id.val = (before.partial.val.length + 1) *
              before.protected.reference.input.instructions.val.length := by
            rw [← widthValue, ← slotValue]
            exact mulExact.2.1
          obtain ⟨entries, insertedRoot, checkedEntries⟩ := returnedBind checkedRows
          have rootShape : entries.val = [rootEntry before.protected.reference.input.root] :=
            push_readout insertedRoot
          obtain ⟨⟨recorded, ledger⟩, added, checkedLedger⟩ := returnedBind checkedEntries
          cases recorded with
          | none =>
            have ledgerAt := Publication.record_family_declined added
            have same : after = before := by
              obtain rfl := (Result.ok_injective checkedLedger).symm
              rw [ledgerAt]
            exact ⟨unchanged same, .inl same⟩
          | some marker =>
            cases marker
            simp only [query.without_facts, family.FamilyClaim.new, bind_ok] at checkedLedger
            obtain ⟨updated, retained, returned⟩ := returnedBind checkedLedger
            obtain rfl := (Result.ok_injective returned).symm
            let claim : family.FamilyClaim :=
              { entries := entries, table := some (TableScan.eraseFacts snapshot), arena := none }
            have claimAt : PartialAt ⟨before.protected.reference.input, before.automaton⟩ claim :=
              ⟨rootShape, TableScan.eraseFacts snapshot, rfl, checked.eraseFacts, rows,
                by simpa only [TableScan.selected_eraseFacts] using selected, nonempty⟩
            exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, .inr
              ⟨claim, id, push_readout retained, rfl, claimAt, idValue, added⟩⟩

end RwLogVerified.PartialAdmission
