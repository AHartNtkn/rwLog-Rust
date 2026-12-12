import RwLogVerified.DirectTerm.Views

/-! Total indexed lookup of the sparse demand tables supplied to the checker. -/
namespace RwLogVerified.TableLookup

open Aeneas Aeneas.Std Result ControlFlow rwlog_certificate
open Runtime.Term (deref_list slice_get_list)

private def Hit (entries : List table.DemandRows) (demand : Usize) : Option Usize → Prop
  | none => True
  | some index => ∃ entry, entries[index.val]? = some entry ∧ entry.demand = demand

def Sorted (entries : List table.DemandRows) : Prop :=
  entries.Pairwise fun a b => a.demand.val < b.demand.val

private theorem keys_strict {entries : List table.DemandRows} (sorted : Sorted entries)
    {i j : Nat} {a b : table.DemandRows} (earlier : i < j)
    (left : entries[i]? = some a) (right : entries[j]? = some b) : a.demand.val < b.demand.val := by
  obtain ⟨iBound, iAt⟩ := List.getElem?_eq_some_iff.mp left
  obtain ⟨jBound, jAt⟩ := List.getElem?_eq_some_iff.mp right
  rw [← iAt, ← jAt]
  exact List.pairwise_iff_getElem.mp sorted i j iBound jBound earlier

private theorem keys_mono {entries : List table.DemandRows} (sorted : Sorted entries)
    {i j : Nat} {a b : table.DemandRows} (earlier : i ≤ j)
    (left : entries[i]? = some a) (right : entries[j]? = some b) : a.demand.val ≤ b.demand.val := by
  rcases lt_or_eq_of_le earlier with before | rfl
  · exact (keys_strict sorted before left right).le
  · obtain rfl := Option.some.inj (left.symm.trans right)
    exact le_rfl

private def Remaining (entries : List table.DemandRows) (demand : Usize) (lo hi : Nat) : Prop :=
  ∀ (index : Usize) entry, Sorted entries → entries[index.val]? = some entry →
    entry.demand = demand → lo ≤ index.val ∧ index.val < hi

private def Finds (entries : List table.DemandRows) (demand : Usize) (result : Option Usize) : Prop :=
  Hit entries demand result ∧ ∀ (index : Usize) entry, Sorted entries →
    entries[index.val]? = some entry → entry.demand = demand → result = some index

private theorem find_loop_spec (entries : Slice table.DemandRows) (demand : Usize)
    {first stop : Usize} (ordered : first.val ≤ stop.val) (inside : stop.val ≤ entries.val.length)
    (remaining : Remaining entries.val demand first.val stop.val) :
    table.find_demand_loop entries demand first stop ⦃ result => Finds entries.val demand result ⦄ := by
  unfold table.find_demand_loop
  apply loop.spec_decr_nat (fun (range : Usize × Usize) => range.2.val - range.1.val)
    (fun range => range.1.val ≤ range.2.val ∧ range.2.val ≤ entries.val.length ∧
      Remaining entries.val demand range.1.val range.2.val)
  · rintro ⟨lo, hi⟩ ⟨order, bounded, current⟩
    unfold table.find_demand_loop.body
    dsimp only at order bounded current ⊢
    split
    · rename_i openRange
      have loLtHi : lo.val < hi.val := by scalar_tac
      step with Usize.sub_spec (x := hi) (y := lo) order as ⟨width, widthAt⟩
      step with Usize.div_spec width (y := 2#usize) (by decide) as ⟨half, halfAt⟩
      have halfVal : half.val = (hi.val - lo.val) / 2 := by simpa [widthAt] using halfAt
      have limited : lo.val + half.val < hi.val := by omega
      step with Usize.add_spec (x := lo) (y := half) (by scalar_tac) as ⟨mid, midAt⟩
      have midIn : mid.val < entries.val.length := by omega
      step with Slice.index_usize_spec entries mid midIn as ⟨entry, atMid⟩
      have read : entries.val[mid.val]? = some entry := by simp [atMid]
      split
      · rename_i same
        refine (WP.spec_ok _).mpr ⟨⟨entry, read, same⟩, ?_⟩
        intro index other sorted stored key
        apply congrArg some
        apply UScalar.eq_of_val_eq
        rcases lt_trichotomy mid.val index.val with before | equal | after
        · have comparison := keys_strict sorted before read stored
          rw [same, key] at comparison
          omega
        · exact equal
        · have comparison := keys_strict sorted after stored read
          rw [same, key] at comparison
          omega
      · rename_i different
        split
        · rename_i smaller
          have smallerVal : entry.demand.val < demand.val := by scalar_tac
          step with Usize.add_spec (x := mid) (y := 1#usize) (by scalar_tac) as ⟨next, nextAt⟩
          refine ⟨by omega, bounded, ?_, by omega⟩
          intro index other sorted stored key
          obtain ⟨_, upper⟩ := current index other sorted stored key
          have afterMid : mid.val < index.val := by
            by_contra outside
            have comparison := keys_mono sorted (by omega) stored read
            rw [key] at comparison
            omega
          exact ⟨by omega, upper⟩
        · rename_i atLeast
          have demandLe : demand.val ≤ entry.demand.val := by scalar_tac
          have keyNe : entry.demand.val ≠ demand.val := fun eq => different (UScalar.eq_of_val_eq eq)
          refine (WP.spec_ok _).mpr ?_
          dsimp only
          refine ⟨by omega, by omega, ?_, by omega⟩
          intro index other sorted stored key
          obtain ⟨lower, _⟩ := current index other sorted stored key
          have beforeMid : index.val < mid.val := by
            by_contra outside
            have comparison := keys_mono sorted (by omega) read stored
            rw [key] at comparison
            omega
          exact ⟨lower, beforeMid⟩
    · rename_i closed
      have equal : lo.val = hi.val := by scalar_tac
      refine (WP.spec_ok _).mpr ⟨trivial, ?_⟩
      intro index entry sorted stored key
      obtain ⟨lower, upper⟩ := current index entry sorted stored key
      omega
  · exact ⟨ordered, inside, remaining⟩

private theorem find_spec (entries : Slice table.DemandRows) (demand : Usize) :
    table.find_demand entries demand ⦃ result => Finds entries.val demand result ⦄ := by
  apply find_loop_spec entries demand (Nat.zero_le _) le_rfl
  intro index entry _ stored _
  exact ⟨Nat.zero_le _, (List.getElem?_eq_some_iff.mp stored).choose⟩

theorem find_entry_at {snapshot : table.TableClaim} {demand index : Usize}
    (executed : table.find_demand snapshot.demands.deref demand = .ok (some index)) :
    ∃ entry, snapshot.demands.val[index.val]? = some entry ∧ entry.demand = demand := by
  have found := find_spec snapshot.demands.deref demand
  rw [executed, WP.spec_ok] at found
  simpa only [Hit, deref_list] using found.1

private def RowsAt (snapshot : table.TableClaim) (demand : Usize) (result : Option (Slice table.Row)) : Prop :=
  (match result with
    | none => True
    | some rows => ∃ (index : Usize) (entry : table.DemandRows), snapshot.demands.val[index.val]? = some entry ∧
        entry.demand = demand ∧ entry.rows.deref = rows) ∧
  ∀ (index : Usize) entry, Sorted snapshot.demands.val → snapshot.demands.val[index.val]? = some entry →
    entry.demand = demand → result = some entry.rows.deref

private theorem rows_spec (snapshot : table.TableClaim) (demand : Usize) :
    table.rows snapshot demand ⦃ result => RowsAt snapshot demand result ⦄ := by
  unfold table.rows
  step with find_spec snapshot.demands.deref demand as ⟨found, foundSpec⟩
  obtain ⟨hit, complete⟩ := foundSpec
  simp only [deref_list] at hit complete
  cases found with
  | none =>
    refine (WP.spec_ok _).mpr ⟨trivial, ?_⟩
    intro index entry sorted stored key
    cases complete index entry sorted stored key
  | some index =>
    obtain ⟨entry, read, same⟩ := hit
    dsimp only
    rw [slice_get_list, bind_ok, deref_list, read]
    refine (WP.spec_ok _).mpr ⟨⟨index, entry, read, same, rfl⟩, ?_⟩
    intro otherIndex other sorted stored key
    obtain rfl := Option.some.inj (complete otherIndex other sorted stored key)
    obtain rfl := Option.some.inj (read.symm.trans stored)
    rfl

def selected (snapshot : table.TableClaim) (demand : Usize) : Option (Slice table.Row) :=
  match (table.rows snapshot demand).match with
  | .ok rows => rows
  | _ => none

theorem rows_eval (snapshot : table.TableClaim) (demand : Usize) :
    table.rows snapshot demand = .ok (selected snapshot demand) := by
  have checked := rows_spec snapshot demand
  cases returned : table.rows snapshot demand with
  | ret rows => simp [selected, returned, Result.match.ok]
  | vis effect resume =>
    rw [returned, WP.spec_vis] at checked
    exact checked.elim
  | div =>
    rw [returned, WP.spec_div] at checked
    exact checked.elim

theorem selected_entry {snapshot : table.TableClaim} {demand : Usize} {rows : Slice table.Row}
    (found : selected snapshot demand = some rows) :
    ∃ (index : Usize) (entry : table.DemandRows), snapshot.demands.val[index.val]? = some entry ∧
      entry.demand = demand ∧ entry.rows.deref = rows := by
  have checked := rows_spec snapshot demand
  rw [rows_eval, found, WP.spec_ok] at checked
  exact checked.1

theorem selected_stored {snapshot : table.TableClaim} {index : Usize} {entry : table.DemandRows}
    (sorted : Sorted snapshot.demands.val) (stored : snapshot.demands.val[index.val]? = some entry) :
    selected snapshot entry.demand = some entry.rows.deref := by
  have checked := rows_spec snapshot entry.demand
  rw [rows_eval, WP.spec_ok] at checked
  exact checked.2 index entry sorted stored rfl

end RwLogVerified.TableLookup
