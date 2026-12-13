import RwLogVerified.DirectTerm.Views

/-! Total indexed lookup of the sparse demand tables supplied to the checker. -/
namespace RwLogVerified.TableLookup

open Aeneas Aeneas.Std Result ControlFlow rwlog_certificate
open Runtime.Term (deref_list slice_get_list)

deriving instance DecidableEq for table.Endpoint, table.DemandKey

abbrev unbound (instruction : Usize) : table.DemandKey := ⟨instruction, none, none⟩

private def EndpointBefore : Option table.Endpoint → Option table.Endpoint → Prop
  | none, some _ => True
  | some (.Ground a), some (.Ground b) => a.val < b.val
  | some (.Ground _), some (.Projected _ _) => True
  | some (.Projected a ar), some (.Projected b br) =>
    a.val < b.val ∨ (a = b ∧ ar = false ∧ br = true)
  | _, _ => False

private instance (a b : Option table.Endpoint) : Decidable (EndpointBefore a b) := by
  cases a <;> cases b <;> (try casesm* table.Endpoint) <;> unfold EndpointBefore <;> infer_instance

private theorem endpoint_before_trans {a b c : Option table.Endpoint}
    (first : EndpointBefore a b) (second : EndpointBefore b c) : EndpointBefore a c := by
  cases a <;> cases b <;> cases c <;> (try casesm* table.Endpoint) <;> simp_all [EndpointBefore]
  · omega
  · rcases first with smaller | ⟨same, _, middle⟩ <;> rcases second with larger | ⟨equal, middle', _⟩
    · exact .inl (smaller.trans larger)
    · exact .inl (equal ▸ smaller)
    · exact .inl (same.symm ▸ larger)
    · exact (Bool.false_ne_true (middle'.symm.trans middle)).elim

private theorem endpoint_before_irrefl (a : Option table.Endpoint) : ¬ EndpointBefore a a := by
  cases a <;> (try casesm* table.Endpoint) <;> (try casesm* Bool) <;> simp [EndpointBefore]

private theorem endpoint_trichotomy (a b : Option table.Endpoint) :
    EndpointBefore a b ∨ a = b ∨ EndpointBefore b a := by
  cases a <;> cases b <;> (try casesm* table.Endpoint) <;> try (solve | simp [EndpointBefore])
  · rename_i x y
    rcases lt_trichotomy x.val y.val with less | equal | greater
    · exact .inl less
    · exact .inr (.inl (congrArg (fun id => some (table.Endpoint.Ground id)) (UScalar.eq_of_val_eq equal)))
    · exact .inr (.inr greater)
  · rename_i x xr y yr
    rcases lt_trichotomy x.val y.val with less | equal | greater
    · exact .inl (.inl less)
    · have same : x = y := UScalar.eq_of_val_eq equal
      subst y
      cases xr <;> cases yr <;> simp [EndpointBefore]
    · exact .inr (.inr (.inl greater))

/-- Lexicographic order of the instruction and both optional endpoint restrictions. -/
def Before (a b : table.DemandKey) : Prop :=
  a.instruction.val < b.instruction.val ∨ (a.instruction = b.instruction ∧
    (EndpointBefore a.left b.left ∨ (a.left = b.left ∧ EndpointBefore a.right b.right)))

instance (a b : table.DemandKey) : Decidable (Before a b) := by unfold Before; infer_instance

theorem before_trans {a b c : table.DemandKey} (ab : Before a b) (bc : Before b c) :
    Before a c := by
  unfold Before at *
  rcases ab with head | ⟨abKey, left | ⟨abLeft, right⟩⟩ <;>
    rcases bc with head' | ⟨bcKey, left' | ⟨bcLeft, right'⟩⟩
  · exact .inl (head.trans head')
  · exact .inl (bcKey ▸ head)
  · exact .inl (bcKey ▸ head)
  · exact .inl (abKey.symm ▸ head')
  · exact .inr ⟨abKey.trans bcKey, .inl (endpoint_before_trans left left')⟩
  · exact .inr ⟨abKey.trans bcKey, .inl (bcLeft ▸ left)⟩
  · exact .inl (abKey.symm ▸ head')
  · exact .inr ⟨abKey.trans bcKey, .inl (abLeft.symm ▸ left')⟩
  · exact .inr ⟨abKey.trans bcKey, .inr ⟨abLeft.trans bcLeft,
      endpoint_before_trans right right'⟩⟩

theorem before_irrefl (a : table.DemandKey) : ¬ Before a a := by
  simp [Before, endpoint_before_irrefl]

private theorem key_trichotomy (a b : table.DemandKey) : Before a b ∨ a = b ∨ Before b a := by
  rcases lt_trichotomy a.instruction.val b.instruction.val with less | equal | greater
  · exact .inl (.inl less)
  · have instruction := UScalar.eq_of_val_eq equal
    rcases endpoint_trichotomy a.left b.left with left | sameLeft | left
    · exact .inl (.inr ⟨instruction, .inl left⟩)
    · rcases endpoint_trichotomy a.right b.right with right | sameRight | right
      · exact .inl (.inr ⟨instruction, .inr ⟨sameLeft, right⟩⟩)
      · exact .inr (.inl (by cases a; cases b; simp_all))
      · exact .inr (.inr (.inr ⟨instruction.symm, .inr ⟨sameLeft.symm, right⟩⟩))
    · exact .inr (.inr (.inr ⟨instruction.symm, .inl left⟩))
  · exact .inr (.inr (.inl greater))

private theorem endpoint_equal_eval (a b : Option table.Endpoint) :
    table.endpoint_equal a b = .ok (decide (a = b)) := by
  cases a <;> cases b <;> (try casesm* table.Endpoint) <;> simp [table.endpoint_equal]
  rename_i lhs _ rhs _
  by_cases same : lhs = rhs <;> simp [same]

private theorem endpoint_less_eval (a b : Option table.Endpoint) :
    table.endpoint_less a b = .ok (decide (EndpointBefore a b)) := by
  cases a <;> cases b <;> (try casesm* table.Endpoint) <;> simp [table.endpoint_less, EndpointBefore]
  rename_i lhs lr rhs rr
  by_cases smaller : lhs.val < rhs.val
  · simp [smaller]
  · by_cases same : lhs = rhs <;> cases lr <;> cases rr <;> simp [smaller, same]

theorem key_equal_eval (a b : table.DemandKey) : table.key_equal a b = .ok (decide (a = b)) := by
  obtain ⟨ai, al, ar⟩ := a
  obtain ⟨bi, bl, br⟩ := b
  by_cases sameInstruction : ai = bi
  · subst bi
    by_cases sameLeft : al = bl
    · subst bl
      simp [table.key_equal, endpoint_equal_eval]
    · simp [table.key_equal, endpoint_equal_eval, sameLeft]
  · simp [table.key_equal, sameInstruction]

theorem key_less_eval (a b : table.DemandKey) :
    table.key_less a b = .ok (decide (Before a b)) := by
  obtain ⟨ai, al, ar⟩ := a
  obtain ⟨bi, bl, br⟩ := b
  by_cases sameInstruction : ai = bi
  · subst bi
    by_cases sameLeft : al = bl
    · subst bl
      simp [table.key_less, endpoint_equal_eval, endpoint_less_eval, Before, endpoint_before_irrefl]
    · simp [table.key_less, endpoint_equal_eval, endpoint_less_eval, Before, sameLeft]
  · simp [table.key_less, Before, sameInstruction]

private def Hit (entries : List table.DemandRows) (demand : table.DemandKey) : Option Usize → Prop
  | none => True
  | some index => ∃ entry, entries[index.val]? = some entry ∧ entry.demand = demand

def Sorted (entries : List table.DemandRows) : Prop :=
  entries.Pairwise fun a b => Before a.demand b.demand

theorem ordered {entries : List table.DemandRows} (sorted : Sorted entries)
    {i j : Nat} {a b : table.DemandRows} (earlier : i < j)
    (left : entries[i]? = some a) (right : entries[j]? = some b) : Before a.demand b.demand := by
  obtain ⟨iBound, iAt⟩ := List.getElem?_eq_some_iff.mp left
  obtain ⟨jBound, jAt⟩ := List.getElem?_eq_some_iff.mp right
  rw [← iAt, ← jAt]
  exact List.pairwise_iff_getElem.mp sorted i j iBound jBound earlier

private theorem keys_mono {entries : List table.DemandRows} (sorted : Sorted entries)
    {i j : Nat} {a b : table.DemandRows} (earlier : i ≤ j)
    (left : entries[i]? = some a) (right : entries[j]? = some b) : a.demand = b.demand ∨ Before a.demand b.demand := by
  rcases lt_or_eq_of_le earlier with before | rfl
  · exact .inr (ordered sorted before left right)
  · obtain rfl := Option.some.inj (left.symm.trans right)
    exact .inl rfl

private def Remaining (entries : List table.DemandRows) (demand : table.DemandKey) (lo hi : Nat) : Prop :=
  ∀ (index : Usize) entry, Sorted entries → entries[index.val]? = some entry →
    entry.demand = demand → lo ≤ index.val ∧ index.val < hi

private def Finds (entries : List table.DemandRows) (demand : table.DemandKey) (result : Option Usize) : Prop :=
  Hit entries demand result ∧ ∀ (index : Usize) entry, Sorted entries →
    entries[index.val]? = some entry → entry.demand = demand → result = some index

private theorem find_loop_spec (entries : Slice table.DemandRows) (demand : table.DemandKey)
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
      simp only [key_equal_eval, bind_ok]
      by_cases same : entry.demand = demand
      · simp only [same, decide_true, ite_true]
        refine (WP.spec_ok _).mpr ⟨⟨entry, read, same⟩, ?_⟩
        intro index other sorted stored key
        apply congrArg some
        apply UScalar.eq_of_val_eq
        rcases lt_trichotomy mid.val index.val with before | equal | after
        · have comparison := TableLookup.ordered sorted before read stored
          exact (before_irrefl demand (by simpa only [same, key] using comparison)).elim
        · exact equal
        · have comparison := TableLookup.ordered sorted after stored read
          exact (before_irrefl demand (by simpa only [same, key] using comparison)).elim
      · simp only [same, decide_false, Bool.false_eq_true, ite_false, key_less_eval, bind_ok]
        by_cases smaller : Before entry.demand demand
        · simp only [smaller, decide_true, ite_true]
          step with Usize.add_spec (x := mid) (y := 1#usize) (by scalar_tac) as ⟨next, nextAt⟩
          refine ⟨by omega, bounded, ?_, by omega⟩
          intro index other sorted stored key
          obtain ⟨_, upper⟩ := current index other sorted stored key
          have afterMid : mid.val < index.val := by
            by_contra outside
            rcases keys_mono sorted (by omega) stored read with equal | strict
            · exact same (equal.symm.trans key)
            · exact before_irrefl demand (by simpa only [key] using before_trans strict smaller)
          exact ⟨by omega, upper⟩
        · simp only [smaller, decide_false, Bool.false_eq_true, ite_false]
          have greater : Before demand entry.demand := by
            rcases key_trichotomy entry.demand demand with below | equal | above
            · exact (smaller below).elim
            · exact (same equal).elim
            · exact above
          refine (WP.spec_ok _).mpr ?_
          dsimp only
          refine ⟨by omega, by omega, ?_, by omega⟩
          intro index other sorted stored key
          obtain ⟨lower, _⟩ := current index other sorted stored key
          have beforeMid : index.val < mid.val := by
            by_contra outside
            rcases keys_mono sorted (by omega) read stored with equal | strict
            · exact same (equal.trans key)
            · exact before_irrefl demand (by simpa only [key] using before_trans greater strict)
          exact ⟨lower, beforeMid⟩
    · rename_i closed
      have equal : lo.val = hi.val := by scalar_tac
      refine (WP.spec_ok _).mpr ⟨trivial, ?_⟩
      intro index entry sorted stored key
      obtain ⟨lower, upper⟩ := current index entry sorted stored key
      omega
  · exact ⟨ordered, inside, remaining⟩

private theorem find_spec (entries : Slice table.DemandRows) (demand : table.DemandKey) :
    table.find_demand entries demand ⦃ result => Finds entries.val demand result ⦄ := by
  apply find_loop_spec entries demand (Nat.zero_le _) le_rfl
  intro index entry _ stored _
  exact ⟨Nat.zero_le _, (List.getElem?_eq_some_iff.mp stored).choose⟩

theorem find_entry_at {snapshot : table.TableClaim} {demand : table.DemandKey} {index : Usize}
    (executed : table.find_demand snapshot.demands.deref demand = .ok (some index)) :
    ∃ entry, snapshot.demands.val[index.val]? = some entry ∧ entry.demand = demand := by
  have found := find_spec snapshot.demands.deref demand
  rw [executed, WP.spec_ok] at found
  simpa only [Hit, deref_list] using found.1

private def RowsAt (snapshot : table.TableClaim) (demand : table.DemandKey) (result : Option (Slice table.Row)) : Prop :=
  (match result with
    | none => True
    | some rows => ∃ (index : Usize) (entry : table.DemandRows), snapshot.demands.val[index.val]? = some entry ∧
        entry.demand = demand ∧ entry.rows.deref = rows) ∧
  ∀ (index : Usize) entry, Sorted snapshot.demands.val → snapshot.demands.val[index.val]? = some entry →
    entry.demand = demand → result = some entry.rows.deref

private theorem restricted_rows_spec (snapshot : table.TableClaim) (demand : table.DemandKey) :
    table.restricted_rows snapshot demand ⦃ result => RowsAt snapshot demand result ⦄ := by
  unfold table.restricted_rows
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

def selected (snapshot : table.TableClaim) (demand : table.DemandKey) : Option (Slice table.Row) :=
  match (table.restricted_rows snapshot demand).match with
  | .ok rows => rows
  | _ => none

theorem restricted_rows_eval (snapshot : table.TableClaim) (demand : table.DemandKey) :
    table.restricted_rows snapshot demand = .ok (selected snapshot demand) := by
  have checked := restricted_rows_spec snapshot demand
  cases returned : table.restricted_rows snapshot demand with
  | ret rows => simp [selected, returned, Result.match.ok]
  | vis effect resume =>
    rw [returned, WP.spec_vis] at checked
    exact checked.elim
  | div =>
    rw [returned, WP.spec_div] at checked
    exact checked.elim

theorem rows_eval (snapshot : table.TableClaim) (instruction : Usize) :
    table.rows snapshot instruction = .ok (selected snapshot (unbound instruction)) := by
  unfold table.rows table.DemandKey.unbound
  rw [bind_ok]
  exact restricted_rows_eval snapshot (unbound instruction)

theorem selected_entry {snapshot : table.TableClaim} {demand : table.DemandKey} {rows : Slice table.Row}
    (found : selected snapshot demand = some rows) :
    ∃ (index : Usize) (entry : table.DemandRows), snapshot.demands.val[index.val]? = some entry ∧
      entry.demand = demand ∧ entry.rows.deref = rows := by
  have checked := restricted_rows_spec snapshot demand
  rw [restricted_rows_eval, found, WP.spec_ok] at checked
  exact checked.1

theorem selected_stored {snapshot : table.TableClaim} {index : Usize} {entry : table.DemandRows}
    (sorted : Sorted snapshot.demands.val) (stored : snapshot.demands.val[index.val]? = some entry) :
    selected snapshot entry.demand = some entry.rows.deref := by
  have checked := restricted_rows_spec snapshot entry.demand
  rw [restricted_rows_eval, WP.spec_ok] at checked
  exact checked.2 index entry sorted stored rfl

end RwLogVerified.TableLookup
