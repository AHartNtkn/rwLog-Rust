import RwLogVerified.FamilyExtentLaws

/-! Exact successful summaries from native family cardinality steps. -/
namespace RwLogVerified.FamilyCardinality

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open SourceCertificate (returnedBind)
open FamilyCertificate (KeyAt Keyed pairs)
open family_cardinality (Cardinality)

def Summarizes (relation : PRel) : Cardinality → Prop
  | .Finite n => relation.encard = (n.val : ENat)
  | .Infinite => relation.encard = ⊤
  | .Unknown => True

private theorem empty_relation {relation : PRel}
    (known : Summarizes relation (.Finite 0#u128)) : relation = ∅ :=
  Set.encard_eq_zero.mp known

private theorem unknown_result {relation : PRel} {result : Cardinality}
    (ran : (ok .Unknown : Result Cardinality) = .ok result) : Summarizes relation result := by
  obtain rfl := (Result.ok_injective ran).symm
  trivial

private theorem empty_result {relation : PRel} {result : Cardinality} (empty : relation = ∅)
    (ran : (ok (.Finite 0#u128) : Result Cardinality) = .ok result) :
    Summarizes relation result := by
  obtain rfl := (Result.ok_injective ran).symm
  rw [empty]
  change (∅ : PRel).encard = 0
  exact Set.encard_empty

private theorem decoded_injective {key : Nat → GTerm} (distinct : Function.Injective key) :
    Function.Injective (TableCertificate.decode key) := by
  intro left right equal
  obtain ⟨first, second⟩ := Prod.mk.inj equal
  exact Prod.ext (UScalar.eq_of_val_eq (distinct first)) (UScalar.eq_of_val_eq (distinct second))

private theorem rows_encard {key : Nat → GTerm} {rows : Slice table.Row}
    (distinct : Function.Injective key) (sorted : TableScan.Sorted rows.val)
    (ground : TableScan.AllGround rows.val) :
    (TableCertificate.decodedRows key rows).encard = (rows.val.length : ENat) := by
  classical
  let pairOf (row : table.Row) : TableScan.Pair :=
    match row.value with
    | .Ground pair => pair
    | .Span _ _ => (0#usize, 0#usize)
  have exactPair {row : table.Row} {pair : TableScan.Pair} (value : row.value = .Ground pair) :
      pairOf row = pair := by simp [pairOf, value]
  have groundValue {row : table.Row} (member : row ∈ rows.val) :
      row.value = .Ground (pairOf row) := by
    obtain ⟨pair, value⟩ := ground row member
    rwa [exactPair value]
  let decoded := rows.val.map (fun row => TableCertificate.decode key (pairOf row))
  have distinctRows : decoded.Nodup := by
    rw [List.Nodup, List.pairwise_map]
    apply List.Pairwise.imp_of_mem (l := rows.val) _ sorted
    intro first last firstMem lastMem ordered same
    have equal := decoded_injective distinct same
    change TableScan.ValueBefore first.value last.value at ordered
    rw [groundValue firstMem, groundValue lastMem, equal] at ordered
    exact TableScan.value_before_irrefl _ ordered
  have exactSet : TableCertificate.decodedRows key rows = ↑decoded.toFinset := by
    ext point
    simp only [TableCertificate.decodedRows, Set.mem_ofPred_eq, Finset.mem_coe,
      List.mem_toFinset, decoded, List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨pair, ⟨row, read, shape⟩, value⟩
      exact ⟨row, read, by rwa [exactPair shape]⟩
    · rintro ⟨row, read, value⟩
      exact ⟨pairOf row, ⟨row, read, groundValue read⟩, value⟩
  rw [exactSet, Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup distinctRows]
  simp only [decoded, List.length_map]

/-- A finite table size retains the physical row read and the checked cut
immediately after its last ground row. -/
theorem table_size_of_ok {claim : family.FamilyClaim} {sizes : Slice Cardinality}
    {demand : Usize} {result : Cardinality}
    (ran : family_cardinality.size_at claim sizes (.Table demand) = .ok result) :
    result = .Unknown ∨ ∃ (snapshot : table.TableClaim) (rows : Slice table.Row) (count : U128),
      claim.table = some snapshot ∧ table.rows snapshot demand = .ok (some rows) ∧
      table.first_span rows = .ok rows.len ∧ rows.val.length = count.val ∧
      result = .Finite count := by
  simp only [family_cardinality.size_at] at ran
  cases stored : claim.table with
  | none =>
    rw [stored] at ran
    exact .inl (Result.ok_injective ran).symm
  | some snapshot =>
    rw [stored] at ran
    obtain ⟨read, queried, counted⟩ := returnedBind ran
    cases read with
    | none => exact .inl (Result.ok_injective counted).symm
    | some rows =>
      obtain ⟨cut, cutAt, finish⟩ := returnedBind counted
      by_cases allGround : cut = rows.len
      · simp only [allGround, ite_true] at finish
        obtain ⟨count, widened, returned⟩ := returnedBind finish
        have maxWide : Usize.max ≤ U128.max := by
          rcases Usize.bounds_eq with bound | bound <;>
            simp [bound, U32.max_eq, U64.max_eq, U128.max_eq]
        have fits : rows.len.val ≤ Usize.max := by scalar_tac
        have wide : rows.len.val ≤ UScalar.max .U128 := by
          rw [show UScalar.max .U128 = U128.max by simp [U128.max, U128.numBits]]
          exact fits.trans maxWide
        have exactCast := UScalar.cast_inBounds_spec .U128 rows.len wide
        rw [widened, WP.spec_ok, Slice.len_val] at exactCast
        exact .inr ⟨snapshot, rows, count, rfl, queried, allGround ▸ cutAt,
          exactCast.symm, (Result.ok_injective returned).symm⟩
      · simp only [allGround, ite_false] at finish
        exact .inl (Result.ok_injective finish).symm

private theorem different_of_ok {left right : Option Usize}
    (ran : family_cardinality.different left right = .ok true) :
    ∃ a b, left = some a ∧ right = some b ∧ a ≠ b := by
  cases left <;> cases right <;> simp_all [family_cardinality.different]

theorem fixed_of_ok {column : Option Usize} {key : Usize}
    (ran : family_cardinality.fixed column key = .ok true) : column = some key := by
  cases column <;> simp_all [family_cardinality.fixed]

theorem separate {key : Nat → GTerm} {left right : family.ClaimEntry} {L R : PRel}
    (distinct : Function.Injective key) (leftAt : Keyed key left.keys L)
    (rightAt : Keyed key right.keys R)
    (ran : family_cardinality.disjoint left right = .ok true) : Disjoint L R := by
  unfold family_cardinality.disjoint at ran
  obtain ⟨tested, checked, result⟩ := returnedBind ran
  cases tested with
  | true =>
    obtain ⟨a, b, first, second, different⟩ := different_of_ok checked
    have keys : key a.val ≠ key b.val := fun same => different (UScalar.eq_of_val_eq (distinct same))
    exact FamilyExtentLaws.disjoint_fixed_endpoint Prod.fst keys
      (fun point found => (leftAt point found).1 first)
      (fun point found => (rightAt point found).1 second)
  | false =>
    obtain ⟨a, b, first, second, different⟩ := different_of_ok result
    have keys : key a.val ≠ key b.val := fun same => different (UScalar.eq_of_val_eq (distinct same))
    exact FamilyExtentLaws.disjoint_fixed_endpoint Prod.snd keys
      (fun point found => (leftAt point found).2 first)
      (fun point found => (rightAt point found).2 second)

private theorem zero_decided {relation : PRel} {size : Cardinality}
    (known : Summarizes relation size)
    (ran : (match size with
      | .Finite n => match n with | 0#uscalar => ok true | _ => ok false
      | .Infinite | .Unknown => ok false) = .ok true) :
    relation = ∅ := by
  cases size with
  | Finite n =>
    dsimp only at ran
    split at ran
    · exact empty_relation known
    · cases Result.ok_injective ran
  | Infinite | Unknown => cases Result.ok_injective ran

private theorem join_empty_left {L R : PRel} {middle : GTerm} (empty : L = ∅) :
    ({pair | (pair.1, middle) ∈ L ∧ (middle, pair.2) ∈ R} : PRel) = ∅ := by
  ext point
  simp [empty]

private theorem join_empty_right {L R : PRel} {middle : GTerm} (empty : R = ∅) :
    ({pair | (pair.1, middle) ∈ L ∧ (middle, pair.2) ∈ R} : PRel) = ∅ := by
  ext point
  simp [empty]


private theorem union_exact {L R : PRel} {left right result : Cardinality} {disjoint : Bool}
    (leftAt : Summarizes L left) (rightAt : Summarizes R right)
    (distinct : disjoint = true → Disjoint L R)
    (ran : family_cardinality.union left right disjoint = .ok result) :
    Summarizes (L ∪ R) result := by
  cases left <;> cases right <;> simp only [family_cardinality.union] at ran
  case Finite.Finite a b =>
    split at ran
    · obtain rfl := (Result.ok_injective ran).symm
      rw [empty_relation leftAt, Set.empty_union]
      exact rightAt
    · split at ran
      · obtain rfl := (Result.ok_injective ran).symm
        rw [empty_relation rightAt, Set.union_empty]
        exact leftAt
      · cases disjoint with
        | false => exact unknown_result ran
        | true =>
          simp only [ite_true, lift, bind_ok] at ran
          cases computed : U128.checked_add a b with
          | none => exact unknown_result (by simpa only [computed] using ran)
          | some total =>
            rw [computed] at ran
            obtain rfl := (Result.ok_injective ran).symm
            have exactSum := U128.checked_add_bv_spec a b
            rw [computed] at exactSum
            change L.encard = (a.val : ENat) at leftAt
            change R.encard = (b.val : ENat) at rightAt
            change (L ∪ R).encard = (total.val : ENat)
            rw [Set.encard_union_eq (distinct rfl), leftAt, rightAt, exactSum.2.1, ENat.natCast_add]
  case Finite.Infinite =>
    obtain rfl := (Result.ok_injective ran).symm
    exact FamilyExtentLaws.union_encard_top (.inr rightAt)
  case Finite.Unknown =>
    split at ran <;> exact unknown_result ran
  case Infinite.Finite | Infinite.Infinite | Infinite.Unknown =>
    obtain rfl := (Result.ok_injective ran).symm
    exact FamilyExtentLaws.union_encard_top (.inl leftAt)
  case Unknown.Finite =>
    split at ran <;> exact unknown_result ran
  case Unknown.Infinite =>
    obtain rfl := (Result.ok_injective ran).symm
    exact FamilyExtentLaws.union_encard_top (.inr rightAt)
  case Unknown.Unknown => exact unknown_result ran

private theorem product_zero {L R relation : PRel} {result : Cardinality}
    (formula : relation.encard = L.encard * R.encard)
    (empty : L.encard = 0 ∨ R.encard = 0)
    (ran : (ok (.Finite 0#u128) : Result Cardinality) = .ok result) :
    Summarizes relation result := by
  obtain rfl := (Result.ok_injective ran).symm
  rcases empty with left | right
  · simp [Summarizes, formula, left]
  · simp [Summarizes, formula, right]

private theorem positive_count {relation : PRel} {size : U128}
    (known : Summarizes relation (.Finite size)) (positive : size ≠ 0#u128) :
    relation.encard ≠ 0 := by
  change relation.encard = (size.val : ENat) at known
  rw [known]
  simpa using (fun zero : size.val = 0 => positive (UScalar.eq_of_val_eq zero))

private theorem product_exact {L R relation : PRel} {left right result : Cardinality}
    (formula : relation.encard = L.encard * R.encard)
    (leftAt : Summarizes L left) (rightAt : Summarizes R right)
    (ran : family_cardinality.product left right = .ok result) : Summarizes relation result := by
  cases left with
  | Finite a =>
    simp only [family_cardinality.product] at ran
    split at ran
    · exact product_zero formula (.inl leftAt) ran
    · rename_i nonzero
      have positive : a ≠ 0#u128 := fun equal => nonzero equal
      cases right with
      | Finite b =>
        dsimp only at ran
        split at ran
        · exact product_zero formula (.inr rightAt) ran
        · simp only [lift, bind_ok] at ran
          cases computed : U128.checked_mul a b with
          | none => exact unknown_result (by simpa only [computed] using ran)
          | some total =>
            rw [computed] at ran
            obtain rfl := (Result.ok_injective ran).symm
            have exactProd := U128.checked_mul_bv_spec a b
            rw [computed] at exactProd
            change L.encard = (a.val : ENat) at leftAt
            change R.encard = (b.val : ENat) at rightAt
            change relation.encard = (total.val : ENat)
            rw [formula, leftAt, rightAt, exactProd.2.1, ENat.natCast_mul]
      | Infinite =>
        obtain rfl := (Result.ok_injective ran).symm
        change R.encard = ⊤ at rightAt
        change relation.encard = ⊤
        rw [formula, rightAt, ENat.mul_top (positive_count leftAt positive)]
      | Unknown => exact unknown_result ran
  | Infinite =>
    change L.encard = ⊤ at leftAt
    cases right with
    | Finite b =>
      simp only [family_cardinality.product] at ran
      split at ran
      · exact product_zero formula (.inr rightAt) ran
      · rename_i nonzero
        have positive : b ≠ 0#u128 := fun equal => nonzero equal
        obtain rfl := (Result.ok_injective ran).symm
        change relation.encard = ⊤
        rw [formula, leftAt, ENat.top_mul (positive_count rightAt positive)]
    | Infinite =>
      obtain rfl := (Result.ok_injective ran).symm
      change R.encard = ⊤ at rightAt
      change relation.encard = ⊤
      rw [formula, leftAt, rightAt, ENat.top_mul (by simp)]
    | Unknown => exact unknown_result ran
  | Unknown =>
    cases right with
    | Finite _ =>
      simp only [family_cardinality.product] at ran
      split at ran
      · exact product_zero formula (.inr rightAt) ran
      · exact unknown_result ran
    | Infinite | Unknown => exact unknown_result ran

theorem operand_of_ok {claim : family.FamilyClaim} {sizes : Slice Cardinality}
    {child : Usize} {operand : family.ClaimEntry × Cardinality}
    (ran : family_cardinality.operand claim sizes child = .ok (some operand)) :
    claim.entries.val[child.val]? = some operand.1 ∧ sizes.val[child.val]? = some operand.2 := by
  simp only [family_cardinality.operand, TableScan.read_slice, Runtime.Term.deref_list, bind_ok] at ran
  cases entryAt : claim.entries.val[child.val]? with
  | none =>
    rw [entryAt] at ran
    cases Result.ok_injective ran
  | some entry =>
    rw [entryAt] at ran
    cases sizeAt : sizes.val[child.val]? with
    | none =>
      simp only [sizeAt] at ran
      cases Result.ok_injective ran
    | some size =>
      simp only [sizeAt] at ran
      obtain rfl := (Option.some.inj (Result.ok_injective ran)).symm
      exact ⟨rfl, rfl⟩

private theorem two_operands {claim : family.FamilyClaim} {sizes : Slice Cardinality}
    {left right : Usize} {result : Cardinality} {relation : PRel}
    {finish : (family.ClaimEntry × Cardinality) → (family.ClaimEntry × Cardinality) → Result Cardinality}
    (ran : (do
      let first ← family_cardinality.operand claim sizes left
      match first with
      | none => ok Cardinality.Unknown
      | some a =>
        let second ← family_cardinality.operand claim sizes right
        match second with
        | none => ok Cardinality.Unknown
        | some b => finish a b) = .ok result)
    (interpreted : ∀ first second, claim.entries.val[left.val]? = some first.1 →
      sizes.val[left.val]? = some first.2 → claim.entries.val[right.val]? = some second.1 →
      sizes.val[right.val]? = some second.2 → finish first second = .ok result →
      Summarizes relation result) : Summarizes relation result := by
  obtain ⟨first, inspected, next⟩ := returnedBind ran
  cases first with
  | none => exact unknown_result next
  | some a =>
    obtain ⟨second, lookedUp, continued⟩ := returnedBind next
    cases second with
    | none => exact unknown_result continued
    | some b =>
      obtain ⟨firstAt, sizeFirst⟩ := operand_of_ok inspected
      obtain ⟨secondAt, sizeSecond⟩ := operand_of_ok lookedUp
      exact interpreted a b firstAt sizeFirst secondAt sizeSecond continued

private theorem slot_earlier {sizes : Slice Cardinality} {slot : Usize} {size : Cardinality}
    (found : sizes.val[slot.val]? = some size) : slot.val < sizes.val.length :=
  (List.getElem?_eq_some_iff.mp found).choose

/-- Each native shape retains an exact finite or infinite count whenever
it reports one. Cached operand indices are earlier than this entry. -/
theorem size_at_exact {scope : ground.Scope} {tape : source.SourceTape} {M : Interp}
    {spell : Nat → Sym} {key : Nat → GTerm} {claim : family.FamilyClaim}
    {sizes : Slice Cardinality} {entry : family.ClaimEntry} {result : Cardinality}
    (distinct : Function.Injective key)
    (checkedTables : ∀ snapshot, claim.table = some snapshot → TableScan.DerivationsAt scope snapshot)
    (checkedKeys : ∀ (child : Usize) childEntry, claim.entries.val[child.val]? = some childEntry →
      Keyed key childEntry.keys (pairs tape M spell key claim.table claim.entries.val child.val))
    (checkedSizes : ∀ (child : Usize) size, sizes.val[child.val]? = some size →
      Summarizes (pairs tape M spell key claim.table claim.entries.val child.val) size)
    (found : claim.entries.val[sizes.val.length]? = some entry)
    (ran : family_cardinality.size_at claim sizes entry.node = .ok result) :
    Summarizes (pairs tape M spell key claim.table claim.entries.val sizes.val.length) result := by
  rw [pairs, found]
  dsimp only
  cases nodeAt : entry.node <;> dsimp only
  case Empty => exact empty_result rfl (by simpa only [family_cardinality.size_at, nodeAt] using ran)
  case Pair left right =>
    simp only [family_cardinality.size_at, nodeAt] at ran
    obtain rfl := (Result.ok_injective ran).symm
    exact Set.encard_singleton _
  case Span _ =>
    exact unknown_result (by simpa only [family_cardinality.size_at, nodeAt] using ran)
  case Recurrence description zero =>
    simp only [family_cardinality.size_at, nodeAt] at ran
    obtain rfl := (Result.ok_injective ran).symm
    exact FamilyExtentLaws.recurrence_encard _ _
  case Table demand =>
    rw [nodeAt] at ran
    rcases table_size_of_ok ran with unknown | ⟨snapshot, rows, count, stored, queried, cutAt, length, rfl⟩
    · subst result
      trivial
    · rw [TableScan.rows_eval] at queried
      have selected := Result.ok_injective queried
      have sorted := (checkedTables snapshot stored).sorted _ _ selected
      have grounded := TableScan.all_ground_of_first_span sorted cutAt (Slice.len_val rows)
      simp only [stored, TableCertificate.unbound_pairs, TableCertificate.pairs, selected]
      rw [TableCertificate.relationRows_ground grounded]
      change (TableCertificate.decodedRows key rows).encard = (count.val : ENat)
      rw [← length]
      exact rows_encard distinct sorted grounded
  case Converse child =>
    simp only [family_cardinality.size_at, nodeAt, TableScan.read_slice, bind_ok] at ran
    cases read : sizes.val[child.val]? with
    | none => exact unknown_result (by simpa only [read] using ran)
    | some size =>
      rw [read] at ran
      have same : result = size := (Result.ok_injective ran).symm
      subst result
      simp only [slot_earlier read, ite_true]
      have verified := checkedSizes child size read
      cases size with
      | Finite _ | Infinite =>
        simpa only [Summarizes, FamilyExtentLaws.converse_encard] using verified
      | Unknown => trivial
  case Alias child =>
    simp only [family_cardinality.size_at, nodeAt, TableScan.read_slice, bind_ok] at ran
    cases read : sizes.val[child.val]? with
    | none => exact unknown_result (by simpa only [read] using ran)
    | some size =>
      rw [read] at ran
      have same : result = size := (Result.ok_injective ran).symm
      subst result
      simp only [slot_earlier read, ite_true]
      exact checkedSizes child size read
  case Union left right =>
    simp only [family_cardinality.size_at, nodeAt] at ran
    apply two_operands (left := left) (right := right) ran
    intro first second firstAt firstSize secondAt secondSize continued
    simp only [slot_earlier firstSize, slot_earlier secondSize, and_self, ite_true]
    by_cases same : left = right
    · subst right
      rcases second with ⟨_, _⟩
      simp only at continued
      obtain rfl := (Result.ok_injective continued).symm
      rw [Set.union_self]
      exact checkedSizes left first.2 firstSize
    · simp only [same, ite_false] at continued
      obtain ⟨split, test, decided⟩ := returnedBind continued
      exact union_exact (checkedSizes left first.2 firstSize) (checkedSizes right second.2 secondSize)
        (fun active => separate distinct (checkedKeys left first.1 firstAt)
          (checkedKeys right second.1 secondAt) (active ▸ test)) decided
  case Meet left right =>
    simp only [family_cardinality.size_at, nodeAt] at ran
    apply two_operands (left := left) (right := right) ran
    intro first second firstAt firstSize secondAt secondSize continued
    simp only [slot_earlier firstSize, slot_earlier secondSize, and_self, ite_true]
    by_cases same : left = right
    · subst right
      rcases second with ⟨_, _⟩
      simp only at continued
      obtain rfl := (Result.ok_injective continued).symm
      rw [Set.inter_self]
      exact checkedSizes left first.2 firstSize
    · simp only [same, ite_false] at continued
      obtain ⟨split, test, decided⟩ := returnedBind continued
      cases split with
      | true =>
        exact empty_result (Set.disjoint_iff_inter_eq_empty.mp
          (separate distinct (checkedKeys left first.1 firstAt)
            (checkedKeys right second.1 secondAt) test)) decided
      | false =>
        obtain ⟨emptyL, checkedL, rest⟩ := returnedBind decided
        cases emptyL with
        | true =>
          apply empty_result _ rest
          rw [zero_decided (checkedSizes left first.2 firstSize) checkedL, Set.empty_inter]
        | false =>
          obtain ⟨emptyR, checkedR, done⟩ := returnedBind rest
          cases emptyR with
          | true =>
            apply empty_result _ done
            rw [zero_decided (checkedSizes right second.2 secondSize) checkedR, Set.inter_empty]
          | false => exact unknown_result done
  case Join left right middle =>
    cases middle
    · exact unknown_result (by simpa only [family_cardinality.size_at, nodeAt] using ran)
    rename_i middle
    simp only [family_cardinality.size_at, nodeAt] at ran
    apply two_operands (left := left) (right := right) ran
    intro first second firstAt firstSize secondAt secondSize continued
    simp only [slot_earlier firstSize, slot_earlier secondSize, and_self, ite_true]
    have leftKeys := checkedKeys left first.1 firstAt
    have rightKeys := checkedKeys right second.1 secondAt
    have leftKnown := checkedSizes left first.2 firstSize
    have rightKnown := checkedSizes right second.2 secondSize
    obtain ⟨mismatchL, checkedL, laterL⟩ := returnedBind continued
    cases mismatchL with
    | true =>
      apply empty_result _ laterL
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro point member
      obtain ⟨actual, checked, fixed, compared, other⟩ := different_of_ok checkedL
      have sameMiddle : checked = middle := (Option.some.inj compared).symm
      subst checked
      have same := (leftKeys (point.1, key middle.val) member.1).2 fixed
      exact other (UScalar.eq_of_val_eq (distinct same.symm))
    | false =>
      obtain ⟨mismatchR, checkedR, laterR⟩ := returnedBind laterL
      cases mismatchR with
      | true =>
        apply empty_result _ laterR
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro point member
        obtain ⟨actual, checked, fixed, compared, other⟩ := different_of_ok checkedR
        have sameMiddle : checked = middle := (Option.some.inj compared).symm
        subst checked
        have same := (rightKeys (key middle.val, point.2) member.2).1 fixed
        exact other (UScalar.eq_of_val_eq (distinct same.symm))
      | false =>
        obtain ⟨emptyL, testedL, still⟩ := returnedBind laterR
        cases emptyL with
        | true => exact empty_result (join_empty_left (zero_decided leftKnown testedL)) still
        | false =>
          obtain ⟨emptyR, testedR, rest⟩ := returnedBind still
          cases emptyR with
          | true => exact empty_result (join_empty_right (zero_decided rightKnown testedR)) rest
          | false =>
            obtain ⟨hasLeft, inspectedL, maybeRight⟩ := returnedBind rest
            cases hasLeft with
            | false => exact unknown_result maybeRight
            | true =>
              obtain ⟨hasRight, inspectedR, measured⟩ := returnedBind maybeRight
              cases hasRight with
              | false => exact unknown_result measured
              | true =>
                apply product_exact _ leftKnown rightKnown measured
                exact FamilyExtentLaws.fixed_join_encard
                  (fun point member => (leftKeys point member).2 (fixed_of_ok inspectedL))
                  (fun point member => (rightKeys point member).1 (fixed_of_ok inspectedR))

end RwLogVerified.FamilyCardinality
