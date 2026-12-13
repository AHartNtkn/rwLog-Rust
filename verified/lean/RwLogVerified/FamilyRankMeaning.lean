import RwLogVerified.FamilyCount
import RwLogVerified.FamilyRankPlan

/-! Mathematical rank meanings for finite checked family circuits. -/
namespace RwLogVerified.FamilyRankMeaning

open Aeneas Aeneas.Std Result RwLog rwlog_certificate

/-- Rank identifies a pair. The native cursor can follow one endpoint at
a time, while both endpoint observations refer to this same relation. -/
def RankAt (key : Nat → GTerm) (snapshot : Option table.TableClaim)
    (entries : List family.ClaimEntry) (count : Nat → Option Nat)
    (index rank : Nat) (point : GTerm × GTerm) : Prop :=
  ∃ entry width, entries[index]? = some entry ∧ count index = some width ∧ rank < width ∧
    match entry.node with
    | .Empty | .Span _ | .Recurrence _ _ => False
    | .Pair left right => rank = 0 ∧ point = (key left.val, key right.val)
    | .Table address =>
      ∃ table rows row pair, snapshot = some table ∧
        TableScan.selected table (TableScan.unbound address) = some rows ∧
        rows.val[rank]? = some row ∧ row.value = .Ground pair ∧
        TableCertificate.decode key pair = point
    | .Alias child =>
      if child.val < index then RankAt key snapshot entries count child.val rank point else False
    | .Converse child =>
      if child.val < index then RankAt key snapshot entries count child.val rank point.swap else False
    | .Meet left right =>
      if left.val < index ∧ right.val < index then
        left = right ∧ RankAt key snapshot entries count left.val rank point
      else False
    | .Union left right =>
      if left.val < index ∧ right.val < index then
        if left = right then RankAt key snapshot entries count left.val rank point
        else ∃ width,
          count left.val = some width ∧
          ((rank < width ∧ RankAt key snapshot entries count left.val rank point) ∨
            (width ≤ rank ∧ RankAt key snapshot entries count right.val (rank - width) point))
      else False
    | .Join left right _ =>
      if left.val < index ∧ right.val < index then
        ∃ width a b, count right.val = some width ∧ 0 < width ∧
          RankAt key snapshot entries count left.val (rank / width) a ∧
          RankAt key snapshot entries count right.val (rank % width) b ∧
          point = (a.1, b.2)
      else False
termination_by index

/-- A bijection between the initial segment of ranks and a relation. -/
structure Enumerates (relation : PRel) (width : Nat)
    (ranked : Nat → (GTerm × GTerm) → Prop) : Prop where
  bounded : ∀ {rank point}, ranked rank point → rank < width
  sound : ∀ {rank point}, ranked rank point → point ∈ relation
  total : ∀ {rank}, rank < width → ∃ point, ranked rank point
  complete : ∀ {point}, point ∈ relation → ∃ rank, ranked rank point
  functional : ∀ {rank a b}, ranked rank a → ranked rank b → a = b
  injective : ∀ {rank other point}, ranked rank point → ranked other point → rank = other

private theorem Enumerates.changeRank {relation : PRel} {width : Nat}
    {ranked next : Nat → (GTerm × GTerm) → Prop} (known : Enumerates relation width ranked)
    (same : ∀ rank point, next rank point ↔ ranked rank point) : Enumerates relation width next where
  bounded seen := known.bounded ((same _ _).mp seen)
  sound seen := known.sound ((same _ _).mp seen)
  total inside := by
    obtain ⟨point, seen⟩ := known.total inside
    exact ⟨point, (same _ _).mpr seen⟩
  complete member := by
    obtain ⟨rank, seen⟩ := known.complete member
    exact ⟨rank, (same _ _).mpr seen⟩
  functional a b := known.functional ((same _ _).mp a) ((same _ _).mp b)
  injective a b := known.injective ((same _ _).mp a) ((same _ _).mp b)

theorem rank_bound {key : Nat → GTerm} {snapshot : Option table.TableClaim}
    {entries : List family.ClaimEntry} {count : Nat → Option Nat} {index rank width : Nat}
    {point : GTerm × GTerm} (cached : count index = some width)
    (known : RankAt key snapshot entries count index rank point) : rank < width := by
  rw [RankAt] at known
  obtain ⟨entry, actual, _, read, bounded, _⟩ := known
  obtain rfl := Option.some.inj (read.symm.trans cached)
  exact bounded

private theorem Enumerates.converse {relation : PRel} {width : Nat}
    {ranked : Nat → (GTerm × GTerm) → Prop} (known : Enumerates relation width ranked) :
    Enumerates relation.inv width (fun rank point => ranked rank point.swap) where
  bounded seen := known.bounded seen
  sound seen := known.sound seen
  total inside := by
    obtain ⟨point, seen⟩ := known.total inside
    exact ⟨point.swap, by simpa only [Prod.swap_swap] using seen⟩
  complete member := known.complete member
  functional a b := by
    simpa only [Prod.swap_swap] using congrArg Prod.swap (known.functional a b)
  injective a b := known.injective a b

private theorem Enumerates.union {left right : PRel} {a b : Nat}
    {rankLeft rankRight : Nat → (GTerm × GTerm) → Prop}
    (first : Enumerates left a rankLeft) (second : Enumerates right b rankRight)
    (separate : Disjoint left right) :
    Enumerates (left ∪ right) (a + b) (fun rank point =>
      (rank < a ∧ rankLeft rank point) ∨ (a ≤ rank ∧ rankRight (rank - a) point)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rank point (⟨below, _⟩ | ⟨after, seen⟩)
    · omega
    · have := second.bounded seen
      omega
  · rintro _ _ (⟨_, seen⟩ | ⟨_, seen⟩)
    · exact .inl (first.sound seen)
    · exact .inr (second.sound seen)
  · intro rank below
    by_cases onLeft : rank < a
    · obtain ⟨point, seen⟩ := first.total onLeft
      exact ⟨point, .inl ⟨onLeft, seen⟩⟩
    · obtain ⟨point, seen⟩ := second.total (rank := rank - a) (by omega)
      exact ⟨point, .inr ⟨by omega, seen⟩⟩
  · rintro point (member | member)
    · obtain ⟨rank, seen⟩ := first.complete member
      exact ⟨rank, .inl ⟨first.bounded seen, seen⟩⟩
    · obtain ⟨rank, seen⟩ := second.complete member
      exact ⟨a + rank, .inr ⟨by omega, by simpa using seen⟩⟩
  · rintro rank point other (⟨below, aAt⟩ | ⟨after, aAt⟩) (⟨below', bAt⟩ | ⟨after', bAt⟩)
    · exact first.functional aAt bAt
    · omega
    · omega
    · exact second.functional aAt bAt
  · rintro rank other point (⟨below, aAt⟩ | ⟨after, aAt⟩) (⟨below', bAt⟩ | ⟨after', bAt⟩)
    · exact first.injective aAt bAt
    · exact (Set.disjoint_left.mp separate (first.sound aAt) (second.sound bAt)).elim
    · exact (Set.disjoint_left.mp separate (first.sound bAt) (second.sound aAt)).elim
    · have := second.injective aAt bAt
      omega

private theorem Enumerates.join {left right : PRel} {a b : Nat} {middle : GTerm}
    {rankLeft rankRight : Nat → (GTerm × GTerm) → Prop}
    (first : Enumerates left a rankLeft) (second : Enumerates right b rankRight)
    (leftFixed : ∀ pair ∈ left, pair.2 = middle) (rightFixed : ∀ pair ∈ right, pair.1 = middle)
    (nonzero : 0 < b) :
    Enumerates {p | (p.1, middle) ∈ left ∧ (middle, p.2) ∈ right} (a * b)
      (fun rank point => ∃ l r, rankLeft (rank / b) l ∧ rankRight (rank % b) r ∧
        point = (l.1, r.2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rank _ ⟨_, _, atLeft, _, _⟩
    exact (Nat.div_lt_iff_lt_mul nonzero).mp (first.bounded atLeft)
  · rintro rank _ ⟨l, r, atLeft, atRight, rfl⟩
    have before := first.sound atLeft
    have after := second.sound atRight
    have hl : l = (l.1, middle) := Prod.ext rfl (leftFixed l before)
    have hr : r = (middle, r.2) := Prod.ext (rightFixed r after) rfl
    exact ⟨hl ▸ before, hr ▸ after⟩
  · intro rank bounded
    obtain ⟨l, atLeft⟩ := first.total ((Nat.div_lt_iff_lt_mul nonzero).mpr bounded)
    obtain ⟨r, atRight⟩ := second.total (Nat.mod_lt rank nonzero)
    exact ⟨(l.1, r.2), l, r, atLeft, atRight, rfl⟩
  · rintro ⟨x, z⟩ ⟨inLeft, inRight⟩
    obtain ⟨l, atLeft⟩ := first.complete inLeft
    obtain ⟨r, atRight⟩ := second.complete inRight
    have bounded := second.bounded atRight
    refine ⟨l * b + r, (x, middle), (middle, z), ?_, ?_, rfl⟩
    · rw [Nat.mul_comm l b, Nat.mul_add_div nonzero, Nat.div_eq_of_lt bounded, Nat.add_zero]
      exact atLeft
    · rw [Nat.mul_add_mod_of_lt bounded]
      exact atRight
  · rintro _ _ _ ⟨l, r, atLeft, atRight, rfl⟩ ⟨l', r', atLeft', atRight', equal⟩
    rw [first.functional atLeft atLeft', second.functional atRight atRight']
    exact equal.symm
  · rintro rank other point ⟨l, r, atLeft, atRight, outer⟩ ⟨l', r', atLeft', atRight', otherOuter⟩
    have same := Prod.mk.inj (outer.symm.trans otherOuter)
    have leftEq : l = l' := Prod.ext same.1
      ((leftFixed l (first.sound atLeft)).trans (leftFixed l' (first.sound atLeft')).symm)
    have rightEq : r = r' := Prod.ext
      ((rightFixed r (second.sound atRight)).trans (rightFixed r' (second.sound atRight')).symm) same.2
    have quotient := first.injective (leftEq ▸ atLeft) atLeft'
    have remainder := second.injective (rightEq ▸ atRight) atRight'
    calc
      rank = rank / b * b + rank % b := (Nat.div_add_mod' rank b).symm
      _ = other / b * b + other % b := by rw [quotient, remainder]
      _ = other := Nat.div_add_mod' other b

private theorem singleton_rank (value : GTerm × GTerm) :
    Enumerates {value} 1 (fun rank point => rank = 0 ∧ point = value) where
  bounded seen := by simp [seen.1]
  sound seen := Set.mem_singleton_iff.mpr seen.2
  total inside := ⟨value, by omega, rfl⟩
  complete member := ⟨0, rfl, Set.mem_singleton_iff.mp member⟩
  functional first second := first.2.trans second.2.symm
  injective first second := first.1.trans second.1.symm

private theorem table_rank {key : Nat → GTerm} {rows : Slice table.Row}
    (distinct : Function.Injective key) (sorted : TableScan.Sorted rows.val)
    (ground : TableScan.AllGround rows.val) :
    Enumerates (TableCertificate.decodedRows key rows) rows.val.length (fun rank point =>
      ∃ row pair, rows.val[rank]? = some row ∧ row.value = .Ground pair ∧
        TableCertificate.decode key pair = point) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ _ ⟨row, pair, stored, _, _⟩
    exact (List.getElem?_eq_some_iff.mp stored).choose
  · rintro _ _ ⟨row, pair, stored, shape, exactPair⟩
    exact ⟨pair, ⟨row, List.mem_of_getElem? stored, shape⟩, exactPair⟩
  · intro rank inside
    have stored : rows.val[rank]? = some rows.val[rank] := List.getElem?_eq_getElem inside
    obtain ⟨pair, shape⟩ := ground _ (List.mem_of_getElem? stored)
    exact ⟨TableCertificate.decode key pair, _, pair, stored, shape, rfl⟩
  · rintro _ ⟨pair, ⟨row, retained, shape⟩, exactPair⟩
    obtain ⟨rank, _, found⟩ := List.getElem_of_mem retained
    exact ⟨rank, row, pair, List.getElem?_eq_some_iff.mpr ⟨_, found⟩, shape, exactPair⟩
  · rintro _ _ _ ⟨a, p, first, shapeA, left⟩ ⟨b, q, second, shapeB, right⟩
    obtain rfl := Option.some.inj (first.symm.trans second)
    obtain rfl := table.RowValue.Ground.inj (shapeA.symm.trans shapeB)
    exact left.symm.trans right
  · rintro rank other _ ⟨a, p, first, shapeA, left⟩ ⟨b, q, second, shapeB, right⟩
    obtain ⟨lo, hi⟩ := Prod.mk.inj (left.trans right.symm)
    have same : p = q :=
      Prod.ext (UScalar.eq_of_val_eq (distinct lo)) (UScalar.eq_of_val_eq (distinct hi))
    have sameValue : a.value = b.value :=
      shapeA.trans ((congrArg table.RowValue.Ground same).trans shapeB.symm)
    rcases lt_trichotomy rank other with earlier | equal | later
    · have ordered := TableScan.ordered sorted earlier first second
      rw [sameValue] at ordered
      exact (TableScan.value_before_irrefl _ ordered).elim
    · exact equal
    · have ordered := TableScan.ordered sorted later second first
      rw [sameValue] at ordered
      exact (TableScan.value_before_irrefl _ ordered).elim

/-- Only finite native cache entries supply a rank bound. -/
def counts (sizes : List family_cardinality.Cardinality) (index : Nat) : Option Nat :=
  match sizes[index]? with
  | some (.Finite size) => some size.val
  | _ => none

theorem counts_finite {sizes : List family_cardinality.Cardinality} {index : Nat} {size : U128}
    (read : sizes[index]? = some (.Finite size)) : counts sizes index = some size.val := by
  simp [counts, read]

private theorem Enumerates.guard {relation : PRel} {width : Nat}
    {ranked guarded : Nat → (GTerm × GTerm) → Prop} (known : Enumerates relation width ranked)
    (equivalent : ∀ rank point, guarded rank point ↔ rank < width ∧ ranked rank point) :
    Enumerates relation width guarded :=
  known.changeRank (fun rank point =>
    (equivalent rank point).trans ⟨And.right, fun seen => ⟨known.bounded seen, seen⟩⟩)

private theorem Enumerates.empty {relation : PRel} {width : Nat} {ranked : Nat → (GTerm × GTerm) → Prop}
    (known : Enumerates relation width ranked) (zero : width = 0) : relation = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro point member
  obtain ⟨rank, seen⟩ := known.complete member
  have := known.bounded seen
  omega

private theorem empty_rank {ranked : Nat → (GTerm × GTerm) → Prop}
    (noRanks : ∀ rank point, ¬ ranked rank point) : Enumerates ∅ 0 ranked where
  bounded seen := (noRanks _ _ seen).elim
  sound seen := (noRanks _ _ seen).elim
  total impossible := (Nat.not_lt_zero _ impossible).elim
  complete impossible := impossible.elim
  functional seen _ := (noRanks _ _ seen).elim
  injective seen _ := (noRanks _ _ seen).elim

private theorem earlier_finite {previous : Slice family_cardinality.Cardinality}
    {sizes : List family_cardinality.Cardinality} {index : Nat} {child : Usize} {width : U128}
    (prefixAt : previous.val = sizes.take index)
    (cached : FamilyRankPlan.FiniteAt previous child width) :
    child.val < index ∧ sizes[child.val]? = some (.Finite width) := by
  have inside := (List.getElem?_eq_some_iff.mp cached).choose
  rw [prefixAt, List.length_take] at inside
  have earlier : child.val < index := inside.trans_le (Nat.min_le_left _ _)
  refine ⟨earlier, ?_⟩
  simpa only [FamilyRankPlan.FiniteAt, prefixAt, List.getElem?_take, earlier, ite_true] using cached

/-- The finished finite native cache and its physical operand reads induce
a bijection between its ranks and the checked relation. -/
theorem cached_enumerates {scope : ground.Scope} {tape : source.SourceTape} {M : Interp}
    {spell : Nat → Sym} {key : Nat → GTerm} {claim : family.FamilyClaim}
    {sizes : List family_cardinality.Cardinality}
    (circuit : FamilyCount.CircuitAt scope tape M spell key claim)
    (known : FamilyCount.CountsAt tape M spell key claim sizes)
    (computed : FamilyCount.ComputedAt claim sizes) {id : Usize} {width : U128}
    (finite : sizes[id.val]? = some (.Finite width)) :
    Enumerates (FamilyCertificate.pairs tape M spell key claim.table claim.entries.val id.val)
      width.val (RankAt key claim.table claim.entries.val (counts sizes) id.val) := by
  generalize atIndex : id.val = index
  induction index using Nat.strong_induction_on generalizing id width with
  | h index ih =>
    subst index
    have cached := counts_finite finite
    by_cases zero : width.val = 0
    · have empty : FamilyCertificate.pairs tape M spell key claim.table claim.entries.val id.val = ∅ := by
        apply Set.encard_eq_zero.mp
        simpa [FamilyCardinality.Summarizes, zero] using known id (.Finite width) finite
      rw [empty, zero]
      apply empty_rank
      intro rank point retained
      have bounded := rank_bound cached retained
      omega
    have positive : 0 < width.val := by omega
    obtain ⟨entry, previous, found, prefixAt, ran⟩ := computed id.val (.Finite width) finite
    have plan := FamilyRankPlan.positive_of_ok positive ran
    have operand {child : Usize} {size : U128} (earlier : FamilyRankPlan.FiniteAt previous child size) :
        child.val < id.val ∧ counts sizes child.val = some size.val ∧
          Enumerates (FamilyCertificate.pairs tape M spell key claim.table claim.entries.val child.val)
            size.val (RankAt key claim.table claim.entries.val (counts sizes) child.val) := by
      obtain ⟨below, stored⟩ := earlier_finite prefixAt earlier
      exact ⟨below, counts_finite stored, ih _ below stored rfl⟩
    rw [FamilyCertificate.pairs, found]
    cases node : entry.node <;> simp only [node, FamilyRankPlan.Plan] at plan
    all_goals simp only [node]
    case Pair left right =>
      rw [plan]
      apply (singleton_rank (key left.val, key right.val)).guard
      intro rank point
      rw [RankAt]
      simp [found, cached, plan, node]
    case Table address =>
      obtain ⟨snapshot, rows, kept, queried, cutAt, length⟩ := plan
      have selected : TableScan.selected snapshot (TableScan.unbound address) = some rows := by
        rw [TableScan.rows_eval] at queried
        exact Result.ok_injective queried
      have sorted := (circuit.tables snapshot kept).sorted _ _ selected
      have grounded := TableScan.all_ground_of_first_span sorted cutAt (Slice.len_val rows)
      simp only [kept, TableCertificate.unbound_pairs, TableCertificate.pairs, selected]
      rw [TableCertificate.relationRows_ground grounded, ← length]
      apply (table_rank circuit.injective sorted grounded).guard
      intro rank point
      rw [RankAt]
      simp [found, cached, node, selected, length]
    case Alias child =>
      obtain ⟨earlier, _, exactRanks⟩ := operand plan
      simp only [earlier, ite_true]
      apply exactRanks.guard
      intro rank point
      rw [RankAt]
      simp [found, cached, node, earlier]
    case Converse child =>
      obtain ⟨earlier, _, exactRanks⟩ := operand plan
      simp only [earlier, ite_true]
      apply exactRanks.converse.guard
      intro rank point
      rw [RankAt]
      simp [found, cached, node, earlier]
    case Meet left right =>
      obtain ⟨rfl, checked⟩ := plan
      obtain ⟨earlier, _, exactRanks⟩ := operand checked
      simp only [earlier, and_self, ite_true, Set.inter_self]
      apply exactRanks.guard
      intro rank point
      rw [RankAt]
      simp [found, cached, node, earlier]
    case Union left right =>
      rcases plan with ⟨rfl, checked⟩ | ⟨different, first, second, a, b, foundA, foundB, checkedA,
          checkedB, total, separated⟩
      · obtain ⟨earlier, _, exactRanks⟩ := operand checked
        simp only [earlier, and_self, ite_true, Set.union_self]
        apply exactRanks.guard
        intro rank point
        rw [RankAt]
        simp [found, cached, node, earlier]
      · obtain ⟨beforeA, aCount, exactA⟩ := operand checkedA
        obtain ⟨beforeB, _, exactB⟩ := operand checkedB
        have separate : Disjoint (FamilyCertificate.pairs tape M spell key claim.table claim.entries.val left.val)
            (FamilyCertificate.pairs tape M spell key claim.table claim.entries.val right.val) := by
          rcases separated with emptyA | emptyB | native
          · simp [exactA.empty emptyA]
          · simp [exactB.empty emptyB]
          · exact FamilyCardinality.separate circuit.injective (circuit.keys left first foundA)
              (circuit.keys right second foundB) native
        simp only [beforeA, beforeB, and_self, ite_true, total]
        apply (exactA.union exactB separate).guard
        intro rank point
        rw [RankAt]
        simp [found, cached, node, beforeA, beforeB, different, aCount, total]
    case Join left right middle =>
      cases middle
      · exact plan.elim
      rename_i middle
      obtain ⟨first, second, a, b, foundA, foundB, checkedA, checkedB, fixedA, fixedB, total⟩ := plan
      obtain ⟨beforeA, _, exactA⟩ := operand checkedA
      obtain ⟨beforeB, bCount, exactB⟩ := operand checkedB
      have nonzero : 0 < b.val := by
        by_contra no
        have empty : b.val = 0 := by omega
        rw [total, empty, Nat.mul_zero] at positive
        omega
      have joined := exactA.join exactB
        (fun point member => (circuit.keys left first foundA point member).2 fixedA)
        (fun point member => (circuit.keys right second foundB point member).1 fixedB) nonzero
      simp only [beforeA, beforeB, and_self, ite_true, total]
      apply joined.guard
      intro rank point
      rw [RankAt]
      simp [found, cached, node, beforeA, beforeB, bCount, nonzero, total]

end RwLogVerified.FamilyRankMeaning
