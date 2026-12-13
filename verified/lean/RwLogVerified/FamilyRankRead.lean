import RwLogVerified.FamilyCount
import RwLogVerified.FamilyRankMeaning

/-! Exact indexed readout through the two extracted coordinate traversals. -/
namespace RwLogVerified.FamilyRankRead

open Aeneas Aeneas.Std Result ControlFlow RwLog rwlog_certificate
open SourceCertificate (returnedBind)
open FamilyRankMeaning (RankAt counts)
open family_cardinality (Cardinality FamilyCount)
open family_rank (Axis Coordinate RankRead)

private def pick {α : Type} : Axis → α × α → α
  | .Left, pair => pair.1
  | .Right, pair => pair.2

private def exchanged : Axis → Axis
  | .Left => .Right
  | .Right => .Left

private theorem pick_exchanged {α : Type} (axis : Axis) (pair : α × α) :
    pick (exchanged axis) pair.swap = pick axis pair := by
  cases axis <;> rfl

private theorem pick_decode (axis : Axis) (key : Nat → GTerm) (pair : Usize × Usize) :
    pick axis (TableCertificate.decode key pair) = key (pick axis pair).val := by
  cases axis <;> rfl

private theorem read_count {sizes : Slice Cardinality} {id : Usize} {count : Nat}
    (found : counts sizes.val id.val = some count) :
    ∃ scalar : U128, scalar.val = count ∧
      sizes.val[id.val]? = some (.Finite scalar) ∧
      family_rank.finite_size sizes id = .ok (some scalar) := by
  simp only [counts] at found
  cases stored : sizes.val[id.val]? with
  | none => simp [stored] at found
  | some value =>
    cases value with
    | Infinite | Unknown => simp [stored] at found
    | Finite n =>
      exact ⟨n, by simpa [stored] using found, rfl,
        by simp [family_rank.finite_size, TableScan.read_slice, stored]⟩

private theorem leaf_coordinate {claim : family.FamilyClaim} {id : Usize} {rank : U128} {axis : Axis}
    {work : Usize} {pair : Usize × Usize}
    {tick : ControlFlow (Usize × U128 × Axis × Usize) (Coordinate × Usize)}
    (fits : rank.val ≤ Usize.max)
    (leaf : ∀ index : Usize, index.val = rank.val → family.ground_pair claim id index = .ok (some pair))
    (ran : (do
      let hi ← lift (UScalar.cast .U128 core.num.Usize.MAX)
      if rank > hi then ok (done (Coordinate.Unsupported, work))
      else
        let narrow ← lift (UScalar.cast .Usize rank)
        let observed ← family.ground_pair claim id narrow
        match observed with
        | none => ok (done (Coordinate.Unsupported, work))
        | some value =>
          let term ← axis.select value
          ok (done (Coordinate.Term term, work))) = .ok tick) :
    tick = .done (.Term (pick axis pair), work) := by
  obtain ⟨hi, widened, rest⟩ := returnedBind ran
  have maxWide : Usize.max ≤ U128.max := by
    rcases Usize.bounds_eq with bound | bound <;> simp [bound, U32.max_eq, U64.max_eq, U128.max_eq]
  have maxAt : core.num.Usize.MAX.val = Usize.max := by scalar_tac
  have wide : core.num.Usize.MAX.val ≤ UScalar.max .U128 := by
    rw [maxAt]
    simpa [U128.max, U128.numBits] using maxWide
  have expanded := UScalar.cast_inBounds_spec .U128 core.num.Usize.MAX wide
  rw [widened, WP.spec_ok, maxAt] at expanded
  have noOverflow : ¬ rank > hi := by scalar_tac
  rw [ite_eq_right noOverflow] at rest
  obtain ⟨index, narrowed, finish⟩ := returnedBind rest
  have conversion := UScalar.cast_inBounds_spec .Usize rank (by simpa [UScalar.max, UScalarTy.numBits, Usize.max, Usize.numBits] using fits)
  rw [narrowed, WP.spec_ok] at conversion
  have selected : axis.select pair = .ok (pick axis pair) := by cases axis <;> rfl
  obtain ⟨seen, observed, next⟩ := returnedBind finish
  obtain rfl := Result.ok_injective (observed.symm.trans (leaf index conversion))
  obtain ⟨term, decision, returned⟩ := returnedBind next
  obtain rfl := Result.ok_injective (decision.symm.trans selected)
  exact (Result.ok_injective returned).symm

private def Reading (claim : family.FamilyClaim) (sizes : Slice Cardinality) (key : Nat → GTerm)
    (id : Usize) (rank : U128) (axis : Axis) (target : GTerm) : Prop :=
  ∃ point, RankAt key claim.table claim.entries.val (counts sizes.val) id.val rank.val point ∧
    pick axis point = target

private def ReadResult (key : Nat → GTerm) (id work : Usize) (target : GTerm)
    (out : Coordinate × Usize) : Prop :=
  out.2.val ≤ work.val ∧ work.val ≤ out.2.val + id.val + 1 ∧
    match out.1 with
    | .Term handle => key handle.val = target
    | .Pending => work.val ≤ id.val
    | .Unsupported => False

private def Transition (claim : family.FamilyClaim) (sizes : Slice Cardinality) (key : Nat → GTerm)
    (id work : Usize) (target : GTerm) :
    ControlFlow (Usize × U128 × Axis × Usize) (Coordinate × Usize) → Prop
  | .done out => ReadResult key id work target out
  | .cont (child, rank, axis, remaining) => child.val < id.val ∧ remaining.val + 1 = work.val ∧
      Reading claim sizes key child rank axis target

private theorem coordinate_tick {claim : family.FamilyClaim} {sizes : Slice Cardinality}
    {key : Nat → GTerm} {id work : Usize} {rank : U128} {axis : Axis} {target : GTerm}
    {tick : ControlFlow (Usize × U128 × Axis × Usize) (Coordinate × Usize)}
    (position : Reading claim sizes key id rank axis target)
    (ran : family_rank.coordinate_loop.body claim sizes id rank axis work = .ok tick) :
    Transition claim sizes key id work target tick := by
  obtain ⟨point, ranked, same⟩ := position
  rw [RankAt] at ranked
  obtain ⟨entry, _, found, _, _, model⟩ := ranked
  unfold family_rank.coordinate_loop.body at ran
  split at ran
  · obtain ⟨remaining, charged, returned⟩ := returnedBind ran
    have cost := UScalar.sub_equiv work 1#usize
    rw [charged] at cost
    have paid : remaining.val + 1 = work.val := cost.2.1.symm
    have balance : remaining.val ≤ work.val := by omega
    have limited : work.val ≤ remaining.val + id.val + 1 := by omega
    simp only [TableScan.read_vec, bind_ok, found] at returned
    cases node : entry.node
    all_goals simp only [node] at returned model
    case Pair left right =>
      obtain ⟨zero, rfl⟩ := model
      have fits : rank.val ≤ Usize.max := by simp [zero]
      have leaf (index : Usize) (value : index.val = rank.val) :
          family.ground_pair claim id index = .ok (some (left, right)) := by
        have first : index = 0#usize := UScalar.eq_of_val_eq (value.trans zero)
        simp [family.ground_pair, TableScan.read_vec, found, node, first]
      rw [leaf_coordinate fits leaf returned]
      exact ⟨balance, limited, (pick_decode axis key _).symm.trans same⟩
    case Table demand =>
      obtain ⟨snapshot, rows, row, pair, held, actual, location, shape, rfl⟩ := model
      have inside := (List.getElem?_eq_some_iff.mp location).choose
      have fits : rank.val ≤ Usize.max := by
        have lengthAt : rows.val.length = rows.len.val := rfl
        rw [lengthAt] at inside
        scalar_tac
      have leaf (index : Usize) (value : index.val = rank.val) :
          family.ground_pair claim id index = .ok (some pair) := by
        have read : rows.val[index.val]? = some row := by simpa only [value] using location
        simp [family.ground_pair, TableScan.read_vec, found, node, held, TableScan.row_at actual read,
          shape, table.RowValue.ground]
      rw [leaf_coordinate fits leaf returned]
      exact ⟨balance, limited, (pick_decode axis key _).symm.trans same⟩
    case Alias child =>
      by_cases earlier : child.val < id.val
      · obtain rfl := (Result.ok_injective returned).symm
        exact ⟨earlier, paid, point, by simpa only [earlier, ite_true] using model, same⟩
      · simp [earlier] at model
    case Converse child =>
      by_cases earlier : child.val < id.val
      · have swapped : axis.swap = .ok (exchanged axis) := by cases axis <;> rfl
        simp only [swapped, bind_ok] at returned
        obtain rfl := (Result.ok_injective returned).symm
        exact ⟨earlier, paid, point.swap, by simpa only [earlier, ite_true] using model,
          (pick_exchanged axis point).trans same⟩
      · simp [earlier] at model
    case Meet left right =>
      by_cases earlier : left.val < id.val ∧ right.val < id.val
      · simp only [earlier] at model
        obtain ⟨sameId, seen⟩ := model
        rw [ite_eq_left sameId] at returned
        obtain rfl := (Result.ok_injective returned).symm
        exact ⟨earlier.1, paid, point, seen, same⟩
      · simp [earlier] at model
    case Union left right =>
      by_cases earlier : left.val < id.val ∧ right.val < id.val
      · simp only [earlier] at model
        by_cases sameId : left = right
        · simp only [sameId, ite_true] at model returned
          obtain rfl := (Result.ok_injective returned).symm
          exact ⟨earlier.2, paid, point, model, same⟩
        · simp only [sameId, ite_false] at model returned
          obtain ⟨width, cached, choice⟩ := model
          obtain ⟨leftSize, exactSize, _, loaded⟩ := read_count cached
          simp only [loaded, bind_ok] at returned
          rcases choice with ⟨below, seen⟩ | ⟨after, seen⟩
          · have before : rank < leftSize := by scalar_tac
            rw [ite_eq_left before] at returned
            obtain rfl := (Result.ok_injective returned).symm
            exact ⟨earlier.1, paid, point, seen, same⟩
          · have offset : ¬ rank < leftSize := by scalar_tac
            rw [ite_eq_right offset] at returned
            obtain ⟨tailRank, removed, next⟩ := returnedBind returned
            obtain rfl := (Result.ok_injective next).symm
            have subtraction := UScalar.sub_equiv rank leftSize
            rw [removed] at subtraction
            have difference : rank.val = tailRank.val + leftSize.val := subtraction.2.1
            have shifted : tailRank.val = rank.val - width := by omega
            exact ⟨earlier.2, paid, point, shifted.symm ▸ seen, same⟩
      · simp [earlier] at model
    case Join left right middle =>
      by_cases earlier : left.val < id.val ∧ right.val < id.val
      · simp only [earlier] at model
        obtain ⟨width, a, b, cached, positive, first, second, rfl⟩ := model
        obtain ⟨rightSize, exactSize, _, loaded⟩ := read_count cached
        have nonzero : rightSize ≠ 0#u128 := by scalar_tac
        have widthNonzero : rightSize.val ≠ 0 := by omega
        simp only [loaded, bind_ok, nonzero, ite_false] at returned
        cases axis with
        | Left =>
          obtain ⟨quotient, divided, next⟩ := returnedBind returned
          obtain rfl := (Result.ok_injective next).symm
          have exactQuotient := U128.div_spec rank (y := rightSize) widthNonzero
          rw [divided, WP.spec_ok] at exactQuotient
          have sameQuotient : quotient.val = rank.val / width := by
            simpa only [exactSize] using exactQuotient
          exact ⟨earlier.1, paid, a, by simpa only [sameQuotient] using first, same⟩
        | Right =>
          obtain ⟨remainder, divided, next⟩ := returnedBind returned
          obtain rfl := (Result.ok_injective next).symm
          have exactRemainder := U128.rem_spec rank (y := rightSize) widthNonzero
          rw [divided, WP.spec_ok] at exactRemainder
          have sameRemainder : remainder.val = rank.val % width := by
            simpa only [exactSize] using exactRemainder
          exact ⟨earlier.2, paid, b, by simpa only [sameRemainder] using second, same⟩
      · simp [earlier] at model
  · obtain rfl := (Result.ok_injective ran).symm
    exact ⟨Nat.le_refl _, by change work.val ≤ work.val + id.val + 1; omega, by scalar_tac⟩

private theorem coordinate_exact {claim : family.FamilyClaim} {sizes : Slice Cardinality}
    {key : Nat → GTerm} {id work remaining : Usize} {rank : U128} {axis : Axis}
    {target : GTerm} {out : Coordinate}
    (position : Reading claim sizes key id rank axis target)
    (ran : family_rank.coordinate claim sizes id rank axis work = .ok (out, remaining)) :
    ReadResult key id work target (out, remaining) := by
  generalize measure : work.val = credits
  induction credits using Nat.strong_induction_on generalizing id rank axis work with
  | h credits ih =>
    unfold family_rank.coordinate family_rank.coordinate_loop at ran
    rw [loop.eq_1] at ran
    obtain ⟨tick, executed, tail⟩ := returnedBind ran
    change family_rank.coordinate_loop.body claim sizes id rank axis work = .ok tick at executed
    have next := coordinate_tick position executed
    cases tick with
    | done result =>
      obtain rfl := Result.ok_injective tail
      exact next
    | cont request =>
      obtain ⟨child, index, direction, fuel⟩ := request
      obtain ⟨earlier, charge, located⟩ := next
      obtain ⟨spent, bound, correct⟩ := ih fuel.val (by omega) located tail rfl
      refine ⟨by omega, by omega, ?_⟩
      cases out with
      | Term handle => exact correct
      | Pending =>
        change fuel.val ≤ child.val at correct
        change work.val ≤ id.val
        omega
      | Unsupported => exact correct

private theorem ground_pair_total (claim : family.FamilyClaim) (id index : Usize) :
    family.ground_pair claim id index ⦃ _ => True ⦄ := by
  simp only [family.ground_pair, TableScan.read_vec, bind_ok]
  cases stored : claim.entries.val[id.val]? with
  | none => simp
  | some entry =>
    cases node : entry.node <;> simp only [node]
    all_goals try solve | simp [WP.spec_ok]
    case Pair =>
      split <;> simp [WP.spec_ok]
    case Table demand =>
      cases held : claim.table with
      | none => simp
      | some snapshot =>
        simp only [table.row_at, TableScan.rows_eval, bind_ok]
        cases choose : TableScan.selected snapshot (TableScan.unbound demand) with
        | none => simp
        | some rows =>
          simp only [TableScan.read_slice, bind_ok]
          cases storedRow : rows.val[index.val]? with
          | none => simp [WP.spec_ok]
          | some row =>
            cases shape : row.value <;> simp [table.RowValue.ground, shape, WP.spec_ok]

private theorem finite_size_total (sizes : Slice Cardinality) (id : Usize) :
    family_rank.finite_size sizes id ⦃ _ => True ⦄ := by
  simp only [family_rank.finite_size, TableScan.read_slice, bind_ok]
  cases sizes.val[id.val]? with
  | none => simp [WP.spec_ok]
  | some size => cases size <;> simp [WP.spec_ok]

private theorem coordinate_body_total (claim : family.FamilyClaim) (sizes : Slice Cardinality)
    (id : Usize) (rank : U128) (axis : Axis) (work : Usize) :
    family_rank.coordinate_loop.body claim sizes id rank axis work ⦃ _ => True ⦄ := by
  unfold family_rank.coordinate_loop.body
  split
  · step with Usize.sub_spec (x := work) (y := 1#usize) (by scalar_tac) as ⟨_, _⟩
    simp only [TableScan.read_vec, bind_ok]
    cases found : claim.entries.val[id.val]? with
    | none => simp [WP.spec_ok]
    | some entry =>
      cases node : entry.node <;> simp only [node]
      all_goals try solve | simp [WP.spec_ok]
      case Pair | Table =>
        simp only [lift, bind_ok]
        split
        · simp [WP.spec_ok]
        · step with ground_pair_total
          split
          · simp [WP.spec_ok]
          · rename_i pair
            cases pair
            cases axis <;> simp [family_rank.Axis.select, bind_ok, WP.spec_ok]
      case Converse => cases axis <;> simp [family_rank.Axis.swap, WP.spec_ok]
      case Meet => split <;> simp [WP.spec_ok]
      case Union left right =>
        split
        · simp [WP.spec_ok]
        · step with finite_size_total as ⟨width⟩
          cases width with
          | none => simp [WP.spec_ok]
          | some leftCount =>
            change (if rank < leftCount then _ else _) ⦃ _ => True ⦄
            split
            · simp [WP.spec_ok]
            · step with U128.sub_spec (x := rank) (y := leftCount) (by scalar_tac)
      case Join left right middle =>
        step with finite_size_total as ⟨width⟩
        cases width with
        | none => simp [WP.spec_ok]
        | some rightCount =>
          change (if rightCount = 0#u128 then _ else _) ⦃ _ => True ⦄
          split
          · simp [WP.spec_ok]
          · have nonzero : rightCount.val ≠ 0 := by scalar_tac
            cases axis with
            | Left =>
              step with U128.div_spec rank nonzero
            | Right =>
              step with U128.rem_spec rank nonzero
  · simp [WP.spec_ok]

private theorem returned_value {α : Type} {run : Result α} (safe : run ⦃ _ => True ⦄) :
    ∃ out, run = .ok out := by
  cases finished : run using Result.cases with
  | ret value => exact ⟨value, rfl⟩
  | vis effect resume => simp [finished] at safe
  | div => simp [finished] at safe

private theorem coordinate_runs {claim : family.FamilyClaim} {sizes : Slice Cardinality}
    {key : Nat → GTerm} {id work : Usize} {rank : U128} {axis : Axis} {target : GTerm}
    (position : Reading claim sizes key id rank axis target) :
    ∃ result, family_rank.coordinate claim sizes id rank axis work = .ok result := by
  generalize measure : work.val = credits
  induction credits using Nat.strong_induction_on generalizing id rank axis work with
  | h credits ih =>
    obtain ⟨tick, executed⟩ := returned_value (coordinate_body_total claim sizes id rank axis work)
    have next := coordinate_tick position executed
    unfold family_rank.coordinate family_rank.coordinate_loop
    rw [loop.eq_1]
    simp only [executed, bind_ok]
    cases tick with
    | done result => exact ⟨result, rfl⟩
    | cont request =>
      obtain ⟨child, index, direction, fuel⟩ := request
      obtain ⟨_, charge, located⟩ := next
      exact ih fuel.val (by omega) located rfl

def Ranked (cursor : FamilyCount) (key : Nat → GTerm) (rank : Nat) (point : GTerm × GTerm) : Prop :=
  RankAt key cursor.claim.table cursor.claim.entries.val (counts cursor.sizes.val) cursor.root.val rank point

/-- Returned handles give exactly the pair at the requested finite rank.
An unfinished read of a valid rank needs fewer than two credits per entry
in the indexed prefix to complete the two coordinate traversals. -/
theorem pair_at_exact {scope : ground.Scope} {tape : source.SourceTape} {M : Interp}
    {spell : Nat → Sym} {key : Nat → GTerm} {cursor : FamilyCount} {rank : U128} {work : Usize}
    {out : RankRead} (ready : FamilyCount.Ready scope tape M spell key cursor)
    (ran : cursor.pair_at rank work = .ok out) :
    match out with
    | .Pair pair => Ranked cursor key rank.val (TableCertificate.decode key pair)
    | .End => ∃ width : U128, cursor.sizes.val[cursor.root.val]? = some (.Finite width) ∧ width.val ≤ rank.val
    | .Pending => cursor.sizes.val[cursor.root.val]? = none ∨ work.val < 2 * (cursor.root.val + 1)
    | .Unsupported => cursor.sizes.val[cursor.root.val]? = some .Unknown ∨
        cursor.sizes.val[cursor.root.val]? = some .Infinite := by
  simp only [FamilyCount.pair_at, family_rank.pair_at, TableScan.read_slice, bind_ok,
    Runtime.Term.deref_list] at ran
  cases cached : cursor.sizes.val[cursor.root.val]? with
  | none =>
    simp only [cached] at ran
    obtain rfl := (Result.ok_injective ran).symm
    exact .inl rfl
  | some size =>
    simp only [cached] at ran
    cases size with
    | Unknown =>
      obtain rfl := (Result.ok_injective ran).symm
      exact .inl rfl
    | Infinite =>
      obtain rfl := (Result.ok_injective ran).symm
      exact .inr rfl
    | Finite width =>
      change (if rank ≥ width then ok RankRead.End else do
        let (left, available) ← family_rank.coordinate cursor.claim cursor.sizes.deref cursor.root rank .Left work
        match left with
        | .Term a =>
          let (right, _) ← family_rank.coordinate cursor.claim cursor.sizes.deref cursor.root rank .Right available
          match right with
          | .Term b => ok (.Pair (a, b))
          | .Pending => ok .Pending
          | .Unsupported => ok .Unsupported
        | .Pending => ok .Pending
        | .Unsupported => ok .Unsupported) = .ok out at ran
      by_cases beyond : rank ≥ width
      · rw [ite_eq_left beyond] at ran
        obtain rfl := (Result.ok_injective ran).symm
        exact ⟨width, rfl, beyond⟩
      · rw [ite_eq_right beyond] at ran
        have checked := FamilyRankMeaning.cached_enumerates ready.circuit ready.counts ready.computed cached
        obtain ⟨point, ranked⟩ := checked.total (rank := rank.val) (by scalar_tac)
        have leftAt : Reading cursor.claim cursor.sizes.deref key cursor.root rank .Left point.1 := by
          exact ⟨point, by simpa only [Runtime.Term.deref_list] using ranked, rfl⟩
        obtain ⟨⟨left, balance⟩, readLeft, finish⟩ := returnedBind ran
        obtain ⟨_, used, exactLeft⟩ := coordinate_exact leftAt readLeft
        cases left with
        | Unsupported => exact exactLeft.elim
        | Pending =>
          obtain rfl := (Result.ok_injective finish).symm
          change work.val ≤ cursor.root.val at exactLeft
          exact .inr (by omega)
        | Term a =>
          change work.val ≤ balance.val + cursor.root.val + 1 at used
          have rightAt : Reading cursor.claim cursor.sizes.deref key cursor.root rank .Right point.2 := by
            exact ⟨point, by simpa only [Runtime.Term.deref_list] using ranked, rfl⟩
          obtain ⟨⟨right, _⟩, readRight, doneAt⟩ := returnedBind finish
          obtain ⟨_, _, exactRight⟩ := coordinate_exact rightAt readRight
          cases right with
          | Unsupported => exact exactRight.elim
          | Pending =>
            obtain rfl := (Result.ok_injective doneAt).symm
            change balance.val ≤ cursor.root.val at exactRight
            exact .inr (by omega)
          | Term b =>
            obtain rfl := (Result.ok_injective doneAt).symm
            have same : TableCertificate.decode key (a, b) = point := Prod.ext exactLeft exactRight
            simpa only [Ranked, same] using ranked

/-- Every rank of a counted finite family reads a distinct source pair with
enough credits for both traversals. -/
theorem finite_pair_at {scope : ground.Scope} {tape : source.SourceTape} {M : Interp}
    {spell : Nat → Sym} {key : Nat → GTerm} {cursor : FamilyCount} {rank width : U128}
    {work : Usize} {out : RankRead} (ready : FamilyCount.Ready scope tape M spell key cursor)
    (finite : cursor.sizes.val[cursor.root.val]? = some (.Finite width))
    (inside : rank.val < width.val) (budget : 2 * (cursor.root.val + 1) ≤ work.val)
    (ran : cursor.pair_at rank work = .ok out) :
    ∃ pair, out = .Pair pair ∧ Ranked cursor key rank.val (TableCertificate.decode key pair) := by
  have result := pair_at_exact ready ran
  cases out with
  | Pair pair => exact ⟨pair, rfl, result⟩
  | End =>
    obtain ⟨other, cached, beyond⟩ := result
    have same := Cardinality.Finite.inj (Option.some.inj (finite.symm.trans cached))
    rw [← same] at beyond
    exact (Nat.not_le_of_lt inside beyond).elim
  | Pending =>
    rcases result with missing | tooLittle
    · rw [finite] at missing
      cases missing
    · omega
  | Unsupported => simp [finite] at result

/-- A valid finite rank produces a pair within the stated credit bound. -/
theorem finite_pair_runs {scope : ground.Scope} {tape : source.SourceTape} {M : Interp}
    {spell : Nat → Sym} {key : Nat → GTerm} {cursor : FamilyCount} {rank width : U128}
    {work : Usize} (ready : FamilyCount.Ready scope tape M spell key cursor)
    (finite : cursor.sizes.val[cursor.root.val]? = some (.Finite width))
    (inside : rank.val < width.val) (budget : 2 * (cursor.root.val + 1) ≤ work.val) :
    ∃ pair, cursor.pair_at rank work = .ok (.Pair pair) ∧
      Ranked cursor key rank.val (TableCertificate.decode key pair) := by
  have known := FamilyRankMeaning.cached_enumerates ready.circuit ready.counts ready.computed finite
  obtain ⟨point, ranked⟩ := known.total (rank := rank.val) inside
  have leftAt : Reading cursor.claim cursor.sizes.deref key cursor.root rank .Left point.1 :=
    ⟨point, by simpa only [Runtime.Term.deref_list] using ranked, rfl⟩
  have rightAt : Reading cursor.claim cursor.sizes.deref key cursor.root rank .Right point.2 :=
    ⟨point, by simpa only [Runtime.Term.deref_list] using ranked, rfl⟩
  obtain ⟨⟨left, balance⟩, readLeft⟩ := coordinate_runs (work := work) leftAt
  have inBounds : ¬ width.val ≤ rank.val := Nat.not_le_of_gt inside
  have returns : ∃ answer, cursor.pair_at rank work = .ok answer := by
    cases left with
    | Pending =>
      exact ⟨.Pending, by simp [FamilyCount.pair_at, family_rank.pair_at, TableScan.read_slice,
        Runtime.Term.deref_list, finite, inBounds, readLeft]⟩
    | Unsupported =>
      exact ⟨.Unsupported, by simp [FamilyCount.pair_at, family_rank.pair_at, TableScan.read_slice,
        Runtime.Term.deref_list, finite, inBounds, readLeft]⟩
    | Term a =>
      obtain ⟨⟨right, _⟩, readRight⟩ := coordinate_runs (work := balance) rightAt
      let answer : RankRead := match right with
        | .Term b => .Pair (a, b)
        | .Pending => .Pending
        | .Unsupported => .Unsupported
      refine ⟨answer, ?_⟩
      cases right <;>
        simp [FamilyCount.pair_at, family_rank.pair_at, TableScan.read_slice,
          Runtime.Term.deref_list, finite, inBounds, readLeft, readRight, answer]
  obtain ⟨out, finished⟩ := returns
  obtain ⟨pair, rfl, same⟩ := finite_pair_at ready finite inside budget finished
  exact ⟨pair, finished, same⟩

end RwLogVerified.FamilyRankRead
