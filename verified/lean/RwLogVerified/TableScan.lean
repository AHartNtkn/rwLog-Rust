import RwLogVerified.DirectTerm.Model
import RwLogVerified.SourceCertificate
import RwLogVerified.TableLookup

/-! Sorted table lookup and coverage checks used by the finite closure checker. -/
namespace RwLogVerified.TableScan

open Aeneas Aeneas.Std Result ControlFlow rwlog_certificate
open SourceCertificate (returnedBind)

abbrev Pair := Usize × Usize

def Before (a b : Pair) : Prop :=
  a.1.val < b.1.val ∨ (a.1 = b.1 ∧ a.2.val < b.2.val)

instance (a b : Pair) : Decidable (Before a b) := by unfold Before; infer_instance

theorem before_trans {a b c : Pair} (ab : Before a b) (bc : Before b c) : Before a c := by
  unfold Before at ab bc ⊢
  rcases ab with smaller | ⟨same, second⟩ <;> rcases bc with smaller' | ⟨same', second'⟩
  · exact .inl (smaller.trans smaller')
  · exact .inl (same' ▸ smaller)
  · exact .inl (same.symm ▸ smaller')
  · exact .inr ⟨same.trans same', second.trans second'⟩

theorem before_irrefl (key : Pair) : ¬ Before key key := by simp [Before]

def Sorted (rows : List table.Row) : Prop := rows.Pairwise (fun a b => Before a.pair b.pair)

def Has (rows : List table.Row) (pair : Pair) : Prop := ∃ row ∈ rows, row.pair = pair

theorem ordered {rows : List table.Row} (sorted : Sorted rows) {first second : Nat} {a b : table.Row}
    (earlier : first < second) (left : rows[first]? = some a) (right : rows[second]? = some b) :
    Before a.pair b.pair := by
  obtain ⟨aBound, aAt⟩ := List.getElem?_eq_some_iff.mp left
  obtain ⟨bBound, bAt⟩ := List.getElem?_eq_some_iff.mp right
  rw [← aAt, ← bAt]
  exact List.pairwise_iff_getElem.mp sorted first second aBound bBound earlier

theorem less_eval (a b : Pair) : table.less a b = .ok (decide (Before a b)) := by
  obtain ⟨x, y⟩ := a
  obtain ⟨u, v⟩ := b
  unfold table.less Before
  dsimp only
  by_cases smaller : x < u
  · have atVal : x.val < u.val := by scalar_tac
    simp [atVal]
  · have notLess : ¬ x.val < u.val := by scalar_tac
    by_cases same : x = u
    · subst u
      simp
    · simp [notLess, same]

theorem equal_eval (a b : Pair) : table.equal a b = .ok (decide (a = b)) := by
  obtain ⟨x, y⟩ := a
  obtain ⟨u, v⟩ := b
  by_cases same : x = u <;> simp [table.equal, same]

theorem read_slice {α : Type} (values : Slice α) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) values i = .ok values.val[i.val]? := rfl

theorem read_vec {α : Type} (values : alloc.vec.Vec α) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) values.deref i = .ok values.val[i.val]? := by
  rw [read_slice, Runtime.Term.deref_list]

theorem row_read {α : Type} {values : Slice α} {i : Usize} {row : α}
    (returned : Slice.index_usize values i = .ok row) : values.val[i.val]? = some row := by
  unfold Slice.index_usize at returned
  split at returned
  · simp_all
  · simp_all

private def LeftOf (rows : List table.Row) (pair : Pair) (index : Nat) : Prop :=
  ∀ {i row}, i < index → rows[i]? = some row → Before row.pair pair

private def RightOf (rows : List table.Row) (pair : Pair) (index : Nat) : Prop :=
  ∀ {i row}, index ≤ i → rows[i]? = some row → ¬ Before row.pair pair

private theorem lower_bound_loop_spec (rows : Slice table.Row) (pair : Pair) (sorted : Sorted rows.val)
    {first stop : Usize} (orderedRange : first.val ≤ stop.val) (inside : stop.val ≤ rows.val.length)
    (before : LeftOf rows.val pair first.val) (after : RightOf rows.val pair stop.val) :
    table.lower_bound_loop rows pair first stop ⦃ result =>
      result.val ≤ rows.val.length ∧ LeftOf rows.val pair result.val ∧ RightOf rows.val pair result.val ⦄ := by
  unfold table.lower_bound_loop
  apply loop.spec_decr_nat (fun (p : Usize × Usize) => p.2.val - p.1.val)
    (fun p => p.1.val ≤ p.2.val ∧ p.2.val ≤ rows.val.length ∧
      LeftOf rows.val pair p.1.val ∧ RightOf rows.val pair p.2.val)
  · rintro ⟨lo, hi⟩ ⟨order, bounded, before, after⟩
    unfold table.lower_bound_loop.body
    dsimp only at order bounded before after ⊢
    split
    · rename_i openRange
      have loLtHi : lo.val < hi.val := by scalar_tac
      step with Usize.sub_spec (x := hi) (y := lo) order as ⟨width, widthAt⟩
      step with Usize.div_spec width (y := 2#usize) (by decide) as ⟨half, halfAt⟩
      have halfVal : half.val = (hi.val - lo.val) / 2 := by simpa [widthAt] using halfAt
      have limited : lo.val + half.val < hi.val := by omega
      step with Usize.add_spec (x := lo) (y := half) (by scalar_tac) as ⟨mid, midAt⟩
      have midIn : mid.val < rows.val.length := by omega
      step with Slice.index_usize_spec rows mid midIn as ⟨row, atMid⟩
      have read : rows.val[mid.val]? = some row := by simp [atMid]
      rw [less_eval, bind_ok]
      by_cases goesLeft : Before row.pair pair
      · simp only [goesLeft, decide_true, ite_true]
        step with Usize.add_spec (x := mid) (y := 1#usize) (by scalar_tac) as ⟨next, nextAt⟩
        refine ⟨by omega, bounded, ?_, after, by omega⟩
        intro i value earlier stored
        by_cases equal : i = mid.val
        · subst i
          rw [read] at stored
          cases Option.some.inj stored
          exact goesLeft
        · exact before_trans (ordered sorted (by omega) stored read) goesLeft
      · simp only [goesLeft, decide_false, Bool.false_eq_true, ite_false]
        have suffix : RightOf rows.val pair mid.val := by
          intro i value later stored smaller
          by_cases equal : i = mid.val
          · subst i
            rw [read] at stored
            cases Option.some.inj stored
            exact goesLeft smaller
          · exact goesLeft (before_trans (ordered sorted (by omega) read stored) smaller)
        refine (WP.spec_ok _).mpr ?_
        dsimp only
        exact ⟨by omega, by omega, before, suffix, by omega⟩
    · rename_i closed
      have equal : lo.val = hi.val := by scalar_tac
      exact (WP.spec_ok _).mpr ⟨by omega, before, equal.symm ▸ after⟩
  · exact ⟨orderedRange, inside, before, after⟩

theorem lower_bound_spec (rows : Slice table.Row) (pair : Pair) (sorted : Sorted rows.val) :
    table.lower_bound rows pair ⦃ result =>
      result.val ≤ rows.val.length ∧ LeftOf rows.val pair result.val ∧ RightOf rows.val pair result.val ⦄ := by
  exact lower_bound_loop_spec rows pair sorted (Nat.zero_le _) le_rfl
    (fun earlier => (Nat.not_lt_zero _ earlier).elim)
    (fun later read => by
      have inside := (List.getElem?_eq_some_iff.mp read).choose
      change rows.val.length ≤ _ at later
      omega)

theorem contains_spec (rows : Slice table.Row) (pair : Pair) (sorted : Sorted rows.val) :
    table.contains rows pair ⦃ result => result = true ↔ Has rows.val pair ⦄ := by
  unfold table.contains
  step with lower_bound_spec rows pair sorted as ⟨index, fits, earlier, later⟩
  rw [read_slice, bind_ok]
  have sameIndex {found : Nat} {row : table.Row} (read : rows.val[found]? = some row)
      (key : row.pair = pair) : found = index.val := by
    by_contra different
    rcases lt_or_gt_of_ne different with before | after
    · exact before_irrefl pair (key ▸ earlier before read)
    · have bound := (List.getElem?_eq_some_iff.mp read).choose
      have inside : index.val < rows.val.length := by omega
      have atIndex : rows.val[index.val]? = some rows.val[index.val] := List.getElem?_eq_getElem inside
      exact later le_rfl atIndex (key ▸ ordered sorted after atIndex read)
  cases read : rows.val[index.val]? with
  | none =>
    refine (WP.spec_ok _).mpr ⟨by simp, ?_⟩
    rintro ⟨row, inRows, key⟩
    obtain ⟨found, stored⟩ := List.mem_iff_getElem?.mp inRows
    rw [sameIndex stored key, read] at stored
    cases stored
  | some row =>
    change table.equal row.pair pair ⦃ result => result = true ↔ Has rows.val pair ⦄
    rw [equal_eval]
    refine (WP.spec_ok _).mpr ⟨?_, ?_⟩
    · intro member
      exact ⟨row, List.mem_of_getElem? read, of_decide_eq_true member⟩
    · rintro ⟨other, inRows, key⟩
      obtain ⟨found, stored⟩ := List.mem_iff_getElem?.mp inRows
      rw [sameIndex stored key, read] at stored
      exact decide_eq_true (Option.some.inj stored ▸ key)

theorem contains_at {rows : Slice table.Row} {pair : Pair} {answer : Bool}
    (sorted : Sorted rows.val) (returned : table.contains rows pair = .ok answer) :
    answer = true ↔ Has rows.val pair := by
  have decided := contains_spec rows pair sorted
  rw [returned, WP.spec_ok] at decided
  exact decided

private def ScanTick (length : Nat) (good : Usize → Prop) (index : Usize) :
    ControlFlow Usize Bool → Prop
  | .done answer => answer = true → length ≤ index.val
  | .cont next => index.val < length ∧ next.val = index.val + 1 ∧ good index

private theorem scan_accepts {length : Nat} {good : Usize → Prop}
    {body : Usize → Result (ControlFlow Usize Bool)} {start : Usize}
    (step : ∀ index result, body index = .ok result → ScanTick length good index result)
    (accepted : loop body start = .ok true) :
    ∀ cursor : Usize, start.val ≤ cursor.val → cursor.val < length → good cursor := by
  generalize count : length - start.val = remaining
  induction remaining using Nat.strong_induction_on generalizing start with
  | h remaining ih =>
    unfold loop at accepted
    obtain ⟨result, ran, tail⟩ := returnedBind accepted
    have tested := step start result ran
    cases result with
    | done answer =>
      obtain rfl := Result.ok_injective tail
      have ended := tested rfl
      exact fun _ lower upper => (by omega : False).elim
    | cont next =>
      obtain ⟨inside, shifted, valid⟩ := tested
      intro cursor beginning finish
      by_cases same : cursor = start
      · exact same.symm ▸ valid
      · have distinct : cursor.val ≠ start.val := fun e => same (UScalar.eq_of_val_eq e)
        exact ih (length - next.val) (by omega) tail rfl cursor (by omega) finish

private theorem cont_one {good : Usize → Prop} {length : Nat} {i next : Usize}
    {result : ControlFlow Usize Bool} (inside : i.val < length) (valid : good i)
    (added : (i + 1#usize : Result Usize) = .ok next)
    (finished : (ok (cont next) : Result (ControlFlow Usize Bool)) = .ok result) :
    ScanTick length good i result := by
  obtain rfl := (Result.ok_injective finished).symm
  have exactNext := UScalar.add_equiv i 1#usize
  rw [added] at exactNext
  exact ⟨inside, exactNext.2.1, valid⟩

private theorem copy_scan {output input : Slice table.Row} {converse : Bool}
    (sorted : Sorted output.val) (accepted : table.copy_covers output input converse = .ok true) :
    ∀ row ∈ input.val, Has output.val (if converse then (row.pair.2, row.pair.1) else row.pair) := by
  unfold table.copy_covers table.copy_covers_loop at accepted
  let good := fun i : Usize => ∀ row, input.val[i.val]? = some row →
    Has output.val (if converse then (row.pair.2, row.pair.1) else row.pair)
  have scan := scan_accepts (length := input.val.length) (good := good) (start := 0#usize)
    (body := table.copy_covers_loop.body output input converse) ?_ accepted
  · intro row member
    obtain ⟨position, read⟩ := List.mem_iff_getElem?.mp member
    have inside := (List.getElem?_eq_some_iff.mp read).choose
    let cursor := Usize.ofNatCore position (by exact inside.trans input.len.hmax)
    exact scan cursor (Nat.zero_le _) inside row read
  · intro i result ran
    unfold table.copy_covers_loop.body at ran
    dsimp only at ran
    split at ran
    · rename_i before
      have inside : i.val < input.val.length := by scalar_tac
      obtain ⟨row, observed, next⟩ := returnedBind ran
      have read := row_read observed
      obtain ⟨orderedPair, selected, checkedPair⟩ := returnedBind next
      have oriented : orderedPair = (if converse then (row.pair.2, row.pair.1) else row.pair) := by
        rcases row with ⟨⟨left, right⟩, fact⟩
        cases converse <;> simpa using (Result.ok_injective (by simpa using selected)).symm
      obtain ⟨test, check, finish⟩ := returnedBind checkedPair
      cases test with
      | false =>
        have done : result = .done false := (Result.ok_injective finish).symm
        simp [done, ScanTick]
      | true =>
        simp only [ite_true] at finish
        obtain ⟨cursor, added, continued⟩ := returnedBind finish
        apply cont_one (good := good) inside ?_ added continued
        intro found foundAt
        have same := Option.some.inj (read.symm.trans foundAt)
        subst found
        exact oriented ▸ (contains_at sorted check).mp rfl
    · rename_i noWork
      obtain rfl := (Result.ok_injective ran).symm
      exact fun _ => by scalar_tac

theorem copy_accepted {output input : Slice table.Row} {converse : Bool} {pair : Pair}
    (sorted : Sorted output.val) (accepted : table.copy_covers output input converse = .ok true)
    (member : Has input.val pair) : Has output.val (if converse then (pair.2, pair.1) else pair) := by
  obtain ⟨row, seen, rfl⟩ := member
  exact copy_scan sorted accepted row seen

theorem meet_accepted {output first second : Slice table.Row} {pair : Pair}
    (outSorted : Sorted output.val) (rightSorted : Sorted second.val)
    (accepted : table.meet_covers output first second = .ok true)
    (left : Has first.val pair) (right : Has second.val pair) : Has output.val pair := by
  unfold table.meet_covers table.meet_covers_loop at accepted
  let good := fun i : Usize => ∀ row, first.val[i.val]? = some row →
    Has second.val row.pair → Has output.val row.pair
  have scan := scan_accepts (length := first.val.length) (good := good) (start := 0#usize)
    (body := table.meet_covers_loop.body output first second) ?_ accepted
  · obtain ⟨row, member, rfl⟩ := left
    obtain ⟨position, read⟩ := List.mem_iff_getElem?.mp member
    have inside := (List.getElem?_eq_some_iff.mp read).choose
    let cursor := Usize.ofNatCore position (by exact inside.trans first.len.hmax)
    exact scan cursor (Nat.zero_le _) inside row read right
  · intro i result ran
    unfold table.meet_covers_loop.body at ran
    dsimp only at ran
    split at ran
    · rename_i before
      have inside : i.val < first.val.length := by scalar_tac
      obtain ⟨row, observed, next⟩ := returnedBind ran
      obtain ⟨tested, matchAt, finish⟩ := returnedBind next
      have seen := contains_at rightSorted matchAt
      have read := row_read observed
      cases tested with
      | false =>
        simp only [Bool.false_eq_true, ite_false] at finish
        obtain ⟨cursor, added, continued⟩ := returnedBind finish
        apply cont_one (good := good) inside ?_ added continued
        intro found stored member
        have same := Option.some.inj (read.symm.trans stored)
        subst found
        exact (Bool.false_ne_true (seen.mpr member)).elim
      | true =>
        simp only [ite_true] at finish
        obtain ⟨covered, checked, closed⟩ := returnedBind finish
        cases covered with
        | false =>
          have done : result = .done false := (Result.ok_injective closed).symm
          simp [done, ScanTick]
        | true =>
          simp only [ite_true] at closed
          obtain ⟨cursor, added, continued⟩ := returnedBind closed
          apply cont_one (good := good) inside ?_ added continued
          intro found stored _
          have same := Option.some.inj (read.symm.trans stored)
          subst found
          exact (contains_at outSorted checked).mp rfl
    · rename_i noWork
      obtain rfl := (Result.ok_injective ran).symm
      exact fun _ => by scalar_tac

private theorem join_bucket_suffix {output input : Slice table.Row} {origin middle start : Usize}
    (outSorted : Sorted output.val) (inSorted : Sorted input.val)
    (fromKey : ∀ {i row}, start.val ≤ i → input.val[i]? = some row → middle.val ≤ row.pair.1.val)
    (accepted : table.join_bucket_loop output input origin middle start = .ok true) :
    ∀ (i : Nat) (row : table.Row), start.val ≤ i → input.val[i]? = some row → row.pair.1 = middle →
      Has output.val (origin, row.pair.2) := by
  generalize count : input.val.length - start.val = remaining
  induction remaining using Nat.strong_induction_on generalizing start with
  | h remaining ih =>
    unfold table.join_bucket_loop at accepted
    rw [loop.eq_1] at accepted
    obtain ⟨result, ran, tail⟩ := returnedBind accepted
    unfold table.join_bucket_loop.body at ran
    dsimp only at ran
    by_cases inRange : start < input.len
    · simp only [inRange, ite_true] at ran
      obtain ⟨head, observed, next⟩ := returnedBind ran
      have atHead := row_read observed
      have inRows : start.val < input.val.length := by scalar_tac
      by_cases atKey : head.pair.1 = middle
      · rcases head with ⟨⟨headKey, headRight⟩, proof⟩
        change headKey = middle at atKey
        subst headKey
        simp at next
        obtain ⟨present, checked, continued⟩ := returnedBind next
        cases present with
        | false =>
          have stopped : result = .done false := (Result.ok_injective continued).symm
          simp [stopped] at tail
        | true =>
          simp only [ite_true] at continued
          obtain ⟨cursor, moved, rest⟩ := returnedBind continued
          obtain rfl := (Result.ok_injective rest).symm
          have clock := UScalar.add_equiv start 1#usize
          rw [moved] at clock
          have increased : cursor.val = start.val + 1 := clock.2.1
          intro position target begins here key
          by_cases same : position = start.val
          · subst position
            have equal := Option.some.inj (here.symm.trans atHead)
            subst target
            exact (contains_at outSorted checked).mp rfl
          · exact ih (input.val.length - cursor.val) (by omega)
              (fun h read => fromKey (by omega) read) tail rfl position target (by omega) here key
      · intro position target begins here key
        have greater : middle.val < head.pair.1.val := by
          have weak := fromKey le_rfl atHead
          have unequal : head.pair.1.val ≠ middle.val := fun e => atKey (UScalar.eq_of_val_eq e)
          omega
        by_cases same : position = start.val
        · subst position
          have equal := Option.some.inj (here.symm.trans atHead)
          exact (atKey (equal ▸ key)).elim
        · have step := ordered inSorted (by omega : start.val < position) atHead here
          unfold Before at step
          rcases step with small | ⟨same, _⟩
          · rw [key] at small
            exact (Nat.lt_asymm greater small).elim
          · exact (atKey (same.trans key)).elim
    · intro position target begins here _
      have ended : input.val.length ≤ start.val := by scalar_tac
      have hereIn := (List.getElem?_eq_some_iff.mp here).choose
      exact (by omega : False).elim

private theorem join_bucket_accepted {output input : Slice table.Row} {origin middle : Usize}
    (outSorted : Sorted output.val) (inSorted : Sorted input.val)
    (accepted : table.join_bucket output input origin middle = .ok true)
    {row : table.Row} (member : row ∈ input.val) (key : row.pair.1 = middle) :
    Has output.val (origin, row.pair.2) := by
  unfold table.join_bucket at accepted
  obtain ⟨first, located, verified⟩ := returnedBind accepted
  have cut := lower_bound_spec input (middle, 0#usize) inSorted
  rw [located, WP.spec_ok] at cut
  obtain ⟨_, before, after⟩ := cut
  obtain ⟨i, read⟩ := List.mem_iff_getElem?.mp member
  have inside : first.val ≤ i := by
    by_contra h
    have smaller := before (by omega) read
    simp [Before, key] at smaller
  apply join_bucket_suffix outSorted inSorted ?_ verified i row inside read key
  intro j candidate start found
  have notBefore := after start found
  by_contra h
  apply notBefore
  change candidate.pair.1.val < middle.val ∨ _
  exact .inl (by omega)

theorem join_accepted {output first second : Slice table.Row} {one two : Pair}
    (outSorted : Sorted output.val) (rightSorted : Sorted second.val)
    (accepted : table.join_covers output first second = .ok true)
    (left : Has first.val one) (right : Has second.val two) (matched : one.2 = two.1) :
    Has output.val (one.1, two.2) := by
  unfold table.join_covers table.join_covers_loop at accepted
  let good := fun i : Usize => ∀ row, first.val[i.val]? = some row →
    table.join_bucket output second row.pair.1 row.pair.2 = .ok true
  have scan := scan_accepts (length := first.val.length) (good := good) (start := 0#usize)
    (body := table.join_covers_loop.body output first second) ?_ accepted
  · obtain ⟨row, member, rfl⟩ := left
    obtain ⟨other, there, rfl⟩ := right
    obtain ⟨position, read⟩ := List.mem_iff_getElem?.mp member
    have inside := (List.getElem?_eq_some_iff.mp read).choose
    let cursor := Usize.ofNatCore position (inside.trans first.len.hmax)
    exact join_bucket_accepted outSorted rightSorted
      (scan cursor (Nat.zero_le _) inside row read) there matched.symm
  · intro i result ran
    unfold table.join_covers_loop.body at ran
    dsimp only at ran
    split at ran
    · rename_i before
      have inside : i.val < first.val.length := by scalar_tac
      obtain ⟨row, observed, next⟩ := returnedBind ran
      have read := row_read observed
      obtain ⟨test, checked, finish⟩ := returnedBind next
      cases test with
      | false =>
        have done : result = .done false := (Result.ok_injective finish).symm
        simp [done, ScanTick]
      | true =>
        simp only [ite_true] at finish
        obtain ⟨cursor, added, continued⟩ := returnedBind finish
        apply cont_one (good := good) inside ?_ added continued
        intro found stored
        have same := Option.some.inj (read.symm.trans stored)
        subst found
        exact checked
    · obtain rfl := (Result.ok_injective ran).symm
      exact fun _ => by scalar_tac

abbrev selected := TableLookup.selected

theorem rows_eval (snapshot : table.TableClaim) (demand : Usize) :
    table.rows snapshot demand = .ok (selected snapshot demand) :=
  TableLookup.rows_eval snapshot demand

theorem row_at {snapshot : table.TableClaim} {demand index : Usize}
    {rows : Slice table.Row} {row : table.Row}
    (found : selected snapshot demand = some rows) (read : rows.val[index.val]? = some row) :
    table.row_at snapshot demand index = .ok (some row.pair) := by
  simp [table.row_at, rows_eval, found, read_slice, read]

def RowProof (facts : List table.Fact) (demand : Usize) (row : table.Row) : Prop :=
  ∃ fact, facts[row.fact.val]? = some fact ∧ fact.demand = demand ∧ fact.pair = row.pair

private def ValidSuffix (rows : List table.Row) (demand : Usize) (facts : List table.Fact)
    (last : Option Pair) : Prop := Sorted rows ∧ ∀ row ∈ rows,
      RowProof facts demand row ∧ ∀ {previous}, last = some previous → Before previous row.pair

private theorem rows_valid_suffix {rows : Slice table.Row} {demand : Usize} {facts : Slice table.Fact}
    {index : Usize} {last : Option Pair}
    (accepted : table.rows_valid_loop rows demand facts index last = .ok true) :
    ValidSuffix (rows.val.drop index.val) demand facts.val last := by
  generalize count : rows.val.length - index.val = remaining
  induction remaining using Nat.strong_induction_on generalizing index last with
  | h remaining ih =>
    unfold table.rows_valid_loop at accepted
    rw [loop.eq_1] at accepted
    obtain ⟨result, ran, tail⟩ := returnedBind accepted
    unfold table.rows_valid_loop.body at ran
    dsimp only at ran
    by_cases active : index < rows.len
    · simp only [active, ite_true] at ran
      have inside : index.val < rows.val.length := by scalar_tac
      obtain ⟨row, observed, next⟩ := returnedBind ran
      have atRow := row_read observed
      rw [read_slice, bind_ok] at next
      cases observedFact : facts.val[row.fact.val]? with
      | none =>
        rw [observedFact] at next
        have finished : result = .done false := (Result.ok_injective next).symm
        simp [finished] at tail
      | some fact =>
        simp only [observedFact] at next
        by_cases sameDemand : fact.demand = demand
        · simp [sameDemand] at next
          rw [equal_eval, bind_ok] at next
          by_cases same : row.pair = fact.pair
          · simp only [same, decide_true, ite_true] at next
            have combine (earlier : ∀ {previous}, last = some previous → Before previous row.pair)
                (continued : (do
                  let cursor ← index + 1#usize
                  ok (cont (cursor, some fact.pair))) = .ok result) :
                ValidSuffix (rows.val.drop index.val) demand facts.val last := by
              obtain ⟨cursor, moved, finished⟩ := returnedBind continued
              obtain rfl := (Result.ok_injective finished).symm
              have increment := UScalar.add_equiv index 1#usize
              rw [moved] at increment
              have plusOne : cursor.val = index.val + 1 := increment.2.1
              obtain ⟨laterSorted, laterProofs⟩ := ih (rows.val.length - cursor.val) (by omega) tail rfl
              have exactRow := (List.getElem?_eq_some_iff.mp atRow).2
              rw [List.drop_eq_getElem_cons inside, exactRow, ← plusOne, ValidSuffix, Sorted, List.pairwise_cons]
              refine ⟨⟨fun value mem => (laterProofs value mem).2 (congrArg some same.symm), laterSorted⟩, ?_⟩
              intro value member
              rcases List.mem_cons.mp member with rfl | suffix
              · exact ⟨⟨fact, observedFact, sameDemand, same.symm⟩, earlier⟩
              · obtain ⟨proven, afterHead⟩ := laterProofs value suffix
                exact ⟨proven, fun fixed => before_trans (earlier fixed) (afterHead (congrArg some same.symm))⟩
            cases last with
            | none =>
              exact combine (by simp) next
            | some previous =>
              simp only at next
              rw [less_eval, bind_ok] at next
              by_cases ordered : Before previous fact.pair
              · simp only [ordered, decide_true, ite_true] at next
                exact combine (by intro value found; cases Option.some.inj found; rwa [same]) next
              · simp only [ordered, decide_false, Bool.false_eq_true, ite_false] at next
                have finished : result = .done false := (Result.ok_injective next).symm
                simp [finished] at tail
          · simp only [same, decide_false, Bool.false_eq_true, ite_false] at next
            have finished : result = .done false := (Result.ok_injective next).symm
            simp [finished] at tail
        · simp [sameDemand] at next
          have finished : result = .done false := next.symm
          simp [finished] at tail
    · have ended : rows.val.length ≤ index.val := by scalar_tac
      have noRows : rows.val.drop index.val = [] := List.drop_eq_nil_of_le ended
      simp [ValidSuffix, Sorted, noRows]

theorem valid_rows {rows : Slice table.Row} {demand : Usize} {facts : Slice table.Fact}
    (accepted : table.rows_valid rows demand facts = .ok true) :
    Sorted rows.val ∧ ∀ row ∈ rows.val, RowProof facts.val demand row := by
  have accepted := rows_valid_suffix (index := 0#usize) (last := none) accepted
  simpa [ValidSuffix] using accepted

private theorem accepted_facts {scope : ground.Scope} {facts : Slice table.Fact}
    (accepted : table.facts_valid scope facts = .ok true) :
    ∀ i : Usize, ∀ fact, facts.val[i.val]? = some fact → table.derived scope facts i fact = .ok true := by
  rcases scope with ⟨input, sorts⟩
  unfold table.facts_valid table.facts_valid_loop at accepted
  let good := fun i : Usize => ∀ fact, facts.val[i.val]? = some fact → table.derived ⟨input, sorts⟩ facts i fact = .ok true
  have scan := scan_accepts (length := facts.val.length) (good := good) (start := 0#usize)
    (body := table.facts_valid_loop.body input sorts facts) ?_ accepted
  · intro i fact recorded
    exact scan i (Nat.zero_le _) (List.getElem?_eq_some_iff.mp recorded).choose fact recorded
  · intro i result ran
    unfold table.facts_valid_loop.body at ran
    dsimp only at ran
    split at ran
    · rename_i before
      have inside : i.val < facts.val.length := by scalar_tac
      obtain ⟨fact, observed, next⟩ := returnedBind ran
      obtain ⟨verified, checked, finish⟩ := returnedBind next
      cases verified with
      | false =>
        have ended : result = .done false := (Result.ok_injective finish).symm
        simp [ended, ScanTick]
      | true =>
        simp only [ite_true] at finish
        obtain ⟨cursor, moved, continued⟩ := returnedBind finish
        apply cont_one (good := good) inside ?_ moved continued
        intro found stored
        have same := Option.some.inj ((row_read observed).symm.trans stored)
        subst found
        exact checked
    · obtain rfl := (Result.ok_injective ran).symm
      exact fun _ => by scalar_tac

private theorem ordered_demands {entries : List table.DemandRows}
    (adjacent : ∀ (i : Nat) (inside : i < entries.length) (later : 0 < i),
      entries[i - 1].demand.val < entries[i].demand.val) :
    entries.Pairwise (fun a b => a.demand.val < b.demand.val) := by
  apply List.pairwise_iff_getElem.mpr
  intro first second left right earlier
  induction second using Nat.strong_induction_on with
  | h second ih =>
    have previous : second - 1 < entries.length := by omega
    have rises := adjacent second right (by omega)
    by_cases consecutive : first = second - 1
    · subst first
      exact rises
    · exact (ih (second - 1) (by omega) previous (by omega)).trans rises

private theorem checked_rows {snapshot : table.TableClaim}
    (accepted : table.all_rows_valid snapshot = .ok true) :
    snapshot.demands.val.Pairwise (fun a b => a.demand.val < b.demand.val) ∧
    (∀ demand rows, selected snapshot demand = some rows →
      table.rows_valid rows demand snapshot.facts.deref = .ok true) := by
  unfold table.all_rows_valid table.all_rows_valid_loop at accepted
  let good := fun i : Usize => ∀ entry : table.DemandRows, snapshot.demands.val[i.val]? = some entry →
    table.rows_valid entry.rows.deref entry.demand snapshot.facts.deref = .ok true ∧
    ∀ earlier : table.DemandRows, 0 < i.val → snapshot.demands.val[i.val - 1]? = some earlier →
      earlier.demand.val < entry.demand.val
  have scan := scan_accepts (length := snapshot.demands.val.length) (good := good) (start := 0#usize)
    (body := table.all_rows_valid_loop.body snapshot) ?_ accepted
  · constructor
    · apply ordered_demands
      intro i inside later
      let cursor := Usize.ofNatCore i (inside.trans snapshot.demands.len.hmax)
      have previous : i - 1 < snapshot.demands.val.length := by omega
      exact (scan cursor (Nat.zero_le _) inside _ (List.getElem?_eq_getElem inside)).2
        _ later (List.getElem?_eq_getElem previous)
    · intro demand rows found
      obtain ⟨i, entry, stored, key, body⟩ := TableLookup.selected_entry found
      simpa only [key, body] using (scan i (Nat.zero_le _)
        (List.getElem?_eq_some_iff.mp stored).choose entry stored).1
  · intro i result ran
    unfold table.all_rows_valid_loop.body at ran
    dsimp only at ran
    split at ran
    · rename_i before
      have inside : i.val < snapshot.demands.val.length := by scalar_tac
      obtain ⟨entry, read, remaining⟩ := returnedBind ran
      rw [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize] at read
      have stored : snapshot.demands.val[i.val]? = some entry := row_read read
      obtain ⟨verified, checked, finish⟩ := returnedBind remaining
      cases verified with
      | false =>
        have ended : result = .done false := (Result.ok_injective finish).symm
        simp [ended, ScanTick]
      | true =>
        simp only [ite_true] at finish
        have valid (inOrder : ∀ earlier : table.DemandRows, 0 < i.val →
            snapshot.demands.val[i.val - 1]? = some earlier →
            earlier.demand.val < entry.demand.val) : good i := by
          intro found atIndex
          obtain rfl := Option.some.inj (stored.symm.trans atIndex)
          exact ⟨checked, inOrder⟩
        split at finish
        · obtain ⟨previous, shifted, rest⟩ := returnedBind finish
          obtain ⟨earlier, readEarlier, test⟩ := returnedBind rest
          split at test
          · have ended : result = .done false := (Result.ok_injective test).symm
            simp [ended, ScanTick]
          · rename_i notDecreasing
            obtain ⟨cursor, moved, continued⟩ := returnedBind test
            apply cont_one inside (valid ?_) moved continued
            intro value later earlierAt
            have minus := UScalar.sub_equiv i 1#usize
            rw [shifted] at minus
            have previousAt : previous.val = i.val - 1 := by
              have sumAt := minus.2.1
              scalar_tac
            rw [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize] at readEarlier
            have readAt : snapshot.demands.val[previous.val]? = some earlier := row_read readEarlier
            rw [previousAt, earlierAt] at readAt
            obtain rfl := Option.some.inj readAt
            scalar_tac
        · rename_i first
          obtain ⟨cursor, moved, continued⟩ := returnedBind finish
          exact cont_one inside (valid (by intro _ later; scalar_tac)) moved continued
    · obtain rfl := (Result.ok_injective ran).symm
      exact fun _ => by scalar_tac

private theorem checked_closure {scope : ground.Scope} {snapshot : table.TableClaim}
    (accepted : table.all_closed scope snapshot = .ok true) :
    ∀ demand rows, selected snapshot demand = some rows → table.closed scope snapshot demand rows = .ok true := by
  rcases scope with ⟨input, sorts⟩
  unfold table.all_closed table.all_closed_loop at accepted
  let good := fun i : Usize => ∀ entry : table.DemandRows, snapshot.demands.val[i.val]? = some entry →
    table.closed ⟨input, sorts⟩ snapshot entry.demand entry.rows.deref = .ok true
  have scan := scan_accepts (length := snapshot.demands.val.length) (good := good) (start := 0#usize)
    (body := table.all_closed_loop.body input sorts snapshot) ?_ accepted
  · intro demand rows found
    obtain ⟨i, entry, stored, key, body⟩ := TableLookup.selected_entry found
    simpa only [key, body] using scan i (Nat.zero_le _)
      (List.getElem?_eq_some_iff.mp stored).choose entry stored
  · intro i result ran
    unfold table.all_closed_loop.body at ran
    dsimp only at ran
    split at ran
    · rename_i before
      have inside : i.val < snapshot.demands.val.length := by scalar_tac
      obtain ⟨entry, read, remaining⟩ := returnedBind ran
      rw [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize] at read
      have stored : snapshot.demands.val[i.val]? = some entry := row_read read
      obtain ⟨verified, checked, finish⟩ := returnedBind remaining
      cases verified with
      | false =>
        have ended : result = .done false := (Result.ok_injective finish).symm
        simp [ended, ScanTick]
      | true =>
        simp only [ite_true] at finish
        obtain ⟨cursor, moved, continued⟩ := returnedBind finish
        apply cont_one (good := good) inside ?_ moved continued
        intro found atIndex
        obtain rfl := Option.some.inj (stored.symm.trans atIndex)
        exact checked
    · obtain rfl := (Result.ok_injective ran).symm
      exact fun _ => by scalar_tac

structure Accepted (scope : ground.Scope) (snapshot : table.TableClaim) : Prop where
  facts : ∀ i fact, snapshot.facts.val[i.val]? = some fact →
    table.derived scope snapshot.facts.deref i fact = .ok true
  ordered : snapshot.demands.val.Pairwise (fun a b => a.demand.val < b.demand.val)
  rows : ∀ demand body, selected snapshot demand = some body →
    Sorted body.val ∧ ∀ row ∈ body.val, RowProof snapshot.facts.val demand row
  closure : ∀ demand body, selected snapshot demand = some body →
    table.closed scope snapshot demand body = .ok true

theorem accepted {scope : ground.Scope} {snapshot : table.TableClaim}
    (checked : table.check scope snapshot = .ok true) : Accepted scope snapshot := by
  unfold table.check at checked
  dsimp only at checked
  obtain ⟨facts, tested, rest⟩ := returnedBind checked
  cases facts with
  | false => simp at rest
  | true =>
    simp only [ite_true] at rest
    obtain ⟨rows, byRow, suffix⟩ := returnedBind rest
    cases rows with
    | false => simp at suffix
    | true =>
      simp only [ite_true] at suffix
      obtain ⟨ordered, validRows⟩ := checked_rows byRow
      refine ⟨?_, ordered, fun i body found => ?_, checked_closure suffix⟩
      · intro i fact read
        exact accepted_facts tested i fact (by rwa [Runtime.Term.deref_list])
      · have valid := valid_rows (validRows i body found)
        simpa [Runtime.Term.deref_list] using valid

/-- Accepted sparse tables resolve exactly the demand keys present in the certificate. -/
theorem checked_lookup {scope : ground.Scope} {snapshot : table.TableClaim}
    {demand : Usize} {rows : Slice table.Row} (checked : table.check scope snapshot = .ok true) :
    selected snapshot demand = some rows ↔
      ∃ (index : Usize) (entry : table.DemandRows), snapshot.demands.val[index.val]? = some entry ∧
        entry.demand = demand ∧ entry.rows.deref = rows := by
  refine ⟨TableLookup.selected_entry, ?_⟩
  rintro ⟨index, entry, stored, key, body⟩
  simpa only [key, body] using TableLookup.selected_stored (accepted checked).ordered stored

end RwLogVerified.TableScan
