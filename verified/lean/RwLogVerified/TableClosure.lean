import RwLogVerified.TableScan

/-! Coverage preserved by the retained cursors of the extracted table closure checker. -/
namespace RwLogVerified.TableClosure

open Aeneas Aeneas.Std Result rwlog_certificate
open SourceCertificate (returnedBind)
open TableScan (Coverage Has Pair RowsAt Sorted contains_at read_vec read_slice)
open TableLookup (selected)

def Complete (scope : ground.Scope) (snapshot : table.TableClaim) : Prop :=
  ∀ demand rows instruction, selected snapshot demand = some rows →
    scope.input.instructions.val[demand.val]? = some instruction →
    Coverage scope snapshot demand rows instruction

private def Checked {α : Type} (entries : List α) (stop : Nat) (valid : α → Prop) : Prop :=
  ∀ i value, i < stop → entries[i]? = some value → valid value

private theorem Checked.empty {α : Type} (entries : List α) (valid : α → Prop) :
    Checked entries 0 valid := fun i _ before _ => (Nat.not_lt_zero i before).elim

private theorem Checked.extend {α : Type} {entries : List α} {stop : Nat} {valid : α → Prop}
    (checked : Checked entries stop valid) {current : α}
    (read : entries[stop]? = some current) (good : valid current) :
    Checked entries (stop + 1) valid := by
  intro i entry before found
  by_cases old : i < stop
  · exact checked i entry old found
  · have equal : i = stop := by omega
    subst i
    obtain rfl := Option.some.inj (read.symm.trans found)
    exact good

private theorem Checked.all {α : Type} {entries : List α} {stop : Nat} {valid : α → Prop}
    (checked : Checked entries stop valid) (ended : entries[stop]? = none) :
    ∀ entry ∈ entries, valid entry := by
  intro entry member
  obtain ⟨i, read⟩ := List.mem_iff_getElem?.mp member
  have inside := (List.getElem?_eq_some_iff.mp read).choose
  have limit := List.getElem?_eq_none_iff.mp ended
  exact checked i entry (by omega) read

private def DemandCovered (scope : ground.Scope) (snapshot : table.TableClaim)
    (entry : table.DemandRows) : Prop :=
  ∃ instruction, scope.input.instructions.val[entry.demand.val]? = some instruction ∧
    Coverage scope snapshot entry.demand entry.rows.deref instruction

private abbrev Prefix (scope : ground.Scope) (snapshot : table.TableClaim) (stop : Usize) : Prop :=
  Checked snapshot.demands.val stop.val (DemandCovered scope snapshot)

private theorem prefix_complete {scope : ground.Scope} {snapshot : table.TableClaim} {stop : Usize}
    (prefixAt : Prefix scope snapshot stop) (ended : snapshot.demands.val[stop.val]? = none) :
    Complete scope snapshot := by
  intro demand rows instruction found declared
  obtain ⟨_, entry, read, key, view⟩ := TableLookup.selected_entry found
  obtain ⟨actual, matched, coverage⟩ := prefixAt.all ended entry (List.mem_of_getElem? read)
  subst demand rows
  obtain rfl := Option.some.inj (matched.symm.trans declared)
  exact coverage

private def Local (scope : ground.Scope) (snapshot : table.TableClaim) (demand : Usize)
    (obligation : Slice table.Row → Prop → Prop) : Prop :=
  ∃ entry instruction, snapshot.demands.val[demand.val]? = some entry ∧
    scope.input.instructions.val[entry.demand.val]? = some instruction ∧
    obligation entry.rows.deref (Coverage scope snapshot entry.demand entry.rows.deref instruction)

private def oriented (converse : Bool) (pair : Pair) : Pair :=
  if converse then (pair.2, pair.1) else pair

private def CopyRow (output : Slice table.Row) (converse : Bool) (row : table.Row) : Prop :=
  Has output.val (oriented converse row.pair)

private theorem copy_has {output : Slice table.Row} {input : table.DemandRows} {converse : Bool}
    (covered : ∀ row ∈ input.rows.val, CopyRow output converse row)
    {pair : Pair} (seen : Has input.rows.val pair) : Has output.val (oriented converse pair) := by
  obtain ⟨row, member, rfl⟩ := seen
  exact covered row member

private def CopyTail (snapshot : table.TableClaim) (output : Slice table.Row)
    (next : Option Usize) (converse : Bool) (goal : Prop) : Prop :=
  match next with
  | none => goal
  | some position => ∃ entry, snapshot.demands.val[position.val]? = some entry ∧
      ((∀ row ∈ entry.rows.val, CopyRow output converse row) → goal)

private def CopyAt (snapshot : table.TableClaim) (source row : Usize) (next : Option Usize)
    (converse : Bool) (output : Slice table.Row) (goal : Prop) : Prop :=
  ∃ input, snapshot.demands.val[source.val]? = some input ∧
    Checked input.rows.val row.val (CopyRow output converse) ∧
    ((∀ row ∈ input.rows.val, CopyRow output converse row) → CopyTail snapshot output next converse goal)

private def MeetRow (output : Slice table.Row) (other : table.DemandRows) (row : table.Row) : Prop :=
  Has other.rows.val row.pair → Has output.val row.pair

private theorem meet_has {output : Slice table.Row} {first second : table.DemandRows}
    (covered : ∀ row ∈ first.rows.val, MeetRow output second row)
    {pair : Pair} (left : Has first.rows.val pair) (right : Has second.rows.val pair) :
    Has output.val pair := by
  obtain ⟨row, member, rfl⟩ := left
  exact covered row member right

private def MeetAt (snapshot : table.TableClaim) (first second row : Usize)
    (output : Slice table.Row) (goal : Prop) : Prop :=
  ∃ left right, snapshot.demands.val[first.val]? = some left ∧
    snapshot.demands.val[second.val]? = some right ∧
    Checked left.rows.val row.val (MeetRow output right) ∧
    ((∀ row ∈ left.rows.val, MeetRow output right row) → goal)

private def JoinPair (output : Slice table.Row) (left right : table.Row) : Prop :=
  left.pair.2 = right.pair.1 → Has output.val (left.pair.1, right.pair.2)

private def JoinRow (output : Slice table.Row) (right : table.DemandRows) (left : table.Row) : Prop :=
  ∀ entry ∈ right.rows.val, JoinPair output left entry

private theorem join_has {output : Slice table.Row} {left right : table.DemandRows}
    (covered : ∀ row ∈ left.rows.val, JoinRow output right row)
    {x y : Pair} (first : Has left.rows.val x) (second : Has right.rows.val y)
    (same : x.2 = y.1) : Has output.val (x.1, y.2) := by
  obtain ⟨a, there, rfl⟩ := first
  obtain ⟨b, seen, rfl⟩ := second
  exact covered a there b seen same

private structure BucketAt (output : Slice table.Row) (right : List table.Row)
    (left : table.Row) (stop : Nat) : Prop where
  covered : Checked right stop (JoinPair output left)
  keys : ∀ i row, stop ≤ i → right[i]? = some row → left.pair.2.val ≤ row.pair.1.val

private def JoinAt (snapshot : table.TableClaim) (first second row : Usize) (bucket : Option Usize)
    (output : Slice table.Row) (goal : Prop) : Prop :=
  ∃ left right, snapshot.demands.val[first.val]? = some left ∧
    snapshot.demands.val[second.val]? = some right ∧
    Checked left.rows.val row.val (JoinRow output right) ∧
    (match bucket with
      | none => True
      | some cursor => ∃ current, left.rows.val[row.val]? = some current ∧
          BucketAt output right.rows.val current cursor.val) ∧
    ((∀ row ∈ left.rows.val, JoinRow output right row) → goal)

private theorem BucketAt.advance {output : Slice table.Row} {right : List table.Row}
    {left current : table.Row} {stop : Nat} (prior : BucketAt output right left stop)
    (read : right[stop]? = some current) (covered : JoinPair output left current) :
    BucketAt output right left (stop + 1) :=
  ⟨prior.covered.extend read covered, fun i row beyond found => prior.keys i row (by omega) found⟩

private theorem BucketAt.exhausted {output : Slice table.Row} {right : List table.Row}
    {left : table.Row} {stop : Nat} (prior : BucketAt output right left stop)
    (read : right[stop]? = none) : ∀ row ∈ right, JoinPair output left row :=
  prior.covered.all read

private theorem BucketAt.past {output : Slice table.Row} {right : List table.Row}
    {left current : table.Row} {stop : Nat} (prior : BucketAt output right left stop)
    (sorted : Sorted right) (read : right[stop]? = some current)
    (different : current.pair.1 ≠ left.pair.2) : ∀ row ∈ right, JoinPair output left row := by
  intro row member same
  obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp member
  by_cases earlier : i < stop
  · exact prior.covered i row earlier found same
  · have beyond : left.pair.2.val < current.pair.1.val := by
      have bounds := prior.keys stop current le_rfl read
      have ne : current.pair.1.val ≠ left.pair.2.val := fun equal =>
        different (UScalar.eq_of_val_eq equal)
      omega
    have order : current.pair.1.val ≤ row.pair.1.val := by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt earlier) with equal | later
      · subst i
        obtain rfl := Option.some.inj (read.symm.trans found)
        exact le_rfl
      · rcases TableScan.ordered sorted later read found with first | ⟨equal, _⟩
        · exact first.le
        · exact Nat.le_of_eq (congrArg UScalar.val equal)
    have exactKey := congrArg UScalar.val same
    omega

private theorem BucketAt.seek {output : Slice table.Row} {right : Slice table.Row}
    {left : table.Row} {stop : Usize} (sorted : Sorted right.val)
    (called : table.lower_bound right (left.pair.2, 0#usize) = .ok stop) :
    BucketAt output right.val left stop.val := by
  have found := TableScan.lower_bound_spec right (left.pair.2, 0#usize) sorted
  rw [called, WP.spec_ok] at found
  refine ⟨?_, ?_⟩
  · intro i row earlier read same
    rcases found.2.1 earlier read with first | ⟨_, second⟩
    · change row.pair.1.val < left.pair.2.val at first
      have equal := congrArg UScalar.val same
      exact (by omega : False).elim
    · exact (by scalar_tac : False).elim
  · intro i row later read
    by_contra smaller
    exact found.2.2 later read (.inl (by change row.pair.1.val < left.pair.2.val; omega))

/-- Only closure cursors have a local coverage obligation. A rejected check
cannot supply a coverage certificate. -/
def At (scope : ground.Scope) (snapshot : table.TableClaim) : table.CheckState → Prop
  | .Closure position => Prefix scope snapshot position
  | .Copy demand source row next converse => Prefix scope snapshot demand ∧
      Local scope snapshot demand (CopyAt snapshot source row next converse)
  | .Meet demand first second row => Prefix scope snapshot demand ∧
      Local scope snapshot demand (MeetAt snapshot first second row)
  | .Join demand left right row bucket => Prefix scope snapshot demand ∧
      Local scope snapshot demand (JoinAt snapshot left right row bucket)
  | .Accepted => Complete scope snapshot
  | .Rejected => True
  | _ => False

theorem initial (scope : ground.Scope) (snapshot : table.TableClaim) :
    At scope snapshot (.Closure 0#usize) :=
  Checked.empty _ _

private theorem add_one {i next : Usize} (called : (i + 1#usize : Result Usize) = .ok next) :
    next.val = i.val + 1 := by
  have exact := UScalar.add_equiv i 1#usize
  rw [called] at exact
  exact exact.2.1

private theorem advance_demand {scope : ground.Scope} {snapshot : table.TableClaim}
    {position : Usize} (prior : Prefix scope snapshot position) {entry : table.DemandRows}
    (stored : snapshot.demands.val[position.val]? = some entry)
    (covered : DemandCovered scope snapshot entry) {after : table.CheckState}
    (called : (do let next ← position + 1#usize; ok (.Closure next : table.CheckState)) =
      .ok after) : At scope snapshot after := by
  obtain ⟨next, advanced, returned⟩ := returnedBind called
  obtain rfl := (Result.ok_injective returned).symm
  change Checked snapshot.demands.val next.val (DemandCovered scope snapshot)
  rw [add_one advanced]
  exact prior.extend stored covered

private theorem demand_index {snapshot : table.TableClaim} {i : Usize} {entry : table.DemandRows}
    (read : snapshot.demands.val[i.val]? = some entry) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice table.DemandRows) snapshot.demands i =
      .ok entry := by
  change snapshot.demands.index_usize i = .ok entry
  simp [alloc.vec.Vec.index_usize, read]

private theorem sorted_rows {snapshot : table.TableClaim} (checked : RowsAt snapshot)
    {position : Usize} {entry : table.DemandRows} (stored : snapshot.demands.val[position.val]? = some entry) :
    Sorted entry.rows.deref.val := by
  simpa only [Runtime.Term.deref_list] using (checked.rows position.val entry stored).1

private theorem stored_selected {snapshot : table.TableClaim} (checked : RowsAt snapshot)
    {position : Usize} {entry : table.DemandRows} {key : Usize}
    (stored : snapshot.demands.val[position.val]? = some entry) (same : entry.demand = key) :
    selected snapshot key = some entry.rows.deref :=
  same ▸ TableLookup.selected_stored checked.ordered stored


private theorem check_copy {scope : ground.Scope} {snapshot : table.TableClaim}
    (rowsAt : RowsAt snapshot) {demand source row : Usize} {next : Option Usize}
    {converse : Bool} {after : table.CheckState}
    (prior : At scope snapshot (.Copy demand source row next converse))
    (called : table.check_copy snapshot demand source row next converse = .ok after) :
    At scope snapshot after := by
  obtain ⟨done, output, instruction, stored, declared, input, inputAt, scan, finish⟩ := prior
  simp only [table.check_copy, demand_index inputAt, bind_ok, read_vec] at called
  cases found : input.rows.val[row.val]? with
  | none =>
    rw [found] at called
    have remaining := finish (scan.all found)
    cases next with
    | none => exact advance_demand done stored ⟨instruction, declared, remaining⟩ called
    | some next =>
      obtain ⟨nextInput, nextAt, ends⟩ := remaining
      obtain rfl := (Result.ok_injective called).symm
      exact ⟨done, output, instruction, stored, declared, nextInput, nextAt, Checked.empty _ _, ends⟩
  | some sourceRow =>
    rw [found] at called
    have stepResult (test : Bool)
        (tested : table.contains output.rows.deref (oriented converse sourceRow.pair) = .ok test)
        (continued : (if test then do
          let nextRow ← row + 1#usize
          ok (.Copy demand source nextRow next converse : table.CheckState)
          else ok .Rejected) = .ok after) : At scope snapshot after := by
      cases test with
      | false =>
        obtain rfl := (Result.ok_injective continued).symm
        trivial
      | true =>
        obtain ⟨nextRow, advanced, returned⟩ := returnedBind continued
        obtain rfl := (Result.ok_injective returned).symm
        have valid : CopyRow output.rows.deref converse sourceRow :=
          (contains_at (sorted_rows rowsAt stored) tested).mp rfl
        exact ⟨done, output, instruction, stored, declared, input, inputAt,
          (add_one advanced).symm ▸ scan.extend found valid, finish⟩
    have afterRead : (do
      let test ← table.contains output.rows.deref (oriented converse sourceRow.pair)
      if test then do
        let nextRow ← row + 1#usize
        ok (.Copy demand source nextRow next converse : table.CheckState)
      else ok .Rejected) = .ok after := by
      rcases sourceRow with ⟨⟨left, right⟩, fact⟩
      cases converse <;>
        simp only [oriented, Bool.false_eq_true, ite_false, ite_true, demand_index stored, bind_ok] at called ⊢ <;> exact called
    obtain ⟨test, tested, continued⟩ := returnedBind afterRead
    exact stepResult test tested continued

private theorem check_meet {scope : ground.Scope} {snapshot : table.TableClaim}
    (rowsAt : RowsAt snapshot) {demand first second row : Usize} {after : table.CheckState}
    (prior : At scope snapshot (.Meet demand first second row))
    (called : table.check_meet snapshot demand first second row = .ok after) :
    At scope snapshot after := by
  obtain ⟨done, output, instruction, stored, declared, left, right, leftAt, rightAt, scan, finish⟩ := prior
  simp only [table.check_meet, demand_index leftAt, bind_ok, read_vec] at called
  cases found : left.rows.val[row.val]? with
  | none =>
    rw [found] at called
    exact advance_demand done stored ⟨instruction, declared, finish (scan.all found)⟩ called
  | some sourceRow =>
    rw [found] at called
    simp only [demand_index rightAt, demand_index stored, bind_ok] at called
    have advanced (valid : MeetRow output.rows.deref right sourceRow)
        (continued : (do
          let nextRow ← row + 1#usize
          ok (.Meet demand first second nextRow : table.CheckState)) = .ok after) :
        At scope snapshot after := by
      obtain ⟨nextRow, moved, returned⟩ := returnedBind continued
      obtain rfl := (Result.ok_injective returned).symm
      exact ⟨done, output, instruction, stored, declared, left, right, leftAt, rightAt,
        (add_one moved).symm ▸ scan.extend found valid, finish⟩
    obtain ⟨test, tested, continued⟩ := returnedBind called
    cases test with
    | false =>
      apply advanced (continued := continued)
      intro present
      exact (Bool.false_ne_true ((contains_at (sorted_rows rowsAt rightAt) tested).mpr
        (by simpa only [Runtime.Term.deref_list] using present))).elim
    | true =>
      obtain ⟨covered, checked, next⟩ := returnedBind continued
      cases covered with
      | false =>
        obtain rfl := (Result.ok_injective next).symm
        trivial
      | true => exact advanced (fun _ => (contains_at (sorted_rows rowsAt stored) checked).mp rfl) next


private theorem check_join {scope : ground.Scope} {snapshot : table.TableClaim}
    (rowsAt : RowsAt snapshot) {demand left right row : Usize} {bucket : Option Usize}
    {after : table.CheckState}
    (prior : At scope snapshot (.Join demand left right row bucket))
    (called : table.check_join snapshot demand left right row bucket = .ok after) :
    At scope snapshot after := by
  obtain ⟨done, output, instruction, stored, declared, first, second, firstAt, secondAt,
    scan, active, finish⟩ := prior
  simp only [table.check_join, demand_index firstAt, bind_ok, read_vec] at called
  cases found : first.rows.val[row.val]? with
  | none =>
    rw [found] at called
    exact advance_demand done stored ⟨instruction, declared, finish (scan.all found)⟩ called
  | some sourceRow =>
    rw [found] at called
    simp only [demand_index secondAt, demand_index stored, bind_ok] at called
    have shiftRow (valid : JoinRow output.rows.deref second sourceRow)
        (continued : (do
          let nextRow ← row + 1#usize
          ok (.Join demand left right nextRow none : table.CheckState)) = .ok after) :
        At scope snapshot after := by
      obtain ⟨nextRow, moved, returned⟩ := returnedBind continued
      obtain rfl := (Result.ok_injective returned).symm
      exact ⟨done, output, instruction, stored, declared, first, second, firstAt, secondAt,
        (add_one moved).symm ▸ scan.extend found valid, trivial, finish⟩
    have positioned : ∃ position,
        (match bucket with
          | none => table.lower_bound second.rows.deref (sourceRow.pair.2, 0#usize)
          | some cursor => ok cursor) = .ok position ∧
        (do
          match second.rows.val[position.val]? with
          | none =>
            let nextRow ← row + 1#usize
            ok (.Join demand left right nextRow none : table.CheckState)
          | some candidate =>
            if candidate.pair.1 = sourceRow.pair.2 then
              let covered ← table.contains output.rows.deref (sourceRow.pair.1, candidate.pair.2)
              if covered then
                let nextBucket ← position + 1#usize
                ok (.Join demand left right row (some nextBucket) : table.CheckState)
              else ok .Rejected
            else
              let nextRow ← row + 1#usize
              ok (.Join demand left right nextRow none : table.CheckState)) = .ok after := by
      rcases sourceRow with ⟨⟨x, middle⟩, fact⟩
      obtain ⟨position, located, continuation⟩ := returnedBind called
      refine ⟨position, located, ?_⟩
      cases read : second.rows.val[position.val]? with
      | none =>
        simp only [read] at continuation ⊢
        exact continuation
      | some candidate =>
        rcases candidate with ⟨⟨key, target⟩, provenance⟩
        simp only [read] at continuation ⊢
        exact continuation
    obtain ⟨position, located, continuation⟩ := positioned
    have known : BucketAt output.rows.deref second.rows.val sourceRow position.val := by
      cases bucket with
      | none =>
        simpa only [Runtime.Term.deref_list] using
          (BucketAt.seek (output := output.rows.deref) (left := sourceRow)
            (sorted_rows rowsAt secondAt) located)
      | some cursor =>
        obtain rfl := Result.ok_injective located
        obtain ⟨current, currentAt, priorBucket⟩ := active
        obtain rfl := Option.some.inj (currentAt.symm.trans found)
        exact priorBucket
    cases read : second.rows.val[position.val]? with
    | none =>
      simp only [read] at continuation
      exact shiftRow (known.exhausted read) continuation
    | some candidate =>
      by_cases equal : candidate.pair.1 = sourceRow.pair.2
      · simp only [read, equal, ite_true] at continuation
        obtain ⟨covered, tested, decided⟩ := returnedBind continuation
        cases covered with
        | false =>
          obtain rfl := (Result.ok_injective decided).symm
          trivial
        | true =>
          obtain ⟨nextBucket, moved, returned⟩ := returnedBind decided
          obtain rfl := (Result.ok_injective returned).symm
          have valid : JoinPair output.rows.deref sourceRow candidate :=
            fun _ => (contains_at (sorted_rows rowsAt stored) tested).mp rfl
          exact ⟨done, output, instruction, stored, declared, first, second, firstAt, secondAt,
            scan, ⟨sourceRow, found, (add_one moved).symm ▸ known.advance read valid⟩, finish⟩
      · simp only [read, equal, ite_false] at continuation
        exact shiftRow (known.past (rowsAt.rows _ _ secondAt).1 read equal) continuation


private theorem begin_copy {scope : ground.Scope} {snapshot : table.TableClaim}
    (rowsAt : RowsAt snapshot) {position sourceKey : Usize} {converse : Bool}
    (prior : Prefix scope snapshot position) {entry : table.DemandRows}
    {instruction : source.Instruction}
    (stored : snapshot.demands.val[position.val]? = some entry)
    (declared : scope.input.instructions.val[entry.demand.val]? = some instruction)
    (covered : ∀ input : table.DemandRows, selected snapshot sourceKey = some input.rows.deref →
      (∀ row ∈ input.rows.val, CopyRow entry.rows.deref converse row) →
      Coverage scope snapshot entry.demand entry.rows.deref instruction)
    {after : table.CheckState}
    (called : table.begin_copy snapshot position sourceKey converse = .ok after) :
    At scope snapshot after := by
  unfold table.begin_copy at called
  obtain ⟨answer, found, continuation⟩ := returnedBind called
  cases answer with
  | none =>
    obtain rfl := (Result.ok_injective continuation).symm
    trivial
  | some sourcePosition =>
    obtain ⟨input, existing, same⟩ := TableLookup.find_entry_at found
    obtain rfl := (Result.ok_injective continuation).symm
    exact ⟨prior, entry, instruction, stored, declared, input, existing, Checked.empty _ _,
      covered input (stored_selected rowsAt existing same)⟩

private theorem two_sources {scope : ground.Scope} {snapshot : table.TableClaim}
    {left right : Usize} {after : table.CheckState}
    {continueWith : Usize → Usize → Option Usize → Result table.CheckState}
    (called : (do
      let first ← table.find_demand snapshot.demands.deref left
      match first with
      | none => ok (.Rejected : table.CheckState)
      | some a =>
        let second ← table.find_demand snapshot.demands.deref right
        match second with
        | none => ok .Rejected
        | some b => continueWith a b second) = .ok after)
    (resume : ∀ (a b : Usize) (first second : table.DemandRows),
      snapshot.demands.val[a.val]? = some first → first.demand = left →
      snapshot.demands.val[b.val]? = some second → second.demand = right →
      continueWith a b (some b) = .ok after → At scope snapshot after) :
    At scope snapshot after := by
  obtain ⟨first, found, next⟩ := returnedBind called
  cases first with
  | none =>
    obtain rfl := (Result.ok_injective next).symm
    trivial
  | some a =>
    obtain ⟨second, tested, continuation⟩ := returnedBind next
    cases second with
    | none =>
      obtain rfl := (Result.ok_injective continuation).symm
      trivial
    | some b =>
      obtain ⟨leftEntry, leftAt, leftKey⟩ := TableLookup.find_entry_at found
      obtain ⟨rightEntry, rightAt, rightKey⟩ := TableLookup.find_entry_at tested
      exact resume a b leftEntry rightEntry leftAt leftKey rightAt rightKey continuation

private theorem begin_closure {scope : ground.Scope} {snapshot : table.TableClaim}
    (rowsAt : RowsAt snapshot) {position : Usize} (prior : Prefix scope snapshot position)
    {after : table.CheckState} (called : table.begin_closure scope snapshot position = .ok after) :
    At scope snapshot after := by
  simp only [table.begin_closure, read_vec, bind_ok] at called
  cases stored : snapshot.demands.val[position.val]? with
  | none =>
    rw [stored] at called
    obtain rfl := (Result.ok_injective called).symm
    exact prefix_complete prior stored
  | some output =>
    rw [stored] at called
    dsimp only at called
    cases declared : scope.input.instructions.val[output.demand.val]? with
    | none =>
      rw [declared] at called
      obtain rfl := (Result.ok_injective called).symm
      trivial
    | some instruction =>
      rw [declared] at called
      dsimp only at called
      cases instruction with
      | Zero => exact advance_demand prior stored ⟨.Zero, declared, trivial⟩ called
      | Span a b guards =>
        obtain ⟨seed, computed, continuation⟩ := returnedBind called
        cases seed with
        | Unsupported =>
          obtain rfl := (Result.ok_injective continuation).symm
          trivial
        | Empty =>
          exact advance_demand prior stored
            ⟨.Span a b guards, declared, .Empty, computed, trivial⟩ continuation
        | Pair x y =>
          obtain ⟨covered, tested, next⟩ := returnedBind continuation
          cases covered with
          | false =>
            obtain rfl := (Result.ok_injective next).symm
            trivial
          | true => exact advance_demand prior stored ⟨.Span a b guards, declared,
              .Pair x y, computed, (contains_at (sorted_rows rowsAt stored) tested).mp rfl⟩ next
      | Conv body =>
        apply begin_copy rowsAt prior stored declared (called := called)
        intro input selectedAt scanned
        exact ⟨input.rows.deref, selectedAt, fun _ seen =>
          copy_has scanned (by simpa only [Runtime.Term.deref_list] using seen)⟩
      | Call definition =>
        dsimp only at called
        cases bodyAt : scope.input.bodies.val[definition.val]? with
        | none =>
          rw [bodyAt] at called
          obtain rfl := (Result.ok_injective called).symm
          trivial
        | some body =>
          rw [bodyAt] at called
          apply begin_copy rowsAt prior stored declared (called := called)
          intro input selectedAt scanned
          exact ⟨body, input.rows.deref, bodyAt, selectedAt, fun _ seen =>
            copy_has scanned (by simpa only [Runtime.Term.deref_list] using seen)⟩
      | Or left right =>
        dsimp only at called
        apply two_sources (scope := scope) (left := left) (right := right)
          (continueWith := fun a _ next => ok (.Copy position a 0#usize next false)) (by exact called)
        intro a b first second firstAt firstKey secondAt secondKey continued
        obtain rfl := (Result.ok_injective continued).symm
        refine ⟨prior, output, .Or left right, stored, declared, first, firstAt,
          Checked.empty _ _, fun firstScan => ⟨second, secondAt, fun secondScan => ?_⟩⟩
        refine ⟨first.rows.deref, second.rows.deref, stored_selected rowsAt firstAt firstKey,
          stored_selected rowsAt secondAt secondKey, ?_⟩
        intro pair seen
        rcases seen with fromFirst | fromSecond
        · exact copy_has firstScan (by simpa only [Runtime.Term.deref_list] using fromFirst)
        · exact copy_has secondScan (by simpa only [Runtime.Term.deref_list] using fromSecond)
      | And left right =>
        apply two_sources (scope := scope) (left := left) (right := right) called
        intro a b first second firstAt firstKey secondAt secondKey continued
        simp only [demand_index firstAt, demand_index secondAt, bind_ok] at continued
        have selectedLeft := stored_selected rowsAt firstAt firstKey
        have selectedRight := stored_selected rowsAt secondAt secondKey
        split at continued
        · obtain rfl := (Result.ok_injective continued).symm
          refine ⟨prior, output, .And left right, stored, declared, first, second, firstAt, secondAt,
            Checked.empty _ _, fun scanned => ⟨first.rows.deref, second.rows.deref, selectedLeft,
              selectedRight, ?_⟩⟩
          intro pair inFirst inSecond
          exact meet_has scanned (by simpa only [Runtime.Term.deref_list] using inFirst)
            (by simpa only [Runtime.Term.deref_list] using inSecond)
        · obtain rfl := (Result.ok_injective continued).symm
          refine ⟨prior, output, .And left right, stored, declared, second, first, secondAt, firstAt,
            Checked.empty _ _, fun scanned => ⟨first.rows.deref, second.rows.deref, selectedLeft,
              selectedRight, ?_⟩⟩
          intro pair inFirst inSecond
          exact meet_has scanned (by simpa only [Runtime.Term.deref_list] using inSecond)
            (by simpa only [Runtime.Term.deref_list] using inFirst)
      | Seq left right =>
        apply two_sources (scope := scope) (left := left) (right := right)
          (continueWith := fun a b _ => ok (.Join position a b 0#usize none)) called
        intro a b first second firstAt firstKey secondAt secondKey continued
        obtain rfl := (Result.ok_injective continued).symm
        refine ⟨prior, output, .Seq left right, stored, declared, first, second, firstAt, secondAt,
          Checked.empty _ _, trivial, fun scanned => ⟨first.rows.deref, second.rows.deref,
            stored_selected rowsAt firstAt firstKey, stored_selected rowsAt secondAt secondKey, ?_⟩⟩
        intro x y inFirst inSecond matching
        exact join_has scanned (by simpa only [Runtime.Term.deref_list] using inFirst)
          (by simpa only [Runtime.Term.deref_list] using inSecond) matching

theorem step_preserves {scope : ground.Scope} {snapshot : table.TableClaim}
    (rowsAt : RowsAt snapshot) {before after : table.CheckState} (prior : At scope snapshot before)
    (executed : table.check_step scope snapshot before = .ok after) : At scope snapshot after := by
  cases before with
  | Initial | Fact _ | Row _ _ => exact prior.elim
  | Closure position => exact begin_closure rowsAt (position := position) prior executed
  | Copy demand source row next converse =>
    exact check_copy rowsAt (demand := demand) (source := source) (row := row) (next := next)
      (converse := converse) prior executed
  | Meet demand first second row =>
    exact check_meet rowsAt (demand := demand) (first := first) (second := second) (row := row)
      prior executed
  | Join demand left right row bucket =>
    exact check_join rowsAt (demand := demand) (left := left) (right := right) (row := row)
      (bucket := bucket) prior executed
  | Accepted | Rejected =>
    obtain rfl := (Result.ok_injective executed).symm
    exact prior

end RwLogVerified.TableClosure
