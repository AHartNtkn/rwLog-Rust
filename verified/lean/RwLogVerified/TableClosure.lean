import RwLogVerified.TableScan

/-! Coverage preserved by the retained cursors of the extracted table closure checker. -/
namespace RwLogVerified.TableClosure

open Aeneas Aeneas.Std Result rwlog_certificate
open SourceCertificate (returnedBind)
open TableScan (Coverage Has HasValue AllGround Pair RowsAt Sorted contains_at contains_value_at read_vec read_slice
  sequenceStart sequenceFollow sequencePair sequence_start_eval sequence_follow_eval sequence_pair_eval)
open TableLookup (selected)

def Complete (scope : ground.Scope) (snapshot : table.TableClaim) : Prop :=
  ∀ demand rows instruction, selected snapshot demand = some rows →
    scope.input.instructions.val[demand.instruction.val]? = some instruction →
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
  ∃ instruction, scope.input.instructions.val[entry.demand.instruction.val]? = some instruction ∧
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
    (obligation : table.DemandRows → Prop → Prop) : Prop :=
  ∃ entry instruction, snapshot.demands.val[demand.val]? = some entry ∧
    scope.input.instructions.val[entry.demand.instruction.val]? = some instruction ∧
    obligation entry (Coverage scope snapshot entry.demand entry.rows.deref instruction)

private def oriented (converse : Bool) (value : table.RowValue) : Option table.RowValue :=
  match converse, value with
  | false, value => some value
  | true, .Ground pair => some (.Ground (pair.2, pair.1))
  | true, .Span _ => none

private def CopyRow (output : Slice table.Row) (converse : Bool) (row : table.Row) : Prop :=
  ∃ value, oriented converse row.value = some value ∧ HasValue output.val value

private theorem copy_has {output : Slice table.Row} {input : table.DemandRows} {converse : Bool}
    (covered : ∀ row ∈ input.rows.val, CopyRow output converse row)
    {value transformed : table.RowValue} (read : oriented converse value = some transformed)
    (seen : HasValue input.rows.val value) : HasValue output.val transformed := by
  obtain ⟨row, member, same⟩ := seen
  obtain ⟨actual, atValue, found⟩ := covered row member
  rw [same, read] at atValue
  exact Option.some.inj atValue ▸ found

private theorem copy_ground {output : Slice table.Row} {input : table.DemandRows}
    (covered : ∀ row ∈ input.rows.val, CopyRow output true row) : AllGround input.rows.val := by
  intro row member
  obtain ⟨value, transformed, _⟩ := covered row member
  cases read : row.value with
  | Ground pair => exact ⟨pair, rfl⟩
  | Span span => simp [oriented, read] at transformed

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
  ∃ pair, row.value = .Ground pair ∧ AllGround other.rows.val ∧
    (Has other.rows.val pair → Has output.val pair)

private theorem meet_has {output : Slice table.Row} {first second : table.DemandRows}
    (covered : ∀ row ∈ first.rows.val, MeetRow output second row)
    {pair : Pair} (left : Has first.rows.val pair) (right : Has second.rows.val pair) :
    Has output.val pair := by
  obtain ⟨row, member, value⟩ := left
  obtain ⟨other, same, _, deliver⟩ := covered row member
  obtain rfl := table.RowValue.Ground.inj (value.symm.trans same)
  exact deliver right

private theorem meet_ground {output : Slice table.Row} {first second : table.DemandRows}
    (covered : ∀ row ∈ first.rows.val, MeetRow output second row) :
    first.rows.val = [] ∨ AllGround first.rows.val ∧ AllGround second.rows.val := by
  cases entries : first.rows.val with
  | nil => exact .inl rfl
  | cons row rest =>
    have firstMember : row ∈ first.rows.val := by simp [entries]
    refine .inr ⟨?_, (covered row firstMember).choose_spec.2.1⟩
    intro entry member
    have back : entry ∈ first.rows.val := entries.symm ▸ member
    exact ⟨(covered entry back).choose, (covered entry back).choose_spec.1⟩

private def MeetAt (snapshot : table.TableClaim) (first second row : Usize)
    (output : Slice table.Row) (goal : Prop) : Prop :=
  ∃ left right, snapshot.demands.val[first.val]? = some left ∧
    snapshot.demands.val[second.val]? = some right ∧
    Checked left.rows.val row.val (MeetRow output right) ∧
    ((∀ row ∈ left.rows.val, MeetRow output right row) → goal)

private def JoinPair (output : table.DemandRows) (reverse : Bool) (outer : Pair)
    (inner : table.Row) : Prop :=
  ∃ pair, inner.value = .Ground pair ∧ Has output.rows.deref.val (sequencePair outer pair reverse)

private def JoinRow (snapshot : table.TableClaim) (output : table.DemandRows)
    (inner : Usize) (reverse : Bool) (outer : table.Row) : Prop :=
  ∃ pair rows, outer.value = .Ground pair ∧
    selected snapshot (sequenceFollow output.demand inner pair reverse) = some rows ∧
    ∀ row ∈ rows.val, JoinPair output reverse pair row

private def BucketAt (snapshot : table.TableClaim) (output : table.DemandRows)
    (inner : Usize) (reverse : Bool) (outer : table.Row) (cursor : Usize × Usize) : Prop :=
  ∃ pair entry, outer.value = .Ground pair ∧ snapshot.demands.val[cursor.1.val]? = some entry ∧
    entry.demand = sequenceFollow output.demand inner pair reverse ∧
    Checked entry.rows.val cursor.2.val (JoinPair output reverse pair)

private def JoinAt (snapshot : table.TableClaim) (outer inner : Usize) (reverse : Bool) (row : Usize)
    (bucket : Option (Usize × Usize)) (output : table.DemandRows) (goal : Prop) : Prop :=
  ∃ input, snapshot.demands.val[outer.val]? = some input ∧
    Checked input.rows.val row.val (JoinRow snapshot output inner reverse) ∧
    (match bucket with
      | none => True
      | some cursor => ∃ current, input.rows.val[row.val]? = some current ∧
          BucketAt snapshot output inner reverse current cursor) ∧
    ((∀ row ∈ input.rows.val, JoinRow snapshot output inner reverse row) → goal)

/-- Only closure cursors have a local coverage obligation. A rejected check
cannot supply a coverage certificate. -/
def At (scope : ground.Scope) (snapshot : table.TableClaim) : table.CheckState → Prop
  | .Closure position => Prefix scope snapshot position
  | .Copy demand source row next converse => Prefix scope snapshot demand ∧
      Local scope snapshot demand (fun entry => CopyAt snapshot source row next converse entry.rows.deref)
  | .Meet demand first second row => Prefix scope snapshot demand ∧
      Local scope snapshot demand (fun entry => MeetAt snapshot first second row entry.rows.deref)
  | .Join demand outer inner reverse row bucket => Prefix scope snapshot demand ∧
      Local scope snapshot demand (JoinAt snapshot outer inner reverse row bucket)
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
    {position : Usize} {entry : table.DemandRows} {key : table.DemandKey}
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
    have stepResult {value : table.RowValue}
        (transformed : oriented converse sourceRow.value = some value)
        (continued : (do
          let test ← table.contains_value output.rows.deref value
          if test then do
            let nextRow ← row + 1#usize
            ok (.Copy demand source nextRow next converse : table.CheckState)
          else ok .Rejected) = .ok after) : At scope snapshot after := by
      obtain ⟨test, tested, resumed⟩ := returnedBind continued
      cases test with
      | false =>
        obtain rfl := (Result.ok_injective resumed).symm
        trivial
      | true =>
        obtain ⟨nextRow, advanced, returned⟩ := returnedBind resumed
        obtain rfl := (Result.ok_injective returned).symm
        have valid : CopyRow output.rows.deref converse sourceRow :=
          ⟨value, transformed, (contains_value_at (sorted_rows rowsAt stored) tested).mp rfl⟩
        exact ⟨done, output, instruction, stored, declared, input, inputAt,
          (add_one advanced).symm ▸ scan.extend found valid, finish⟩
    cases converse with
    | false =>
      apply stepResult (value := sourceRow.value) rfl
      simp only [Bool.false_eq_true, ite_false, demand_index stored, bind_ok] at called
      with_unfolding_all exact called
    | true =>
      cases kind : sourceRow.value with
      | Span span =>
        simp only [ite_true, kind] at called
        obtain rfl := (Result.ok_injective called).symm
        trivial
      | Ground pair =>
        rcases pair with ⟨left, right⟩
        apply stepResult (value := .Ground (right, left)) (by simp [oriented, kind])
        simp only [ite_true, kind, demand_index stored, bind_ok] at called
        with_unfolding_all exact called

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
    cases kind : sourceRow.value with
    | Span span =>
      simp only [kind, table.RowValue.ground, bind_ok] at called
      obtain rfl := (Result.ok_injective called).symm
      trivial
    | Ground pair =>
      simp only [kind, table.RowValue.ground, demand_index rightAt, demand_index stored, bind_ok] at called
      obtain ⟨firstSpan, testedSpan, resumed⟩ := returnedBind called
      by_cases atEnd : firstSpan = right.rows.len
      · have peers := TableScan.all_ground_of_first_span (sorted_rows rowsAt rightAt) testedSpan
          (by simp only [atEnd, alloc.vec.Vec.len_val, Runtime.Term.deref_list])
        simp [atEnd] at resumed
        have advanced (valid : Has right.rows.val pair → Has output.rows.deref.val pair)
            (continued : (do
              let nextRow ← row + 1#usize
              ok (.Meet demand first second nextRow : table.CheckState)) = .ok after) :
            At scope snapshot after := by
          obtain ⟨nextRow, moved, returned⟩ := returnedBind continued
          obtain rfl := (Result.ok_injective returned).symm
          have evidence : MeetRow output.rows.deref right sourceRow :=
            ⟨pair, kind, by simpa only [Runtime.Term.deref_list] using peers, valid⟩
          exact ⟨done, output, instruction, stored, declared, left, right, leftAt, rightAt,
            (add_one moved).symm ▸ scan.extend found evidence, finish⟩
        obtain ⟨test, tested, continued⟩ := returnedBind resumed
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
      · simp [atEnd] at resumed
        subst after
        trivial

private theorem check_join {scope : ground.Scope} {snapshot : table.TableClaim}
    (rowsAt : RowsAt snapshot) {demand outer inner row : Usize} {reverse : Bool}
    {bucket : Option (Usize × Usize)} {after : table.CheckState}
    (prior : At scope snapshot (.Join demand outer inner reverse row bucket))
    (called : table.check_join snapshot demand outer inner reverse row bucket = .ok after) :
    At scope snapshot after := by
  obtain ⟨done, output, instruction, stored, declared, input, inputAt, scan, active, finish⟩ := prior
  simp only [table.check_join, demand_index inputAt, bind_ok, read_vec] at called
  cases found : input.rows.val[row.val]? with
  | none =>
    rw [found] at called
    exact advance_demand done stored ⟨instruction, declared, finish (scan.all found)⟩ called
  | some sourceRow =>
    rw [found] at called
    cases kind : sourceRow.value with
    | Span span =>
      simp only [kind, table.RowValue.ground, bind_ok] at called
      obtain rfl := (Result.ok_injective called).symm
      trivial
    | Ground outerPair =>
      simp only [kind, table.RowValue.ground, bind_ok] at called
      have stepBucket {source cursor : Usize} {rhs : table.DemandRows}
          (located : snapshot.demands.val[source.val]? = some rhs)
          (key : rhs.demand = sequenceFollow output.demand inner outerPair reverse)
          (checked : Checked rhs.rows.val cursor.val (JoinPair output reverse outerPair))
          (continued : (do
            match rhs.rows.val[cursor.val]? with
            | none =>
              let nextRow ← row + 1#usize
              ok (.Join demand outer inner reverse nextRow none : table.CheckState)
            | some candidate =>
              match candidate.value with
              | .Span _ => ok .Rejected
              | .Ground innerPair =>
                let covered ← table.contains output.rows.deref (sequencePair outerPair innerPair reverse)
                if covered then
                  let nextCursor ← cursor + 1#usize
                  ok (.Join demand outer inner reverse row (some (source, nextCursor)) : table.CheckState)
                else ok .Rejected) = .ok after) : At scope snapshot after := by
        cases read : rhs.rows.val[cursor.val]? with
        | none =>
          rw [read] at continued
          obtain ⟨nextRow, moved, returned⟩ := returnedBind continued
          obtain rfl := (Result.ok_injective returned).symm
          have here : JoinRow snapshot output inner reverse sourceRow := by
            refine ⟨outerPair, rhs.rows.deref, kind, stored_selected rowsAt located key, fun candidate member => ?_⟩
            exact checked.all read candidate (by simpa only [Runtime.Term.deref_list] using member)
          exact ⟨done, output, instruction, stored, declared, input, inputAt,
            (add_one moved).symm ▸ scan.extend found here, trivial, finish⟩
        | some candidate =>
          simp only [read] at continued
          cases candidateKind : candidate.value with
          | Span span =>
            simp only [candidateKind] at continued
            obtain rfl := (Result.ok_injective continued).symm
            trivial
          | Ground innerPair =>
            simp only [candidateKind] at continued
            obtain ⟨covered, tested, decided⟩ := returnedBind continued
            cases covered with
            | false =>
              obtain rfl := (Result.ok_injective decided).symm
              trivial
            | true =>
              obtain ⟨nextCursor, moved, returned⟩ := returnedBind decided
              obtain rfl := (Result.ok_injective returned).symm
              have valid : JoinPair output reverse outerPair candidate :=
                ⟨innerPair, candidateKind, (contains_at (sorted_rows rowsAt stored) tested).mp rfl⟩
              exact ⟨done, output, instruction, stored, declared, input, inputAt, scan,
                ⟨sourceRow, found, outerPair, rhs, kind, located, key, (add_one moved).symm ▸ checked.extend read valid⟩,
                finish⟩
      cases bucket with
      | none =>
        simp only [demand_index stored, bind_ok, sequence_follow_eval] at called
        obtain ⟨lookup, located, continuation⟩ := returnedBind called
        cases lookup with
        | none =>
          obtain rfl := (Result.ok_injective continuation).symm
          trivial
        | some source =>
          obtain ⟨rhs, readAt, matched⟩ := TableLookup.find_entry_at located
          apply stepBucket (cursor := 0#usize) readAt matched (Checked.empty _ _)
          simp only [demand_index readAt, sequence_pair_eval, bind_ok] at continuation
          cases read : rhs.rows.val[(0#usize).val]? with
          | none =>
            simp only [read] at continuation ⊢
            with_unfolding_all exact continuation
          | some candidate =>
            cases peek : candidate.value <;>
              simp only [read, peek, bind_ok] at continuation <;>
              simp only [peek] <;>
              with_unfolding_all exact continuation
      | some cursor =>
        obtain ⟨source, position⟩ := cursor
        obtain ⟨current, currentAt, priorPair, rhs, currentKind, readAt, matched, checked⟩ := active
        obtain rfl := Option.some.inj (currentAt.symm.trans found)
        obtain rfl := table.RowValue.Ground.inj (currentKind.symm.trans kind)
        apply stepBucket (cursor := position) readAt matched checked
        obtain ⟨loaded, loadedAt, continuation⟩ := returnedBind called
        have same := Result.ok_injective ((demand_index readAt).symm.trans loadedAt)
        subst loaded
        simp only [demand_index stored, sequence_pair_eval, bind_ok] at continuation
        cases read : rhs.rows.val[position.val]? with
        | none =>
          simp only [read] at continuation ⊢
          with_unfolding_all exact continuation
        | some candidate =>
          cases peek : candidate.value <;>
            simp only [read, peek, bind_ok] at continuation <;>
            simp only [peek] <;>
            with_unfolding_all exact continuation

private theorem begin_copy {scope : ground.Scope} {snapshot : table.TableClaim}
    (rowsAt : RowsAt snapshot) {position : Usize} {sourceKey : table.DemandKey} {converse : Bool}
    (prior : Prefix scope snapshot position) {entry : table.DemandRows}
    {instruction : source.Instruction}
    (stored : snapshot.demands.val[position.val]? = some entry)
    (declared : scope.input.instructions.val[entry.demand.instruction.val]? = some instruction)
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
    {left right : table.DemandKey} {after : table.CheckState}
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
    cases declared : scope.input.instructions.val[output.demand.instruction.val]? with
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
          cases leftBound : output.demand.left with
          | some left =>
            simp only [leftBound, core.option.Option.is_none] at continuation
            obtain rfl := (Result.ok_injective continuation).symm
            trivial
          | none =>
            cases rightBound : output.demand.right with
            | some right =>
              simp only [leftBound, rightBound, core.option.Option.is_none] at continuation
              obtain rfl := (Result.ok_injective continuation).symm
              trivial
            | none =>
              simp only [leftBound, rightBound, core.option.Option.is_none] at continuation
              cases first : output.rows.val[(0#usize).val]? with
              | none =>
                rw [first] at continuation
                obtain rfl := (Result.ok_injective continuation).symm
                trivial
              | some row =>
                rw [first] at continuation
                cases value : row.value with
                | Ground pair =>
                  simp only [value] at continuation
                  obtain rfl := (Result.ok_injective continuation).symm
                  trivial
                | Span span =>
                  simp only [value] at continuation
                  exact advance_demand prior stored ⟨.Span a b guards, declared, .Unsupported, computed,
                    span, row, by simpa only [Runtime.Term.deref_list] using List.mem_of_getElem? first,
                    value⟩ continuation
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
        simp only [table.DemandKey.converse_at, bind_ok] at called
        apply begin_copy rowsAt prior stored declared (called := called)
        intro input selectedAt scanned
        exact ⟨input.rows.deref, selectedAt,
          by simpa only [Runtime.Term.deref_list] using copy_ground scanned,
          fun _ seen => copy_has scanned rfl (by simpa only [Runtime.Term.deref_list, Has] using seen)⟩
      | Call definition =>
        dsimp only at called
        cases bodyAt : scope.input.bodies.val[definition.val]? with
        | none =>
          rw [bodyAt] at called
          obtain rfl := (Result.ok_injective called).symm
          trivial
        | some body =>
          rw [bodyAt] at called
          simp only [table.DemandKey.at, bind_ok] at called
          apply begin_copy rowsAt prior stored declared (called := called)
          intro input selectedAt scanned
          exact ⟨body, input.rows.deref, bodyAt, selectedAt, fun _ seen =>
            copy_has scanned rfl (by simpa only [Runtime.Term.deref_list] using seen)⟩
      | Or left right =>
        simp only [table.DemandKey.at, bind_ok] at called
        apply two_sources (scope := scope) (left := ⟨left, output.demand.left, output.demand.right⟩)
          (right := ⟨right, output.demand.left, output.demand.right⟩)
          (continueWith := fun a _ next => ok (.Copy position a 0#usize next false)) (by exact called)
        intro a b first second firstAt firstKey secondAt secondKey continued
        obtain rfl := (Result.ok_injective continued).symm
        refine ⟨prior, output, .Or left right, stored, declared, first, firstAt,
          Checked.empty _ _, fun firstScan => ⟨second, secondAt, fun secondScan => ?_⟩⟩
        refine ⟨first.rows.deref, second.rows.deref, stored_selected rowsAt firstAt firstKey,
          stored_selected rowsAt secondAt secondKey, ?_⟩
        intro pair seen
        rcases seen with fromFirst | fromSecond
        · exact copy_has firstScan rfl (by simpa only [Runtime.Term.deref_list] using fromFirst)
        · exact copy_has secondScan rfl (by simpa only [Runtime.Term.deref_list] using fromSecond)
      | And left right =>
        simp only [table.DemandKey.at, bind_ok] at called
        apply two_sources (scope := scope) (left := ⟨left, output.demand.left, output.demand.right⟩)
          (right := ⟨right, output.demand.left, output.demand.right⟩) called
        intro a b first second firstAt firstKey secondAt secondKey continued
        simp only [demand_index firstAt, demand_index secondAt, bind_ok] at continued
        have selectedLeft := stored_selected rowsAt firstAt firstKey
        have selectedRight := stored_selected rowsAt secondAt secondKey
        split at continued
        · obtain rfl := (Result.ok_injective continued).symm
          refine ⟨prior, output, .And left right, stored, declared, first, second, firstAt, secondAt,
            Checked.empty _ _, fun scanned => ⟨first.rows.deref, second.rows.deref, selectedLeft,
              selectedRight, ?_, ?_⟩⟩
          · rcases meet_ground scanned with empty | ⟨groundL, groundR⟩
            · exact .inl (by simpa only [Runtime.Term.deref_list] using empty)
            · exact .inr (.inr ⟨by simpa only [Runtime.Term.deref_list] using groundL,
                by simpa only [Runtime.Term.deref_list] using groundR⟩)
          · intro pair inFirst inSecond
            exact meet_has scanned (by simpa only [Runtime.Term.deref_list] using inFirst)
              (by simpa only [Runtime.Term.deref_list] using inSecond)
        · obtain rfl := (Result.ok_injective continued).symm
          refine ⟨prior, output, .And left right, stored, declared, second, first, secondAt, firstAt,
            Checked.empty _ _, fun scanned => ⟨first.rows.deref, second.rows.deref, selectedLeft,
              selectedRight, ?_, ?_⟩⟩
          · rcases meet_ground scanned with empty | ⟨groundR, groundL⟩
            · exact .inr (.inl (by simpa only [Runtime.Term.deref_list] using empty))
            · exact .inr (.inr ⟨by simpa only [Runtime.Term.deref_list] using groundL,
                by simpa only [Runtime.Term.deref_list] using groundR⟩)
          · intro pair inFirst inSecond
            exact meet_has scanned (by simpa only [Runtime.Term.deref_list] using inSecond)
              (by simpa only [Runtime.Term.deref_list] using inFirst)
      | Seq left right =>
        obtain ⟨reverse, _, selectedSide⟩ := returnedBind called
        have resume (tested : (do
            let found ← table.find_demand snapshot.demands.deref
              (sequenceStart output.demand (if reverse then right else left) reverse)
            match found with
            | none => ok table.CheckState.Rejected
            | some outer => ok (.Join position outer (if reverse then left else right) reverse
                0#usize none : table.CheckState)) = .ok after) : At scope snapshot after := by
          obtain ⟨found, lookedUp, checked⟩ := returnedBind tested
          cases found with
          | none =>
            obtain rfl := (Result.ok_injective checked).symm
            trivial
          | some outer =>
            obtain ⟨input, inputAt, inputKey⟩ := TableLookup.find_entry_at lookedUp
            obtain rfl := (Result.ok_injective checked).symm
            refine ⟨prior, output, .Seq left right, stored, declared, input, inputAt,
              Checked.empty _ _, trivial, fun scanned => ⟨reverse, input.rows.deref,
                stored_selected rowsAt inputAt inputKey, ?_, ?_⟩⟩
            · intro row member
              obtain ⟨pair, _, kind, _, _⟩ := scanned row
                (by simpa only [Runtime.Term.deref_list] using member)
              exact ⟨pair, kind⟩
            · intro pair found
              obtain ⟨row, member, pairAt⟩ := found
              obtain ⟨actual, rows, kind, selectedInner, covered⟩ := scanned row
                (by simpa only [Runtime.Term.deref_list] using member)
              obtain rfl := table.RowValue.Ground.inj (kind.symm.trans pairAt)
              refine ⟨rows, selectedInner, ?_, ?_⟩
              · intro candidate member
                obtain ⟨innerPair, innerAt, _⟩ := covered candidate member
                exact ⟨innerPair, innerAt⟩
              · rintro innerPair ⟨candidate, member, innerAt⟩
                obtain ⟨actualInner, same, result⟩ := covered candidate member
                obtain rfl := table.RowValue.Ground.inj (same.symm.trans innerAt)
                exact result
        apply resume
        cases reverse <;> simp [sequence_start_eval, bind_ok] at selectedSide ⊢ <;>
          with_unfolding_all exact selectedSide

theorem step_preserves {scope : ground.Scope} {snapshot : table.TableClaim}
    (rowsAt : RowsAt snapshot) {before after : table.CheckState} (prior : At scope snapshot before)
    (executed : table.check_step scope snapshot before = .ok after) : At scope snapshot after := by
  cases before with
  | Initial | Fact _ | Seed _ _ _ _ | CompareSeed _ _ _ | Row _ _ | RowsDone => exact prior.elim
  | Closure position => exact begin_closure rowsAt (position := position) prior executed
  | Copy demand source row next converse =>
    exact check_copy rowsAt (demand := demand) (source := source) (row := row) (next := next)
      (converse := converse) prior executed
  | Meet demand first second row =>
    exact check_meet rowsAt (demand := demand) (first := first) (second := second) (row := row)
      prior executed
  | Join demand outer inner reverse row bucket =>
    exact check_join rowsAt (demand := demand) (outer := outer) (inner := inner) (reverse := reverse)
      (row := row) (bucket := bucket) prior executed
  | Accepted | Rejected =>
    obtain rfl := (Result.ok_injective executed).symm
    exact prior

end RwLogVerified.TableClosure
