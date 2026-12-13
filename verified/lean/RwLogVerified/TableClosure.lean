import RwLogVerified.TableProductKernel
import RwLogVerified.TableSeedGuards

/-! Coverage preserved by the retained cursors of the extracted table closure checker. -/
namespace RwLogVerified.TableClosure

open Aeneas Aeneas.Std Result rwlog_certificate
open Runtime.Term (deref_list)
open SourceCertificate (returnedBind)
open TableScan (Coverage Has HasValue AllGround Pair ProductCovered RowsAt Sorted contains_at contains_value_at
  ground_meet_covered ground_compose_covered read_vec read_slice sequenceStart sequenceTarget sequencePair
  sequence_start_eval sequence_target_eval sequence_pair_eval)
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

private def oriented (reverse : Bool) (value : table.RowValue) : table.RowValue :=
  if reverse then TableScan.reversedValue value else value

private def CopyRow (output : Slice table.Row) (converse : Bool) (row : table.Row) : Prop :=
  HasValue output.val (oriented converse row.value)

private theorem copy_has {output : Slice table.Row} {input : table.DemandRows} {converse : Bool}
    (covered : ∀ row ∈ input.rows.val, CopyRow output converse row)
    {value : table.RowValue} (seen : HasValue input.rows.val value) :
    HasValue output.val (oriented converse value) := by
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
  ∃ pair, row.value = .Ground pair ∧ AllGround other.rows.val ∧
    (Has other.rows.val pair → Has output.val pair)

private theorem meet_products {scope : ground.Scope} {snapshot : table.TableClaim}
    {output : Slice table.Row} {first second : table.DemandRows}
    (covered : ∀ row ∈ first.rows.val, MeetRow output second row)
    {lhs rhs : table.RowValue} (left : HasValue first.rows.val lhs)
    (right : HasValue second.rows.val rhs) :
    ProductCovered scope snapshot.arena output .Meet lhs rhs := by
  obtain ⟨row, member, rfl⟩ := left
  obtain ⟨pair, isGround, peers, deliver⟩ := covered row member
  obtain ⟨peer, present, rfl⟩ := right
  obtain ⟨other, peerGround⟩ := peers peer present
  rw [isGround, peerGround]
  apply ground_meet_covered
  intro same
  exact deliver ⟨peer, present, same.symm ▸ peerGround⟩

private theorem meet_comm {scope arena output first second}
    (covered : ProductCovered scope arena output .Meet first second) :
    ProductCovered scope arena output .Meet second first := by
  intro tape spell key M inputAt grounds disequality sorts distinct unique lhs rhs point both
  exact covered M inputAt grounds disequality sorts distinct unique rhs lhs ⟨both.2, both.1⟩

private def MeetAt (snapshot : table.TableClaim) (first second row : Usize)
    (output : Slice table.Row) (goal : Prop) : Prop :=
  ∃ left right, snapshot.demands.val[first.val]? = some left ∧
    snapshot.demands.val[second.val]? = some right ∧
    Checked left.rows.val row.val (MeetRow output right) ∧
    ((∀ row ∈ left.rows.val, MeetRow output right row) → goal)

private def MeetPair (scope : ground.Scope) (snapshot : table.TableClaim)
    (output : Slice table.Row) (first second : table.Row) : Prop :=
  ProductCovered scope snapshot.arena output .Meet first.value second.value

private def ProductMeetAt (scope : ground.Scope) (snapshot : table.TableClaim)
    (left right row : Usize) (peer : Option Usize) (output : Slice table.Row) (goal : Prop) : Prop :=
  ∃ first second, snapshot.demands.val[left.val]? = some first ∧
    snapshot.demands.val[right.val]? = some second ∧
    Checked first.rows.val row.val (fun a => ∀ b ∈ second.rows.val, MeetPair scope snapshot output a b) ∧
    (match peer with
      | none => True
      | some position => ∃ current, first.rows.val[row.val]? = some current ∧
          Checked second.rows.val position.val (MeetPair scope snapshot output current)) ∧
    ((∀ a ∈ first.rows.val, ∀ b ∈ second.rows.val, MeetPair scope snapshot output a b) → goal)

private def JoinPair (scope : ground.Scope) (snapshot : table.TableClaim)
    (output : table.DemandRows) (reverse : Bool) (outer inner : table.Row) : Prop :=
  ProductCovered scope snapshot.arena output.rows.deref .Compose
    (if reverse then inner.value else outer.value) (if reverse then outer.value else inner.value)

private def JoinRow (scope : ground.Scope) (snapshot : table.TableClaim) (output : table.DemandRows)
    (inner : Usize) (reverse : Bool) (outer : table.Row) : Prop :=
  ∃ rows, selected snapshot (sequenceTarget output.demand inner outer.value reverse) = some rows ∧
    ∀ row ∈ rows.val, JoinPair scope snapshot output reverse outer row

private def BucketAt (scope : ground.Scope) (snapshot : table.TableClaim) (output : table.DemandRows)
    (inner : Usize) (reverse : Bool) (outer : table.Row) (cursor : Usize × Usize) : Prop :=
  ∃ entry, snapshot.demands.val[cursor.1.val]? = some entry ∧
    entry.demand = sequenceTarget output.demand inner outer.value reverse ∧
    Checked entry.rows.val cursor.2.val (JoinPair scope snapshot output reverse outer)

private def JoinAt (scope : ground.Scope) (snapshot : table.TableClaim) (outer inner : Usize)
    (reverse : Bool) (row : Usize) (bucket : Option (Usize × Usize)) (output : table.DemandRows)
    (goal : Prop) : Prop :=
  ∃ input, snapshot.demands.val[outer.val]? = some input ∧
    Checked input.rows.val row.val (JoinRow scope snapshot output inner reverse) ∧
    (match bucket with
      | none => True
      | some cursor => ∃ current, input.rows.val[row.val]? = some current ∧
          BucketAt scope snapshot output inner reverse current cursor) ∧
    ((∀ row ∈ input.rows.val, JoinRow scope snapshot output inner reverse row) → goal)

private def RefutingSeed (scope : ground.Scope) (snapshot : table.TableClaim)
    (demand : Usize) (evidence : table.DemandKey → Prop) : Prop :=
  ∃ (entry : table.DemandRows) (left right : Usize) (window : source.Window),
    snapshot.demands.val[demand.val]? = some entry ∧
    scope.input.instructions.val[entry.demand.instruction.val]? = some (.Span left right window) ∧
    evidence entry.demand

private def ScanAt (scope : ground.Scope) (snapshot : table.TableClaim) : table.Scan → Prop
  | .Closure position => Prefix scope snapshot position
  | .RefuteSeed demand clash _ pair first => Prefix scope snapshot demand ∧
      RefutingSeed scope snapshot demand
        (fun key => TableScan.SeedRefutationAt scope.input snapshot key clash pair first)
  | .RefuteSort demand probe => Prefix scope snapshot demand ∧
      RefutingSeed scope snapshot demand (fun key => TableScan.SortRefutationAt scope snapshot.arena key probe)
  | .Copy demand source row next converse => Prefix scope snapshot demand ∧
      Local scope snapshot demand (fun entry => CopyAt snapshot source row next converse entry.rows.deref)
  | .Meet demand first second row => Prefix scope snapshot demand ∧
      Local scope snapshot demand (fun entry => MeetAt snapshot first second row entry.rows.deref)
  | .ProductMeet demand left right row peer => Prefix scope snapshot demand ∧
      Local scope snapshot demand (fun entry => ProductMeetAt scope snapshot left right row peer entry.rows.deref)
  | .Join demand outer inner reverse row bucket => Prefix scope snapshot demand ∧
      Local scope snapshot demand (JoinAt scope snapshot outer inner reverse row bucket)
  | .Accepted => Complete scope snapshot
  | .Rejected => True
  | _ => False

private def ProductAt (scope : ground.Scope) (snapshot : table.TableClaim) (replay : table.Replay)
    (scan : table.Scan) : Prop :=
  ∃ cursor output op first second,
    TableProductKernel.At scope snapshot replay cursor scan output op first second ∧
    (ProductCovered scope snapshot.arena output op first second →
      ∀ after, cursor.resume = .ok after → ScanAt scope snapshot after)

private def SeedGuardsAt (scope : ground.Scope) (snapshot : table.TableClaim)
    (replay : table.Replay) (demand : Usize) (scan : table.Scan) : Prop :=
  Prefix scope snapshot demand ∧
    RefutingSeed scope snapshot demand (fun key => TableSeedGuards.At scope snapshot key demand replay scan)

/-- Live closure cursors retain coverage and any pending native check. -/
def At (scope : ground.Scope) (snapshot : table.TableClaim) (replay : table.Replay)
    (scan : table.Scan) : Prop :=
  match scan with
  | .CloseProduct .. | .CompareProduct .. | .RefuteProduct .. | .CompareGuard .. | .ReduceProductSort .. =>
      ProductAt scope snapshot replay scan
  | .ReadSeedGuards demand .. | .ReduceSeedGuards demand .. | .CheckRestrictedSeed demand .. =>
      SeedGuardsAt scope snapshot replay demand scan
  | _ => ScanAt scope snapshot scan

private theorem scan_at {scope snapshot replay scan} (checked : ScanAt scope snapshot scan) :
    At scope snapshot replay scan := by
  cases scan <;> first | exact checked | exact checked.elim

private theorem guards_at {scope snapshot replay demand scan}
    (checked : SeedGuardsAt scope snapshot replay demand scan) : At scope snapshot replay scan := by
  rcases checked with ⟨prior, entry, left, right, window, stored, declared, running⟩
  cases scan <;> try exact running.elim
  all_goals
    have same := running.1
    subst demand
    exact ⟨prior, entry, left, right, window, stored, declared, running⟩

theorem initial (scope : ground.Scope) (snapshot : table.TableClaim) (replay : table.Replay) :
    At scope snapshot replay (.Closure 0#usize) :=
  Checked.empty _ _

private theorem add_one {i next : Usize} (called : (i + 1#usize : Result Usize) = .ok next) :
    next.val = i.val + 1 := by
  have exact := UScalar.add_equiv i 1#usize
  rw [called] at exact
  exact exact.2.1

private theorem extend_prefix {scope : ground.Scope} {snapshot : table.TableClaim}
    {position next : Usize} (prior : Prefix scope snapshot position) {entry : table.DemandRows}
    (stored : snapshot.demands.val[position.val]? = some entry)
    (covered : DemandCovered scope snapshot entry) (advanced : next.val = position.val + 1) :
    Prefix scope snapshot next := by
  change Checked snapshot.demands.val next.val (DemandCovered scope snapshot)
  rw [advanced]
  exact prior.extend stored covered

private theorem advance_demand {scope : ground.Scope} {snapshot : table.TableClaim}
    {position : Usize} (prior : Prefix scope snapshot position) {entry : table.DemandRows}
    (stored : snapshot.demands.val[position.val]? = some entry)
    (covered : DemandCovered scope snapshot entry) {after : table.Scan}
    (called : (do let next ← position + 1#usize; ok (.Closure next : table.Scan)) =
      .ok after) : ScanAt scope snapshot after := by
  obtain ⟨next, advanced, returned⟩ := returnedBind called
  obtain rfl := (Result.ok_injective returned).symm
  exact extend_prefix prior stored covered (add_one advanced)

private theorem begin_seed_refutation {scope : ground.Scope} {snapshot : table.TableClaim}
    {demand left right : Usize} {window : source.Window} {entry : table.DemandRows} {after : table.Scan}
    (prior : Prefix scope snapshot demand)
    (stored : snapshot.demands.val[demand.val]? = some entry)
    (declared : scope.input.instructions.val[entry.demand.instruction.val]? = some (.Span left right window))
    (called : table.begin_seed_refutation scope snapshot demand = .ok after) :
    ScanAt scope snapshot after := by
  rcases TableScan.seed_refutation_opened stored called with
    rfl | ⟨clash, position, pair, rfl, tracked⟩
  · trivial
  · exact ⟨prior, entry, left, right, window, stored, declared, tracked⟩

private theorem check_sort_refutation {scope : ground.Scope} {snapshot : table.TableClaim}
    {demand : Usize} {probe : table.SortProbe} {after : table.Scan}
    (prior : ScanAt scope snapshot (.RefuteSort demand probe))
    (called : table.check_sort_refutation scope demand probe = .ok after) :
    ScanAt scope snapshot after := by
  obtain ⟨done, entry, left, right, window, stored, declared, tracked⟩ := prior
  rcases TableScan.sort_refutation_step (snapshot := snapshot) (entry := entry) tracked called with
    rfl | ⟨nextProbe, rfl, traced⟩ | ⟨next, rfl, moved, refuted⟩
  · trivial
  · exact ⟨done, entry, left, right, window, stored, declared, traced⟩
  · exact extend_prefix done stored ⟨.Span left right window, declared, .inr (.inr (.inl refuted))⟩ moved

private theorem check_seed_refutation {scope : ground.Scope} {snapshot : table.TableClaim}
    {demand clash position : Usize} {pair : table.PatternPair} {first : Option table.PatternPair}
    {after : table.Scan}
    (prior : ScanAt scope snapshot (.RefuteSeed demand clash position pair first))
    (called : table.check_seed_refutation scope snapshot demand clash position pair first = .ok after) :
    ScanAt scope snapshot after := by
  obtain ⟨done, entry, left, right, window, stored, declared, tracked⟩ := prior
  rcases TableScan.seed_refutation_step (entry := entry) tracked called with
    rfl | ⟨next, nextPair, saved, rfl, traced⟩ | ⟨probe, rfl, traced⟩ | ⟨next, rfl, moved, refuted⟩
  · trivial
  · exact ⟨done, entry, left, right, window, stored, declared, traced⟩
  · exact ⟨done, entry, left, right, window, stored, declared, traced⟩
  · exact extend_prefix done stored ⟨.Span left right window, declared, .inr (.inl refuted)⟩ moved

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
    {converse : Bool} {after : table.Scan}
    (prior : ScanAt scope snapshot (.Copy demand source row next converse))
    (called : table.check_copy snapshot demand source row next converse = .ok after) :
    ScanAt scope snapshot after := by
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
    have transformed : (if converse then sourceRow.value.converse else .ok sourceRow.value) =
        .ok (oriented converse sourceRow.value) := by
      cases converse <;> simp [oriented, TableScan.reversed_eval]
    simp only [transformed, bind_ok, demand_index stored] at called
    obtain ⟨test, tested, resumed⟩ := returnedBind called
    cases test with
    | false =>
      obtain rfl := (Result.ok_injective resumed).symm
      trivial
    | true =>
      obtain ⟨nextRow, advanced, returned⟩ := returnedBind resumed
      obtain rfl := (Result.ok_injective returned).symm
      have valid : CopyRow output.rows.deref converse sourceRow :=
        (contains_value_at (sorted_rows rowsAt stored) tested).mp rfl
      exact ⟨done, output, instruction, stored, declared, input, inputAt,
        (add_one advanced).symm ▸ scan.extend found valid, finish⟩

private theorem check_meet {scope : ground.Scope} {snapshot : table.TableClaim}
    (rowsAt : RowsAt snapshot) {demand first second row : Usize} {after : table.Scan}
    (prior : ScanAt scope snapshot (.Meet demand first second row))
    (called : table.check_meet snapshot demand first second row = .ok after) :
    ScanAt scope snapshot after := by
  obtain ⟨done, output, instruction, stored, declared, left, right, leftAt, rightAt, scan, finish⟩ := prior
  simp only [table.check_meet, demand_index leftAt, bind_ok, read_vec] at called
  cases found : left.rows.val[row.val]? with
  | none =>
    rw [found] at called
    exact advance_demand done stored ⟨instruction, declared, finish (scan.all found)⟩ called
  | some sourceRow =>
    rw [found] at called
    cases kind : sourceRow.value with
    | Span span reverseSpan =>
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
              ok (.Meet demand first second nextRow : table.Scan)) = .ok after) :
            ScanAt scope snapshot after := by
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

private theorem product_at {scope snapshot replay cursor scan output op first second}
    (checked : TableProductKernel.At scope snapshot replay cursor scan output op first second)
    (finish : ProductCovered scope snapshot.arena output op first second →
      ∀ resumed, cursor.resume = .ok resumed → ScanAt scope snapshot resumed) :
    At scope snapshot replay scan := by
  have pending : ProductAt scope snapshot replay scan := ⟨cursor, output, op, first, second, checked, finish⟩
  cases scan <;> first | exact pending | cases checked

private theorem open_product {scope snapshot replay cursor demand entry compose first second after}
    (rowsAt : RowsAt snapshot) (replayAt : TableReplay.ReplayAt scope snapshot replay)
    (position : cursor.demand = .ok demand) (read : snapshot.demands.val[demand.val]? = some entry)
    (called : table.begin_product scope snapshot replay cursor compose first second = .ok after)
    (finish : ProductCovered scope snapshot.arena entry.rows.deref
      (if compose then .Compose else .Meet) first second →
      ∀ resumed, cursor.resume = .ok resumed → ScanAt scope snapshot resumed) :
    At scope snapshot replay after := by
  rcases TableProductKernel.opened replayAt position read
      (by simpa only [deref_list] using sorted_rows rowsAt read) called with checking | rfl
  · exact product_at checking finish
  · trivial

private theorem check_join {scope : ground.Scope} {snapshot : table.TableClaim} {replay : table.Replay}
    (rowsAt : RowsAt snapshot) (replayAt : TableReplay.ReplayAt scope snapshot replay)
    {demand outer inner row : Usize} {reverse : Bool}
    {bucket : Option (Usize × Usize)} {after : table.Scan}
    (prior : ScanAt scope snapshot (.Join demand outer inner reverse row bucket))
    (called : table.check_join scope snapshot replay demand outer inner reverse row bucket = .ok after) :
    At scope snapshot replay after := by
  obtain ⟨done, output, instruction, stored, declared, input, inputAt, scan, active, finish⟩ := prior
  simp only [table.check_join, demand_index inputAt, bind_ok, read_vec] at called
  cases found : input.rows.val[row.val]? with
  | none =>
    rw [found] at called
    exact scan_at (advance_demand done stored ⟨instruction, declared, finish (scan.all found)⟩ called)
  | some sourceRow =>
    rw [found] at called
    have stepBucket {source cursor : Usize} {rhs : table.DemandRows}
        (located : snapshot.demands.val[source.val]? = some rhs)
        (key : rhs.demand = sequenceTarget output.demand inner sourceRow.value reverse)
        (checked : Checked rhs.rows.val cursor.val (JoinPair scope snapshot output reverse sourceRow))
        (continued : (do
          match rhs.rows.val[cursor.val]? with
          | none =>
            let next ← row + 1#usize
            ok (.Join demand outer inner reverse next none : table.Scan)
          | some candidate =>
            let outerGround ← sourceRow.value.ground
            let innerGround ← candidate.value.ground
            let product := do
              let (first, second) ←
                if reverse then ok (candidate.value, sourceRow.value) else ok (sourceRow.value, candidate.value)
              table.begin_product scope snapshot replay (.Join demand outer inner reverse row source cursor)
                true first second
            match outerGround with
            | none => product
            | some a =>
              match innerGround with
              | none => product
              | some b =>
                let covered ← table.contains output.rows.deref (sequencePair a b reverse)
                if covered then
                  let next ← cursor + 1#usize
                  ok (.Join demand outer inner reverse row (some (source, next)) : table.Scan)
                else ok .Rejected) = .ok after) :
        At scope snapshot replay after := by
      cases read : rhs.rows.val[cursor.val]? with
      | none =>
        rw [read] at continued
        obtain ⟨next, moved, returned⟩ := returnedBind continued
        obtain rfl := (Result.ok_injective returned).symm
        have here : JoinRow scope snapshot output inner reverse sourceRow :=
          ⟨rhs.rows.deref, stored_selected rowsAt located key, fun candidate member =>
            checked.all read candidate (by simpa only [deref_list] using member)⟩
        exact ⟨done, output, instruction, stored, declared, input, inputAt,
          (add_one moved).symm ▸ scan.extend found here, trivial, finish⟩
      | some candidate =>
        rw [read] at continued
        have advance (covers : JoinPair scope snapshot output reverse sourceRow candidate)
            {resumed : table.Scan}
            (next : (do let following ← cursor + 1#usize
                        ok (.Join demand outer inner reverse row (some (source, following)) : table.Scan)) =
              .ok resumed) : ScanAt scope snapshot resumed := by
          obtain ⟨following, moved, returned⟩ := returnedBind next
          obtain rfl := (Result.ok_injective returned).symm
          exact ⟨done, output, instruction, stored, declared, input, inputAt, scan,
            ⟨sourceRow, found, rhs, located, key, (add_one moved).symm ▸ checked.extend read covers⟩,
            finish⟩
        have symbolics
            (opened : (if reverse then
              table.begin_product scope snapshot replay (.Join demand outer inner reverse row source cursor)
                true candidate.value sourceRow.value
            else table.begin_product scope snapshot replay (.Join demand outer inner reverse row source cursor)
                true sourceRow.value candidate.value) = .ok after) :
            At scope snapshot replay after := by
          cases reverse <;> (apply open_product rowsAt replayAt rfl stored (by simpa using opened))
          all_goals
            intro covers _ next
            exact advance covers next
        cases x : sourceRow.value <;> cases y : candidate.value <;>
          simp only [x, y, table.RowValue.ground, bind_tc_eq, bind_ok] at continued
        all_goals try exact symbolics (by simpa only [x, y, bind_tc_eq] using continued)
        obtain ⟨test, tested, next⟩ := returnedBind continued
        cases test with
        | false =>
          obtain rfl := (Result.ok_injective next).symm
          trivial
        | true =>
          apply scan_at (advance ?_ next)
          have present := (contains_at (sorted_rows rowsAt stored) tested).mp rfl
          cases reverse <;> simp [JoinPair, x, y] <;>
            apply ground_compose_covered <;>
            simpa [sequencePair] using present
    cases bucket with
    | none =>
      simp only [demand_index stored, sequence_target_eval, bind_ok] at called
      obtain ⟨lookup, located, next⟩ := returnedBind called
      cases lookup with
      | none =>
        obtain rfl := (Result.ok_injective next).symm
        trivial
      | some source =>
        obtain ⟨rhs, readAt, matched⟩ := TableLookup.find_entry_at located
        apply stepBucket (cursor := 0#usize) readAt matched (Checked.empty _ _)
        simp only [demand_index readAt, sequence_pair_eval, bind_ok] at next
        cases reverse <;> simp [bind_tc_eq] at next ⊢ <;>
          with_unfolding_all exact next
    | some cursor =>
      obtain ⟨source, position⟩ := cursor
      obtain ⟨current, currentAt, rhs, readAt, matched, checked⟩ := active
      obtain rfl := Option.some.inj (currentAt.symm.trans found)
      apply stepBucket (source := source) (cursor := position) readAt matched checked
      obtain ⟨loaded, loadedAt, continuation⟩ := returnedBind called
      obtain rfl := Result.ok_injective ((demand_index readAt).symm.trans loadedAt)
      simp only [demand_index stored, sequence_pair_eval, bind_ok] at continuation
      cases reverse <;> simp [bind_tc_eq] at continuation ⊢ <;>
        with_unfolding_all exact continuation

set_option maxHeartbeats 400000 in
private theorem check_product_meet {scope : ground.Scope} {snapshot : table.TableClaim}
    {replay : table.Replay} (rowsAt : RowsAt snapshot)
    (replayAt : TableReplay.ReplayAt scope snapshot replay) {demand left right row : Usize}
    {peer : Option Usize} {after : table.Scan}
    (prior : ScanAt scope snapshot (.ProductMeet demand left right row peer))
    (called : table.check_product_meet scope snapshot replay demand left right row peer = .ok after) :
    At scope snapshot replay after := by
  obtain ⟨done, output, instruction, stored, declared, lhs, rhs, lhsAt, rhsAt, scan, active, finish⟩ := prior
  simp only [table.check_product_meet, demand_index lhsAt, demand_index rhsAt, bind_ok, read_vec] at called
  cases found : lhs.rows.val[row.val]? with
  | none =>
    rw [found] at called
    exact scan_at (advance_demand done stored ⟨instruction, declared, finish (scan.all found)⟩ called)
  | some first =>
    rw [found] at called
    have stepPeer {cursor : Usize}
        (checked : Checked rhs.rows.val cursor.val (MeetPair scope snapshot output.rows.deref first))
        (continued : (do
          match rhs.rows.val[cursor.val]? with
          | none => let next ← row + 1#usize; ok (.ProductMeet demand left right next none : table.Scan)
          | some second =>
            table.begin_product scope snapshot replay (.Meet demand left right row cursor)
              false first.value second.value) = .ok after) : At scope snapshot replay after := by
      cases read : rhs.rows.val[cursor.val]? with
      | none =>
        rw [read] at continued
        obtain ⟨next, moved, returned⟩ := returnedBind continued
        obtain rfl := (Result.ok_injective returned).symm
        exact ⟨done, output, instruction, stored, declared, lhs, rhs, lhsAt, rhsAt,
          (add_one moved).symm ▸ scan.extend found (checked.all read), trivial, finish⟩
      | some second =>
        rw [read] at continued
        apply open_product rowsAt replayAt rfl stored continued
        intro covers _ next
        obtain ⟨following, moved, returned⟩ := returnedBind next
        obtain rfl := (Result.ok_injective returned).symm
        exact ⟨done, output, instruction, stored, declared, lhs, rhs, lhsAt, rhsAt, scan,
          ⟨first, found, (add_one moved).symm ▸ checked.extend read covers⟩, finish⟩
    cases peer with
    | some cursor =>
      obtain ⟨current, atFirst, checked⟩ := active
      obtain rfl := Option.some.inj (atFirst.symm.trans found)
      apply stepPeer (cursor := cursor) checked
      cases peerAt : rhs.rows.val[cursor.val]? <;>
        simp only [peerAt] at called ⊢ <;>
        with_unfolding_all exact called
    | none =>
      simp only [demand_index stored, bind_ok] at called
      cases value : first.value with
      | Span span reverseSpan =>
        simp only [value, table.RowValue.ground, bind_ok] at called
        apply stepPeer (cursor := 0#usize) (Checked.empty _ _)
        cases peerAt : rhs.rows.val[(0#usize).val]? <;>
          simp only [peerAt, value] at called ⊢ <;>
          with_unfolding_all exact called
      | Ground pair =>
        simp only [value, table.RowValue.ground, bind_ok] at called
        obtain ⟨test, tested, rest⟩ := returnedBind called
        have resume
            (deliver : Has rhs.rows.deref.val pair → Has output.rows.deref.val pair)
            (continued : (do
              let cursor ← table.first_span rhs.rows.deref
              match rhs.rows.val[cursor.val]? with
              | none => let next ← row + 1#usize; ok (.ProductMeet demand left right next none : table.Scan)
              | some second =>
                table.begin_product scope snapshot replay (.Meet demand left right row cursor)
                  false (.Ground pair) second.value) = .ok after) :
            At scope snapshot replay after := by
          obtain ⟨cursor, placed, finished⟩ := returnedBind continued
          have cut := TableScan.first_span_at (sorted_rows rowsAt rhsAt) placed
          apply stepPeer (cursor := cursor) ?_ (by simpa only [value] using finished)
          intro i second earlier read
          have readSlice : rhs.rows.deref.val[i]? = some second := by simpa only [deref_list] using read
          obtain ⟨other, ground⟩ := (cut.2 i second readSlice).mp earlier
          rw [MeetPair, value, ground]
          apply ground_meet_covered
          intro same
          exact deliver ⟨second, List.mem_of_getElem? readSlice, same.symm ▸ ground⟩
        cases test with
        | false =>
          apply resume (fun present =>
            (Bool.false_ne_true ((contains_at (sorted_rows rowsAt rhsAt) tested).mpr present)).elim)
          obtain ⟨cursor, placed, finished⟩ := returnedBind rest
          simp only [bind_tc_eq, placed, bind_ok]
          cases peerAt : rhs.rows.val[cursor.val]? <;>
            simp only [peerAt] at finished ⊢ <;>
            with_unfolding_all exact finished
        | true =>
          obtain ⟨covered, checked, continued⟩ := returnedBind rest
          cases covered with
          | false =>
            obtain rfl := (Result.ok_injective continued).symm
            trivial
          | true =>
            apply resume (fun _ => (contains_at (sorted_rows rowsAt stored) checked).mp rfl)
            obtain ⟨cursor, placed, finished⟩ := returnedBind continued
            simp only [bind_tc_eq, placed, bind_ok]
            cases peerAt : rhs.rows.val[cursor.val]? <;>
              simp only [peerAt] at finished ⊢ <;>
              with_unfolding_all exact finished

private theorem begin_copy {scope : ground.Scope} {snapshot : table.TableClaim}
    (rowsAt : RowsAt snapshot) {position : Usize} {sourceKey : table.DemandKey} {converse : Bool}
    (prior : Prefix scope snapshot position) {entry : table.DemandRows}
    {instruction : source.Instruction}
    (stored : snapshot.demands.val[position.val]? = some entry)
    (declared : scope.input.instructions.val[entry.demand.instruction.val]? = some instruction)
    (covered : ∀ input : table.DemandRows, selected snapshot sourceKey = some input.rows.deref →
      (∀ row ∈ input.rows.val, CopyRow entry.rows.deref converse row) →
      Coverage scope snapshot entry.demand entry.rows.deref instruction)
    {after : table.Scan}
    (called : table.begin_copy snapshot position sourceKey converse = .ok after) :
    ScanAt scope snapshot after := by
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
    {left right : table.DemandKey} {after : table.Scan}
    {continueWith : Usize → Usize → Option Usize → Result table.Scan}
    (called : (do
      let first ← table.find_demand snapshot.demands.deref left
      match first with
      | none => ok (.Rejected : table.Scan)
      | some a =>
        let second ← table.find_demand snapshot.demands.deref right
        match second with
        | none => ok .Rejected
        | some b => continueWith a b second) = .ok after)
    (resume : ∀ (a b : Usize) (first second : table.DemandRows),
      snapshot.demands.val[a.val]? = some first → first.demand = left →
      snapshot.demands.val[b.val]? = some second → second.demand = right →
      continueWith a b (some b) = .ok after → ScanAt scope snapshot after) :
    ScanAt scope snapshot after := by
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
    {replay : table.Replay} (replayAt : TableReplay.ReplayAt scope snapshot replay)
    {after : table.Scan} (called : table.begin_closure scope snapshot position replay = .ok after) :
    At scope snapshot replay after := by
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
      | Zero => exact scan_at (advance_demand prior stored ⟨.Zero, declared, trivial⟩ called)
      | Span a b guards =>
        have arena_at : (match snapshot.arena with
            | none => ok (none, none)
            | some _ => ok (snapshot.arena, snapshot.arena)) =
            .ok (snapshot.arena, snapshot.arena) := by
          cases snapshot.arena <;> rfl
        obtain ⟨⟨kept, arena⟩, borrowed, called⟩ := returnedBind called
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (borrowed.symm.trans arena_at))
        obtain ⟨seed, computed, continuation⟩ := returnedBind called
        have refute (ran : table.begin_seed_refutation scope snapshot position = .ok after) :
            At scope snapshot replay after :=
          scan_at (begin_seed_refutation prior stored declared ran)
        cases seed with
        | Unsupported =>
          cases first : output.rows.val[(0#usize).val]? with
          | none =>
            rw [first] at continuation
            obtain ⟨clash, _, checked⟩ := returnedBind continuation
            cases clash with
            | none =>
              have opened : table.begin_seed_guards scope output.demand position replay = .ok after := by
                with_unfolding_all exact checked
              rcases TableSeedGuards.opened replayAt opened with tracked | rfl
              · exact guards_at ⟨prior, output, a, b, guards, stored, declared, tracked⟩
              · trivial
            | some _ =>
              exact refute (by with_unfolding_all exact checked)
          | some row =>
            rw [first] at continuation
            cases value : row.value with
            | Ground pair =>
              simp only [value] at continuation
              exact refute continuation
            | Span span reverseSpan =>
              cases reverseSpan
              · simp only [value] at continuation
                exact scan_at (advance_demand prior stored ⟨.Span a b guards, declared, .inl ⟨.Unsupported,
                  computed, span, row, by simpa only [Runtime.Term.deref_list] using List.mem_of_getElem? first,
                  value⟩⟩ continuation)
              · simp only [value] at continuation
                exact refute continuation
        | Empty =>
          exact scan_at (advance_demand prior stored
            ⟨.Span a b guards, declared, .inl ⟨.Empty, computed, trivial⟩⟩ continuation)
        | Pair x y =>
          obtain ⟨covered, tested, next⟩ := returnedBind continuation
          cases covered with
          | false => exact refute next
          | true => exact scan_at (advance_demand prior stored ⟨.Span a b guards, declared, .inl ⟨
              .Pair x y, computed, (contains_at (sorted_rows rowsAt stored) tested).mp rfl⟩⟩ next)
      | Conv body =>
        apply scan_at
        simp only [table.DemandKey.converse_at, bind_ok] at called
        apply begin_copy rowsAt prior stored declared (called := called)
        intro input selectedAt scanned
        exact ⟨input.rows.deref, selectedAt,
          fun _ seen => by
            simpa only [oriented, ite_true] using
              copy_has scanned (by simpa only [Runtime.Term.deref_list] using seen)⟩
      | Call definition =>
        apply scan_at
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
            copy_has scanned (by simpa only [Runtime.Term.deref_list] using seen)⟩
      | Or left right =>
        apply scan_at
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
        · exact copy_has firstScan (by simpa only [Runtime.Term.deref_list] using fromFirst)
        · exact copy_has secondScan (by simpa only [Runtime.Term.deref_list] using fromSecond)
      | And left right =>
        apply scan_at
        simp only [table.DemandKey.at, bind_ok] at called
        apply two_sources (scope := scope) (left := ⟨left, output.demand.left, output.demand.right⟩)
          (right := ⟨right, output.demand.left, output.demand.right⟩) called
        intro a b first second firstAt firstKey secondAt secondKey continued
        simp only [demand_index firstAt, demand_index secondAt, bind_ok] at continued
        have selectedLeft := stored_selected rowsAt firstAt firstKey
        have selectedRight := stored_selected rowsAt secondAt secondKey
        have product (returned : ok (.ProductMeet position a b 0#usize none : table.Scan) = .ok after) :
            ScanAt scope snapshot after := by
          obtain rfl := (Result.ok_injective returned).symm
          refine ⟨prior, output, .And left right, stored, declared, first, second, firstAt, secondAt,
            Checked.empty _ _, trivial, fun scanned => ⟨first.rows.deref, second.rows.deref,
              selectedLeft, selectedRight, ?_⟩⟩
          rintro _ _ ⟨lhs, lm, rfl⟩ ⟨rhs, rm, rfl⟩
          exact scanned lhs (by simpa only [deref_list] using lm) rhs (by simpa only [deref_list] using rm)
        have ground (returned : (if first.rows.len ≤ second.rows.len then
              ok (.Meet position a b 0#usize : table.Scan)
            else ok (.Meet position b a 0#usize : table.Scan)) = .ok after) :
            ScanAt scope snapshot after := by
          split at returned
          · obtain rfl := (Result.ok_injective returned).symm
            refine ⟨prior, output, .And left right, stored, declared, first, second, firstAt, secondAt,
              Checked.empty _ _, fun scanned => ⟨first.rows.deref, second.rows.deref,
                selectedLeft, selectedRight, ?_⟩⟩
            intro _ _ lhs rhs
            exact meet_products (snapshot := snapshot) scanned
              (by simpa only [deref_list] using lhs) (by simpa only [deref_list] using rhs)
          · obtain rfl := (Result.ok_injective returned).symm
            refine ⟨prior, output, .And left right, stored, declared, second, first, secondAt, firstAt,
              Checked.empty _ _, fun scanned => ⟨first.rows.deref, second.rows.deref,
                selectedLeft, selectedRight, ?_⟩⟩
            intro _ _ lhs rhs
            exact meet_comm (meet_products (snapshot := snapshot) scanned
              (by simpa only [deref_list] using rhs) (by simpa only [deref_list] using lhs))
        obtain ⟨_, _, next⟩ := returnedBind continued
        split at next
        · exact product (by with_unfolding_all exact next)
        · obtain ⟨_, _, next⟩ := returnedBind next
          split at next
          · exact product (by with_unfolding_all exact next)
          · exact ground (by with_unfolding_all exact next)
      | Seq left right =>
        apply scan_at
        obtain ⟨reverse, _, selectedSide⟩ := returnedBind called
        have resume (tested : (do
            let found ← table.find_demand snapshot.demands.deref
              (sequenceStart output.demand (if reverse then right else left) reverse)
            match found with
            | none => ok table.Scan.Rejected
            | some outer => ok (.Join position outer (if reverse then left else right) reverse
                0#usize none : table.Scan)) = .ok after) : ScanAt scope snapshot after := by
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
                stored_selected rowsAt inputAt inputKey, ?_⟩⟩
            rintro _ ⟨row, member, rfl⟩
            obtain ⟨rows, selectedInner, covered⟩ := scanned row
              (by simpa only [deref_list] using member)
            exact ⟨rows, selectedInner, fun _ ⟨candidate, seen, eq⟩ => eq ▸ covered candidate seen⟩
        apply resume
        cases reverse <;> simp [sequence_start_eval, bind_ok] at selectedSide ⊢ <;>
          with_unfolding_all exact selectedSide

private theorem advance_seed_guards {scope snapshot replay written before after demand}
    (replayAt : TableReplay.ReplayAt scope snapshot replay)
    (prior : SeedGuardsAt scope snapshot replay demand before)
    (executed : table.check_scan scope snapshot before replay = .ok (after, written)) :
    At scope snapshot written after ∧ TableReplay.ReplayAt scope snapshot written := by
  obtain ⟨done, entry, left, right, window, stored, declared, running⟩ := prior
  obtain ⟨kept, next | rfl | ⟨resumed, advanced, rfl, refuted⟩⟩ :=
    TableSeedGuards.step replayAt stored running executed
  · exact ⟨guards_at ⟨done, entry, left, right, window, stored, declared, next⟩, kept⟩
  · exact ⟨trivial, kept⟩
  · exact ⟨extend_prefix done stored ⟨.Span left right window, declared, .inr (.inr (.inr refuted))⟩
      (add_one advanced), kept⟩

private theorem advance_product {scope snapshot replay written before after}
    (replayAt : TableReplay.ReplayAt scope snapshot replay)
    (prior : ProductAt scope snapshot replay before)
    (executed : table.check_scan scope snapshot before replay = .ok (after, written)) :
    At scope snapshot written after ∧ TableReplay.ReplayAt scope snapshot written := by
  obtain ⟨cursor, output, op, first, second, checked, finish⟩ := prior
  obtain ⟨kept, next | rejected | ⟨resumed, covered⟩⟩ := TableProductKernel.step replayAt checked executed
  · exact ⟨product_at next finish, kept⟩
  · subst after
    exact ⟨trivial, kept⟩
  · exact ⟨scan_at (finish covered after resumed), kept⟩

theorem step_preserves {scope : ground.Scope} {snapshot : table.TableClaim}
    (rowsAt : RowsAt snapshot) {before after : table.Scan} {replay written : table.Replay}
    (replayAt : TableReplay.ReplayAt scope snapshot replay) (prior : At scope snapshot replay before)
    (executed : table.check_scan scope snapshot before replay = .ok (after, written)) :
    At scope snapshot written after ∧ TableReplay.ReplayAt scope snapshot written := by
  have read_result {run : Result table.Scan}
      (wrapped : (do let scan ← run; ok (scan, replay)) = .ok (after, written)) :
      run = .ok after ∧ written = replay := by
    obtain ⟨actual, read, returned⟩ := returnedBind wrapped
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
    exact ⟨read, rfl⟩
  cases before with
  | Initial | Fact _ | Produce _ _ _ _ | Compare _ _ _ | Record _ _ _ | Row _ _ | RowsDone => exact prior.elim
  | Closure position =>
    obtain ⟨run, rfl⟩ := read_result executed
    exact ⟨begin_closure rowsAt (position := position) prior replayAt run, replayAt⟩
  | RefuteSeed demand clash position pair first =>
    obtain ⟨run, rfl⟩ := read_result executed
    exact ⟨scan_at (check_seed_refutation (demand := demand) (clash := clash)
      (position := position) (pair := pair) (first := first) prior run), replayAt⟩
  | RefuteSort demand probe =>
    obtain ⟨run, rfl⟩ := read_result executed
    exact ⟨scan_at (check_sort_refutation (demand := demand) (probe := probe) prior run), replayAt⟩
  | ReadSeedGuards demand _ _ | ReduceSeedGuards demand _ _ | CheckRestrictedSeed demand _ =>
    exact advance_seed_guards (demand := demand) replayAt prior executed
  | Copy demand source row next converse =>
    obtain ⟨run, rfl⟩ := read_result executed
    exact ⟨scan_at (check_copy rowsAt (demand := demand) (source := source) (row := row) (next := next)
      (converse := converse) prior run), replayAt⟩
  | Meet demand first second row =>
    obtain ⟨run, rfl⟩ := read_result executed
    exact ⟨scan_at (check_meet rowsAt (demand := demand) (first := first) (second := second) (row := row)
      prior run), replayAt⟩
  | ProductMeet demand left right row peer =>
    obtain ⟨run, rfl⟩ := read_result executed
    exact ⟨check_product_meet rowsAt replayAt (demand := demand) (left := left) (right := right)
      (row := row) (peer := peer) prior run, replayAt⟩
  | Join demand outer inner reverse row bucket =>
    obtain ⟨run, rfl⟩ := read_result executed
    exact ⟨check_join rowsAt replayAt (demand := demand) (outer := outer) (inner := inner) (reverse := reverse)
      (row := row) (bucket := bucket) prior run, replayAt⟩
  | CloseProduct _ _ _ _ | CompareProduct _ _ | RefuteProduct _ _ _ _ | CompareGuard _ _ _ _ | ReduceProductSort _ _ _ =>
    exact advance_product replayAt prior executed
  | Accepted | Rejected =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective executed)
    exact ⟨prior, replayAt⟩

end RwLogVerified.TableClosure
