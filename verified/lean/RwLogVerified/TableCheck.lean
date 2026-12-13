import RwLogVerified.TableClosure
import RwLogVerified.TableSpanCompare
import RwLogVerified.TableWork

/-! Invariants for the live fact, row, and closure phases of the table checker. -/

namespace RwLogVerified.TableCheck

open Aeneas Aeneas.Std Result rwlog_certificate
open SourceCertificate (returnedBind)
open TableScan (ValueBefore Sorted RowProof RowsAt MatchesValue FactEvidence
  value_equal_eval value_less_eval read_vec read_slice row_read)
open TableLookup (key_equal_eval key_less_eval)
open Runtime.Term (deref_list)

private def Prefix {α : Type} (entries : List α) (good : Nat → α → Prop) (stop : Nat) : Prop :=
  ∀ i entry, i < stop → entries[i]? = some entry → good i entry

private theorem prefix_initial {α : Type} (entries : List α) (good : Nat → α → Prop) :
    Prefix entries good 0 := by
  intro i _ inside
  omega

private theorem prefix_push {α : Type} {entries : List α} {good : Nat → α → Prop}
    {i : Nat} {entry : α} (checked : Prefix entries good i)
    (read : entries[i]? = some entry) (valid : good i entry) : Prefix entries good (i + 1) := by
  intro j candidate inside found
  by_cases previous : j < i
  · exact checked j candidate previous found
  · obtain rfl : j = i := by omega
    obtain rfl := Option.some.inj (read.symm.trans found)
    exact valid

private def Adjacent {α : Type} (rel : α → α → Prop)
    (entries : List α) (i : Nat) (entry : α) : Prop :=
  ∀ earlier, 0 < i → entries[i - 1]? = some earlier → rel earlier entry

private theorem adjacent_sorted {α : Type} {rel : α → α → Prop}
    (trans : ∀ {a b c}, rel a b → rel b c → rel a c) {entries : List α}
    (checked : ∀ i entry, entries[i]? = some entry → Adjacent rel entries i entry) :
    entries.Pairwise rel := by
  apply List.pairwise_iff_getElem.mpr
  intro first second left right earlier
  induction second using Nat.strong_induction_on with
  | h second ih =>
    have previous : second - 1 < entries.length := by omega
    have edge := checked second _ (List.getElem?_eq_getElem right)
      _ (by omega) (List.getElem?_eq_getElem previous)
    by_cases consecutive : first = second - 1
    · subst first
      exact edge
    · exact trans (ih (second - 1) (by omega) previous (by omega)) edge

private def FactsPrefix (scope : ground.Scope) (snapshot : table.TableClaim) (stop : Nat) : Prop :=
  ∀ (i : Usize) fact, i.val < stop → snapshot.facts.val[i.val]? = some fact →
    FactEvidence scope snapshot.arena snapshot.facts i fact

private abbrev FactsAt (scope : ground.Scope) (snapshot : table.TableClaim) : Prop :=
  TableScan.CheckedFacts scope snapshot.arena snapshot.facts

private theorem facts_initial (scope : ground.Scope) (snapshot : table.TableClaim) :
    FactsPrefix scope snapshot 0 := by
  intro i _ inside
  omega

private theorem facts_push {scope : ground.Scope} {snapshot : table.TableClaim}
    {i : Usize} {fact : table.Fact} (checked : FactsPrefix scope snapshot i.val)
    (read : snapshot.facts.val[i.val]? = some fact)
    (valid : FactEvidence scope snapshot.arena snapshot.facts i fact) :
    FactsPrefix scope snapshot (i.val + 1) := by
  intro j candidate inside recorded
  by_cases previous : j.val < i.val
  · exact checked j candidate previous recorded
  · obtain rfl : j = i := UScalar.eq_of_val_eq (by omega)
    obtain rfl := Option.some.inj (read.symm.trans recorded)
    exact valid

private theorem facts_done {scope : ground.Scope} {snapshot : table.TableClaim} {i : Usize}
    (checked : FactsPrefix scope snapshot i.val)
    (noMore : snapshot.facts.val[i.val]? = none) : FactsAt scope snapshot := by
  intro j fact read
  have endAt := List.getElem?_eq_none_iff.mp noMore
  have inside := (List.getElem?_eq_some_iff.mp read).choose
  exact checked j fact (by omega) read

private def DemandOrder (a b : table.DemandRows) : Prop := TableLookup.Before a.demand b.demand

private def RowOrder (a b : table.Row) : Prop := ValueBefore a.value b.value

private def RowGood (snapshot : table.TableClaim) (entry : table.DemandRows)
    (j : Nat) (row : table.Row) : Prop :=
  (RowProof snapshot.facts.val entry.demand row ∧ MatchesValue entry.demand row.value) ∧
    Adjacent RowOrder entry.rows.val j row

private def EntryGood (snapshot : table.TableClaim) (demand : Nat) (entry : table.DemandRows) : Prop :=
  Adjacent DemandOrder snapshot.demands.val demand entry ∧
    Sorted entry.rows.val ∧ ∀ row ∈ entry.rows.val,
      RowProof snapshot.facts.val entry.demand row ∧ MatchesValue entry.demand row.value

private def DemandPrefix (snapshot : table.TableClaim) (demand : Nat) : Prop :=
  Prefix snapshot.demands.val (EntryGood snapshot) demand

private def InDemand (snapshot : table.TableClaim) (demand index : Nat) : Prop :=
  ∀ entry, snapshot.demands.val[demand]? = some entry →
    (0 < index → Adjacent DemandOrder snapshot.demands.val demand entry) ∧
    Prefix entry.rows.val (RowGood snapshot entry) index

private theorem row_initial (snapshot : table.TableClaim) (demand : Nat) :
    InDemand snapshot demand 0 := by
  intro entry _
  exact ⟨fun positive => (Nat.lt_irrefl 0 positive).elim, prefix_initial _ _⟩

private theorem entry_done {snapshot : table.TableClaim} {entry : table.DemandRows}
    {demand index : Nat} (order : Adjacent DemandOrder snapshot.demands.val demand entry)
    (checked : Prefix entry.rows.val (RowGood snapshot entry) index)
    (noMore : entry.rows.val[index]? = none) : EntryGood snapshot demand entry := by
  have complete (j : Nat) (row : table.Row) (read : entry.rows.val[j]? = some row) :
      RowGood snapshot entry j row := by
    have endAt := List.getElem?_eq_none_iff.mp noMore
    have fits := (List.getElem?_eq_some_iff.mp read).choose
    exact checked j row (by omega) read
  refine ⟨order, adjacent_sorted (rel := RowOrder) (fun ab bc => TableScan.value_before_trans ab bc)
    (fun i row read => (complete i row read).2), ?_⟩
  intro row member
  obtain ⟨j, inside, stored⟩ := List.mem_iff_getElem.mp member
  exact (complete j row (List.getElem?_eq_some_iff.mpr ⟨inside, stored⟩)).1

private theorem rows_done {snapshot : table.TableClaim} {demand : Nat}
    (checked : DemandPrefix snapshot demand) (noMore : snapshot.demands.val[demand]? = none) :
    RowsAt snapshot := by
  have complete (i : Nat) (entry : table.DemandRows)
      (read : snapshot.demands.val[i]? = some entry) : EntryGood snapshot i entry := by
    have endAt := List.getElem?_eq_none_iff.mp noMore
    have fits := (List.getElem?_eq_some_iff.mp read).choose
    exact checked i entry (by omega) read
  exact ⟨adjacent_sorted (rel := DemandOrder) (fun ab bc => TableLookup.before_trans ab bc)
    (fun i entry read => (complete i entry read).1), fun i entry read => (complete i entry read).2⟩

private theorem value_added {i next : Usize} (executed : (i + 1#usize : Result Usize) = .ok next) :
    next.val = i.val + 1 := by
  have exactNext := UScalar.add_equiv i 1#usize
  rw [executed] at exactNext
  exact exactNext.2.1

private theorem value_subtracted {i previous : Usize} (executed : (i - 1#usize : Result Usize) = .ok previous) :
    previous.val = i.val - 1 := by
  have exactPrevious := UScalar.sub_equiv i 1#usize
  rw [executed] at exactPrevious
  have sum := exactPrevious.2.1
  change i.val = previous.val + 1 at sum
  omega

private def Advertised (snapshot : table.TableClaim) (span : Usize) (row : machine.Row)
    (arena : table.TableArena) : Prop :=
  snapshot.arena = some arena ∧ arena.spans.val[span.val]? = some row

private def Produced (scope : ground.Scope) (snapshot : table.TableClaim) (index span : Usize)
    (comparison : table.CompareSpan) (replay : table.Replay) : Prop :=
  ∃ fact arena, snapshot.facts.val[index.val]? = some fact ∧ fact.value = .Span span false ∧
    Advertised snapshot span comparison.second arena ∧ TableSpanCompare.At replay arena comparison ∧
    TableWork.Returned scope snapshot index fact replay comparison.first

private def AtScan (scope : ground.Scope) (snapshot : table.TableClaim) (arena : table.Replay)
    (state : table.Scan) : Prop :=
  match state with
  | .Initial => TableReplay.ReplayAt scope snapshot arena
  | .Rejected => True
  | .Fact i => FactsPrefix scope snapshot i.val ∧ TableReplay.ReplayAt scope snapshot arena
  | .Produce i span _ work =>
    FactsPrefix scope snapshot i.val ∧ TableReplay.ReplayAt scope snapshot arena ∧
      ∃ fact, snapshot.facts.val[i.val]? = some fact ∧ fact.value = .Span span false ∧
        TableWork.Pending scope snapshot i fact arena work
  | .Compare i span comparison => FactsPrefix scope snapshot i.val ∧
      TableReplay.ReplayAt scope snapshot arena ∧ Produced scope snapshot i span comparison arena
  | .Record i span row => FactsPrefix scope snapshot (i.val + 1) ∧
      TableReplay.ReplayAt scope snapshot arena ∧ TableReplay.RowLink snapshot arena span row
  | .Row demand row => FactsAt scope snapshot ∧ DemandPrefix snapshot demand.val ∧
      InDemand snapshot demand.val row.val ∧ TableReplay.ReplayAt scope snapshot arena
  | .RowsDone => FactsAt scope snapshot ∧ RowsAt snapshot ∧ TableReplay.ReplayAt scope snapshot arena
  | .Closure _ | .RefuteSeed .. | .RefuteSort .. | .ReadSeedGuards .. | .ReduceSeedGuards .. | .CheckRestrictedSeed .. |
      .Copy .. | .Meet .. | .ProductMeet .. | .Join .. |
      .CloseProduct .. | .CompareProduct .. | .RefuteProduct .. | .CompareGuard .. | .ReduceProductSort .. |
      .Accepted =>
      FactsAt scope snapshot ∧ RowsAt snapshot ∧ TableClosure.At scope snapshot arena state ∧
        TableReplay.ReplayAt scope snapshot arena

def At (scope : ground.Scope) (snapshot : table.TableClaim) (state : table.CheckState) : Prop :=
  AtScan scope snapshot state.replay state.scan

theorem initial {scope : ground.Scope} {snapshot : table.TableClaim} {state : table.CheckState}
    (created : table.CheckState.new = .ok state) : At scope snapshot state := by
  obtain ⟨replay, built, returned⟩ := returnedBind created
  obtain rfl := (Result.ok_injective returned).symm
  exact TableReplay.new_at built

private theorem derivations_of_rows {scope : ground.Scope} {snapshot : table.TableClaim}
    (facts : FactsAt scope snapshot) (rows : RowsAt snapshot) : TableScan.DerivationsAt scope snapshot :=
  ⟨⟨snapshot.facts, facts, fun _ _ found => (rows.lookup found).2⟩, rows.ordered,
    fun _ _ found => (rows.lookup found).1, fun _ _ found => rows.matching found⟩

theorem derivations {scope : ground.Scope} {snapshot : table.TableClaim} {state : table.CheckState}
    (checked : At scope snapshot state) (done : state.scan = .RowsDone) :
    TableScan.DerivationsAt scope snapshot := by
  simp only [At, done, AtScan] at checked
  exact derivations_of_rows checked.1 checked.2.1

theorem accepted {scope : ground.Scope} {snapshot : table.TableClaim} {state : table.CheckState}
    (checked : At scope snapshot state) (done : state.scan = .Accepted) :
    TableScan.Accepted scope snapshot := by
  simp only [At, done, AtScan] at checked
  exact ⟨derivations_of_rows checked.1 checked.2.1, checked.2.2.1⟩

private theorem rejected {scope : ground.Scope} {snapshot : table.TableClaim}
    {after : table.Scan} {replay : table.Replay} (executed : ok table.Scan.Rejected = .ok after) :
    AtScan scope snapshot replay after := by
  obtain rfl := (Result.ok_injective executed).symm
  trivial

private theorem rejected_pair {scope : ground.Scope} {snapshot : table.TableClaim}
    {after : table.Scan} {replay written : table.Replay}
    (executed : ok (table.Scan.Rejected, replay) = .ok (after, written)) :
    AtScan scope snapshot written after := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective executed)
  trivial

private theorem fact_step {scope : ground.Scope} {snapshot : table.TableClaim}
    {i : Usize} {after : table.Scan} {replay written : table.Replay}
    (checked : FactsPrefix scope snapshot i.val) (arena : TableReplay.ReplayAt scope snapshot replay)
    (executed : table.check_scan scope snapshot (.Fact i) replay = .ok (after, written)) :
    AtScan scope snapshot written after := by
  simp only [table.check_scan, read_vec, bind_ok] at executed
  cases read : snapshot.facts.val[i.val]? with
  | none =>
    simp only [read] at executed
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective executed).symm
    exact ⟨facts_done checked read, prefix_initial _ _, row_initial _ _, arena⟩
  | some fact =>
    simp only [read] at executed
    obtain ⟨valid, run, remaining⟩ := returnedBind executed
    cases valid with
    | true =>
      obtain ⟨next, added, finish⟩ := returnedBind remaining
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish).symm
      exact ⟨(value_added added).symm ▸ facts_push checked read (.inl run), arena⟩
    | false =>
      cases value : fact.value with
      | Ground _ => exact rejected_pair (by simpa [value] using remaining)
      | Span span reverse =>
        cases reverse with
        | true => exact rejected_pair (by simpa [value] using remaining)
        | false =>
          simp only [value, Bool.false_eq_true, ite_false] at remaining
          obtain ⟨opened, started, finish⟩ := returnedBind remaining
          cases opened with
          | none => exact rejected_pair finish
          | some work =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish).symm
            exact ⟨checked, arena, fact, read, value, TableWork.opened arena started⟩

private theorem produce_step {scope : ground.Scope} {snapshot : table.TableClaim}
    {i span firstNode : Usize} {work : family_spans.SpanWork} {replay written : table.Replay}
    {after : table.Scan} (checked : AtScan scope snapshot replay (.Produce i span firstNode work))
    (executed : table.check_scan scope snapshot (.Produce i span firstNode work) replay = .ok (after, written)) :
    AtScan scope snapshot written after := by
  obtain ⟨previous, history, fact, recorded, symbolic, pending⟩ := checked
  simp only [table.check_scan, read_vec, bind_ok] at executed
  cases arenaAt : snapshot.arena with
  | none => exact rejected_pair (by simpa [arenaAt] using executed)
  | some arena =>
    simp only [arenaAt] at executed
    cases rowAt : arena.spans.val[span.val]? with
    | none => exact rejected_pair (by simpa [rowAt] using executed)
    | some row =>
      simp only [rowAt] at executed
      obtain ⟨⟨event, handed⟩, stepped, next⟩ := returnedBind executed
      obtain ⟨topology, proof⟩ := TableWork.advance history pending stepped
      cases event with
      | Pending continued =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective next).symm
        exact ⟨previous, topology, fact, recorded, symbolic, proof⟩
      | Ready result =>
        obtain ⟨opened, inspected, finish⟩ := returnedBind next
        cases opened with
        | none => exact rejected_pair finish
        | some comparison =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish).symm
          obtain ⟨first, second, ready⟩ := TableSpanCompare.new_at
            (expected := written) (advertised := arena) inspected
          exact ⟨previous, topology, fact, arena, recorded, symbolic,
            ⟨arenaAt, second.symm ▸ rowAt⟩, ready, first.symm ▸ proof⟩
      | Empty | Unavailable | DiscardReadback => exact rejected_pair next

private theorem compare_step {scope : ground.Scope} {snapshot : table.TableClaim}
    {i span : Usize} {comparison : table.CompareSpan} {replay written : table.Replay} {after : table.Scan}
    (prior : AtScan scope snapshot replay (.Compare i span comparison))
    (executed : table.check_scan scope snapshot (.Compare i span comparison) replay = .ok (after, written)) :
    AtScan scope snapshot written after := by
  obtain ⟨previous, replayAt, fact, arena, recorded, symbolic, ⟨arenaAt, rowAt⟩, checked, ready⟩ := prior
  simp only [table.check_scan, arenaAt] at executed
  split at executed
  · exact rejected_pair executed
  · rename_i boundary
    have guardBound : comparison.first.end_guard.val ≤ replay.guards.val.length := by scalar_tac
    obtain ⟨⟨event, following⟩, stepped, next⟩ := returnedBind executed
    cases event with
    | Different => exact rejected_pair next
    | Pending =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective next).symm
      obtain ⟨first, second, continued⟩ := TableSpanCompare.step_pending checked stepped
      exact ⟨previous, replayAt, fact, arena, recorded, symbolic,
        ⟨arenaAt, second.symm ▸ rowAt⟩, continued, first.symm ▸ ready⟩
    | Equal =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective next).symm
      have first : following.first = comparison.first := TableSpanCompare.step_equal_first checked stepped
      rw [first]
      refine ⟨facts_push previous recorded (.inr (TableWork.completed arenaAt rowAt symbolic ready
        (TableSpanCompare.step_equal checked stepped))), replayAt, ?_⟩
      exact ⟨arena, comparison.second, arenaAt, rowAt, fun span =>
        TableSpanCompare.step_equal_backwards checked stepped guardBound span⟩

private theorem move_closure {scope : ground.Scope} {snapshot : table.TableClaim}
    {before after : table.Scan} {replay written : table.Replay}
    (facts : FactsAt scope snapshot) (rows : RowsAt snapshot)
    (checked : TableClosure.At scope snapshot replay before) (arena : TableReplay.ReplayAt scope snapshot replay)
    (executed : table.check_scan scope snapshot before replay = .ok (after, written)) :
    AtScan scope snapshot written after := by
  obtain ⟨next, geometry⟩ := TableClosure.step_preserves rows arena checked executed
  cases after <;> first
    | exact ⟨facts, rows, next, geometry⟩
    | exact next.elim
    | trivial

private theorem indexed_vec_read {α : Type} {entries : alloc.vec.Vec α} {i : Usize} {entry : α}
    (executed : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) entries i = .ok entry) :
    entries.val[i.val]? = some entry := by
  rw [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize] at executed
  exact row_read executed

private theorem matches_at {demand : table.DemandKey} {value : table.RowValue}
    (tested : table.accepts_value demand value = .ok true) : MatchesValue demand value := by
  cases value with
  | Ground pair => exact tested
  | Span _ _ => trivial

private theorem row_step {scope : ground.Scope} {snapshot : table.TableClaim}
    {demand index : Usize} {after : table.Scan} {replay : table.Replay} (facts : FactsAt scope snapshot)
    (previous : DemandPrefix snapshot demand.val) (current : InDemand snapshot demand.val index.val)
    (arena : TableReplay.ReplayAt scope snapshot replay)
    (executed : table.check_row scope snapshot demand index = .ok after) : AtScan scope snapshot replay after := by
  unfold table.check_row at executed
  simp only [read_vec, bind_ok] at executed
  cases entryAt : snapshot.demands.val[demand.val]? with
  | none =>
    simp only [entryAt] at executed
    obtain rfl := (Result.ok_injective executed).symm
    exact ⟨facts, rows_done previous entryAt, arena⟩
  | some entry =>
    simp only [entryAt] at executed
    obtain ⟨orderAfterFirst, rows⟩ := current entry entryAt
    have inspect (ordered : Adjacent DemandOrder snapshot.demands.val demand.val entry)
        (remaining : (do
          let observed ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice table.Row)
            entry.rows.deref index
          match observed with
          | none =>
            let next ← demand + 1#usize
            ok (table.Scan.Row next 0#usize)
          | some row =>
            let evidence ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice table.Fact)
              snapshot.facts.deref row.fact
            match evidence with
            | none => ok table.Scan.Rejected
            | some fact =>
              let key ← table.key_equal fact.demand entry.demand
              if key then
                let same ← table.value_equal row.value fact.value
                if same then
                  let matching ← table.accepts_value entry.demand row.value
                  if matching then
                    if index > 0#usize then
                      let prior ← index - 1#usize
                      let earlier ← alloc.vec.Vec.index
                        (core.slice.index.SliceIndexUsizeSlice table.Row) entry.rows prior
                      let ascending ← table.value_less earlier.value row.value
                      if ascending then
                        let next ← index + 1#usize
                        ok (table.Scan.Row demand next)
                      else ok table.Scan.Rejected
                    else
                      let next ← index + 1#usize
                      ok (table.Scan.Row demand next)
                  else ok table.Scan.Rejected
                else ok table.Scan.Rejected
              else ok table.Scan.Rejected) = .ok after) : AtScan scope snapshot replay after := by
      simp only [bind_tc_eq, read_vec, bind_ok] at remaining
      cases rowAt : entry.rows.val[index.val]? with
      | none =>
        simp only [rowAt] at remaining
        obtain ⟨next, added, done⟩ := returnedBind remaining
        obtain rfl := (Result.ok_injective done).symm
        refine ⟨facts, ?_, row_initial _ _, arena⟩
        rw [value_added added]
        exact prefix_push previous entryAt (entry_done ordered rows rowAt)
      | some row =>
        simp only [rowAt] at remaining
        cases factAt : snapshot.facts.val[row.fact.val]? with
        | none => exact rejected (by simpa only [factAt] using remaining)
        | some fact =>
          simp only [factAt, key_equal_eval, bind_ok] at remaining
          by_cases correctDemand : fact.demand = entry.demand
          · simp only [decide_eq_true correctDemand, ite_true, value_equal_eval, bind_ok] at remaining
            by_cases correctPair : row.value = fact.value
            · simp only [decide_eq_true correctPair, ite_true] at remaining
              have proof : RowProof snapshot.facts.val entry.demand row :=
                ⟨fact, factAt, correctDemand, correctPair.symm⟩
              obtain ⟨matching, mask, masked⟩ := returnedBind remaining
              cases matching with
              | false => exact rejected (by simpa using masked)
              | true =>
                simp only [ite_true] at masked
                have compatible := matches_at mask
                have advance (ascending : Adjacent RowOrder entry.rows.val index.val row)
                    (step : (do let next ← index + 1#usize
                                ok (table.Scan.Row demand next)) = .ok after) :
                    AtScan scope snapshot replay after := by
                  obtain ⟨next, added, done⟩ := returnedBind step
                  obtain rfl := (Result.ok_injective done).symm
                  refine ⟨facts, previous, ?_, arena⟩
                  intro observed stored
                  obtain rfl := Option.some.inj (entryAt.symm.trans stored)
                  refine ⟨fun _ => ordered, ?_⟩
                  rw [value_added added]
                  exact prefix_push rows rowAt ⟨⟨proof, compatible⟩, ascending⟩
                by_cases positive : index > 0#usize
                · simp only [positive, ite_true] at masked
                  obtain ⟨prior, shifted, readEarlier⟩ := returnedBind masked
                  obtain ⟨earlier, read, comparison⟩ := returnedBind readEarlier
                  rw [value_less_eval, bind_ok] at comparison
                  by_cases ascending : ValueBefore earlier.value row.value
                  · simp only [ascending, decide_true, ite_true] at comparison
                    apply advance ?_ comparison
                    intro value _ stored
                    have previousAt := indexed_vec_read read
                    rw [value_subtracted shifted, stored] at previousAt
                    obtain rfl := Option.some.inj previousAt
                    exact ascending
                  · exact rejected (by simpa [ascending] using comparison)
                · simp only [positive, ite_false] at masked
                  apply advance ?_ masked
                  intro _ hasPrevious _
                  exact (positive (by scalar_tac)).elim
            · exact rejected (by simpa [correctPair] using remaining)
          · exact rejected (by simpa [correctDemand] using remaining)
    by_cases first : index = 0#usize
    · simp only [first, ite_true] at executed
      obtain ⟨left, _, rightCheck⟩ := returnedBind executed
      cases left with
      | false => exact rejected (by simpa using rightCheck)
      | true =>
        simp only [ite_true] at rightCheck
        obtain ⟨right, _, header⟩ := returnedBind rightCheck
        cases right with
        | false => exact rejected (by simpa using header)
        | true =>
          simp only [ite_true] at header
          by_cases hasPrevious : demand > 0#usize
          · simp only [hasPrevious, ite_true] at header
            obtain ⟨prior, shifted, earlier⟩ := returnedBind header
            obtain ⟨previousEntry, read, comparison⟩ := returnedBind earlier
            rw [key_less_eval, bind_ok] at comparison
            by_cases ascending : TableLookup.Before previousEntry.demand entry.demand
            · simp only [decide_eq_true ascending, ite_true] at comparison
              apply inspect ?_ (by
                simp only [bind_tc_eq, read_vec, bind_ok, first]
                with_unfolding_all exact comparison)
              intro value _ stored
              have earlierAt := indexed_vec_read read
              rw [value_subtracted shifted, stored] at earlierAt
              obtain rfl := Option.some.inj earlierAt
              exact ascending
            · exact rejected (by simpa [ascending] using comparison)
          · simp only [hasPrevious, ite_false] at header
            apply inspect ?_ (by
              simp only [bind_tc_eq, read_vec, bind_ok, first]
              with_unfolding_all exact header)
            intro _ positive _
            exact (hasPrevious (by scalar_tac)).elim
    · simp only [first, ite_false] at executed
      exact inspect (orderAfterFirst (by scalar_tac))
        (by
          simp only [bind_tc_eq, read_vec, bind_ok]
          with_unfolding_all exact executed)

private theorem scan_step {scope : ground.Scope} {snapshot : table.TableClaim}
    {before after : table.Scan} {replay written : table.Replay} (checked : AtScan scope snapshot replay before)
    (executed : table.check_scan scope snapshot before replay = .ok (after, written)) :
    AtScan scope snapshot written after := by
  cases before
  case Initial =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective executed).symm
    exact ⟨facts_initial _ _, checked⟩
  case Fact i => exact fact_step checked.1 checked.2 executed
  case Produce i span firstNode work => exact produce_step checked executed
  case Compare i span comparison => exact compare_step checked executed
  case Record i span row =>
    have linked := TableReplay.record_at checked.2.1 checked.2.2 executed
    unfold table.check_scan at executed
    dsimp only at executed
    split at executed
    · obtain ⟨rows, _, returned⟩ := returnedBind executed
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned).symm
      exact ⟨checked.1, linked, checked.2.2⟩
    · obtain ⟨_, _, onward⟩ := returnedBind executed
      obtain ⟨next, counted, done⟩ := returnedBind onward
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective done).symm
      exact ⟨(value_added counted).symm ▸ checked.1, linked⟩
  case Row demand index =>
    obtain ⟨actual, stepped, finished⟩ := returnedBind executed
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finished)
    exact row_step checked.1 checked.2.1 checked.2.2.1 checked.2.2.2 stepped
  case RowsDone =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective executed).symm
    exact ⟨checked.1, checked.2.1, TableClosure.initial scope snapshot _, checked.2.2⟩
  case Rejected => exact rejected_pair executed
  all_goals exact move_closure checked.1 checked.2.1 checked.2.2.1 checked.2.2.2 executed

/-- Every actual checker step preserves admission evidence and replay links. -/
theorem step_preserves {scope : ground.Scope} {snapshot : table.TableClaim}
    {before after : table.CheckState} (checked : At scope snapshot before)
    (executed : table.check_step scope snapshot before = .ok after) : At scope snapshot after := by
  obtain ⟨⟨scan, arena⟩, stepped, returned⟩ := returnedBind executed
  obtain rfl := (Result.ok_injective returned).symm
  exact scan_step checked stepped

end RwLogVerified.TableCheck
