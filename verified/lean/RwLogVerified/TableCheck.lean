import RwLogVerified.TableClosure
import RwLogVerified.TableSpanCompare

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

private def SourceFact (fact : table.Fact) (span : Usize) : Prop :=
  fact.value = .Span span ∧ fact.reason = .Leaf ∧ fact.demand.left = none ∧ fact.demand.right = none

private def SeedAt (scope : ground.Scope) (snapshot : table.TableClaim) (index span : Usize)
    (work : family_spans.SpanWork) (scratch : table.TableArena) : Prop :=
  ∃ fact, snapshot.facts.val[index.val]? = some fact ∧ SourceFact fact span ∧
    ScopedSpans.SourceRun scope.input fact.demand.instruction work scratch.nodes scratch.guards

private def CompareAt (scope : ground.Scope) (snapshot : table.TableClaim) (index : Usize)
    (comparison : table.CompareSpan) (scratch : table.TableArena) : Prop :=
  ∃ fact span arena work initial guards,
    snapshot.facts.val[index.val]? = some fact ∧ SourceFact fact span ∧
    snapshot.arena = some arena ∧ arena.spans.val[span.val]? = some comparison.second ∧
    ScopedSpans.SourceRun scope.input fact.demand.instruction work initial guards ∧
    work.step scope.input initial guards = .ok (.Ready comparison.first, scratch.nodes, scratch.guards) ∧
    TableSpanCompare.At scratch arena comparison

/-- Only admitted facts, rows and completed coverage are carried between
checker steps. A rejected certificate has no admissible readout. -/
def At (scope : ground.Scope) (snapshot : table.TableClaim) (state : table.CheckState) : Prop :=
  match state with
  | .Initial | .Rejected => True
  | .Fact i => FactsPrefix scope snapshot i.val
  | .Seed i span work scratch => FactsPrefix scope snapshot i.val ∧ SeedAt scope snapshot i span work scratch
  | .CompareSeed i comparison scratch => FactsPrefix scope snapshot i.val ∧
      CompareAt scope snapshot i comparison scratch
  | .Row demand row => FactsAt scope snapshot ∧ DemandPrefix snapshot demand.val ∧
      InDemand snapshot demand.val row.val
  | .RowsDone => FactsAt scope snapshot ∧ RowsAt snapshot
  | .Closure _ | .Copy .. | .Meet .. | .Join .. | .Accepted =>
      FactsAt scope snapshot ∧ RowsAt snapshot ∧ TableClosure.At scope snapshot state

theorem initial (scope : ground.Scope) (snapshot : table.TableClaim) :
    At scope snapshot .Initial := trivial

private theorem derivations_of_rows {scope : ground.Scope} {snapshot : table.TableClaim}
    (facts : FactsAt scope snapshot) (rows : RowsAt snapshot) : TableScan.DerivationsAt scope snapshot :=
  ⟨⟨snapshot.facts, facts, fun _ _ found => (rows.lookup found).2⟩, rows.ordered,
    fun _ _ found => (rows.lookup found).1, fun _ _ found => rows.matching found⟩

theorem derivations {scope : ground.Scope} {snapshot : table.TableClaim}
    (checked : At scope snapshot .RowsDone) : TableScan.DerivationsAt scope snapshot :=
  derivations_of_rows checked.1 checked.2

theorem accepted {scope : ground.Scope} {snapshot : table.TableClaim}
    (checked : At scope snapshot .Accepted) : TableScan.Accepted scope snapshot :=
  ⟨derivations_of_rows checked.1 checked.2.1, checked.2.2⟩

private theorem fact_step {scope : ground.Scope} {snapshot : table.TableClaim}
    {i : Usize} {after : table.CheckState} (checked : FactsPrefix scope snapshot i.val)
    (executed : table.check_step scope snapshot (.Fact i) = .ok after) :
    At scope snapshot after := by
  unfold table.check_step at executed
  simp only [read_vec, bind_ok] at executed
  cases read : snapshot.facts.val[i.val]? with
  | none =>
    simp only [read] at executed
    obtain rfl := (Result.ok_injective executed).symm
    exact ⟨facts_done checked read, prefix_initial _ _, row_initial _ _⟩
  | some fact =>
    simp only [read] at executed
    obtain ⟨valid, run, remaining⟩ := returnedBind executed
    cases valid with
    | false =>
      cases value : fact.value with
      | Ground _ =>
        obtain rfl := (Result.ok_injective (by simpa [value] using remaining)).symm
        trivial
      | Span span =>
        rw [value] at remaining
        cases reason : fact.reason with
        | One _ | Both _ _ =>
          obtain rfl := (Result.ok_injective (by simpa [reason] using remaining)).symm
          trivial
        | Leaf =>
          rw [reason] at remaining
          cases left : fact.demand.left <;> cases right : fact.demand.right <;>
            simp only [left, right, core.option.Option.is_none] at remaining
          all_goals first
            | obtain rfl := (Result.ok_injective remaining).symm
              trivial
            | obtain ⟨candidate, opened, finished⟩ := returnedBind remaining
              cases candidate with
              | none =>
                obtain rfl := (Result.ok_injective finished).symm
                trivial
              | some work =>
                obtain rfl := (Result.ok_injective finished).symm
                exact ⟨checked, fact, read, ⟨value, reason, left, right⟩, .start opened⟩
    | true =>
      simp only [ite_true] at remaining
      obtain ⟨next, added, finish⟩ := returnedBind remaining
      obtain rfl := (Result.ok_injective finish).symm
      show FactsPrefix scope snapshot next.val
      rw [value_added added]
      exact facts_push checked read (.inl run)

private theorem move_closure {scope : ground.Scope} {snapshot : table.TableClaim}
    {before after : table.CheckState} (facts : FactsAt scope snapshot) (rows : RowsAt snapshot)
    (checked : TableClosure.At scope snapshot before)
    (executed : table.check_step scope snapshot before = .ok after) : At scope snapshot after := by
  have next := TableClosure.step_preserves rows checked executed
  cases after <;> first
    | exact ⟨facts, rows, next⟩
    | exact next.elim
    | trivial

private theorem rejected {scope : ground.Scope} {snapshot : table.TableClaim} {after : table.CheckState}
    (executed : (ok table.CheckState.Rejected : Result table.CheckState) = .ok after) :
    At scope snapshot after := by
  obtain rfl := (Result.ok_injective executed).symm
  trivial

private theorem seed_step {scope : ground.Scope} {snapshot : table.TableClaim}
    {i span : Usize} {work : family_spans.SpanWork} {scratch : table.TableArena}
    {after : table.CheckState} (previous : FactsPrefix scope snapshot i.val)
    (prepared : SeedAt scope snapshot i span work scratch)
    (executed : table.check_step scope snapshot (.Seed i span work scratch) = .ok after) :
    At scope snapshot after := by
  obtain ⟨fact, recorded, source, ran⟩ := prepared
  simp only [table.check_step, read_vec, bind_ok] at executed
  cases arenaAt : snapshot.arena with
  | none => exact rejected (by simpa [arenaAt] using executed)
  | some arena =>
    simp only [arenaAt] at executed
    cases rowAt : arena.spans.val[span.val]? with
    | none => exact rejected (by simpa [rowAt] using executed)
    | some row =>
      simp only [rowAt] at executed
      obtain ⟨⟨event, nodes, guards⟩, stepped, next⟩ := returnedBind executed
      cases event with
      | Pending continued =>
        obtain rfl := (Result.ok_injective next).symm
        exact ⟨previous, fact, recorded, source, .step ran stepped⟩
      | Ready seed =>
        obtain ⟨opened, inspected, next⟩ := returnedBind next
        cases opened with
        | none => exact rejected next
        | some comparison =>
          obtain rfl := (Result.ok_injective next).symm
          obtain ⟨first, second, ready⟩ := TableSpanCompare.new_at
            (expected := { scratch with nodes := nodes, guards := guards }) (advertised := arena) inspected
          exact ⟨previous, fact, span, arena, work, scratch.nodes, scratch.guards,
            recorded, source, arenaAt, second.symm ▸ rowAt, ran, first.symm ▸ stepped, ready⟩
      | Empty | Unavailable | DiscardReadback => exact rejected next

private theorem compare_step {scope : ground.Scope} {snapshot : table.TableClaim}
    {i : Usize} {comparison : table.CompareSpan} {scratch : table.TableArena}
    {after : table.CheckState} (previous : FactsPrefix scope snapshot i.val)
    (prepared : CompareAt scope snapshot i comparison scratch)
    (executed : table.check_step scope snapshot (.CompareSeed i comparison scratch) = .ok after) :
    At scope snapshot after := by
  obtain ⟨fact, span, arena, work, initial, guards, recorded, source, arenaAt, rowAt, ran, ready, checked⟩ :=
    prepared
  simp only [table.check_step, arenaAt] at executed
  obtain ⟨⟨event, following⟩, stepped, next⟩ := returnedBind executed
  cases event with
  | Different => exact rejected next
  | Pending =>
    obtain rfl := (Result.ok_injective next).symm
    obtain ⟨first, second, continued⟩ := TableSpanCompare.step_pending checked stepped
    exact ⟨previous, fact, span, arena, work, initial, guards, recorded, source, arenaAt,
      second.symm ▸ rowAt, ran, first.symm ▸ ready, continued⟩
  | Equal =>
    obtain ⟨advanced, counted, finish⟩ := returnedBind next
    obtain rfl := (Result.ok_injective finish).symm
    show FactsPrefix scope snapshot advanced.val
    rw [value_added counted]
    refine facts_push previous recorded (.inr ⟨source.2.1, source.2.2.1, source.2.2.2,
      arena, span, comparison.second, arenaAt, source.1, rowAt, ran.instruction, ?_⟩)
    intro tape spell expr M inputs typed
    obtain ⟨dense, decoded, membership⟩ := ScopedSpans.source_ready inputs typed ran M ready
    exact ⟨dense, TableSpanCompare.step_equal checked stepped decoded, membership⟩

private theorem indexed_vec_read {α : Type} {entries : alloc.vec.Vec α} {i : Usize} {entry : α}
    (executed : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) entries i = .ok entry) :
    entries.val[i.val]? = some entry := by
  rw [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize] at executed
  exact row_read executed

private theorem matches_at {demand : table.DemandKey} {value : table.RowValue}
    (tested : table.accepts_value demand value = .ok true) : MatchesValue demand value := by
  cases value with
  | Ground pair => exact tested
  | Span _ =>
    cases left : demand.left <;> cases right : demand.right <;>
      simp [table.accepts_value, MatchesValue, left, right, core.option.Option.is_none] at tested ⊢

private theorem row_step {scope : ground.Scope} {snapshot : table.TableClaim}
    {demand index : Usize} {after : table.CheckState} (facts : FactsAt scope snapshot)
    (previous : DemandPrefix snapshot demand.val) (current : InDemand snapshot demand.val index.val)
    (executed : table.check_row scope snapshot demand index = .ok after) : At scope snapshot after := by
  unfold table.check_row at executed
  simp only [read_vec, bind_ok] at executed
  cases entryAt : snapshot.demands.val[demand.val]? with
  | none =>
    simp only [entryAt] at executed
    obtain rfl := (Result.ok_injective executed).symm
    exact ⟨facts, rows_done previous entryAt⟩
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
            ok (table.CheckState.Row next 0#usize)
          | some row =>
            let evidence ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice table.Fact)
              snapshot.facts.deref row.fact
            match evidence with
            | none => ok table.CheckState.Rejected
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
                        ok (table.CheckState.Row demand next)
                      else ok table.CheckState.Rejected
                    else
                      let next ← index + 1#usize
                      ok (table.CheckState.Row demand next)
                  else ok table.CheckState.Rejected
                else ok table.CheckState.Rejected
              else ok table.CheckState.Rejected) = .ok after) : At scope snapshot after := by
      simp only [bind_tc_eq, read_vec, bind_ok] at remaining
      cases rowAt : entry.rows.val[index.val]? with
      | none =>
        simp only [rowAt] at remaining
        obtain ⟨next, added, done⟩ := returnedBind remaining
        obtain rfl := (Result.ok_injective done).symm
        refine ⟨facts, ?_, row_initial _ _⟩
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
                                ok (table.CheckState.Row demand next)) = .ok after) :
                    At scope snapshot after := by
                  obtain ⟨next, added, done⟩ := returnedBind step
                  obtain rfl := (Result.ok_injective done).symm
                  refine ⟨facts, previous, ?_⟩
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

/-- Every successful extracted checker step retains admission evidence. -/
theorem step_preserves {scope : ground.Scope} {snapshot : table.TableClaim}
    {before after : table.CheckState} (checked : At scope snapshot before)
    (executed : table.check_step scope snapshot before = .ok after) :
    At scope snapshot after := by
  cases before
  case Initial =>
    have first : after = .Fact 0#usize := (Result.ok_injective executed).symm
    rw [first]
    exact facts_initial _ _
  case Fact i => exact fact_step checked executed
  case Seed i span work scratch => exact seed_step checked.1 checked.2 executed
  case CompareSeed i comparison scratch => exact compare_step checked.1 checked.2 executed
  case Row demand index =>
    exact row_step checked.1 checked.2.1 checked.2.2
      (by simpa only [table.check_step] using executed)
  case RowsDone =>
    obtain rfl := (Result.ok_injective executed).symm
    exact ⟨checked.1, checked.2, TableClosure.initial scope snapshot⟩
  case Rejected => exact rejected executed
  all_goals exact move_closure checked.1 checked.2.1 checked.2.2 executed

end RwLogVerified.TableCheck
