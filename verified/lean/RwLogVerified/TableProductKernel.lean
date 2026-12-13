import RwLogVerified.SortReductionSearch
import RwLogVerified.SpanGuards
import RwLogVerified.TableReplay
import RwLogVerified.TableSpanCompare

/-! Interpret the replay of one pair of operands in the table closure scan. -/
namespace RwLogVerified.TableProductKernel

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open SourceCertificate (returnedBind)
open TableScan (HasValue ProductCovered read_vec)

private def Meaning (scope : ground.Scope) (snapshot : table.TableClaim)
    (operation : machine.Binary) (first second : table.RowValue)
    (holds : source.SourceTape → (Nat → Sym) → Interp → PRel → Prop) : Prop :=
  ∀ {tape spell key} (M : Interp),
    DirectReference.LeafInputAt spell tape scope.input → TableScan.GroundInputs scope tape key →
    TableScan.DisequalityAt scope spell M → TableScan.SortReductionAt scope spell M →
    Function.Injective spell → TableScan.ValueTyped spell snapshot.arena first →
    TableScan.ValueTyped spell snapshot.arena second →
    holds tape spell M (ScopedSpans.applyRelation operation
      (TableScan.valueRelation spell M key snapshot.arena first)
      (TableScan.valueRelation spell M key snapshot.arena second))

private def Expected (output : Slice table.Row) (expected : Option Usize) : Prop :=
  ∀ id, expected = some id → HasValue output.val (.Span id false)

private abbrev Fused (scope : ground.Scope) (snapshot : table.TableClaim)
    (replay : table.Replay) (operation : machine.Binary) (first second : table.RowValue)
    (row : machine.Row) : Prop :=
  Meaning scope snapshot operation first second
    (fun _ spell M rel => ScopedSpans.RowAt spell M replay.nodes replay.guards row rel)

private def ComparedGuard (scope : ground.Scope) (replay : table.Replay)
    (row : machine.Row) (guard : Usize) (comparison : table.CompareSpan) : Prop :=
  ∃ handle lhs rhs, row.first_guard.val ≤ guard.val ∧ guard.val < row.end_guard.val ∧
    replay.guards.val[guard.val]? = some handle ∧
    family_spans.residual_disequality scope.input replay.nodes.deref handle = .ok (some (lhs, rhs)) ∧
    comparison.first = TableSpanCompare.termRow row lhs ∧
    comparison.second = TableSpanCompare.termRow row rhs ∧
    TableSpanCompare.At replay (TableSpanCompare.replayArena replay) comparison

private inductive Phase (scope : ground.Scope) (snapshot : table.TableClaim) (replay : table.Replay)
    (cursor : table.ProductCursor) (output : Slice table.Row) (operation : machine.Binary)
    (first second : table.RowValue) : table.Scan → Prop where
  | pending {expected firstNode work} (member : Expected output expected)
      (model : Meaning scope snapshot operation first second
        (fun tape spell M rel => ScopedSpans.WorkAt tape scope.input spell M replay.nodes replay.guards work rel)) :
      Phase scope snapshot replay cursor output operation first second (.CloseProduct cursor expected firstNode work)
  | comparing {comparison : table.CompareSpan} {arena : table.TableArena} {id : Usize}
      (held : snapshot.arena = some arena)
      (stored : arena.spans.val[id.val]? = some comparison.second)
      (member : HasValue output.val (.Span id false)) (equal : TableSpanCompare.At replay arena comparison)
      (model : Meaning scope snapshot operation first second
        (fun _ spell M rel => ScopedSpans.RowAt spell M replay.nodes replay.guards comparison.first rel)) :
      Phase scope snapshot replay cursor output operation first second (.CompareProduct cursor comparison)
  | refuting {row guard firstNode} (lower : row.first_guard.val ≤ guard.val)
      (model : Fused scope snapshot replay operation first second row) :
      Phase scope snapshot replay cursor output operation first second
        (.RefuteProduct cursor row guard firstNode)
  | compareGuard {row guard comparison} (compared : ComparedGuard scope replay row guard comparison)
      (model : Fused scope snapshot replay operation first second row) :
      Phase scope snapshot replay cursor output operation first second
        (.CompareGuard cursor row guard comparison)
  | reduceSort {row work}
      (checked : SortReductionSearch.Invariant scope replay.nodes replay.guards row work)
      (model : Fused scope snapshot replay operation first second row) :
      Phase scope snapshot replay cursor output operation first second (.ReduceProductSort cursor row work)

abbrev At (scope : ground.Scope) (snapshot : table.TableClaim) (replay : table.Replay)
    (cursor : table.ProductCursor) (state : table.Scan) (output : Slice table.Row)
    (operation : machine.Binary) (first second : table.RowValue) : Prop :=
  Phase scope snapshot replay cursor output operation first second state

private theorem demand_index {snapshot : table.TableClaim} {i : Usize} {entry : table.DemandRows}
    (read : snapshot.demands.val[i.val]? = some entry) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice table.DemandRows) snapshot.demands i =
      .ok entry := by
  change snapshot.demands.index_usize i = .ok entry
  simp [alloc.vec.Vec.index_usize, read]

private theorem opened_work {scope snapshot replay operation first second a b work}
    (atReplay : TableReplay.ReplayAt scope snapshot replay)
    (readFirst : replay.operand scope.input first = .ok (some a))
    (readSecond : replay.operand scope.input second = .ok (some b))
    (ran : family_spans.SpanWork.operands operation a b replay.guards.len = .ok (some work)) :
    Meaning scope snapshot operation first second
      (fun tape spell M rel => ScopedSpans.WorkAt tape scope.input spell M replay.nodes replay.guards work rel) := by
  intro tape spell key M inputAt grounded _ _ _ lhs rhs
  exact ScopedSpans.operands_begin inputAt atReplay.topological
    (TableReplay.operand_at atReplay grounded lhs readFirst)
    (TableReplay.operand_at atReplay grounded rhs readSecond) ran

theorem opened {scope snapshot replay cursor first second next demand entry} {compose : Bool}
    (atReplay : TableReplay.ReplayAt scope snapshot replay)
    (cursorAt : cursor.demand = .ok demand)
    (stored : snapshot.demands.val[demand.val]? = some entry)
    (sorted : TableScan.Sorted entry.rows.val)
    (ran : table.begin_product scope snapshot replay cursor compose first second = .ok next) :
    At scope snapshot replay cursor next entry.rows.deref
      (if compose then .Compose else .Meet) first second ∨ next = .Rejected := by
  unfold table.begin_product at ran
  obtain ⟨expected, found, rest⟩ := returnedBind ran
  clear found
  cases expected
  case' none =>
    have included : Expected entry.rows.deref none := by simp [Expected]
  case' some id =>
    simp only [cursorAt, demand_index stored, bind_ok] at rest
    obtain ⟨present, checked, rest⟩ := returnedBind rest
    cases present
    case false => exact .inr (Result.ok_injective rest).symm
    case' true =>
      have included : Expected entry.rows.deref (some id) := by
        intro found same
        obtain rfl := Option.some.inj same
        have ordered : TableScan.Sorted entry.rows.deref.val := by
          simpa only [Runtime.Term.deref_list] using sorted
        exact (TableScan.contains_value_at ordered checked).mp rfl
  all_goals
    obtain ⟨a, readFirst, rest⟩ := returnedBind rest
    obtain ⟨b, readSecond, rest⟩ := returnedBind rest
    cases a with
    | none => exact .inr (Result.ok_injective rest).symm
    | some a =>
      cases b with
      | none => exact .inr (Result.ok_injective rest).symm
      | some b =>
        cases compose <;> simp [bind_ok] at rest
        all_goals
          obtain ⟨work, opened, rest⟩ := returnedBind rest
          cases work with
          | none => exact .inr (Result.ok_injective rest).symm
          | some work =>
            obtain rfl := (Result.ok_injective rest).symm
            exact .inl (.pending included (opened_work atReplay readFirst readSecond opened))

private theorem advanced_work {scope snapshot replay written operation first second work event}
    (atReplay : TableReplay.ReplayAt scope snapshot replay)
    (model : Meaning scope snapshot operation first second
      (fun tape spell M rel => ScopedSpans.WorkAt tape scope.input spell M replay.nodes replay.guards work rel))
    (executed : replay.step scope.input work = .ok (event, written)) :
    TableReplay.ReplayAt scope snapshot written ∧ Meaning scope snapshot operation first second
      (fun tape spell M rel => ScopedSpans.ServiceMeaning tape scope.input spell M written.nodes written.guards rel event) := by
  unfold table.Replay.step at executed
  obtain ⟨⟨observed, nodes, guards⟩, ran, returned⟩ := returnedBind executed
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
  obtain ⟨nodesKept, guardsKept, topology⟩ := ScopedSpans.arena_service atReplay.topological ran
  refine ⟨atReplay.kept nodesKept topology guardsKept rfl, ?_⟩
  intro tape spell key M inputAt grounded disequality sorts distinct lhs rhs
  exact (ScopedSpans.work_service inputAt distinct atReplay.topological
    (model M inputAt grounded disequality sorts distinct lhs rhs) ran).2.2.2

private theorem empty_covered {scope snapshot output operation first second}
    (model : Meaning scope snapshot operation first second (fun _ _ _ rel => rel = ∅)) :
    ProductCovered scope snapshot.arena output operation first second := by
  intro tape spell key M inputAt grounded disequality sorts distinct _ a b point member
  rw [model M inputAt grounded disequality sorts distinct a b] at member
  exact False.elim member

private theorem compared_covered {scope : ground.Scope} {snapshot : table.TableClaim} {replay : table.Replay}
    {output : Slice table.Row} {operation : machine.Binary} {first second : table.RowValue}
    {comparison following : table.CompareSpan} {arena : table.TableArena} {id : Usize}
    (held : snapshot.arena = some arena) (stored : arena.spans.val[id.val]? = some comparison.second)
    (member : HasValue output.val (.Span id false))
    (model : Meaning scope snapshot operation first second
      (fun _ spell M rel => ScopedSpans.RowAt spell M replay.nodes replay.guards comparison.first rel))
    (compared : TableSpanCompare.At replay arena comparison)
    (ran : comparison.step replay arena = .ok (.Equal, following)) :
    ProductCovered scope snapshot.arena output operation first second := by
  intro tape spell key M inputAt grounded disequality sorts distinct _ a b point covered
  obtain ⟨span, decoded, relation⟩ := model M inputAt grounded disequality sorts distinct a b
  have copied := TableSpanCompare.step_equal compared ran decoded
  refine ⟨.Span id false, member, ?_⟩
  simp only [TableScan.valueRelation, held, stored]
  change point ∈ ScopedSpans.rowDenotation spell M arena comparison.second
  rw [ScopedSpans.rowDenotation_eq copied, relation]
  exact covered

private theorem next_guard {scope snapshot replay cursor output operation first second}
    {row : machine.Row} {guard firstNode : Usize} {next : table.Scan}
    (lower : row.first_guard.val ≤ guard.val)
    (model : Fused scope snapshot replay operation first second row)
    (ran : (do
      let advanced ← guard + 1#usize
      ok (.RefuteProduct cursor row advanced firstNode : table.Scan)) = .ok next) :
    At scope snapshot replay cursor next output operation first second := by
  obtain ⟨afterGuard, advanced, resumed⟩ := returnedBind ran
  obtain rfl := (Result.ok_injective resumed).symm
  have moved := UScalar.add_equiv guard 1#usize
  rw [advanced] at moved
  have increment : afterGuard.val = guard.val + 1 := moved.2.1
  exact .refuting (by omega) model

private theorem compared_guard_covered {scope snapshot replay output operation first second row guard comparison following}
    (guardAt : ComparedGuard scope replay row guard comparison)
    (model : Fused scope snapshot replay operation first second row)
    (ran : comparison.step_in replay.nodes.deref replay.guards.deref
      replay.nodes.deref replay.guards.deref = .ok (.Equal, following)) :
    ProductCovered scope snapshot.arena output operation first second := by
  obtain ⟨handle, lhs, rhs, lower, upper, stored, recognized, left, right, compared⟩ := guardAt
  apply empty_covered
  intro tape spell key M inputAt grounded disequality sorts distinct lhsTyped rhsTyped
  apply SpanGuards.refuted_row_by_terms
    (model M inputAt grounded disequality sorts distinct lhsTyped rhsTyped) disequality
    lower upper stored recognized
  intro leftPat rightPat leftAt rightAt
  exact TableSpanCompare.same_arena_equal_term compared ran (spell := spell)
    (by simpa only [left, TableSpanCompare.termRow] using leftAt)
    (by simpa only [right, TableSpanCompare.termRow] using rightAt)

theorem step {scope snapshot replay cursor state output operation first second next written}
    (atReplay : TableReplay.ReplayAt scope snapshot replay)
    (known : At scope snapshot replay cursor state output operation first second)
    (executed : table.check_scan scope snapshot state replay = .ok (next, written)) :
    TableReplay.ReplayAt scope snapshot written ∧
      (At scope snapshot written cursor next output operation first second ∨ next = .Rejected ∨
        (cursor.resume = .ok next ∧ ProductCovered scope snapshot.arena output operation first second)) := by
  cases known with
  | @pending expected _ _ selected model =>
    simp only [table.check_scan] at executed
    obtain ⟨⟨event, after⟩, ran, returned⟩ := returnedBind executed
    obtain ⟨kept, meaning⟩ := advanced_work atReplay model ran
    cases event with
    | Pending pending =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned).symm
      exact ⟨kept, .inl (.pending selected meaning)⟩
    | Empty =>
      cases expected with
      | none =>
        change (do let s ← cursor.resume; ok (s, after)) = .ok (next, written) at returned
        obtain ⟨afterScan, resumed, done⟩ := returnedBind returned
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective done).symm
        exact ⟨kept, .inr (.inr ⟨resumed, empty_covered meaning⟩)⟩
      | some id =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned).symm
        exact ⟨kept, .inr (.inl rfl)⟩
    | Ready row =>
      cases expected with
      | none =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned).symm
        exact ⟨kept, .inl (.refuting le_rfl meaning)⟩
      | some id =>
        cases held : snapshot.arena with
        | none =>
          simp only [held] at returned
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned).symm
          exact ⟨kept, .inr (.inl rfl)⟩
        | some arena =>
          simp only [held, read_vec, bind_ok] at returned
          cases stored : arena.spans.val[id.val]? with
          | none =>
            simp only [stored] at returned
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned).symm
            exact ⟨kept, .inr (.inl rfl)⟩
          | some advertised =>
            simp only [stored] at returned
            obtain ⟨candidate, made, done⟩ := returnedBind returned
            cases candidate with
            | none =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective done).symm
              exact ⟨kept, .inr (.inl rfl)⟩
            | some comparison =>
              obtain ⟨firstAt, secondAt, compared⟩ := TableSpanCompare.new_at (expected := after)
                (advertised := arena) made
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective done).symm
              exact ⟨kept, .inl (.comparing held (secondAt.symm ▸ stored) (selected id rfl)
                compared (firstAt.symm ▸ meaning))⟩
    | Unavailable | DiscardReadback =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned).symm
      exact ⟨kept, .inr (.inl rfl)⟩
  | comparing held stored member equal model =>
    simp only [table.check_scan, held] at executed
    split at executed
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective executed).symm
      exact ⟨atReplay, .inr (.inl rfl)⟩
    · obtain ⟨⟨event, following⟩, ran, returned⟩ := returnedBind executed
      cases event with
      | Pending =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned).symm
        obtain ⟨firstAt, secondAt, compared⟩ := TableSpanCompare.step_pending equal ran
        exact ⟨atReplay, .inl (.comparing held (secondAt.symm ▸ stored) member compared (firstAt.symm ▸ model))⟩
      | Equal =>
        obtain ⟨afterScan, resumed, done⟩ := returnedBind returned
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective done).symm
        exact ⟨atReplay, .inr (.inr ⟨resumed, compared_covered held stored member model equal ran⟩)⟩
      | Different =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned).symm
        exact ⟨atReplay, .inr (.inl rfl)⟩
  | @refuting row guard firstNode lower model =>
    simp only [table.check_scan] at executed
    obtain ⟨scan, ran, returned⟩ := returnedBind executed
    obtain ⟨sameScan, sameReplay⟩ := Prod.mk.inj (Result.ok_injective returned)
    subst next written
    refine ⟨atReplay, ?_⟩
    simp only [table.check_refute_product, read_vec, bind_ok] at ran
    split at ran
    · obtain ⟨opened, started, ran⟩ := returnedBind ran
      cases opened with
      | none => exact .inr (.inl (Result.ok_injective ran).symm)
      | some work =>
        obtain rfl := (Result.ok_injective ran).symm
        exact .inl (.reduceSort (SortReductionSearch.initial started) model)
    · rename_i inRange
      cases stored : replay.guards.val[guard.val]? with
      | none =>
        simp only [stored] at ran
        exact .inr (.inl (Result.ok_injective ran).symm)
      | some handle =>
        simp only [stored] at ran
        obtain ⟨refuted, checked, continued⟩ := returnedBind ran
        cases refuted with
        | false =>
          have upper : guard.val < row.end_guard.val := by scalar_tac
          obtain ⟨terms, recognized, continued⟩ := returnedBind continued
          cases terms with
          | none => exact .inl (next_guard lower model continued)
          | some terms =>
            obtain ⟨lhs, rhs⟩ := terms
            obtain ⟨candidate, started, continued⟩ := returnedBind continued
            cases candidate with
            | none => exact .inl (next_guard lower model continued)
            | some comparison =>
              obtain rfl := (Result.ok_injective continued).symm
              obtain ⟨firstAt, secondAt, _, compared⟩ :=
                TableSpanCompare.term_comparison_at (replay := replay) started
              exact .inl (.compareGuard
                ⟨handle, lhs, rhs, lower, upper, stored, recognized, firstAt, secondAt, compared⟩ model)
        | true =>
          have upper : guard.val < row.end_guard.val := by scalar_tac
          refine .inr (.inr ⟨continued, empty_covered ?_⟩)
          intro tape spell key M inputAt grounded disequality sorts distinct lhs rhs
          exact SpanGuards.refuted_row
            (model M inputAt grounded disequality sorts distinct lhs rhs) disequality lower upper stored checked
  | @compareGuard row guard comparison known model =>
    simp only [table.check_scan] at executed
    obtain ⟨scan, checked, returned⟩ := returnedBind executed
    obtain ⟨sameScan, sameReplay⟩ := Prod.mk.inj (Result.ok_injective returned)
    subst next written
    refine ⟨atReplay, ?_⟩
    unfold table.check_compare_guard at checked
    obtain ⟨⟨event, following⟩, ran, continued⟩ := returnedBind checked
    cases event with
    | Pending =>
      obtain rfl := (Result.ok_injective continued).symm
      obtain ⟨handle, lhs, rhs, lower, upper, stored, recognized, left, right, compared⟩ := known
      obtain ⟨firstAt, secondAt, _, kept⟩ := TableSpanCompare.same_arena_pending compared ran
      exact .inl (.compareGuard
        ⟨handle, lhs, rhs, lower, upper, stored, recognized, firstAt.trans left, secondAt.trans right, kept⟩ model)
    | Equal =>
      exact .inr (.inr ⟨continued, compared_guard_covered known model ran⟩)
    | Different =>
      obtain ⟨_, _, _, lower, _, _, _, _, _, _⟩ := known
      exact .inl (next_guard lower model continued)
  | @reduceSort row work prior model =>
    simp only [table.check_scan] at executed
    obtain ⟨scan, checked, returned⟩ := returnedBind executed
    obtain ⟨sameScan, sameReplay⟩ := Prod.mk.inj (Result.ok_injective returned)
    subst next written
    refine ⟨atReplay, ?_⟩
    unfold table.check_reduce_product_sort at checked
    obtain ⟨⟨status, following⟩, ran, continued⟩ := returnedBind checked
    have meaning := SortReductionSearch.step prior ran
    cases status with
    | Pending =>
      obtain rfl := (Result.ok_injective continued).symm
      exact .inl (.reduceSort meaning model)
    | Refuted =>
      refine .inr (.inr ⟨continued, empty_covered ?_⟩)
      intro tape spell key M inputAt grounded disequality sorts distinct lhs rhs
      exact meaning sorts disequality (model M inputAt grounded disequality sorts distinct lhs rhs)
    | Possible => exact .inr (.inl (Result.ok_injective continued).symm)

end RwLogVerified.TableProductKernel
