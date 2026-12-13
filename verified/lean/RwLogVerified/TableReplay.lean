import RwLogVerified.ScopedSpans
import RwLogVerified.TableScan

/-! An accepted table row names the corresponding scoped row in the checker's
append-only replay arena. Later native work can borrow those rows as operands. -/
namespace RwLogVerified.TableReplay

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open DirectReference (Keeps RowSpanAt Topological vec_push_result)
open Runtime.Term (deref_list slice_get_list)
open SourceCertificate (returnedBind)

/-- The same span can be read from the advertised row and its replay row. -/
def RowLink (snapshot : table.TableClaim) (replay : table.Replay) (id : Usize) (localRow : machine.Row) : Prop :=
  ∃ arena sourceRow, snapshot.arena = some arena ∧ arena.spans.val[id.val]? = some sourceRow ∧
    ∀ {spell span}, RowSpanAt arena.nodes.deref spell arena.guards.val sourceRow span →
      RowSpanAt replay.nodes.deref spell replay.guards.val localRow span

structure ReplayAt (_scope : ground.Scope) (snapshot : table.TableClaim) (replay : table.Replay) : Prop where
  topological : Topological replay.nodes.deref
  linked : ∀ id localRow, replay.rows.val[id.val]? = some (some localRow) → RowLink snapshot replay id localRow

/-- The native replay starts with empty storage and an empty row map. -/
theorem new_at {scope : ground.Scope} {snapshot : table.TableClaim} {replay : table.Replay}
    (returned : table.Replay.new = .ok replay) : ReplayAt scope snapshot replay := by
  unfold table.Replay.new at returned
  obtain rfl := (Result.ok_injective returned).symm
  refine ⟨?_, ?_⟩
  · intro i fn arg impossible
    simp [deref_list, alloc.vec.Vec.new] at impossible
  · intro i row impossible
    simp [alloc.vec.Vec.new] at impossible

/-- Appending arena storage preserves every row's checked interpretation. -/
theorem ReplayAt.kept {scope : ground.Scope} {snapshot : table.TableClaim} {before after : table.Replay}
    (known : ReplayAt scope snapshot before)
    (nodesKept : Keeps before.nodes.deref after.nodes.deref) (topology : Topological after.nodes.deref)
    (guardsKept : before.guards.val <+: after.guards.val) (rowsSame : after.rows = before.rows) :
    ReplayAt scope snapshot after := by
  refine ⟨topology, ?_⟩
  intro id localRow read
  rw [rowsSame] at read
  obtain ⟨arena, sourceRow, advertised, present, transfer⟩ := known.linked id localRow read
  exact ⟨arena, sourceRow, advertised, present, fun source => (transfer source).kept nodesKept guardsKept⟩

/-- The native work step changes only the term and guard arenas. -/
theorem step_rows {before after : table.Replay} {input : machine.Input}
    {work : family_spans.SpanWork} {event : family_spans.SpanWorkStep}
    (returned : before.step input work = .ok (event, after)) : after.rows = before.rows := by
  unfold table.Replay.step at returned
  obtain ⟨⟨_, _, _⟩, _, done⟩ := returnedBind returned
  exact congrArg (fun out => out.2.rows) (Result.ok_injective done).symm

private theorem table_read {T : Type} (v : alloc.vec.Vec T) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) v.deref i = .ok v.val[i.val]? := by
  rw [slice_get_list, deref_list]

/-- Recording a row only extends the map with empty cells or links the checked row. -/
theorem record_at {scope : ground.Scope} {snapshot : table.TableClaim} {before after : table.Replay}
    {index spanId : Usize} {row : machine.Row} {next : table.Scan}
    (known : ReplayAt scope snapshot before) (link : RowLink snapshot before spanId row)
    (returned : table.check_scan scope snapshot (.Record index spanId row) before = .ok (next, after)) :
    ReplayAt scope snapshot after := by
  unfold table.check_scan at returned
  dsimp only at returned
  split at returned
  · obtain ⟨rows, pushed, done⟩ := returnedBind returned
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective done).symm
    have extended := vec_push_result pushed
    refine ⟨known.topological, ?_⟩
    intro id localRow read
    change rows.val[id.val]? = some (some localRow) at read
    rw [extended] at read
    by_cases inside : id.val < before.rows.val.length
    · rw [List.getElem?_append_left inside] at read
      exact known.linked id localRow read
    · rw [List.getElem?_append_right (Nat.le_of_not_gt inside)] at read
      have absent (k : Nat) : ([none] : List (Option machine.Row))[k]? ≠ some (some localRow) := by
        cases k <;> simp
      exact (absent _ read).elim
  · rename_i inside
    have fits : spanId.val < before.rows.val.length := by scalar_tac
    obtain ⟨⟨_, setter⟩, accessed, advanced⟩ := returnedBind returned
    have spec := alloc.vec.Vec.index_mut_usize_spec before.rows spanId fits
    rw [alloc.vec.Vec.index_mut_slice_index] at accessed
    rw [accessed, WP.spec_ok] at spec
    obtain ⟨_, rfl⟩ := spec
    obtain ⟨_, _, done⟩ := returnedBind advanced
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective done).symm
    refine ⟨known.topological, ?_⟩
    intro id localRow read
    change (before.rows.set spanId (some row)).val[id.val]? = some (some localRow) at read
    rw [alloc.vec.Vec.set_val_eq] at read
    by_cases same : id = spanId
    · subst id
      have sameRow : row = localRow := by simpa [fits] using read
      exact sameRow ▸ link
    · have different : id.val ≠ spanId.val := fun eq => same (UScalar.eq_of_val_eq eq)
      exact known.linked id localRow (by simpa [List.getElem?_set, different] using read)

private theorem ground_flag {input : machine.Input} {id : Usize}
    (returned : table.is_ground input id = .ok true) : input.term_ground.val[id.val]? = some true := by
  simp only [table.is_ground, table_read, bind_ok] at returned
  cases read : input.term_ground.val[id.val]? with
  | none => simp [read] at returned
  | some bit => cases bit <;> simp_all

/-- A native replay operand lookup has the checked source or advertised relation. -/
theorem operand_at {scope : ground.Scope} {snapshot : table.TableClaim} {replay : table.Replay}
    {tape : source.SourceTape} {spell : Nat → Sym} {key : Nat → GTerm} {M : Interp}
    {value : table.RowValue} {op : family_spans.Operand}
    (known : ReplayAt scope snapshot replay) (grounded : TableScan.GroundInputs scope tape key)
    (typed : TableScan.ValueTyped spell snapshot.arena value)
    (returned : replay.operand scope.input value = .ok (some op)) :
    ScopedSpans.OperandAt tape spell M replay.nodes replay.guards op
      (TableScan.valueRelation spell M key snapshot.arena value) := by
  cases value with
  | Ground pair =>
    obtain ⟨left, right⟩ := pair
    simp only [table.Replay.operand] at returned
    obtain ⟨first, checkedLeft, rest⟩ := returnedBind returned
    cases first with
    | false => simp at rest
    | true =>
      obtain ⟨second, checkedRight, rest⟩ := returnedBind rest
      cases second with
      | false => simp at rest
      | true =>
        obtain rfl := (Option.some.inj (Result.ok_injective rest)).symm
        obtain ⟨rawLeft, leftAt, leftKey⟩ := grounded left (ground_flag checkedLeft)
        obtain ⟨rawRight, rightAt, rightKey⟩ := grounded right (ground_flag checkedRight)
        exact ⟨rawLeft, rawRight, key left.val, key right.val, leftAt, rightAt, leftKey, rightKey, rfl⟩
  | Span id reverse =>
    simp only [table.Replay.operand, table_read, bind_ok] at returned
    cases selected : replay.rows.val[id.val]? with
    | none => simp [selected] at returned
    | some stored =>
      cases stored with
      | none => simp [selected] at returned
      | some localRow =>
        simp only [selected, ScopedSpans.oriented_eval, bind_ok] at returned
        obtain rfl := (Option.some.inj (Result.ok_injective returned)).symm
        obtain ⟨arena, sourceRow, span, arenaAt, sourceAt, physical⟩ := typed
        obtain ⟨linkedArena, linkedRow, linkedAt, copiedAt, transfer⟩ := known.linked id localRow selected
        obtain rfl := Option.some.inj (linkedAt.symm.trans arenaAt)
        obtain rfl := Option.some.inj (copiedAt.symm.trans sourceAt)
        refine ⟨ScopedSpans.orientedSpan span reverse, ScopedSpans.row_oriented (transfer physical) reverse, ?_⟩
        simp only [TableScan.valueRelation, arenaAt, sourceAt]
        exact (ScopedSpans.rowDenotation_eq (ScopedSpans.row_oriented physical reverse)).symm

end RwLogVerified.TableReplay
