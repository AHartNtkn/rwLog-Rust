import RwLogVerified.FamilySpanView
import RwLogVerified.FamilyGate

/-! Borrowed materialization through the extracted public family lookup. -/
namespace RwLogVerified.FamilyViews

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open family_view (FamilyView GroundRows)

theorem materialize_zero (state : query.Query) (id : family.FamilyId) :
    state.materialize id 0#usize = .ok none := by
  simp [query.Query.materialize]

theorem materialize_selected {state : query.Query} {id localId : Usize}
    {claim : family.FamilyClaim} {entry : family.ClaimEntry} {work : Usize}
    (available : work ≠ 0#usize) (selected : state.family_at id = .ok (some (claim, localId)))
    (found : claim.entries.val[localId.val]? = some entry) :
    state.materialize id work =
      family_view.read state.protected.reference.input claim localId entry.node := by
  simp [query.Query.materialize, available, selected, TableScan.read_vec, found,
    gate.Query.input, machine.Reference.impl.input]

/-- Materialization exposes a symbolic span's original patterns and guards
through borrowed handles into the same checked source DAG. -/
theorem public_span {started after : query.Query} {credits : Nat} {tape : source.SourceTape}
    {spell : Nat → Sym} {decode : Nat → GTerm} {S : Sorts}
    {exact : query.PublishedFamily} {claim : family.FamilyClaim} {entry : family.ClaimEntry}
    {id address work : Usize} {span : SourceCertificate.RawSpan}
    (trace : FamilyGate.Run started credits after)
    (noFamily : started.family = none) (unpublished : started.exact = none)
    (noAdmission : started.admission = none) (emptyPartial : started.partial.val = [])
    (groundAt : GroundCertificate.ScopeAt tape (FamilyGate.scopeOf started) spell decode S)
    (published : after.exact = some exact) (stored : after.family = some claim)
    (eligible : id.val < after.protected.reference.input.instructions.val.length)
    (found : claim.entries.val[id.val]? = some entry) (node : entry.node = .Span address)
    (typed : SourceCertificate.ExprAt tape entry.instruction (.Span span))
    (available : work ≠ 0#usize) :
    ∃ window view, after.materialize id work = .ok (some (.Span view)) ∧
      FamilySpanView.At tape address span window view := by
  obtain ⟨same, verified, _, _⟩ := trace.protected_service noFamily unpublished noAdmission emptyPartial
  obtain ⟨window, view, reads, correct⟩ := FamilySpanView.read_span_spec groundAt.expressions groundAt.guards
    (verified claim stored) found node typed
  refine ⟨window, view, ?_, correct⟩
  rw [materialize_selected available (FamilyGate.exact_family_at published stored eligible) found, node]
  change family_view.read (FamilyGate.scopeOf after).input claim id (.Span address) = _
  rwa [same]

theorem public_circuit {state : query.Query} {exact : query.PublishedFamily}
    {claim : family.FamilyClaim} {entry : family.ClaimEntry} {id work : Usize}
    (published : state.exact = some exact) (stored : state.family = some claim)
    (eligible : id.val < state.protected.reference.input.instructions.val.length)
    (found : claim.entries.val[id.val]? = some entry)
    (notSpan : ∀ address, entry.node ≠ .Span address)
    (notTable : ∀ address, entry.node ≠ .Table address)
    (uncompiled : ∀ arena, claim.arena = some arena → family_view.read_arena arena id = .ok none)
    (available : work ≠ 0#usize) :
    state.materialize id work = .ok (some (.Circuit entry.node)) := by
  rw [materialize_selected available (FamilyGate.exact_family_at published stored eligible) found]
  cases arena : claim.arena with
  | none =>
    cases node : entry.node
    all_goals first | exact ((notSpan _ node).elim) | exact ((notTable _ node).elim) |
      simp [family_view.read, arena]
  | some compiled =>
    have notReady := uncompiled compiled arena
    cases node : entry.node
    all_goals first | exact ((notSpan _ node).elim) | exact ((notTable _ node).elim) |
      simp [family_view.read, arena, notReady, bind_ok]

theorem rows_length (rows : GroundRows) : rows.len = .ok rows.rows.len := rfl

theorem rows_empty (rows : GroundRows) : rows.is_empty = .ok (rows.rows.val.isEmpty) := by
  simp only [GroundRows.is_empty, core.slice.Slice.is_empty, Slice.length, List.length_eq_zero_iff]
  cases rows.rows.val <;> simp

/-- A row is read by index from the retained table, with no intermediate copy. -/
theorem rows_get (rows : GroundRows) (index : Usize) :
    rows.get index = (match rows.rows.val[index.val]? with
      | none => .ok none
      | some row => row.value.ground) := by
  simp only [GroundRows.get, TableScan.read_slice, bind_ok]
  cases rows.rows.val[index.val]? <;> rfl

/-- Indexed reads expose exactly the ground portion of a table. -/
theorem rows_enumerate (rows : GroundRows) (decode : Nat → GTerm) (point : GTerm × GTerm) :
    (∃ (index : Usize) (pair : Usize × Usize),
      rows.get index = .ok (some pair) ∧ TableCertificate.decode decode pair = point) ↔
      point ∈ TableCertificate.decodedRows decode rows.rows := by
  constructor
  · rintro ⟨index, pair, read, same⟩
    rw [rows_get] at read
    cases found : rows.rows.val[index.val]? with
    | none => simp [found] at read
    | some row =>
      cases value : row.value with
      | Span _ _ => simp [found, value, table.RowValue.ground] at read
      | Ground retained =>
        obtain rfl : retained = pair := by simpa [found, value, table.RowValue.ground] using read
        exact ⟨_, ⟨row, List.mem_of_getElem? found, value⟩, same⟩
  · rintro ⟨pair, ⟨row, member, pairAt⟩, same⟩
    obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
    have inside := (List.getElem?_eq_some_iff.mp found).choose
    let cursor := Usize.ofNatCore index (inside.trans rows.rows.len.hmax)
    exact ⟨cursor, pair, by rw [rows_get]; simp [cursor, found, pairAt, table.RowValue.ground], same⟩

/-- A checked table span borrows both endpoints and its exact residual guard window. -/
theorem rows_span {rows : GroundRows} {index id : Usize} {entry : table.Row} {reverse : Bool}
    {arena : table.TableArena} {row : machine.Row} {spell : Nat → Sym} {span : Span}
    (stored : rows.rows.val[index.val]? = some entry) (value : entry.value = .Span id reverse)
    (arenaAt : rows.arena = some arena) (rowAt : arena.spans.val[id.val]? = some row)
    (typed : DirectReference.RowSpanAt arena.nodes.deref spell arena.guards.val row span) :
    ∃ view, rows.span index = .ok (some view) ∧ view.left = (ScopedSpans.orientedRow row reverse).left ∧
      view.right = (ScopedSpans.orientedRow row reverse).right ∧
      view.nodes = some arena.nodes.deref ∧
      view.guards.val = arena.guards.val.slice row.first_guard.val row.end_guard.val := by
  have ordered : row.first_guard.val ≤ row.end_guard.val := by
    have length := typed.guardCount
    omega
  have bounded : row.end_guard.val ≤ arena.guards.deref.val.length := by
    simpa only [Runtime.Term.deref_list] using typed.guardBound
  obtain ⟨guardView, read, selected⟩ := FamilySpanView.get_window arena.guards.deref
    ⟨row.first_guard, row.end_guard⟩ ordered bounded
  let viewRow := ScopedSpans.orientedRow row reverse
  refine ⟨⟨viewRow.left, viewRow.right, guardView, some arena.nodes.deref⟩, ?_, rfl, rfl, rfl, ?_⟩
  · simp only [GroundRows.span, TableScan.read_slice, Runtime.Term.deref_list, stored, bind_ok,
      value, arenaAt, rowAt, ScopedSpans.oriented_eval]
    cases reverse <;> simp [viewRow, ScopedSpans.orientedRow, read]
  · simpa only [Runtime.Term.deref_list] using selected

private theorem table_view {input : machine.Input} {claim : family.FamilyClaim}
    {snapshot : table.TableClaim} {demand id : Usize} {rows : Slice table.Row}
    (stored : claim.table = some snapshot) (read : table.rows snapshot demand = .ok (some rows)) :
    family_view.read input claim id (.Table demand) = .ok (some (.Table ⟨rows, snapshot.arena⟩)) := by
  cases arena : snapshot.arena <;> simp [family_view.read, stored, read, arena]

private theorem materialize_table {scope : ground.Scope} {state : query.Query}
    {id localId demand work : Usize} {claim : family.FamilyClaim} {entry : family.ClaimEntry}
    {snapshot : table.TableClaim} {rows : Slice table.Row}
    (available : work ≠ 0#usize) (selected : state.family_at id = .ok (some (claim, localId)))
    (found : claim.entries.val[localId.val]? = some entry) (node : entry.node = .Table demand)
    (stored : claim.table = some snapshot) (verified : TableScan.DerivationsAt scope snapshot)
    (read : table.rows snapshot demand = .ok (some rows)) :
    state.materialize id work = .ok (some (.Table ⟨rows, snapshot.arena⟩)) ∧ TableScan.Sorted rows.val := by
  refine ⟨?_, ?_⟩
  · rw [materialize_selected available selected found, node]
    exact table_view stored read
  · rw [TableScan.rows_eval] at read
    exact (verified.rows _ _ (Result.ok_injective read)).1

theorem public_table {started after : query.Query} {credits : Nat}
    {exact : query.PublishedFamily} {claim : family.FamilyClaim} {entry : family.ClaimEntry}
    {id demand work : Usize}
    (trace : FamilyGate.Run started credits after)
    (noFamily : started.family = none) (unpublished : started.exact = none)
    (noAdmission : started.admission = none) (emptyPartial : started.partial.val = [])
    (published : after.exact = some exact) (stored : after.family = some claim)
    (eligible : id.val < after.protected.reference.input.instructions.val.length)
    (found : claim.entries.val[id.val]? = some entry) (node : entry.node = .Table demand)
    (available : work ≠ 0#usize) :
    ∃ snapshot rows, claim.table = some snapshot ∧ table.rows snapshot demand = .ok (some rows) ∧
      after.materialize id work = .ok (some (.Table ⟨rows, snapshot.arena⟩)) ∧ TableScan.Sorted rows.val := by
  obtain ⟨_, verified, _, _⟩ := trace.protected_service noFamily unpublished noAdmission emptyPartial
  have checked := verified claim stored
  obtain ⟨snapshot, rows, held, read⟩ := FamilyCertificate.table_source checked found node
  exact ⟨snapshot, rows, held, read,
    materialize_table available (FamilyGate.exact_family_at published stored eligible) found node held
      (FamilyCertificate.checked_table checked held).toDerivationsAt read⟩

theorem public_partial_table {state : query.Query} {id work : Usize} {slot : Nat}
    {claim : family.FamilyClaim} (stored : state.partial.val[slot]? = some claim)
    (positive : 0 < state.protected.reference.input.instructions.val.length)
    (encoded : id.val = (slot + 1) * state.protected.reference.input.instructions.val.length)
    (checked : PartialAdmission.PartialAt (FamilyGate.scopeOf state) claim)
    (available : work ≠ 0#usize) :
    ∃ rows : GroundRows, state.materialize id work = .ok (some (.Table rows)) ∧
      TableScan.Sorted rows.rows.val := by
  obtain ⟨snapshot, held, verified, rows, read, _⟩ := checked.table
  refine ⟨⟨rows, snapshot.arena⟩, materialize_table available (FamilyGate.partial_family_at stored positive encoded)
    (entry := PartialAdmission.rootEntry (FamilyGate.scopeOf state).input.root)
    ?_ rfl held verified ((TableScan.rows_eval _ _).trans (congrArg Result.ok read))⟩
  simp [checked.entries]

end RwLogVerified.FamilyViews
