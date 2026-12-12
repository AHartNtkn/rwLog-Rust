import RwLogVerified.NativePublication

open Aeneas Aeneas.Std Result alloc.vec

namespace RwLogVerified.NativePublicationIndex

open rwlog_engine rwlog_engine.rwlog_agenda
open RuntimePublicationKey (Walk Ordered RowsIndexed Traversed Receipt)
open NativePublication (cellFields phaseFields stepFields)

noncomputable section

abbrev Answer := rwlog_native_answers.Answer
abbrev RowIndex := publication.RowIndex
abbrev Edge := Usize × publication.KeyCell
abbrev Edges := List (Edge × Usize)

def nativeCell : _root_.rwlog_agenda.publication.KeyCell → publication.KeyCell
  | .Width width => .Width width
  | .Column slot term => .Column slot term
  | .Constraint term => .Constraint term

private theorem nativeCell_roundtrip (cell : publication.KeyCell) : nativeCell (cellFields cell) = cell := by
  cases cell <;> rfl

private theorem cellFields_roundtrip (cell : _root_.rwlog_agenda.publication.KeyCell) : cellFields (nativeCell cell) = cell := by
  cases cell <;> rfl

private def nativeEdge (edge : RuntimePublicationKey.Edge) : Edge :=
  (edge.1, nativeCell edge.2)

private theorem nativeEdge_injective : Function.Injective nativeEdge := by
  rintro ⟨lhsParent, lhsCell⟩ ⟨rhsParent, rhsCell⟩ same
  have fields := Prod.mk.inj same
  exact Prod.ext fields.1 (by simpa only [cellFields_roundtrip] using congrArg cellFields fields.2)

private instance : DecidableEq publication.KeyCell := by
  intro lhs rhs
  cases lhs <;> cases rhs
  case Width.Width a b => exact decidable_of_iff (a = b) (by simp)
  case Column.Column a b c d => exact decidable_of_iff (a = c ∧ b = d) (by simp)
  case Constraint.Constraint a b => exact decidable_of_iff (a = b) (by simp)
  all_goals exact isFalse (by intro impossible; cases impossible)

private theorem cell_eq (lhs rhs : publication.KeyCell) :
    publication.KeyCell.Insts.CoreCmpPartialEqKeyCell.eq lhs rhs = .ok (decide (lhs = rhs)) := by
  cases lhs <;> cases rhs <;>
    simp [publication.KeyCell.Insts.CoreCmpPartialEqKeyCell.eq,
      publication.KeyCell.read_discriminant, core.cmp.impls.PartialEqUsize.eq, lift]
  split <;> simp_all

private abbrev eqEdge := Pair.Insts.CoreCmpEq core.cmp.EqUsize publication.KeyCell.Insts.CoreCmpEq

private theorem edge_eq (lhs rhs : Edge) :
    Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqUsize
      publication.KeyCell.Insts.CoreCmpPartialEqKeyCell lhs rhs = .ok (decide (lhs = rhs)) := by
  obtain ⟨left, first⟩ := lhs
  obtain ⟨right, second⟩ := rhs
  by_cases same : left = right <;>
    simp [Pair.Insts.CoreCmpPartialEqPair.eq,
      core.cmp.impls.PartialEqUsize.eq, cell_eq, same]

private def findEdge (edge : Edge) : Edges → Option Usize
  | [] => none
  | (stored, child) :: tail => if edge = stored then some child else findEdge edge tail

/-- Read the actual HashMap payload through its structural edge keys. -/
def edgeView (edges : Edges) (edge : RuntimePublicationKey.Edge) : Option Usize :=
  findEdge (nativeEdge edge) edges

private abbrev dictionary :=
  rwlog_engine.std.collections.hash.map.HashMapPairUsizeKeyCellUsizeRandomStateGlobal.Insts.Rwlog_agendaPublicationEdgeIndex

private theorem map_find (edges : Edges) (edge : Edge) :
    StdStorage.lookup (core.borrow.Borrow.Blanket Edge) eqEdge edge edges = .ok (findEdge edge edges) := by
  induction edges with
  | nil => rfl
  | cons entry tail ih =>
    obtain ⟨stored, child⟩ := entry
    by_cases same : edge = stored <;> simp [StdStorage.lookup, core.borrow.Borrow.Blanket.borrow,
      edge_eq, findEdge, same, ih]

private theorem find_native (edges : Edges) (edge : Edge) :
    dictionary.find edges edge = .ok (findEdge edge edges) := by
  simp [rwlog_engine.std.collections.hash.map.HashMapPairUsizeKeyCellUsizeRandomStateGlobal.Insts.Rwlog_agendaPublicationEdgeIndex.find,
    rwlog_engine.std.collections.hash.map.HashMap.get, _root_.std.collections.hash.map.HashMap.get,
    map_find, core.option.OptionShared0T.copied]

private theorem map_insert (edges : Edges) (edge : Edge) (child : Usize) :
    StdStorage.insert eqEdge edge child edges ⦃ out => findEdge edge out.2 = some child ∧
      ∀ other, other ≠ edge → findEdge other out.2 = findEdge other edges ⦄ := by
  induction edges with
  | nil =>
    rw [StdStorage.insert, WP.spec_ok]
    refine ⟨by simp [findEdge], ?_⟩
    intro other distinct
    simp [findEdge, distinct]
  | cons entry tail ih =>
    obtain ⟨stored, old⟩ := entry
    unfold StdStorage.insert
    simp only [edge_eq, Std.bind_ok, decide_eq_true_eq]
    by_cases atKey : edge = stored
    · subst stored
      rw [ite_eq_left (show edge = edge from rfl), WP.spec_ok]
      refine ⟨by simp [findEdge], ?_⟩
      intro other distinct
      simp [findEdge, distinct]
    · rw [ite_eq_right atKey]
      refine WP.spec_bind ih fun ⟨replaced, updated⟩ ⟨now, keeps⟩ => ?_
      change WP.spec (Result.ok (replaced, (stored, old) :: updated)) _
      rw [WP.spec_ok]
      refine ⟨by simp [findEdge, atKey, now], ?_⟩
      intro other distinct
      by_cases same : other = stored <;> simp [findEdge, same, keeps other distinct]

private theorem insert_native (edges : Edges) (key : Edge) (child : Usize) :
    dictionary.insert edges key child ⦃ out => findEdge key out = some child ∧
      ∀ prior, prior ≠ key → findEdge prior out = findEdge prior edges ⦄ := by
  change WP.spec
    (rwlog_engine.std.collections.hash.map.HashMapPairUsizeKeyCellUsizeRandomStateGlobal.Insts.Rwlog_agendaPublicationEdgeIndex.insert
      edges key child) _
  unfold rwlog_engine.std.collections.hash.map.HashMapPairUsizeKeyCellUsizeRandomStateGlobal.Insts.Rwlog_agendaPublicationEdgeIndex.insert
  change WP.spec (Std.bind (StdStorage.insert eqEdge key child edges) _) _
  refine WP.spec_bind (map_insert edges key child) fun ⟨_, updated⟩ changed => ?_
  exact (WP.spec_ok _).mpr changed

/-- The portable trie laws read and write the live dictionary, converting
    only between the two generated constructor types. -/
def edgeDictionary : _root_.rwlog_agenda.publication.EdgeIndex Edges :=
  ⟨fun edges edge => dictionary.find edges (nativeEdge edge),
    fun edges edge child => dictionary.insert edges (nativeEdge edge) child⟩

theorem edge_index_exact : RuntimePublicationKey.IndexAt edgeDictionary edgeView := by
  constructor
  · intro entries key
    change WP.spec (dictionary.find entries (nativeEdge key)) _
    rw [find_native, WP.spec_ok]
    rfl
  · intro entries key child
    apply WP.spec_mono (insert_native entries (nativeEdge key) child)
    rintro _ ⟨reported, preserved⟩
    refine ⟨reported, ?_⟩
    intro prior different
    exact preserved (nativeEdge prior) (fun same => different (nativeEdge_injective same))

/-- Structural key of the row retained by the live Engine. -/
def keyOf (row : Answer) : List _root_.rwlog_agenda.publication.KeyCell :=
  RuntimePublication.nativeRowKey (NativeObservation.rowFields row)

/-- Every occupied physical leaf is the end of precisely one complete key. -/
structure Indexed (index : RowIndex) (rows : List Answer) : Prop where
  root : 0 < index.leaves.val.length
  ordered : Ordered (edgeView index.edges) index.leaves.val.length
  rows : RowsIndexed (edgeView index.edges) keyOf index.leaves.val rows

/-- An in-flight cursor retains the exact visited prefix of this row's key. -/
structure CursorAt (index : RowIndex) (path : Usize) (phase : publication.PublishPhase)
    (row : Answer) (visited : List _root_.rwlog_agenda.publication.KeyCell) : Prop where
  traversed : Traversed ⟨row.width, row.columns.val, row.constraints.val⟩ (phaseFields phase) visited
  walk : Walk (edgeView index.edges) 0#usize visited path

private theorem commit_duplicate {Row : Type} (rows : Vec Row) (leaf : Option Usize)
    (readers : Usize) (row : Row) (debt : Outstanding)
    {record : delivery.Committed} {afterRows : Vec Row} {afterLeaf : Option Usize}
    (returned : delivery.commit_publication rows leaf readers row debt =
      .ok (.Ok record, afterRows, afterLeaf)) (duplicate : record.publication = .Duplicate) :
    ∃ offset, leaf = some offset := by
  unfold delivery.commit_publication at returned
  simp only [lift, Std.bind_ok] at returned
  cases paid : debt.publications.checked_sub 1#usize with
  | none => simp [paid] at returned
  | some remaining =>
    simp only [paid] at returned
    cases leaf with
    | some offset => exact ⟨offset, rfl⟩
    | none =>
      cases added : debt.deliveries.checked_add readers with
      | none => simp [added] at returned
      | some deliveries =>
        simp only [added] at returned
        by_cases full : Vec.len rows = core.num.Usize.MAX
        · simp [full] at returned
        · simp only [ite_eq_right full] at returned
          obtain ⟨updated, _, packed⟩ := returnedBind returned
          cases Result.ok_injective packed
          cases duplicate

private theorem duplicate_leaf {Row : Type} (leaves : Vec (Option Usize)) (path : Usize)
    (rows : Vec Row) (readers : Usize) (row : Row) (debt : Outstanding)
    {record : delivery.Committed} {afterLeaves : Vec (Option Usize)} {afterRows : Vec Row}
    (returned : publication.commit_leaf leaves path rows readers row debt =
      .ok (.Ok record, afterLeaves, afterRows)) (duplicate : record.publication = .Duplicate) :
    ∃ offset, leaves.val[path.val]? = some (some offset) := by
  unfold publication.commit_leaf at returned
  by_cases outside : path ≥ Vec.len leaves
  · simp [outside] at returned
  · simp only [ite_eq_right outside] at returned
    have inside : path.val < leaves.val.length := by scalar_tac
    obtain ⟨⟨prior, put⟩, read, left⟩ := returnedBind returned
    have readAt := Vec.index_mut_usize_spec leaves path inside
    rw [Vec.index_mut_slice_index] at read
    rw [read, WP.spec_ok] at readAt
    obtain ⟨⟨status, rows', leaf'⟩, ran, packed⟩ := returnedBind left
    cases Result.ok_injective packed
    obtain ⟨offset, same⟩ := commit_duplicate rows prior readers row debt ran duplicate
    exact ⟨offset, List.getElem?_eq_some_iff.mpr ⟨inside, readAt.1.symm.trans same⟩⟩

private theorem publish_duplicate {Row Work Queue : Type}
    (construct : delivery.DeliveryWork Work) (fifo : queue.Fifo Queue (queue.Ticketed Work))
    (closed : Bool) (leaves : Vec (Option Usize)) (path : Usize) (rows : Vec Row)
    (readers : Usize) (row : Row) (debt : Outstanding) (source : Usize)
    (pending : Queue) (ticket : U64)
    {afterLeaves : Vec (Option Usize)} {afterRows : Vec Row} {afterDebt : Outstanding}
    {afterPending : Queue} {afterTicket : U64}
    (returned : publication.publish_leaf construct fifo closed leaves path rows readers row debt
        source pending ticket = .ok (.Ok .Duplicate, afterLeaves, afterRows, afterDebt,
          afterPending, afterTicket)) :
    ∃ offset, leaves.val[path.val]? = some (some offset) := by
  unfold publication.publish_leaf at returned
  cases closed
  case true => simp at returned
  simp only [Bool.false_eq_true, ↓reduceIte] at returned
  obtain ⟨blocked, _, left⟩ := returnedBind returned
  cases blocked
  case true => simp at left
  simp only [Bool.false_eq_true, ↓reduceIte] at left
  obtain ⟨⟨status, leaves', rows'⟩, ran, left⟩ := returnedBind left
  cases status with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at left
  | Ok record =>
    change Std.bind
      (core.result.Result.Insts.CoreOpsTry.branch
        (core.result.Result.Ok record : core.result.Result _ delivery.DeliveryError))
        _ = _ at left
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at left
    cases event : record.publication with
    | Duplicate => exact duplicate_leaf leaves path rows readers row debt ran event
    | Appended index limit =>
      simp only [event] at left
      by_cases wakeNeeded : limit > 0#usize
      · simp only [ite_eq_left wakeNeeded] at left
        obtain ⟨wake, _, left⟩ := returnedBind left
        obtain ⟨⟨next, scheduled⟩, _, left⟩ := returnedBind left
        cases next <;> simp [core.option.Option.ok_or,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at left
      · simp [wakeNeeded] at left

private theorem indexed_publish_duplicate
    {Row Work Queue : Type}
    (construct : delivery.DeliveryWork Work) (fifo : queue.Fifo Queue (queue.Ticketed Work))
    (index : RowIndex) (closed : Bool) (path : Usize) (rows : Vec Row)
    (readers : Usize) (row : Row) (debt : Outstanding) (source : Usize)
    (pending : Queue) (ticket : U64)
    {next : RowIndex} {afterRows : Vec Row} {afterDebt : Outstanding}
    {afterPending : Queue} {afterTicket : U64}
    (returned : publication.RowIndex.publish construct fifo index closed path rows readers row debt
        source pending ticket = .ok (.Ok .Duplicate, next, afterRows, afterDebt,
          afterPending, afterTicket)) :
    ∃ offset, index.leaves.val[path.val]? = some (some offset) := by
  unfold publication.RowIndex.publish at returned
  obtain ⟨⟨status, leaves, newRows, newDebt, newPending, newTicket⟩, ran, packed⟩ :=
    returnedBind returned
  cases Result.ok_injective packed
  exact publish_duplicate _ _ _ _ _ _ _ _ _ _ _ _ ran

private theorem engine_duplicate_leaf
    {state next : NativeEngine} {target path : Usize} {table : engine.Table} {row : Answer}
    (present : state.tables.val[target.val]? = some table)
    (returned : engine.Engine.commit_publication_leaf nativeStorage state target path row =
      .ok (.Ok .Duplicate, next)) :
    ∃ offset, table.index.leaves.val[path.val]? = some (some offset) := by
  unfold engine.Engine.commit_publication_leaf at returned
  have read : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice engine.Table)
      state.tables.slice target = .ok (some table, state.tables.slice.set_opt target) := by
    change Result.ok (state.tables.val[target.val]?, state.tables.slice.set_opt target) = _
    rw [present]
  simp only [Vec.deref_mut, lift, Std.bind_ok] at returned
  obtain ⟨⟨found, replace⟩, selected, afterSelect⟩ := returnedBind returned
  rw [read] at selected
  cases Result.ok_injective selected
  obtain ⟨⟨status, index, rows, debt, pending, ticket⟩, ran, rest⟩ := returnedBind afterSelect
  obtain ⟨mapped, didMap, packed⟩ := returnedBind rest
  cases Result.ok_injective packed
  cases status with
  | Ok event =>
    simp only [core.result.Result.map_err_ok] at didMap
    cases Result.ok_injective didMap
    exact indexed_publish_duplicate _ _ _ _ _ _ _ _ _ _ _ _ ran
  | Err error =>
    simp only [core.result.Result.map_err] at didMap
    obtain ⟨_, _, bad⟩ := returnedBind didMap
    cases Result.ok_injective bad

/-- A native duplicate commit at a completed key finds the exact earlier row
in the selected table. Its denotation covers the offered answer, and the
physical table retains the row at the same offset after the commit. -/
theorem engine_duplicate_covers (M : RwLog.Interp) (names : Nat → RwLog.Sym)
    {query : Query} {next : NativeEngine} {target path : Usize}
    {table : engine.Table} {row : Answer}
    (present : query.engine.tables.val[target.val]? = some table)
    (indexed : Indexed table.index table.rows.val)
    (completed : Walk (edgeView table.index.edges) 0#usize (keyOf row) path)
    (returned : engine.Engine.commit_publication_leaf nativeStorage query.engine target path row =
      .ok (.Ok .Duplicate, next)) :
    ∃ (offset : Usize) (existing : Answer) (after : engine.Table),
      table.rows.val[offset.val]? = some existing ∧
      keyOf existing = keyOf row ∧
      next.tables.val[target.val]? = some after ∧ after.rows.val[offset.val]? = some existing ∧
      ∀ σ, NativeObservation.answerDenotation M names query row σ ↔
        NativeObservation.answerDenotation M names ({ query with engine := next }) existing σ := by
  obtain ⟨offset, leaf⟩ := engine_duplicate_leaf present returned
  obtain ⟨existing, retained, prior⟩ := indexed.rows.byLeaf path offset leaf
  have same := prior.same_leaf indexed.ordered completed
  obtain ⟨plan, _, rows, index, tables, unchanged⟩ :=
    NativePublication.engine_commit_publication_rows present returned
  have still := (List.getElem?_eq_some_iff.mp present).1
  have readAfter : next.tables.val[target.val]? = some { table with rows, index } := by
    rw [tables, List.getElem?_set_self]
    exact still
  refine ⟨offset, existing, { table with rows, index }, retained, same, readAfter, ?_, ?_⟩
  · change rows.val[offset.val]? = some existing
    change rows.val = table.rows.val at unchanged
    rw [unchanged]
    exact retained
  · intro σ
    have den := NativePublication.key_denotation M names query same.symm σ
    simpa only [NativeObservation.answerDenotation, plan] using den

end
end RwLogVerified.NativePublicationIndex
