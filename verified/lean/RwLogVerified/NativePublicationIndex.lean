import RwLogVerified.NativePublication
import RwlogNativeAnswers.StorageLaw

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

/-- A duplicate commit at a completed key identifies the exact previously
retained row and preserves its physical table address. -/
theorem engine_duplicate_retained
    {state : NativeEngine} {next : NativeEngine} {target path : Usize}
    {table : engine.Table} {row : Answer}
    (present : state.tables.val[target.val]? = some table)
    (indexed : Indexed table.index table.rows.val)
    (completed : Walk (edgeView table.index.edges) 0#usize (keyOf row) path)
    (returned : engine.Engine.commit_publication_leaf nativeStorage state target path row =
      .ok (.Ok .Duplicate, next)) :
    next.plan = state.plan ∧
    ∃ (offset : Usize) (existing : Answer) (after : engine.Table),
      table.rows.val[offset.val]? = some existing ∧
      keyOf existing = keyOf row ∧
      next.tables.val[target.val]? = some after ∧ after.rows.val[offset.val]? = some existing := by
  obtain ⟨offset, leaf⟩ := engine_duplicate_leaf present returned
  obtain ⟨existing, retained, prior⟩ := indexed.rows.byLeaf path offset leaf
  have same := prior.same_leaf indexed.ordered completed
  obtain ⟨plan, _, rows, index, tables, unchanged⟩ :=
    NativePublication.engine_commit_publication_rows present returned
  have still := (List.getElem?_eq_some_iff.mp present).1
  have readAfter : next.tables.val[target.val]? = some { table with rows, index } := by
    rw [tables, List.getElem?_set_self]
    exact still
  refine ⟨plan, offset, existing, { table with rows, index }, retained, same, readAfter, ?_⟩
  change rows.val[offset.val]? = some existing
  change rows.val = table.rows.val at unchanged
  rw [unchanged]
  exact retained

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
  obtain ⟨plan, offset, existing, after, retained, same, readAfter, still⟩ :=
    engine_duplicate_retained present indexed completed returned
  refine ⟨offset, existing, after, retained, same, readAfter, still, ?_⟩
  intro σ
  have den := NativePublication.key_denotation M names query same.symm σ
  simpa only [NativeObservation.answerDenotation, plan] using den

private def errorFields : delivery.DeliveryError → _root_.rwlog_agenda.delivery.DeliveryError
  | .Invalid => .Invalid
  | .Capacity => .Capacity

private def statusFields {A B : Type} (f : A → B) :
    core.result.Result A delivery.DeliveryError → core.result.Result B _root_.rwlog_agenda.delivery.DeliveryError
  | .Ok value => .Ok (f value)
  | .Err error => .Err (errorFields error)

private theorem descend_corresponds (leaves : Vec (Option Usize)) (edges : Edges)
    (path : Usize) (cell : publication.KeyCell) :
    Std.bind (publication.descend dictionary leaves edges path cell)
      (fun (status, after, updated) => .ok (statusFields id status, after, updated)) =
    _root_.rwlog_agenda.publication.descend edgeDictionary leaves edges path (cellFields cell) := by
  unfold publication.descend _root_.rwlog_agenda.publication.descend
  simp only
  by_cases outside : path ≥ Vec.len leaves
  · simp [outside, statusFields, errorFields]
  · simp only [ite_eq_right outside, Std.bind_assoc]
    change Std.bind (dictionary.find edges (path, cell)) _ =
      Std.bind (dictionary.find edges (path, nativeCell (cellFields cell))) _
    simp only [nativeCell_roundtrip]
    congr 1
    funext found
    cases found with
    | some old => simp [statusFields]
    | none =>
      by_cases full : Vec.len leaves = core.num.Usize.MAX
      · simp [full, statusFields, errorFields]
      · simp only [ite_eq_right full, Std.bind_assoc]
        congr 1
        funext allocated
        simp only [edgeDictionary, nativeEdge, nativeCell_roundtrip, Std.bind_ok,
          statusFields, id_eq]

private theorem read_spec {A B : Type} {call : Result A} {read : A → B} {post : B → Prop}
    (known : Std.bind call (fun value => .ok (read value)) ⦃ out => post out ⦄) :
    call ⦃ out => post (read out) ⦄ := by
  cases call using Result.cases with
  | ret value =>
    simp only [Std.bind_ok, WP.spec_ok] at known ⊢
    exact known
  | vis effect resume =>
    simp only [Std.bind_vis, WP.spec_vis] at known
  | div =>
    simp only [Std.bind_div, WP.spec_div] at known

private theorem descend_native (leaves : Vec (Option Usize)) (edges : Edges)
    (path : Usize) (cell : publication.KeyCell) (rows : List Answer)
    (ordered : Ordered (edgeView edges) leaves.val.length)
    (indexed : RowsIndexed (edgeView edges) keyOf leaves.val rows) :
    publication.descend dictionary leaves edges path cell ⦃ out =>
      RuntimePublicationKey.DescentAt edgeView leaves edges (path, cellFields cell)
        (statusFields id out.1, out.2) ∧
      Ordered (edgeView out.2.2) out.2.1.val.length ∧
      RowsIndexed (edgeView out.2.2) keyOf out.2.1.val rows ⦄ := by
  let post (out : core.result.Result Usize _root_.rwlog_agenda.delivery.DeliveryError ×
      Vec (Option Usize) × Edges) :=
    RuntimePublicationKey.DescentAt edgeView leaves edges (path, cellFields cell) out ∧
    Ordered (edgeView out.2.2) out.2.1.val.length ∧
    RowsIndexed (edgeView out.2.2) keyOf out.2.1.val rows
  have exactStep :
      _root_.rwlog_agenda.publication.descend edgeDictionary leaves edges path (cellFields cell) ⦃ out =>
        post out ⦄ :=
    WP.spec_and
      (RuntimePublicationKey.descend_spec edgeDictionary edgeView edge_index_exact leaves edges path
        (cellFields cell))
      (WP.spec_and
        (RuntimePublicationKey.descend_ordered_spec edgeDictionary edgeView edge_index_exact leaves edges path
          (cellFields cell) ordered)
        (RuntimePublicationKey.descend_indexed_spec edgeDictionary edgeView edge_index_exact leaves edges path
          (cellFields cell) keyOf rows indexed))
  have same := congrArg (fun call => WP.spec call post) (descend_corresponds leaves edges path cell)
  exact read_spec (call := publication.descend dictionary leaves edges path cell)
    (read := fun out => (statusFields id out.1, out.2)) (post := post) (same.mpr exactStep)

private def phaseOption (value : Option (Usize × publication.PublishPhase)) :
    Option (Usize × _root_.rwlog_agenda.publication.PublishPhase) :=
  value.map fun (path, phase) => (path, phaseFields phase)

private theorem advance_native (index : RowIndex) (path : Usize) (row : Answer)
    (phase : publication.PublishPhase) (rows : List Answer) (known : Indexed index rows)
    {visited : List _root_.rwlog_agenda.publication.KeyCell} (cursor : CursorAt index path phase row visited) :
    publication.advance_key dictionary index.leaves index.edges path row.width row.columns.deref
      row.constraints.deref phase ⦃ result =>
        RuntimePublicationKey.KeyAdvanceAt edgeView keyOf rows index.leaves index.edges path
          ⟨row.width, row.columns.val, row.constraints.val⟩ (phaseFields phase) visited
          (statusFields phaseOption result.1, result.2) ⦄ := by
  unfold publication.advance_key
  step with NativePublication.next_cell_exact row.width row.columns.deref row.constraints.deref phase
    as ⟨result, exactStep⟩
  have receipt : Receipt ⟨row.width, row.columns.val, row.constraints.val⟩
      (phaseFields phase) (stepFields result) := by
    simpa only [Vec.deref, Slice.from_val] using exactStep
  have exactVisit := RuntimePublicationKey.visited_of_receipt cursor.traversed receipt
  cases result with
  | Cell cell next =>
    refine WP.spec_bind (descend_native index.leaves index.edges path cell rows known.ordered known.rows) ?_
    rintro ⟨status, expanded, updated⟩ ⟨changeAt, orderedNext, indexedNext⟩
    change Std.bind _ _ ⦃ _ => _ ⦄
    cases status with
    | Err error =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        Std.bind_ok, bind_tc_ok, WP.spec_ok]
      obtain ⟨sameLeaves, sameEdges, failure⟩ := changeAt
      change expanded.val = index.leaves.val at sameLeaves
      change updated = index.edges at sameEdges
      exact ⟨⟨[], by simp [sameLeaves]⟩, fun edge addr stored => by simpa only [sameEdges] using stored,
        orderedNext, indexedNext, sameLeaves, sameEdges, cellFields cell, phaseFields next, receipt, failure⟩
    | Ok child =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.spec_ok]
      obtain ⟨installed, stable, _, allocation⟩ := changeAt
      have leafPrefix : index.leaves.val <+: expanded.val := by
        cases readEdge : edgeView index.edges (path, cellFields cell) with
        | none =>
          rw [readEdge] at allocation
          exact ⟨[none], allocation.2.1.symm⟩
        | some old =>
          rw [readEdge] at allocation
          have sameLeaves : expanded.val = index.leaves.val := allocation.2.1
          rw [sameLeaves]
      exact ⟨leafPrefix, stable, orderedNext, indexedNext, some (cellFields cell), receipt.2,
        exactVisit, (cursor.walk.kept stable).extend installed, receipt⟩
  | Skip next =>
    exact (WP.spec_ok _).mpr ⟨List.prefix_refl _, fun _ _ stored => stored, known.ordered, known.rows,
      none, receipt.2, by simpa only [stepFields, Option.toList_none, List.append_nil] using exactVisit,
      by simpa using cursor.walk, receipt, rfl, rfl, rfl⟩
  | Finish =>
    exact (WP.spec_ok _).mpr ⟨List.prefix_refl _, fun _ _ stored => stored, known.ordered, known.rows,
      receipt.2, exactVisit ▸ cursor.walk, rfl, rfl⟩

/-- The live RowIndex advances the immutable key cursor, retaining all earlier
row addresses. A ready result carries a walk for the complete offered row. -/
theorem advance_key_exact (index : RowIndex) (path : Usize) (row : Answer)
    (phase : publication.PublishPhase) (rows : List Answer) (known : Indexed index rows)
    {visited : List _root_.rwlog_agenda.publication.KeyCell} (cursor : CursorAt index path phase row visited) :
    publication.RowIndex.advance_key index path row.width row.columns.deref row.constraints.deref phase ⦃ out =>
      Indexed out.2 rows ∧
      index.leaves.val <+: out.2.leaves.val ∧
      (∀ edge addr, edgeView index.edges edge = some addr → edgeView out.2.edges edge = some addr) ∧
      match out.1 with
      | .Err _ => out.2 = index
      | .Ok none =>
        Walk (edgeView out.2.edges) 0#usize (keyOf row) path ∧ out.2 = index
      | .Ok (some (child, next)) =>
        ∃ consumed : Option _root_.rwlog_agenda.publication.KeyCell,
          CursorAt out.2 child next row (visited ++ consumed.toList) ∧
          RuntimePublicationKey.work ⟨row.width, row.columns.val, row.constraints.val⟩ (phaseFields phase) =
            RuntimePublicationKey.work ⟨row.width, row.columns.val, row.constraints.val⟩ (phaseFields next) + 1 ⦄ := by
  unfold publication.RowIndex.advance_key
  refine WP.spec_bind (advance_native index path row phase rows known cursor) ?_
  rintro ⟨status, leaves, edges⟩ ⟨leafPrefix, keepsEdges, ordered, indexed, outcome⟩
  refine (WP.spec_ok _).mpr ?_
  have positive : 0 < leaves.val.length := known.root.trans_le leafPrefix.length_le
  refine ⟨⟨positive, ordered, indexed⟩, leafPrefix, keepsEdges, ?_⟩
  have sameIndex (sameLeaves : leaves.val = index.leaves.val) (sameEdges : edges = index.edges) :
      ({ leaves, edges } : RowIndex) = index := by
    obtain ⟨oldLeaves, oldEdges⟩ := index
    change leaves.val = oldLeaves.val at sameLeaves
    change edges = oldEdges at sameEdges
    have sameVec : leaves = oldLeaves := by
      apply Vec.ext
      exact sameLeaves
    subst oldLeaves
    subst oldEdges
    rfl
  cases status with
  | Err error =>
    exact sameIndex outcome.1 outcome.2.1
  | Ok next =>
    cases next with
    | none =>
      exact ⟨outcome.2.1, sameIndex outcome.2.2.1 outcome.2.2.2⟩
    | some found =>
      obtain ⟨child, phase'⟩ := found
      obtain ⟨consumed, cost, traversed, walk, _⟩ := outcome
      exact ⟨consumed, ⟨traversed, walk⟩, cost⟩

/-- Starting a new publication points at the actual root and has consumed
no cells of its row. -/
theorem cursor_start (index : RowIndex) (row : Answer) : CursorAt index 0#usize .Width row [] :=
  ⟨RuntimePublicationKey.at_start _, .empty _⟩

private theorem set_present {A : Type} (values : List A) (index : Nat) (value : A) :
    values.set_opt index (some value) = values.set index value := by
  induction values generalizing index with
  | nil => rfl
  | cons first rest ih =>
    cases index with
    | zero => rfl
    | succ index =>
      simpa [List.set_opt, List.set] using congrArg (first :: ·) (ih index)

private theorem engine_advance_full
    {state next : NativeEngine} {target path : Usize} {phase : publication.PublishPhase}
    {table : engine.Table} {row : Answer}
    {result : Option (Usize × publication.PublishPhase)}
    {visited : List _root_.rwlog_agenda.publication.KeyCell}
    (present : state.tables.val[target.val]? = some table)
    (known : Indexed table.index table.rows.val)
    (cursor : CursorAt table.index path phase row visited)
    (returned : engine.Engine.advance_publication_key nativeStorage state target path phase row =
      .ok (.Ok result, next)) :
    next.plan = state.plan ∧
    ∃ index : RowIndex,
      next.tables.val = state.tables.val.set target.val { table with index } ∧
      next.tables.val[target.val]? = some { table with index } ∧
      Indexed index table.rows.val ∧
      (∀ edge addr, edgeView table.index.edges edge = some addr → edgeView index.edges edge = some addr) ∧
      match result with
      | none => index = table.index ∧ Walk (edgeView index.edges) 0#usize (keyOf row) path
      | some (child, phase') =>
        ∃ consumed : Option _root_.rwlog_agenda.publication.KeyCell,
          CursorAt index child phase' row (visited ++ consumed.toList) ∧
          RuntimePublicationKey.work ⟨row.width, row.columns.val, row.constraints.val⟩ (phaseFields phase) =
            RuntimePublicationKey.work ⟨row.width, row.columns.val, row.constraints.val⟩ (phaseFields phase') + 1 := by
  unfold engine.Engine.advance_publication_key at returned
  have read : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice engine.Table)
      state.tables.slice target = .ok (some table, state.tables.slice.set_opt target) := by
    change Result.ok (state.tables.val[target.val]?, state.tables.slice.set_opt target) = _
    rw [present]
  simp only [Vec.deref_mut, lift, Std.bind_ok] at returned
  obtain ⟨⟨found, replace⟩, selected, afterSelect⟩ := returnedBind returned
  rw [read] at selected
  cases Result.ok_injective selected
  simp only [StdStorage.arc_deref, Std.bind_ok] at afterSelect
  obtain ⟨⟨status, index⟩, ran, rest⟩ := returnedBind afterSelect
  have progress := advance_key_exact table.index path row phase table.rows.val known cursor
  rw [ran, WP.spec_ok] at progress
  obtain ⟨mapped, didMap, packed⟩ := returnedBind rest
  cases Result.ok_injective packed
  cases status with
  | Err error =>
    simp only [core.result.Result.map_err] at didMap
    obtain ⟨_, _, impossible⟩ := returnedBind didMap
    cases Result.ok_injective impossible
  | Ok actual =>
    simp only [core.result.Result.map_err_ok] at didMap
    cases Result.ok_injective didMap
    have written : (state.tables.slice.set_opt target (some { table with index })).val =
        state.tables.val.set target.val { table with index } :=
      (Slice.set_opt_val_eq _ _ _).trans (set_present _ _ _)
    have afterRead : (state.tables.slice.set_opt target (some { table with index })).val[target.val]? =
        some { table with index } := by
      rw [written, List.getElem?_set_self]
      exact (List.getElem?_eq_some_iff.mp present).1
    refine ⟨rfl, index, written, afterRead, progress.1, progress.2.2.1, ?_⟩
    cases result with
    | none => exact ⟨progress.2.2.2.2, progress.2.2.2.1⟩
    | some value => exact progress.2.2.2

/-- Advance in the actual target table, retaining its physical rows and
returning either the next exact cursor or the completed walk for this key. -/
theorem engine_advance_exact
    {state next : NativeEngine} {target path : Usize} {phase : publication.PublishPhase}
    {table : engine.Table} {row : Answer}
    {result : Option (Usize × publication.PublishPhase)}
    {visited : List _root_.rwlog_agenda.publication.KeyCell}
    (present : state.tables.val[target.val]? = some table)
    (known : Indexed table.index table.rows.val)
    (cursor : CursorAt table.index path phase row visited)
    (returned : engine.Engine.advance_publication_key nativeStorage state target path phase row =
      .ok (.Ok result, next)) :
    next.plan = state.plan ∧
    ∃ index : RowIndex,
      next.tables.val = state.tables.val.set target.val { table with index } ∧
      next.tables.val[target.val]? = some { table with index } ∧
      Indexed index table.rows.val ∧
      match result with
      | none => index = table.index ∧ Walk (edgeView index.edges) 0#usize (keyOf row) path
      | some (child, phase') =>
        ∃ consumed : Option _root_.rwlog_agenda.publication.KeyCell,
          CursorAt index child phase' row (visited ++ consumed.toList) ∧
          RuntimePublicationKey.work ⟨row.width, row.columns.val, row.constraints.val⟩ (phaseFields phase) =
            RuntimePublicationKey.work ⟨row.width, row.columns.val, row.constraints.val⟩ (phaseFields phase') + 1 := by
  obtain ⟨plan, index, tables, observed, indexed, _, progress⟩ :=
    engine_advance_full present known cursor returned
  exact ⟨plan, index, tables, observed, indexed, progress⟩

/-- Advancing one publication does not invalidate other in-flight cursors
on the same table. All their earlier edge reads remain valid. -/
theorem engine_advance_keeps
    {state next : NativeEngine} {target path : Usize} {phase : publication.PublishPhase}
    {table : engine.Table} {row : Answer}
    {result : Option (Usize × publication.PublishPhase)}
    {visited : List _root_.rwlog_agenda.publication.KeyCell}
    (present : state.tables.val[target.val]? = some table)
    (known : Indexed table.index table.rows.val)
    (cursor : CursorAt table.index path phase row visited)
    (returned : engine.Engine.advance_publication_key nativeStorage state target path phase row =
      .ok (.Ok result, next)) :
    ∃ index : RowIndex,
      next.tables.val = state.tables.val.set target.val { table with index } ∧
      ∀ edge addr, edgeView table.index.edges edge = some addr → edgeView index.edges edge = some addr := by
  obtain ⟨_, index, tables, _, _, retained, _⟩ :=
    engine_advance_full present known cursor returned
  exact ⟨index, tables, retained⟩

theorem CursorAt.kept {before after : RowIndex} {path : Usize}
    {phase : publication.PublishPhase} {row : Answer}
    {visited : List _root_.rwlog_agenda.publication.KeyCell}
    (cursor : CursorAt before path phase row visited)
    (keeps : ∀ edge addr, edgeView before.edges edge = some addr →
      edgeView after.edges edge = some addr) :
    CursorAt after path phase row visited :=
  ⟨cursor.traversed, cursor.walk.kept keeps⟩

/-- The concrete Rust index starts with one empty root leaf and no row keys. -/
theorem index_default_exact :
    publication.RowIndex.Insts.CoreDefaultDefault.default ⦃ out => Indexed out [] ⦄ := by
  unfold publication.RowIndex.Insts.CoreDefaultDefault.default
  have room : (Vec.new (Option Usize)).val.length < Usize.max := by
    change 0 < Usize.max
    scalar_tac
  step with Vec.push_spec (Vec.new (Option Usize)) none room as ⟨leaves, added⟩
  simp only [_root_.std.collections.hash.map.HashMapKVRandomStateGlobal.new, Std.bind_ok]
  refine (WP.spec_ok _).mpr ⟨?_, ?_, ?_⟩
  · simp [added, Vec.new]
  · constructor
    · intro _ _ emptyEdge
      cases emptyEdge
    · intro _ _ _ emptyEdge _
      cases emptyEdge
  · constructor
    · intro _ _ missing
      cases missing
    · intro path offset occupied
      simp only [added, Vec.new] at occupied
      cases slot : path.val with
      | zero => simp [slot] at occupied
      | succ n => simp [slot] at occupied

private def debtFields (debt : Outstanding) : _root_.rwlog_agenda.Outstanding :=
  ⟨debt.activations, debt.deliveries, debt.pairs, debt.kernels, debt.reductions, debt.publications⟩

private def publicationFields : delivery.Publication → _root_.rwlog_agenda.delivery.Publication
  | .Duplicate => .Duplicate
  | .Appended index limit => .Appended index limit

private def committedFields (record : delivery.Committed) : _root_.rwlog_agenda.delivery.Committed :=
  ⟨debtFields record.updated, publicationFields record.publication⟩

private theorem commit_corresponds {Row : Type} (rows : Vec Row) (leaf : Option Usize)
    (readers : Usize) (row : Row) (debt : Outstanding) :
    Std.bind (delivery.commit_publication rows leaf readers row debt)
      (fun (status, kept, written) => .ok (statusFields committedFields status, kept, written)) =
    _root_.rwlog_agenda.delivery.commit_publication rows leaf readers row (debtFields debt) := by
  unfold delivery.commit_publication _root_.rwlog_agenda.delivery.commit_publication
  simp only [lift, Std.bind_ok, debtFields]
  cases debt.publications.checked_sub 1#usize with
  | none => simp only [Std.bind_ok, statusFields, errorFields]
  | some remaining =>
    cases leaf with
    | some index => simp only [Std.bind_ok, statusFields, committedFields, publicationFields, debtFields]
    | none =>
      cases debt.deliveries.checked_add readers with
      | none => simp only [Std.bind_ok, statusFields, errorFields]
      | some paid =>
        by_cases full : Vec.len rows = core.num.Usize.MAX
        · simp [full, statusFields, errorFields]
        · simp [full, Std.bind_assoc, statusFields, committedFields, publicationFields, debtFields]

private theorem commit_leaf_corresponds {Row : Type} (leaves : Vec (Option Usize)) (path : Usize)
    (rows : Vec Row) (readers : Usize) (row : Row) (debt : Outstanding) :
    Std.bind (publication.commit_leaf leaves path rows readers row debt)
      (fun out => .ok (statusFields committedFields out.1, out.2)) =
    _root_.rwlog_agenda.publication.commit_leaf leaves path rows readers row (debtFields debt) := by
  unfold publication.commit_leaf _root_.rwlog_agenda.publication.commit_leaf
  simp only
  by_cases outside : path ≥ Vec.len leaves
  · simp [outside, statusFields, errorFields]
  · simp only [ite_eq_right outside, Std.bind_assoc]
    congr 1
    funext selected
    obtain ⟨prior, put⟩ := selected
    have same := congrArg (fun call =>
      Std.bind call (fun (status, rows', leaf') => .ok (status, put leaf', rows')))
      (commit_corresponds rows prior readers row debt)
    change Std.bind
        (Std.bind (delivery.commit_publication rows prior readers row debt)
          (fun (status, rows', leaf') => .ok (status, put leaf', rows')))
        (fun out => .ok (statusFields committedFields out.1, out.2)) =
      Std.bind (_root_.rwlog_agenda.delivery.commit_publication rows prior readers row (debtFields debt))
        (fun (status, rows', leaf') => .ok (status, put leaf', rows'))
    simpa only [Std.bind_assoc, Std.bind_ok] using same

private theorem commit_leaf_indexed (index : RowIndex) (path : Usize) (rows : Vec Answer)
    (readers : Usize) (row : Answer) (debt : Outstanding)
    (known : Indexed index rows.val) (completed : Walk (edgeView index.edges) 0#usize (keyOf row) path) :
    publication.commit_leaf index.leaves path rows readers row debt ⦃ out =>
      Indexed { leaves := out.2.1, edges := index.edges } out.2.2.val ⦄ := by
  have rootAt : (0#usize : Usize).val < index.leaves.val.length := by simpa using known.root
  have inside : path.val < index.leaves.val.length := completed.in_bounds known.ordered rootAt
  let post (out : core.result.Result _root_.rwlog_agenda.delivery.Committed
        _root_.rwlog_agenda.delivery.DeliveryError × Vec (Option Usize) × Vec Answer) :=
    Indexed { leaves := out.2.1, edges := index.edges } out.2.2.val
  have portable : _root_.rwlog_agenda.publication.commit_leaf index.leaves path rows readers row
      (debtFields debt) ⦃ out => post out ⦄ := by
    apply WP.spec_mono (RuntimePublicationKey.commit_leaf_spec index.leaves path rows readers row
      (debtFields debt) inside)
    rintro ⟨outcome, leaves', rows'⟩ ⟨before, after, old, write, issued⟩
    have length : leaves'.val.length = index.leaves.val.length := by
      change leaves'.val = index.leaves.val.set path.val after at write
      rw [write, List.length_set]
    have positive : 0 < leaves'.val.length := by rw [length]; exact known.root
    have ordered : Ordered (edgeView index.edges) leaves'.val.length := by
      rw [length]
      exact known.ordered
    refine ⟨positive, ordered, ?_⟩
    exact (RuntimePublicationKey.indexed_write (edgeView index.edges) keyOf index.leaves leaves'
      path rows rows' readers row (debtFields debt) known.ordered known.rows completed
      outcome before after old write issued).1
  have same := congrArg (fun call => WP.spec call post)
    (commit_leaf_corresponds index.leaves path rows readers row debt)
  exact read_spec (call := publication.commit_leaf index.leaves path rows readers row debt)
    (read := fun out => (statusFields committedFields out.1, out.2))
    (post := post) (same.mpr portable)

private theorem publish_leaf_indexed {Work Queue : Type}
    (construct : delivery.DeliveryWork Work) (fifo : queue.Fifo Queue (queue.Ticketed Work))
    (closed : Bool) (index : RowIndex) (path : Usize) (rows : Vec Answer)
    (readers : Usize) (row : Answer) (debt : Outstanding) (source : Usize)
    (pending : Queue) (ticket : U64)
    (known : Indexed index rows.val) (completed : Walk (edgeView index.edges) 0#usize (keyOf row) path)
    {out : core.result.Result delivery.Publication delivery.DeliveryError ×
      Vec (Option Usize) × Vec Answer × Outstanding × Queue × U64}
    (returned : publication.publish_leaf construct fifo closed index.leaves path rows readers row debt
      source pending ticket = .ok out) :
    Indexed { index with leaves := out.2.1 } out.2.2.1.val := by
  unfold publication.publish_leaf at returned
  cases closed
  case true =>
    simp only [↓reduceIte] at returned
    cases Result.ok_injective returned
    exact known
  simp only [Bool.false_eq_true, ↓reduceIte] at returned
  obtain ⟨blocked, _, left⟩ := returnedBind returned
  cases blocked
  case true =>
    simp only [↓reduceIte] at left
    cases Result.ok_injective left
    exact known
  simp only [Bool.false_eq_true, ↓reduceIte] at left
  obtain ⟨⟨status, leaves', rows'⟩, ran, left⟩ := returnedBind left
  have exactWrite := commit_leaf_indexed index path rows readers row debt known completed
  rw [ran, WP.spec_ok] at exactWrite
  cases status with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at left
    subst out
    exact exactWrite
  | Ok record =>
    change Std.bind
      (core.result.Result.Insts.CoreOpsTry.branch
        (core.result.Result.Ok record : core.result.Result _ delivery.DeliveryError)) _ = .ok out at left
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at left
    cases event : record.publication with
    | Duplicate =>
      simp only [event] at left
      cases Result.ok_injective left
      exact exactWrite
    | Appended offset limit =>
      simp only [event] at left
      by_cases hasReaders : limit > 0#usize
      · simp only [ite_eq_left hasReaders] at left
        obtain ⟨_, _, left⟩ := returnedBind left
        obtain ⟨⟨next, _⟩, _, left⟩ := returnedBind left
        cases next <;> simp [core.option.Option.ok_or,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at left <;> subst out <;> exact exactWrite
      · simp only [ite_eq_right hasReaders] at left
        cases Result.ok_injective left
        exact exactWrite

private theorem indexed_row_publish {Work Queue : Type}
    (construct : delivery.DeliveryWork Work) (fifo : queue.Fifo Queue (queue.Ticketed Work))
    (index : RowIndex) (closed : Bool) (path : Usize) (rows : Vec Answer)
    (readers : Usize) (row : Answer) (debt : Outstanding) (source : Usize)
    (pending : Queue) (ticket : U64)
    (known : Indexed index rows.val) (completed : Walk (edgeView index.edges) 0#usize (keyOf row) path)
    {out : core.result.Result delivery.Publication delivery.DeliveryError × RowIndex ×
      Vec Answer × Outstanding × Queue × U64}
    (returned : publication.RowIndex.publish construct fifo index closed path rows readers row debt
      source pending ticket = .ok out) :
    out.2.1.edges = index.edges ∧ Indexed out.2.1 out.2.2.1.val := by
  unfold publication.RowIndex.publish at returned
  obtain ⟨⟨status, leaves', rows', debt', pending', ticket'⟩, ran, packed⟩ := returnedBind returned
  cases Result.ok_injective packed
  exact ⟨rfl, publish_leaf_indexed construct fifo closed index path rows readers row debt source
    pending ticket known completed ran⟩

/-- A native commit preserves the index links from retained rows to trie
leaves and back, whether it appends, duplicates, or reports an error.
The commit leaves all edges and other table slots unchanged. -/
theorem engine_commit_indexed
    {state next : NativeEngine} {target path : Usize} {table : engine.Table} {row : Answer}
    {outcome : core.result.Result delivery.Publication engine.EngineError}
    (present : state.tables.val[target.val]? = some table)
    (known : Indexed table.index table.rows.val)
    (completed : Walk (edgeView table.index.edges) 0#usize (keyOf row) path)
    (returned : engine.Engine.commit_publication_leaf nativeStorage state target path row =
      .ok (outcome, next)) :
    ∃ after : engine.Table,
      next.tables.val = state.tables.val.set target.val after ∧
      next.tables.val[target.val]? = some after ∧
      after.index.edges = table.index.edges ∧ Indexed after.index after.rows.val := by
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
  have links := indexed_row_publish _ _ _ _ _ _ _ _ _ _ _ _ known completed ran
  obtain ⟨mapped, _, packed⟩ := returnedBind rest
  cases Result.ok_injective packed
  have written : (state.tables.slice.set_opt target (some { table with rows, index })).val =
      state.tables.val.set target.val { table with rows, index } :=
    (Slice.set_opt_val_eq _ _ _).trans (set_present _ _ _)
  have afterRead : (state.tables.slice.set_opt target (some { table with rows, index })).val[target.val]? =
      some { table with rows, index } := by
    rw [written, List.getElem?_set_self]
    exact (List.getElem?_eq_some_iff.mp present).1
  exact ⟨{ table with rows, index }, written, afterRead, links⟩

end
end RwLogVerified.NativePublicationIndex
