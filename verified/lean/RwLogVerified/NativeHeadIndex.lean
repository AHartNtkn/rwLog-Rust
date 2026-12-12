import RwlogEngine.Funs
import RwlogNativeAnswers.StorageLaw
import RwLogVerified.RuntimeJoinIndex

open Aeneas Aeneas.Std Result RwLog RwLog.Runtime

namespace RwLogVerified.NativeHeadIndex

abbrev Head := rwlog_engine.rwlog_term.view.JoinHead
abbrev Index := rwlog_engine.join_index.HeadIndex
abbrev Bucket := alloc.vec.Vec Usize
abbrev Buckets := List (Head × Bucket)

private instance : DecidableEq Head := fun left right => by
  cases left <;> cases right
  case Symbol.Symbol a b => exact decidable_of_iff (a = b) (by simp)
  all_goals first | exact isTrue rfl | exact isFalse (by intro eq; cases eq)

private abbrev headEq := rwlog_engine.rwlog_term.view.JoinHead.Insts.CoreCmpEq

private theorem head_eq (lhs rhs : Head) :
    rwlog_engine.rwlog_term.view.JoinHead.Insts.CoreCmpPartialEqJoinHead.eq lhs rhs =
      .ok (decide (lhs = rhs)) := by
  cases lhs <;> cases rhs <;> simp [rwlog_engine.rwlog_term.view.JoinHead.read_discriminant,
    rwlog_engine.rwlog_term.view.JoinHead.Insts.CoreCmpPartialEqJoinHead.eq, core.cmp.impls.PartialEqUsize.eq,
    lift]

private def findBucket (key : Head) : Buckets → Option Bucket
  | [] => none
  | (stored, bucket) :: rest => if key = stored then some bucket else findBucket key rest

def rows (index : Index) (key : Head) : List Usize :=
  ((findBucket key index.buckets).getD (alloc.vec.Vec.new Usize)).val

private theorem lookup_eq (key : Head) (entries : Buckets) :
    StdStorage.lookup (core.borrow.Borrow.Blanket Head) headEq key entries =
      .ok (findBucket key entries) := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨stored, bucket⟩
    by_cases equal : key = stored <;> simp [StdStorage.lookup, head_eq, findBucket, ih, core.borrow.Borrow.Blanket.borrow, equal]

/-- The real index returns the contents of the selected bucket, or the empty slice. -/
theorem rows_spec (index : Index) (key : Head) :
    index.rows key ⦃ out => out.val = rows index key ⦄ := by
  unfold rwlog_engine.join_index.HeadIndex.rows
  simp only [rwlog_engine.std.collections.hash.map.HashMap.get, _root_.std.collections.hash.map.HashMap.get,
    lookup_eq, Std.bind_ok]
  cases read : findBucket key index.buckets <;> simp [rows, read, alloc.vec.Vec.deref, alloc.vec.Vec.new,
    Array.to_slice, Std.Array.empty]

/-- These are the two exact slices used by the live rigid candidate cursor. -/
theorem bucket_slices_spec (index : Index) (key : Head) :
    index.bucket_slices key ⦃ out => out.1.val = rows index key ∧ out.2.val = rows index .Open ⦄ := by
  unfold rwlog_engine.join_index.HeadIndex.bucket_slices
  refine WP.spec_bind (rows_spec index key) fun same sameRead => ?_
  refine WP.spec_bind (rows_spec index .Open) fun opened openRead => ?_
  exact (WP.spec_ok _).mpr ⟨sameRead, openRead⟩

/-- The live capture lengths count exactly the selected and open row IDs. -/
theorem bucket_lengths_spec (index : Index) (key : Head) :
    index.bucket_lengths key ⦃ out => out.1.val = (rows index key).length ∧
      out.2.val = (rows index .Open).length ⦄ := by
  unfold rwlog_engine.join_index.HeadIndex.bucket_lengths
  refine WP.spec_bind (bucket_slices_spec index key) fun out obs => ?_
  rcases out with ⟨same, opened⟩
  simp [Slice.len, obs.1, obs.2]

/-- Numeric codes use the fixed source interner when decoded as semantic heads. -/
def decodeHead (names : Nat → Sym) : Head → HeadKey
  | .Open => .openSlot
  | .Symbol symbol => .symbol (names symbol.val)
  | .Application => .application

def Exact (index : Index) (names : Nat → Sym) (keys : List HeadKey) : Prop :=
  ∀ head, (rows index head).map UScalar.val = RuntimeJoinIndex.bucketFor keys (decodeHead names head)

/-- The actual two native slices supply the exact premises of the existing rigid capture proof. -/
theorem bucket_slices_exact (index : Index) (names : Nat → Sym) (keys : List HeadKey)
    (exactIndex : Exact index names keys) (head : Head) :
    index.bucket_slices head ⦃ out =>
      out.1.val.map UScalar.val = RuntimeJoinIndex.bucketFor keys (decodeHead names head) ∧
      out.2.val.map UScalar.val = RuntimeJoinIndex.bucketFor keys .openSlot ⦄ := by
  apply WP.spec_mono (bucket_slices_spec index head)
  intro out ⟨same, opened⟩
  exact ⟨same ▸ exactIndex head, opened ▸ exactIndex .Open⟩

section Writeback

open rwlog_engine.MapEntry (entryValue focusEntry)

private abbrev Entry := rwlog_engine.std.collections.hash.map.Entry Head Bucket alloc.alloc.Global

private def Replaces (before : Buckets) (key : Head) (value : Bucket) (after : Buckets) : Prop :=
  findBucket key after = some value ∧
    ∀ other, other ≠ key → findBucket other after = findBucket other before

private theorem focusEntry_spec (key : Head) (entries : Buckets) :
    focusEntry (A := alloc.alloc.Global) headEq key entries ⦃ focused =>
      entryValue focused.1 = findBucket key entries ∧
        ∀ replacement value, entryValue replacement = some value →
          Replaces entries key value (focused.2 replacement) ⦄ := by
  induction entries with
  | nil =>
    simp only [focusEntry, WP.spec_ok]
    refine ⟨rfl, ?_⟩
    intro replacement value observed
    refine ⟨?_, ?_⟩
    · simp [findBucket, observed]
    · intro other different
      simp [findBucket, observed, different]
  | cons entry rest ih =>
    rcases entry with ⟨stored, bucket⟩
    unfold focusEntry
    simp only [head_eq, Std.bind_ok, decide_eq_true_eq]
    by_cases found : key = stored
    · subst stored
      rw [ite_eq_left (show key = key from rfl), WP.spec_ok]
      refine ⟨by simp [entryValue, findBucket], ?_⟩
      intro replacement value observed
      refine ⟨?_, ?_⟩
      · simp [findBucket, observed]
      · intro other different
        simp [findBucket, different]
    · rw [ite_eq_right found]
      refine WP.spec_bind ih fun ⟨focused, put⟩ ⟨read, patched⟩ => ?_
      change WP.spec (Result.ok (focused, fun next : Entry => (stored, bucket) :: put next)) _
      rw [WP.spec_ok]
      refine ⟨by simp [findBucket, found, read], ?_⟩
      intro replacement value observed
      obtain ⟨written, untouched⟩ := patched replacement value observed
      refine ⟨by simp [findBucket, found, written], ?_⟩
      intro other distinct
      by_cases same : other = stored
      · simp [findBucket, same]
      · simp [findBucket, same, untouched other distinct]

private theorem orDefault_spec (entry : Entry) :
    rwlog_engine.std.collections.hash.map.EntryAKVGlobal.or_default
      (rwlog_engine.alloc.vec.Vec.Insts.CoreDefaultDefault Usize) entry ⦃ selected =>
      selected.1 = (entryValue entry).getD (alloc.vec.Vec.new Usize) ∧
      ∀ value, entryValue (selected.2 value) = some value ⦄ := by
  cases entry with
  | Occupied data => rcases data with ⟨key, value⟩; exact (WP.spec_ok _).mpr ⟨rfl, fun _ => rfl⟩
  | Vacant data =>
    rcases data with ⟨key, value⟩
    cases value <;> simp [rwlog_engine.std.collections.hash.map.EntryAKVGlobal.or_default,
      entryValue,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default]

def InsertAt (before : Index) (key : Head) (arrival : Usize)
    (out : core.result.Result Unit rwlog_engine.join_index.IndexError × Index) : Prop :=
  (∀ other, other ≠ key → rows out.2 other = rows before other) ∧
    match out.1 with
    | .Ok () => rows out.2 key = rows before key ++ [arrival]
    | .Err _ => rows out.2 key = rows before key

private theorem replaced_at {before : Index} {key : Head} {arrival : Usize} {after : Buckets}
    {value : Bucket} {status : core.result.Result Unit rwlog_engine.join_index.IndexError}
    (patch : Replaces before.buckets key value after)
    (changed : match status with
      | .Ok () => value.val = rows before key ++ [arrival]
      | .Err _ => value.val = rows before key) :
    InsertAt before key arrival (status, ⟨after⟩) := by
  refine ⟨?_, ?_⟩
  · intro other distinct
    simp only [rows, patch.2 other distinct]
  · cases status with
    | Ok acceptedUnit => cases acceptedUnit; simpa [rows, patch.1] using changed
    | Err error => simpa [rows, patch.1] using changed

private theorem nativeAppend_spec (previous : Bucket) (arrival : Usize) :
    rwlog_engine.rwlog_agenda.candidates.append_index previous arrival ⦃ out =>
      RuntimeJoinCursor.AppendAt previous.val arrival out ⦄ :=
  RuntimeJoinCursor.append_index_spec previous arrival

open rwlog_engine.join_index in
/-- A successful native insert appends one row only to the selected bucket. A refused
    insert preserves every logical bucket, including the empty value of a vacant key. -/
theorem insert_spec (index : Index) (key : Head) (arrival : Usize) :
    index.insert key arrival ⦃ out => InsertAt index key arrival out ⦄ := by
  obtain ⟨mapStatus, mapReserve⟩ := StdStorage.reserve_payload .hashMap (Head × Bucket)
    index.buckets index.buckets.length 1#usize
  unfold HeadIndex.insert
  simp only [rwlog_engine.std.collections.hash.map.HashMap.try_reserve,
    _root_.std.collections.hash.map.HashMap.try_reserve, mapReserve, Std.bind_ok]
  cases mapStatus with
  | Err error =>
    simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,
      HeadIndex.insert.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorIndexError.call_once,
      InsertAt]
  | Ok acceptedUnit =>
    cases acceptedUnit
    simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      rwlog_engine.std.collections.hash.map.HashMap.entry]
    refine WP.spec_bind (focusEntry_spec key index.buckets) fun ⟨entry, put⟩ ⟨entryRead, writeback⟩ => ?_
    refine WP.spec_bind (orDefault_spec entry) fun ⟨bucket, replace⟩ ⟨bucketRead, refreshed⟩ => ?_
    have oldRows : bucket.val = rows index key := by
      simp only [rows, ← entryRead, ← bucketRead]
    have permitted (value : Bucket) : Replaces index.buckets key value (put (replace value)) :=
      writeback (replace value) value (refreshed value)
    obtain ⟨bucketStatus, bucketReserve⟩ := StdStorage.reserve_payload .vector Usize bucket bucket.val.length 1#usize
    simp only [alloc.vec.Vec.try_reserve]
    change WP.spec (Std.bind (StdStorage.reserve .vector Usize bucket bucket.val.length 1#usize) _) _
    rw [bucketReserve, Std.bind_ok]
    cases bucketStatus with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        HeadIndex.insert.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorIndexError.call_once]
      exact replaced_at (arrival := arrival) (status := .Err .Capacity) (permitted bucket) oldRows
    | Ok acceptedUnit =>
      cases acceptedUnit
      simp
      refine WP.spec_bind (nativeAppend_spec bucket arrival) fun ⟨accepted, next⟩ appended => ?_
      cases accepted with
      | false => exact (WP.spec_ok _).mpr (replaced_at (status := .Err .Invalid) (permitted next) (appended.1.trans oldRows))
      | true => exact (WP.spec_ok _).mpr (replaced_at (status := .Ok ()) (permitted next) (by simpa [oldRows] using appended.1))

private theorem decodeHead_injective {names : Nat → Sym} (injective : Function.Injective names) :
    Function.Injective (decodeHead names) := by
  intro lhs rhs equal
  cases lhs <;> cases rhs <;> simp [decodeHead] at equal ⊢
  exact UScalar.val_eq_imp _ _ (injective equal)

/-- The Rust append updates the semantic delivery history exactly on success. -/
theorem insert_exact_spec (index : Index) (names : Nat → Sym) (keys : List HeadKey)
    (exactIndex : Exact index names keys) (injective : Function.Injective names)
    (head : Head) (arrival : Usize) (next : arrival.val = keys.length) :
    index.insert head arrival ⦃ out =>
      match out.1 with
      | .Ok () => Exact out.2 names (keys ++ [decodeHead names head])
      | .Err _ => Exact out.2 names keys ⦄ := by
  apply WP.spec_mono (insert_spec index head arrival)
  intro ⟨status, after⟩ ⟨keeps, changed⟩
  cases status with
  | Err error =>
    intro other
    by_cases selected : other = head
    · subst other
      exact changed ▸ exactIndex head
    · exact (keeps other selected) ▸ exactIndex other
  | Ok acceptedUnit =>
    cases acceptedUnit
    intro other
    rw [RuntimeJoinIndex.bucketFor_append]
    by_cases selected : other = head
    · subst other
      change rows after head = rows index head ++ [arrival] at changed
      simp [changed, exactIndex head, next]
    · have distinct : decodeHead names other ≠ decodeHead names head :=
        fun equal => selected (decodeHead_injective injective equal)
      simp [keeps other selected, exactIndex other, distinct]

/-- A new native index captures the empty history for every exact source key. -/
theorem empty_exact (names : Nat → Sym) :
    rwlog_engine.join_index.HeadIndex.Insts.CoreDefaultDefault.default ⦃ index => Exact index names [] ⦄ := by
  simp [rwlog_engine.join_index.HeadIndex.Insts.CoreDefaultDefault.default,
    rwlog_engine.std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
    _root_.std.hash.random.RandomState.Insts.CoreDefaultDefault.default,
    Exact, rows, findBucket, alloc.vec.Vec.new, RuntimeJoinIndex.bucketFor]

end Writeback

section Capture

private def portableInterval (range : rwlog_engine.rwlog_agenda.candidates.Interval) :
    rwlog_agenda.candidates.Interval := ⟨range.next, range.end⟩

private def portableCursor : rwlog_engine.rwlog_agenda.candidates.Cursor → rwlog_agenda.candidates.Cursor
  | .All interval => .All (portableInterval interval)
  | .Matching same opened => .Matching (portableInterval same) (portableInterval opened)

def portableFrozen (captured : rwlog_engine.rwlog_agenda.candidates.Frozen) : rwlog_agenda.candidates.Frozen :=
  ⟨portableCursor captured.cursor, captured.count⟩

private theorem freeze_native (same opened limit : Usize) :
    rwlog_engine.rwlog_agenda.candidates.freeze_matching same opened limit ⦃ native =>
      rwlog_agenda.candidates.freeze_matching same opened limit = .ok (native.map portableFrozen) ⦄ := by
  unfold rwlog_engine.rwlog_agenda.candidates.freeze_matching rwlog_agenda.candidates.freeze_matching
  simp only [lift, Std.bind_ok]
  cases addition : same.checked_add opened with
  | none => simp
  | some count =>
    change (if count > limit then _ else _) ⦃ _ => _ ⦄
    split <;> simp_all [portableFrozen, portableCursor, portableInterval]

/-- The candidate freeze run against the two slices of the native HeadIndex
    captures exactly the compatible row IDs in the indexed delivery prefix. -/
theorem capture_rigid (index : Index) (names : Nat → Sym) (keys : List HeadKey)
    (exactIndex : Exact index names keys) (head : Head) (rigid : head ≠ .Open)
    (limit : Usize) (length : limit.val = keys.length) :
    (do
      let (same, opened) ← index.bucket_slices head
      let frozen ← rwlog_engine.rwlog_agenda.candidates.freeze_matching same.len opened.len limit
      .ok (same, opened, frozen)) ⦃ result =>
      ∃ actual, result.2.2 = some actual ∧ RuntimeJoinIndex.FrozenAt keys (decodeHead names head)
        result.1.val result.2.1.val (portableFrozen actual) ⦄ := by
  refine WP.spec_bind (bucket_slices_exact index names keys exactIndex head) fun ⟨same, opened⟩ ⟨sameAt, openedAt⟩ => ?_
  have nonOpen : decodeHead names head ≠ .openSlot := by cases head <;> simp_all [decodeHead]
  have oracle := RuntimeJoinIndex.freeze_rigid_spec keys (decodeHead names head) nonOpen same opened
    limit length sameAt openedAt
  refine WP.spec_bind (freeze_native same.len opened.len limit) fun native mapped => ?_
  rw [mapped, WP.spec_ok] at oracle
  obtain ⟨translated, result, exactCapture⟩ := oracle
  cases native with
  | none => cases result
  | some actual =>
    cases Option.some.inj result
    exact (WP.spec_ok _).mpr ⟨actual, rfl, exactCapture⟩

end Capture

section HeadRead

abbrev NativeNode := rwlog_native_graph.rwlog_term.view.Node

def portableNode : NativeNode → rwlog_term.view.Node
  | .Var id => .Var id
  | .Sym symbol => .Sym symbol
  | .App left right => .App left right

def portableNodes (nodes : Slice NativeNode) : Slice rwlog_term.view.Node :=
  Slice.from (nodes.val.map portableNode) (by simp)

def portableHead : Head → rwlog_term.view.JoinHead
  | .Open => .Open
  | .Symbol code => .Symbol code
  | .Application => .Application

open RwLogVerified.Runtime.Term (slice_get_list joinHeadAt joinHeadOfNode TermAt)

private theorem checked_head_portable (nodes : Slice NativeNode) (columns : Slice (Usize × Usize))
    (slot : Usize) (candidate : Option Usize) :
    rwlog_engine.rwlog_term.view.checked_join_head nodes columns slot candidate ⦃ head =>
      portableHead head = joinHeadAt (portableNodes nodes) columns slot candidate ⦄ := by
  unfold rwlog_engine.rwlog_term.view.checked_join_head
  cases candidate with
  | none => exact (WP.spec_ok _).mpr rfl
  | some index =>
    simp only [slice_get_list, Std.bind_ok]
    cases selected : columns.val[index.val]? with
    | none => simp [joinHeadAt, joinHeadOfNode, portableHead, selected]
    | some column =>
      obtain ⟨found, term⟩ := column
      by_cases equal : found = slot
      · subst found
        cases stored : nodes.val[term.val]? with
        | none => simp [joinHeadAt, joinHeadOfNode, portableNodes, portableHead, selected, stored]
        | some node =>
          cases node <;> simp [joinHeadAt, joinHeadOfNode, portableNodes, portableHead, portableNode, selected, stored]
      · have unequal : found.val ≠ slot.val := fun same => equal (UScalar.val_eq_imp _ _ same)
        simp [joinHeadAt, joinHeadOfNode, portableHead, selected, unequal]

/-- The actual engine head reads the native binary-search result and rechecks both
    the requested column and its arena node before selecting a rigid key. -/
theorem head_key_spec (row : rwlog_native_answers.Answer) (slot : Usize)
    (arena : rwlog_native_graph.arena.Arena) (candidate : Option Usize)
    (lookup : row.column_index slot = .ok candidate) :
    rwlog_engine.join_index.head_key row slot arena ⦃ head =>
      portableHead head = joinHeadAt (portableNodes arena.nodes.deref) row.columns.deref slot candidate ⦄ := by
  unfold rwlog_engine.join_index.head_key
  simp only [lookup, rwlog_native_graph.arena.Arena.impl.nodes, Std.bind_ok]
  exact checked_head_portable arena.nodes.deref row.columns.deref slot candidate

/-- A value satisfying the selected native column fits the actual head key.
    An absent or stale binary-search candidate is treated as an open key. -/
theorem head_key_fits (row : rwlog_native_answers.Answer) (slot : Usize)
    (arena : rwlog_native_graph.arena.Arena) (candidate : Option Usize)
    (lookup : row.column_index slot = .ok candidate) (names : Nat → Sym)
    (witness : Nat → GTerm) (value : GTerm)
    (columns : ∀ (index term : Usize), row.columns.val[index.val]? = some (slot, term) →
      ∃ pattern, TermAt (portableNodes arena.nodes.deref) names row.width.val ⟨term, 0#usize⟩ pattern ∧
        pattern.bind witness = value) :
    rwlog_engine.join_index.head_key row slot arena ⦃ head =>
      RuntimeJoinIndex.Fits names (portableHead head) value ⦄ := by
  apply WP.spec_mono (head_key_spec row slot arena candidate lookup)
  intro head observed
  have classified := RuntimeJoinIndex.checked_head_fits_spec (portableNodes arena.nodes.deref)
    row.columns.deref names row.width.val slot candidate witness value (by simpa only [RwLogVerified.Runtime.Term.deref_list] using columns)
  have expected := RwLogVerified.Runtime.Term.checked_join_head_spec (portableNodes arena.nodes.deref)
    row.columns.deref slot candidate
  obtain ⟨found, reads⟩ := WP.spec_exists (WP.spec_and classified expected)
  rw [observed, ← reads.2]
  exact reads.1

/-- Rows sharing a satisfying value pass the same semantic compatibility test as
    the native index's capture theorem. -/
theorem common_head_compatible (names : Nat → Sym) {left right : Head} {value : GTerm}
    (lhs : RuntimeJoinIndex.Fits names (portableHead left) value)
    (rhs : RuntimeJoinIndex.Fits names (portableHead right) value) :
    HeadKey.Compatible (decodeHead names left) (decodeHead names right) := by
  have bridges (head : Head) : RuntimeJoinIndex.decodeHead names (portableHead head) = decodeHead names head := by
    cases head <;> rfl
  simpa only [bridges] using RuntimeJoinIndex.fits_common_compatible lhs rhs

end HeadRead

end RwLogVerified.NativeHeadIndex
