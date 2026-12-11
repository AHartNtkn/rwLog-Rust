import RwLogVerified.SparseGuardedIndex

/-! Sparse guarded closure. Both endpoint indices describe exactly the
completed queue prefix. The cursor records the consumed endpoint row prefix. -/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core
open RwLogVerified.FiniteClosure
open RwLog.Optimized.SparseJoin (Side indices count)
open RwLogVerified.GuardedClosure (MaskAt Consequence reach_join)

namespace RwLogVerified.SparseGuarded

abbrev NativeTable := guarded_closure.sparse.Table

def processed (table : NativeTable) : List Fact := table.queue.val.take table.pivot.val

def rows (table : NativeTable) : Side → List (Vec Usize)
  | .start => table.by_start.val
  | .finish => table.by_end.val

def row (table : NativeTable) (side : Side) (pivot : Fact) : List Usize :=
  rowAt (rows table side) (side.other pivot).val

def currentSide (table : NativeTable) : Side := if table.reverse then .finish else .start

def visited (table : NativeTable) (side : Side) (pivot : Fact) : List Usize :=
  match side with
  | .start => if table.reverse then row table .start pivot else (row table .start pivot).take table.offset.val
  | .finish => if table.reverse then (row table .finish pivot).take table.offset.val else []

def Contributes (guards : List Fact) (side : Side) (pivot other pair : Fact) : Prop :=
  match side with
  | .start => Consequence guards pivot other pair
  | .finish => Consequence guards other pivot pair

def Closed (guards earlier known : List Fact) : Prop :=
  ∀ left ∈ earlier, ∀ right ∈ earlier, ∀ pair, Consequence guards left right pair → pair ∈ known

def RowClosed (guards earlier : List Fact) (pivot : Fact) (known : List Fact)
    (side : Side) (scanned : List Usize) : Prop :=
  ∀ index ∈ scanned, ∀ partner pair, earlier[index.val]? = some partner →
    Contributes guards side pivot partner pair → pair ∈ known

private theorem RowClosed.empty (guards earlier known : List Fact) (pivot : Fact) (side : Side) :
    RowClosed guards earlier pivot known side [] := by simp [RowClosed]

private theorem RowClosed.grow {guards earlier before after : List Fact}
    {pivot : Fact} {side : Side} {scanned : List Usize}
    (h : RowClosed guards earlier pivot before side scanned)
    (hGrow : before <+: after) : RowClosed guards earlier pivot after side scanned :=
  fun id hi partner pair he hd => hGrow.sublist.subset (h id hi partner pair he hd)

private theorem RowClosed.snoc {guards earlier before after : List Fact}
    {pivot other : Fact} {side : Side} {scanned : List Usize} {index : Usize}
    (h : RowClosed guards earlier pivot before side scanned)
    (hLookup : earlier[index.val]? = some other)
    (hAdd : Adds before (Contributes guards side pivot other) after) :
    RowClosed guards earlier pivot after side (scanned ++ [index]) := by
  intro id hi partner pair he hDerive
  rw [List.mem_append, List.mem_singleton] at hi
  rcases hi with old | rfl
  · exact h.grow hAdd.order id old partner pair he hDerive
  · have hEq := Option.some.inj (he.symm.trans hLookup)
    exact (hAdd.facts pair).mpr (Or.inr (hEq ▸ hDerive))

structure ActiveAt (guards : List Fact) (table : NativeTable) (pivot : Fact) : Prop where
  offset : table.offset.val ≤ (row table (currentSide table) pivot).length
  closed : ∀ side, RowClosed guards (processed table) pivot table.queue.val side (visited table side pivot)

structure TableAt (vertices : Nat) (seeds guards : List Fact) (table : NativeTable) : Prop where
  width : table.vertices.val = vertices
  mask : MaskAt vertices guards table.guard.val
  queue : WorklistAt vertices table.seen.val table.queue.val
  bound : table.pivot.val ≤ table.queue.val.length
  ended : table.pivot.val = table.queue.val.length → table.reverse = false ∧ table.offset.val = 0
  index : ∀ side, IndexAt vertices side (processed table) (rows table side)
  sound : ∀ pair ∈ table.queue.val, GuardedClosure.Reach seeds guards pair
  seeded : ∀ pair ∈ seeds, pair ∈ table.queue.val
  closed : Closed guards (processed table) table.queue.val
  active : ∀ pivot, table.queue.val[table.pivot.val]? = some pivot → ActiveAt guards table pivot

private theorem prefix_take {before after : List Fact} (h : before <+: after) {n : Nat}
    (hn : n ≤ before.length) : after.take n = before.take n := by
  obtain ⟨more, rfl⟩ := h
  exact List.take_append_of_le_length hn

private theorem prefix_get {before after : List Fact} (h : before <+: after) {n : Nat}
    (hn : n < before.length) : after[n]? = before[n]? := by
  obtain ⟨more, rfl⟩ := h
  exact List.getElem?_append_left hn

theorem TableAt.partner {vertices : Nat} {seeds guards : List Fact} {table : NativeTable}
    (h : TableAt vertices seeds guards table) (side : Side) {pivot : Fact}
    (hp : Within vertices pivot) {index : Usize} (hi : index ∈ row table side pivot) :
    index.val < table.pivot.val ∧ ∃ partner,
      (processed table)[index.val]? = some partner ∧
      table.queue.val[index.val]? = some partner ∧ side.key partner = side.other pivot := by
  have keyVal : (side.other pivot).val < vertices := by
    cases side with
    | start => exact hp.2
    | finish => exact hp.1
  obtain ⟨partner, hIndex, hKey⟩ := (h.index side).lookup keyVal hi
  have hlen := (List.getElem?_eq_some_iff.mp hIndex).1
  have hPart : index.val < table.pivot.val := by
    have ht := List.length_take_le table.pivot.val table.queue.val
    unfold processed at hlen
    omega
  have hQueue : table.queue.val[index.val]? = some partner := by
    rwa [processed, List.getElem?_take, ite_eq_left hPart] at hIndex
  exact ⟨hPart, partner, hIndex, hQueue, hKey⟩

theorem TableAt.exact {vertices : Nat} {seeds guards : List Fact} {table : NativeTable}
    (h : TableAt vertices seeds guards table) (done : table.pivot.val = table.queue.val.length)
    (pair : Fact) : pair ∈ table.queue.val ↔ GuardedClosure.Reach seeds guards pair := by
  refine ⟨h.sound pair, ?_⟩
  intro hp
  induction hp with
  | seed hs => exact h.seeded _ hs
  | @join x y z _ _ hg hl hr =>
    have hc : Closed guards table.queue.val table.queue.val := by simpa [processed, done] using h.closed
    exact hc (x, y) hl (y, z) hr (x, z) ⟨rfl, rfl, hg⟩

private theorem TableAt.switch {vertices : Nat} {seeds guards : List Fact} {table : NativeTable}
    (h : TableAt vertices seeds guards table) {pivot : Fact} (hPivot : table.queue.val[table.pivot.val]? = some pivot)
    (hReverse : table.reverse = false) (hOffset : table.offset.val = (row table .start pivot).length) :
    TableAt vertices seeds guards { table with reverse := true, offset := 0#usize } := by
  have hBound := (List.getElem?_eq_some_iff.mp hPivot).1
  refine ⟨h.width, h.mask, h.queue, h.bound, ?_, h.index, h.sound, h.seeded, h.closed, ?_⟩
  · intro hEnd
    exact (Nat.ne_of_lt hBound hEnd).elim
  · intro current hi
    have he := Option.some.inj (hPivot.symm.trans hi)
    subst current
    refine ⟨by simp, ?_⟩
    intro side
    cases side
    · have hc := (h.active pivot hPivot).closed Side.start
      simpa [visited, row, rows, processed, hReverse, hOffset] using hc
    · exact RowClosed.empty _ _ _ _ _

private theorem TableAt.on_row {vertices : Nat} {seeds guards : List Fact} {table : NativeTable}
    (h : TableAt vertices seeds guards table) (side : Side) (hs : side = currentSide table)
    {pivot other : Fact} {index offset : Usize} {seen : Vec Bool} {newQueue : Vec Fact}
    (hPivot : table.queue.val[table.pivot.val]? = some pivot)
    (hRow : (row table side pivot)[table.offset.val]? = some index)
    (hLookup : (processed table)[index.val]? = some other)
    (hOther : table.queue.val[index.val]? = some other)
    (hOffset : offset.val = table.offset.val + 1)
    (hWork : WorklistAt vertices seen.val newQueue.val)
    (hAdd : Adds table.queue.val (Contributes guards side pivot other) newQueue.val) :
    TableAt vertices seeds guards { table with seen, queue := newQueue, offset } := by
  have hBound := (List.getElem?_eq_some_iff.mp hPivot).1
  have hOld := hAdd.order.length_le
  have hPrefix : newQueue.val.take table.pivot.val = processed table := prefix_take hAdd.order hBound.le
  have hPivotNew : newQueue.val[table.pivot.val]? = some pivot := (prefix_get hAdd.order hBound).trans hPivot
  have hc := h.active pivot hPivot
  have hId := (List.getElem?_eq_some_iff.mp hRow).1
  have hi := (List.getElem?_eq_some_iff.mp hRow).2
  have oldClosed := hc.closed side
  have hScanned : visited table side pivot = (row table side pivot).take table.offset.val := by
    subst side
    cases hRev : table.reverse <;> simp [currentSide, visited, hRev]
  have hRowClosed : RowClosed guards (processed table) pivot newQueue.val side
      ((row table side pivot).take offset.val) := by
    rw [hOffset, List.take_succ_eq_append_getElem hId, hi]
    rw [hScanned] at oldClosed
    exact oldClosed.snoc hLookup hAdd
  have hl := h.sound pivot (List.mem_of_getElem? hPivot)
  have hr := h.sound other (List.mem_of_getElem? hOther)
  refine ⟨h.width, h.mask, hWork, h.bound.trans hOld, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hEnd
    exact (Nat.ne_of_lt (hBound.trans_le hOld) hEnd).elim
  · intro role
    change IndexAt vertices role (newQueue.val.take table.pivot.val) (rows table role)
    exact hPrefix.symm ▸ h.index role
  · intro pair hp
    rcases (hAdd.facts pair).mp hp with previous | derived
    · exact h.sound pair previous
    · cases side
      · exact reach_join hl hr derived
      · exact reach_join hr hl derived
  · exact fun pair hp => hAdd.order.sublist.subset (h.seeded pair hp)
  · change Closed guards (newQueue.val.take table.pivot.val) newQueue.val
    rw [hPrefix]
    exact fun l hl r hr p hd => hAdd.order.sublist.subset (h.closed l hl r hr p hd)
  · intro current hCurrent
    have he := Option.some.inj (hPivotNew.symm.trans hCurrent)
    subst current
    refine ⟨?_, ?_⟩
    · change offset.val ≤ (row table (currentSide table) pivot).length
      rw [← hs, hOffset]
      omega
    · intro role
      change RowClosed guards (newQueue.val.take table.pivot.val) pivot newQueue.val role _
      rw [hPrefix]
      by_cases same : role = side
      · subst role
        subst side
        cases hRev : table.reverse <;>
          simpa [visited, currentSide, row, rows, hRev] using hRowClosed
      · have hc' := (hc.closed role).grow hAdd.order
        cases hRev : table.reverse <;> cases role
        · exact (same (by simp [hs, currentSide, hRev])).elim
        · simpa [visited, row, rows, hRev] using hc'
        · simpa [visited, row, rows, hRev] using hc'
        · exact (same (by simp [hs, currentSide, hRev])).elim

private theorem TableAt.finished_row {vertices : Nat} {seeds guards : List Fact} {table : NativeTable}
    (h : TableAt vertices seeds guards table) (side : Side) {pivot other pair : Fact}
    (hPivot : table.queue.val[table.pivot.val]? = some pivot) (hOther : other ∈ processed table)
    (hReverse : table.reverse = true) (hOffset : table.offset.val = (row table .finish pivot).length)
    (hPair : Contributes guards side pivot other pair) : pair ∈ table.queue.val := by
  have hpBound := h.queue.bounded pivot (List.mem_of_getElem? hPivot)
  have hk : (side.other pivot).val < vertices := by
    cases side with
    | start => exact hpBound.2
    | finish => exact hpBound.1
  have hm : side.key other = side.other pivot := by
    cases side with
    | start => exact hPair.1.symm
    | finish => exact hPair.1
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hOther
  have hGet := List.getElem?_eq_some_iff.mpr ⟨hi, he⟩
  obtain ⟨index, hIndex, hId⟩ := (h.index side).contains hk hGet hm
  have hScanned : visited table side pivot = row table side pivot := by
    cases side <;> simp [visited, hReverse, hOffset]
  have hc := (h.active pivot hPivot).closed side
  rw [hScanned] at hc
  exact hc index hIndex other pair (hId.symm ▸ hGet) hPair

private theorem TableAt.commit {vertices : Nat} {seeds guards : List Fact} {table : NativeTable}
    (h : TableAt vertices seeds guards table) {pivot : Fact} {next : Usize}
    {seen : Vec Bool} {newQueue : Vec Fact} {by_start by_end : Vec (Vec Usize)}
    (hPivot : table.queue.val[table.pivot.val]? = some pivot)
    (hReverse : table.reverse = true) (hOffset : table.offset.val = (row table .finish pivot).length)
    (hNext : next.val = table.pivot.val + 1)
    (hWork : WorklistAt vertices seen.val newQueue.val)
    (hAdd : Adds table.queue.val (Consequence guards pivot pivot) newQueue.val)
    (hStart : IndexAt vertices .start (processed table ++ [pivot]) by_start.val)
    (hEnd : IndexAt vertices .finish (processed table ++ [pivot]) by_end.val) :
    TableAt vertices seeds guards {
      table with
      seen := seen
      queue := newQueue
      by_start := by_start
      by_end := by_end
      pivot := next
      reverse := false
      offset := 0#usize
    } := by
  have hIn := (List.getElem?_eq_some_iff.mp hPivot).1
  have hGet := (List.getElem?_eq_some_iff.mp hPivot).2
  have hPrefix : newQueue.val.take next.val = processed table ++ [pivot] := by
    rw [prefix_take hAdd.order (by omega), hNext, List.take_succ_eq_append_getElem hIn, hGet]
    rfl
  have hGrow := hAdd.order.length_le
  have hKeep (pair : Fact) (hp : pair ∈ table.queue.val) : pair ∈ newQueue.val := hAdd.order.sublist.subset hp
  have hl := h.sound pivot (List.mem_of_getElem? hPivot)
  refine ⟨h.width, h.mask, hWork, ?_, by intro; simp, ?_, ?_, ?_, ?_, ?_⟩
  · change next.val ≤ newQueue.val.length
    omega
  · intro side
    cases side
    · change IndexAt vertices .start (newQueue.val.take next.val) by_start.val
      exact hPrefix.symm ▸ hStart
    · change IndexAt vertices .finish (newQueue.val.take next.val) by_end.val
      exact hPrefix.symm ▸ hEnd
  · intro pair hp
    rcases (hAdd.facts pair).mp hp with old | hs
    · exact h.sound pair old
    · exact reach_join hl hl hs
  · exact fun pair hp => hKeep pair (h.seeded pair hp)
  · change Closed guards (newQueue.val.take next.val) newQueue.val
    rw [hPrefix]
    intro l hL r hR pair hc
    rw [List.mem_append, List.mem_singleton] at hL hR
    rcases hL with hL | rfl <;> rcases hR with hR | rfl
    · exact hKeep pair (h.closed l hL r hR pair hc)
    · exact hKeep pair (h.finished_row .finish hPivot hL hReverse hOffset hc)
    · exact hKeep pair (h.finished_row .start hPivot hR hReverse hOffset hc)
    · exact (hAdd.facts pair).mpr (Or.inr hc)
  · intro newPivot _
    refine ⟨by simp, fun side => ?_⟩
    cases side <;> simp [visited, RowClosed]


def scanned (table : NativeTable) : Nat :=
  match table.queue.val[table.pivot.val]? with
  | none => 0
  | some pivot => (if table.reverse then (row table .start pivot).length else 0) + table.offset.val

/-- Actual number of compatible candidate visits up to this cursor. -/
def candidateCharge (table : NativeTable) : Nat := count true (processed table) + scanned table

/-- Account for compatible partners and the two administrative actions of each pivot. -/
def actionCharge (table : NativeTable) : Nat :=
  count false (processed table) + scanned table + 2 * table.pivot.val + (if table.reverse then 1 else 0)

private theorem charge_switch {table : NativeTable} {pivot : Fact}
    (hPivot : table.queue.val[table.pivot.val]? = some pivot)
    (hReverse : table.reverse = false) (hOffset : table.offset.val = (row table .start pivot).length) :
    let next := { table with reverse := true, offset := 0#usize }
    actionCharge next = actionCharge table + 1 ∧ candidateCharge next = candidateCharge table := by
  simp [actionCharge, candidateCharge, scanned, processed, row, rows, hPivot, hReverse, hOffset]

private theorem charge_partner {table : NativeTable} {pivot : Fact} {offset : Usize}
    {seen : Vec Bool} {queue : Vec Fact} (hPivot : table.queue.val[table.pivot.val]? = some pivot)
    (hGrow : table.queue.val <+: queue.val) (hOffset : offset.val = table.offset.val + 1) :
    let next := { table with seen, queue, offset }
    actionCharge next = actionCharge table + 1 ∧ candidateCharge next = candidateCharge table + 1 := by
  let next := { table with seen, queue, offset }
  have hBound := (List.getElem?_eq_some_iff.mp hPivot).1
  have hPrefix : processed next = processed table := prefix_take hGrow hBound.le
  have hPivotNew := (prefix_get hGrow hBound).trans hPivot
  have hScanned : scanned next = scanned table + 1 := by
    simp [scanned, next, row, rows, hPivot, hPivotNew, hOffset, Nat.add_assoc]
  change actionCharge next = actionCharge table + 1 ∧ candidateCharge next = candidateCharge table + 1
  simp only [actionCharge, candidateCharge, hPrefix, hScanned, next]
  omega

private theorem charge_commit {vertices : Nat} {seeds guards : List Fact} {table : NativeTable}
    (h : TableAt vertices seeds guards table) {pivot : Fact} {next : Usize}
    {seen : Vec Bool} {queue : Vec Fact} {by_start by_end : Vec (Vec Usize)}
    (hPivot : table.queue.val[table.pivot.val]? = some pivot)
    (hReverse : table.reverse = true) (hOffset : table.offset.val = (row table .finish pivot).length)
    (hNext : next.val = table.pivot.val + 1) (hGrow : table.queue.val <+: queue.val) :
    let after := {
      table with
      seen := seen
      queue := queue
      by_start := by_start
      by_end := by_end
      pivot := next
      reverse := false
      offset := 0#usize
    }
    actionCharge after = actionCharge table + 1 ∧
      candidateCharge after = candidateCharge table + (if pivot.1 = pivot.2 then 1 else 0) := by
  let after := {
    table with
    seen := seen
    queue := queue
    by_start := by_start
    by_end := by_end
    pivot := next
    reverse := false
    offset := 0#usize
  }
  have hIn := (List.getElem?_eq_some_iff.mp hPivot).1
  have hGet := (List.getElem?_eq_some_iff.mp hPivot).2
  have hPrefix : processed after = processed table ++ [pivot] := by
    change queue.val.take next.val = processed table ++ [pivot]
    rw [prefix_take hGrow (by omega), hNext, List.take_succ_eq_append_getElem hIn, hGet]
    rfl
  have hp := h.queue.bounded pivot (List.mem_of_getElem? hPivot)
  have hStart : (row table .start pivot).length = (indices .start (processed table) pivot.2).length :=
    (h.index .start).row_length hp.2
  have hEnd : (row table .finish pivot).length = (indices .finish (processed table) pivot.1).length :=
    (h.index .finish).row_length hp.1
  have hScanned : scanned after = 0 := by
    unfold scanned
    split <;> rfl
  have hOld : scanned table = (indices .start (processed table) pivot.2).length +
      (indices .finish (processed table) pivot.1).length := by
    simp [scanned, hPivot, hReverse, hOffset, hStart, hEnd]
  change actionCharge after = actionCharge table + 1 ∧
    candidateCharge after = candidateCharge table + (if pivot.1 = pivot.2 then 1 else 0)
  simp only [actionCharge, candidateCharge, hPrefix, hScanned, hOld, after, hReverse, hNext,
    Bool.false_eq_true, ↓reduceIte, RwLog.Optimized.SparseJoin.count_snoc]
  by_cases same : pivot.1 = pivot.2 <;> simp only [same, decide_true, decide_false, Bool.and_true,
    Bool.and_false, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- The queue identities selected by this cursor for a composition candidate. -/
def nextCandidate (table : NativeTable) : Option (Nat × Nat) := do
  let pivot ← table.queue.val[table.pivot.val]?
  if table.reverse then
    match (row table .finish pivot)[table.offset.val]? with
    | some index => some (index.val, table.pivot.val)
    | none => if pivot.1 = pivot.2 then some (table.pivot.val, table.pivot.val) else none
  else
    (row table .start pivot)[table.offset.val]?.map fun index => (table.pivot.val, index.val)

/-- The reported partner is identified in the original queue. The later insertion
owns the ordered composition, and a compatible pivot may own a self join. -/
def OwnedCandidate (table : NativeTable) : Prop :=
  ∃ leftIndex rightIndex : Nat, ∃ left right : Fact,
    nextCandidate table = some (leftIndex, rightIndex) ∧ table.queue.val[leftIndex]? = some left ∧ table.queue.val[rightIndex]? = some right ∧
    left.2 = right.1 ∧ max leftIndex rightIndex = table.pivot.val

structure ProcessAt (vertices : Nat) (seeds guards : List Fact) (before : NativeTable)
    (out : NativeTable × Bool) : Prop where
  table : TableAt vertices seeds guards out.1
  guard_eq : out.1.guard = before.guard
  published : before.queue.val <+: out.1.queue.val
  pivot_mono : before.pivot.val ≤ out.1.pivot.val
  actions : actionCharge out.1 = actionCharge before + 1
  candidates : candidateCharge out.1 = candidateCharge before + (if out.2 then 1 else 0)
  owned : out.2 = true → OwnedCandidate before

private theorem row_space {vertices : Nat} {seeds guards : List Fact}
    {table : NativeTable} (h : TableAt vertices seeds guards table) (side : Side)
    {key : Usize} (hk : key.val < vertices)
    (hPivot : table.pivot.val < table.queue.val.length) :
    (rowAt (rows table side) key.val).length < Usize.max := by
  rw [(h.index side).row_length hk, RwLog.Optimized.SparseJoin.indices_length]
  have hFilter := List.length_filter_le
    (p := fun pair : Fact => decide (side.key pair = key)) (l := processed table)
  have hp := List.length_take_le table.pivot.val table.queue.val
  change (processed table).length ≤ table.pivot.val at hp
  have hMax : table.queue.val.length ≤ Usize.max := by scalar_tac
  exact hFilter.trans_lt (hp.trans_lt (hPivot.trans_le hMax))

theorem process_spec {vertices : Nat} {seeds guards : List Fact}
    (before : NativeTable) (h : TableAt vertices seeds guards before)
    (hPos : before.pivot.val < before.queue.val.length) :
    before.process ⦃ ProcessAt vertices seeds guards before ⦄ := by
  have hWidth := h.width
  subst vertices
  unfold guarded_closure.sparse.Table.process
  step with Vec.index_usize_spec before.queue before.pivot hPos as ⟨pivot, hPivot⟩
  obtain ⟨x, y⟩ := pivot
  let pivot : Fact := (x, y)
  have hPivot' : before.queue.val[before.pivot.val]? = some pivot :=
    List.getElem?_eq_some_iff.mpr ⟨hPos, hPivot.symm⟩
  have hp := h.queue.bounded pivot (List.mem_of_getElem? hPivot')
  have ha := h.active pivot hPivot'
  split
  · rename_i hRev
    have hSide : currentSide before = .finish := by simp [currentSide, hRev]
    have hRows : pivot.1.val < before.by_end.val.length := by
      have he := (h.index .finish).size
      change before.by_end.val.length = before.vertices.val at he
      exact he.symm ▸ hp.1
    step with Vec.index_usize_spec before.by_end pivot.1 hRows as ⟨partners, hPartners⟩
    have hRow : partners.val = row before .finish pivot := by
      change partners.val = rowAt before.by_end.val pivot.1.val
      rw [rowAt_get hRows, hPartners]
    have hOffset := ha.offset
    rw [hSide, ← hRow] at hOffset
    split
    · rename_i hDiff
      have hx : before.offset.val < partners.val.length := by scalar_tac
      step with Vec.index_usize_spec partners before.offset hx as ⟨index, hIndex⟩
      have hIndex' : partners.val[before.offset.val]? = some index :=
        List.getElem?_eq_some_iff.mpr ⟨hx, hIndex.symm⟩
      have hIndex'' := hIndex'
      rw [hRow] at hIndex''
      obtain ⟨hi, other, hProcessed, hOther, hKey⟩ :=
        h.partner .finish hp (hRow ▸ List.mem_of_getElem? hIndex')
      have he := (List.getElem?_eq_some_iff.mp hOther).1
      step with Vec.index_usize_spec before.queue index he as ⟨partner, hPartner⟩
      have hEq := hPartner.trans (List.getElem?_eq_some_iff.mp hOther).2
      rw [hEq]
      have ho := h.queue.bounded other (List.mem_of_getElem? hOther)
      simp only [Vec.deref_mut, lift]
      step with RwLogVerified.GuardedClosure.attempt_spec before.vertices before.guard.deref
        before.seen.slice other pivot before.queue guards (by simpa [Vec.deref] using h.mask)
        h.queue ho hp as ⟨seen, queue, hw, hAdd⟩
      step with Usize.add_spec (x := before.offset) (y := 1#usize) (by scalar_tac)
        as ⟨next, hNext⟩
      have hn : next.val = before.offset.val + 1 := by scalar_tac
      have hc := charge_partner (seen := ({slice := seen} : Vec Bool)) hPivot' hAdd.order hn
      refine ⟨h.on_row .finish hSide.symm hPivot' hIndex'' hProcessed hOther hn hw hAdd,
        rfl, hAdd.order, le_rfl, hc.1, hc.2, fun _ => ?_⟩
      exact ⟨index.val, before.pivot.val, other, pivot, by simp [nextCandidate, hPivot', hRev, hIndex''],
        hOther, hPivot', hKey, max_eq_right hi.le⟩
    · rename_i hSame
      have hn : before.offset.val = (row before .finish pivot).length := by
        rw [← hRow]
        scalar_tac
      have hSelf :
          (if pivot.1 = pivot.2 then do
              let (seen, queue) ← guarded_closure.attempt before.vertices before.guard.deref
                pivot pivot before.seen.slice before.queue
              ok (({slice := seen} : Vec Bool), queue)
            else ok (before.seen, before.queue)) ⦃ out =>
              WorklistAt before.vertices.val out.1.val out.2.val ∧
              Adds before.queue.val (Consequence guards pivot pivot) out.2.val ⦄ := by
        split
        · step with RwLogVerified.GuardedClosure.attempt_spec before.vertices before.guard.deref
            before.seen.slice pivot pivot before.queue guards (by simpa [Vec.deref] using h.mask)
            h.queue hp hp as ⟨seen, queue, hw, hAdd⟩
          exact ⟨hw, hAdd⟩
        · rename_i hNe
          rw [WP.spec_ok]
          exact ⟨h.queue, ⟨⟨[], List.append_nil _⟩,
            fun _ => ⟨Or.inl, fun hp => hp.elim id (fun hd => False.elim (hNe hd.1.symm))⟩⟩⟩
      simp only [Vec.deref_mut, lift]
      step with hSelf as ⟨seen, queue, hw, hAdd⟩
      have hOrd : before.pivot.val = (processed before).length := by
        simp [processed, Nat.min_eq_left h.bound]
      have hPutStart := insert_index_spec before.by_start .start (processed before) pivot before.pivot
        before.vertices.val (h.index .start) hp.1 hOrd (row_space h .start hp.1 hPos)
      change guarded_closure.sparse.insert_index before.by_start x before.pivot ⦃ out =>
        IndexAt before.vertices.val .start (processed before ++ [pivot]) out.val ⦄ at hPutStart
      step with hPutStart as ⟨starts, hStarts⟩
      have hPutEnd := insert_index_spec before.by_end .finish (processed before) pivot before.pivot
        before.vertices.val (h.index .finish) hp.2 hOrd (row_space h .finish hp.2 hPos)
      change guarded_closure.sparse.insert_index before.by_end y before.pivot ⦃ out =>
        IndexAt before.vertices.val .finish (processed before ++ [pivot]) out.val ⦄ at hPutEnd
      step with hPutEnd as ⟨ends, hEnds⟩
      step with Usize.add_spec (x := before.pivot) (y := 1#usize) (by scalar_tac)
        as ⟨next, hNext⟩
      have hp' : next.val = before.pivot.val + 1 := by scalar_tac
      have hc := charge_commit h (seen := seen) (by_start := starts) (by_end := ends)
        hPivot' hRev hn hp' hAdd.order
      refine ⟨h.commit hPivot' hRev hn hp' hw hAdd hStarts hEnds, rfl, hAdd.order, by
        change before.pivot.val ≤ next.val
        omega, hc.1, ?_, ?_⟩
      · simpa using hc.2
      · intro hm
        have hm' : pivot.1 = pivot.2 := by simpa using hm
        have hNone : (row before .finish pivot)[before.offset.val]? = none :=
          List.getElem?_eq_none (by omega)
        exact ⟨before.pivot.val, before.pivot.val, pivot, pivot,
          by simp [nextCandidate, hPivot', hRev, hNone, hm'], hPivot', hPivot', hm'.symm, max_self _⟩
  · rename_i hRev
    have hFalse : before.reverse = false := Bool.eq_false_iff.mpr hRev
    have hSide : currentSide before = .start := by simp [currentSide, hFalse]
    have hRows : pivot.2.val < before.by_start.val.length := by
      have he := (h.index .start).size
      change before.by_start.val.length = before.vertices.val at he
      exact he.symm ▸ hp.2
    step with Vec.index_usize_spec before.by_start pivot.2 hRows as ⟨partners, hPartners⟩
    have hRow : partners.val = row before .start pivot := by
      change partners.val = rowAt before.by_start.val pivot.2.val
      rw [rowAt_get hRows, hPartners]
    have hOffset := ha.offset
    rw [hSide, ← hRow] at hOffset
    split
    · rename_i hSame
      have hn : before.offset.val = (row before .start pivot).length := by
        rw [← hRow]
        scalar_tac
      have hc := charge_switch hPivot' hFalse hn
      rw [WP.spec_ok]
      refine ⟨h.switch hPivot' hFalse hn, rfl, ⟨[], List.append_nil _⟩, le_rfl, hc.1, ?_, ?_⟩
      · exact hc.2
      · intro he
        cases he
    · rename_i hDiff
      have hx : before.offset.val < partners.val.length := by scalar_tac
      step with Vec.index_usize_spec partners before.offset hx as ⟨index, hIndex⟩
      have hIndex' : partners.val[before.offset.val]? = some index :=
        List.getElem?_eq_some_iff.mpr ⟨hx, hIndex.symm⟩
      have hIndex'' := hIndex'
      rw [hRow] at hIndex''
      obtain ⟨hi, other, hProcessed, hOther, hKey⟩ :=
        h.partner .start hp (hRow ▸ List.mem_of_getElem? hIndex')
      have he := (List.getElem?_eq_some_iff.mp hOther).1
      step with Vec.index_usize_spec before.queue index he as ⟨partner, hPartner⟩
      have hEq := hPartner.trans (List.getElem?_eq_some_iff.mp hOther).2
      rw [hEq]
      have ho := h.queue.bounded other (List.mem_of_getElem? hOther)
      simp only [Vec.deref_mut, lift]
      step with RwLogVerified.GuardedClosure.attempt_spec before.vertices before.guard.deref
        before.seen.slice pivot other before.queue guards (by simpa [Vec.deref] using h.mask)
        h.queue hp ho as ⟨seen, queue, hw, hAdd⟩
      step with Usize.add_spec (x := before.offset) (y := 1#usize) (by scalar_tac)
        as ⟨next, hNext⟩
      have hn : next.val = before.offset.val + 1 := by scalar_tac
      have hc := charge_partner (seen := ({slice := seen} : Vec Bool)) hPivot' hAdd.order hn
      refine ⟨h.on_row .start hSide.symm hPivot' hIndex'' hProcessed hOther hn hw hAdd,
        rfl, hAdd.order, le_rfl, hc.1, hc.2, fun _ => ?_⟩
      exact ⟨before.pivot.val, index.val, pivot, other, by simp [nextCandidate, hPivot', hFalse, hIndex''],
        hPivot', hOther, hKey.symm, max_eq_left hi.le⟩

end RwLogVerified.SparseGuarded
