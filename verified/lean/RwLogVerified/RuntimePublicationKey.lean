import RwlogAgenda.Funs
import RwLogVerified.RuntimeDelivery
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Induction
import Mathlib.Data.List.TakeDrop

namespace RwLogVerified.RuntimePublicationKey

open Aeneas Aeneas.Std Result rwlog_agenda publication
open alloc.vec (Vec)

structure RowKey where
  width : Usize
  columns : List (Usize × Usize)
  constraints : List Usize

def remaining (key : RowKey) : PublishPhase → List KeyCell
  | .Width => .Width key.width ::
      (key.columns.map (fun (slot, term) => .Column slot term) ++ key.constraints.map .Constraint)
  | .Column index =>
      (key.columns.drop index.val).map (fun (slot, term) => .Column slot term) ++
        key.constraints.map .Constraint
  | .Constraint index => (key.constraints.drop index.val).map .Constraint
  | .Finish => []

private theorem cells_injective {left right : List (Usize × Usize)} {before after : List Usize}
    (same :
      left.map (fun (slot, term) => KeyCell.Column slot term) ++ before.map KeyCell.Constraint =
      right.map (fun (slot, term) => KeyCell.Column slot term) ++ after.map KeyCell.Constraint) :
    left = right ∧ before = after := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil =>
      refine ⟨rfl, ?_⟩
      simp only [List.map_nil, List.nil_append] at same
      exact List.map_injective_iff.mpr (fun _ _ => KeyCell.Constraint.inj) same
    | cons cell rest =>
      obtain ⟨slot, value⟩ := cell
      cases before <;> simp at same
  | cons cell rest ih =>
    obtain ⟨slot, value⟩ := cell
    cases right with
    | nil => cases after <;> simp at same
    | cons other tail =>
      obtain ⟨index, handle⟩ := other
      simp only [List.map_cons, List.cons_append, List.cons.injEq, KeyCell.Column.injEq] at same
      obtain ⟨rfl, rfl⟩ := same.1
      obtain ⟨rfl, rfl⟩ := ih same.2
      exact ⟨rfl, rfl⟩

/-- The structural key records the complete public columns and guard
handles, in their original order. -/
theorem row_key_injective {left right : RowKey} (same : remaining left .Width = remaining right .Width) :
    left = right := by
  cases left with
  | mk width columns constraints =>
    cases right with
    | mk other slots guards =>
      simp only [remaining, List.cons.injEq, KeyCell.Width.injEq] at same
      obtain ⟨rfl, sameCells⟩ := same
      obtain ⟨rfl, rfl⟩ := cells_injective sameCells
      rfl

def separators : PublishPhase → Nat
  | .Width | .Column _ => 2
  | .Constraint _ => 1
  | .Finish => 0

def work (key : RowKey) (phase : PublishPhase) : Nat :=
  (remaining key phase).length + separators phase + 1

def Receipt (key : RowKey) (phase : PublishPhase) : KeyStep → Prop
  | .Cell cell next => remaining key phase = cell :: remaining key next ∧
      work key phase = work key next + 1
  | .Skip next => remaining key phase = remaining key next ∧
      work key phase = work key next + 1
  | .Finish => remaining key phase = [] ∧ work key phase = 1

/-- Each real publication pulse consumes one key cell or one phase separator.
The terminal pulse commits the leaf after the entire key has been visited. -/
theorem next_cell_spec (width : Usize) (columns : Slice (Usize × Usize)) (constraints : Slice Usize)
    (phase : PublishPhase) :
    next_cell width columns constraints phase ⦃ step =>
      Receipt ⟨width, columns.val, constraints.val⟩ phase step ⦄ := by
  cases phase with
  | Width => simp [next_cell, Receipt, work, remaining, separators, WP.spec_ok]
  | Finish => simp [next_cell, Receipt, work, remaining, separators, WP.spec_ok]
  | Column index =>
    unfold next_cell
    dsimp only
    split
    · have inside : index.val < columns.val.length := by scalar_tac
      step with Slice.index_usize_spec columns index inside as ⟨pair, entry⟩
      obtain ⟨slot, term⟩ := pair
      step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, counted⟩
      have advances : next.val = index.val + 1 := by scalar_tac
      have exactDrop : columns.val.drop index.val = (slot, term) :: columns.val.drop next.val := by
        rw [List.drop_eq_getElem_cons inside, entry, advances]
      simp [Receipt, work, remaining, separators, exactDrop, Nat.add_comm]
      omega
    · have past : columns.val.length ≤ index.val := by scalar_tac
      simp [Receipt, work, remaining, separators, List.drop_eq_nil_of_le past, WP.spec_ok]
  | Constraint index =>
    unfold next_cell
    dsimp only
    split
    · have inside : index.val < constraints.val.length := by scalar_tac
      step with Slice.index_usize_spec constraints index inside as ⟨term, entry⟩
      step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, counted⟩
      have advances : next.val = index.val + 1 := by scalar_tac
      have exactDrop : constraints.val.drop index.val = term :: constraints.val.drop next.val := by
        rw [List.drop_eq_getElem_cons inside, entry, advances]
      simp [Receipt, work, remaining, separators, exactDrop, Nat.add_comm]
    · have past : constraints.val.length ≤ index.val := by scalar_tac
      simp [Receipt, work, remaining, separators, List.drop_eq_nil_of_le past, WP.spec_ok]

def Traversed (key : RowKey) (phase : PublishPhase) (visited : List KeyCell) : Prop :=
  remaining key .Width = visited ++ remaining key phase

theorem at_start (key : RowKey) : Traversed key .Width [] := by
  rfl

/-- The stored trie path is extended by the next exact cell. When the
cursor commits, the path names the entire row key. -/
theorem visited_of_receipt {key : RowKey} {phase : PublishPhase} {visited : List KeyCell}
    {result : KeyStep} (previous : Traversed key phase visited) (step : Receipt key phase result) :
    match result with
    | .Cell cell next => Traversed key next (visited ++ [cell])
    | .Skip next => Traversed key next visited
    | .Finish => visited = remaining key .Width := by
  unfold Traversed at previous ⊢
  cases result with
  | Cell cell next =>
    change remaining key .Width = (visited ++ [cell]) ++ remaining key next
    rw [previous, step.1, List.append_assoc]
    rfl
  | Skip next =>
    change remaining key .Width = visited ++ remaining key next
    rw [previous, step.1]
  | Finish => simpa [step.1] using previous.symm

def LeafAt {Row : Type} (keyOf : Row → List KeyCell) (rows : List Row)
    (key : List KeyCell) : Option Usize → Prop
  | none => key ∉ rows.map keyOf
  | some index => (rows[index.val]?).map keyOf = some key

/-- Given the leaf for the finished path, the native commit preserves
uniqueness of structural keys. A duplicate selects an already retained
row and a fresh key selects the row appended by this commit. -/
theorem commit_key_spec {Row : Type} (keyOf : Row → List KeyCell) (rows : Vec Row)
    (leaf : Option Usize) (readers : Usize) (row : Row) (debt : Outstanding)
    (indexed : LeafAt keyOf rows.val (keyOf row) leaf) (unique : (rows.val.map keyOf).Nodup) :
    delivery.commit_publication rows leaf readers row debt ⦃ out =>
      (out.2.1.val.map keyOf).Nodup ∧ LeafAt keyOf out.2.1.val (keyOf row) out.2.2 ∧
      ∀ commit, out.1 = .Ok commit → ∃ index, out.2.2 = some index ⦄ := by
  apply WP.spec_mono (RuntimeDelivery.commit_publication_spec rows leaf readers row debt)
  rintro ⟨result, after, nextLeaf⟩ receipt
  cases result with
  | Err error =>
    obtain ⟨same, retained, _⟩ := receipt
    exact ⟨same.symm ▸ unique, retained.symm ▸ same.symm ▸ indexed, by simp⟩
  | Ok commit =>
    obtain ⟨_, _, native⟩ := receipt
    cases observed : commit.publication with
    | Duplicate =>
      rw [observed] at native
      obtain ⟨present, _, same, retained⟩ := native
      rcases leaf with _ | index
      · simp at present
      · exact ⟨same.symm ▸ unique, retained.symm ▸ same.symm ▸ indexed, fun _ _ => ⟨index, retained⟩⟩
    | Appended index limit =>
      rw [observed] at native
      obtain ⟨empty, endIndex, _, _, appended, installed⟩ := native
      have absent : keyOf row ∉ rows.val.map keyOf := by simpa [empty, LeafAt] using indexed
      refine ⟨?_, ?_, fun _ _ => ⟨index, installed⟩⟩
      · rw [appended, List.map_append, List.map_singleton, ← List.concat_eq_append]
        exact (List.nodup_concat _ _).2 ⟨absent, unique⟩
      · rw [installed, appended, LeafAt, endIndex, List.getElem?_append_right (Nat.le_refl _)]
        simp

abbrev Edge := Usize × KeyCell

structure IndexAt {I : Type} (operations : EdgeIndex I) (view : I → Edge → Option Usize) : Prop where
  find : ∀ edges key, operations.find edges key ⦃ found => found = view edges key ⦄
  insert : ∀ edges key child, operations.insert edges key child ⦃ updated =>
    view updated key = some child ∧ ∀ other, other ≠ key → view updated other = view edges other ⦄

def DescentErrorAt (edges : Edge → Option Usize) (size : Nat) (edge : Edge) : delivery.DeliveryError → Prop
  | .Invalid => size ≤ edge.1.val
  | .Capacity => edge.1.val < size ∧ size = Usize.max ∧ edges edge = none

def DescentAt {I : Type} (view : I → Edge → Option Usize) (leaves : Vec (Option Usize))
    (edges : I) (key : Edge)
    (result : core.result.Result Usize delivery.DeliveryError × Vec (Option Usize) × I) : Prop :=
  match result.1 with
  | .Err error => result.2.1.val = leaves.val ∧ result.2.2 = edges ∧
      DescentErrorAt (view edges) leaves.val.length key error
  | .Ok child =>
    view result.2.2 key = some child ∧
      (∀ prior addr, view edges prior = some addr → view result.2.2 prior = some addr) ∧
      key.1.val < leaves.val.length ∧
      match view edges key with
      | some previous => child = previous ∧ result.2.1.val = leaves.val ∧ result.2.2 = edges
      | none => child.val = leaves.val.length ∧ result.2.1.val = leaves.val ++ [none] ∧
          ∀ other, other ≠ key → view result.2.2 other = view edges other

/-- A trie descent retains all old paths and leaf addresses. An absent
edge reserves exactly one new address with an empty leaf. -/
theorem descend_spec {I : Type} (operations : EdgeIndex I) (view : I → Edge → Option Usize)
    (storage : IndexAt operations view) (leaves : Vec (Option Usize)) (edges : I)
    (parent : Usize) (cell : KeyCell) :
    descend operations leaves edges parent cell ⦃ result =>
      DescentAt view leaves edges (parent, cell) result ⦄ := by
  unfold descend
  dsimp only
  split
  · have outside : leaves.val.length ≤ parent.val := by scalar_tac
    exact (WP.spec_ok _).mpr ⟨rfl, rfl, outside⟩
  · have parentAt : parent.val < leaves.val.length := by scalar_tac
    refine WP.spec_bind (storage.find edges (parent, cell)) ?_
    intro found exactRead
    cases found with
    | some child =>
      simpa [DescentAt, ← exactRead, WP.spec_ok] using parentAt
    | none =>
      change (if leaves.len = core.num.Usize.MAX then _ else _) ⦃ result =>
        DescentAt view leaves edges (parent, cell) result ⦄
      split
      · have full : leaves.val.length = Usize.max := by scalar_tac
        exact (WP.spec_ok _).mpr ⟨rfl, rfl, parentAt, full, exactRead.symm⟩
      · rename_i available
        have distinct : leaves.len.val ≠ core.num.Usize.MAX.val :=
          fun eq => available (UScalar.val_eq_imp _ _ eq)
        have room : leaves.val.length < Usize.max := by scalar_tac
        step with alloc.vec.Vec.push_spec leaves none room as ⟨expanded, appended⟩
        step with storage.insert edges (parent, cell) leaves.len as ⟨updated, readNew, readOthers⟩
        rw [DescentAt, ← exactRead]
        refine ⟨readNew, ?_, parentAt, Vec.len_val leaves, appended, readOthers⟩
        intro prior addr stored
        have distinct : prior ≠ (parent, cell) := by
          rintro rfl
          rw [← exactRead] at stored
          contradiction
        exact (readOthers prior distinct).trans stored

structure Ordered (edges : Edge → Option Usize) (size : Nat) : Prop where
  bounds : ∀ key child, edges key = some child → key.1.val < child.val ∧ child.val < size
  injective : ∀ first second child, edges first = some child → edges second = some child → first = second

theorem descend_ordered_spec {I : Type} (operations : EdgeIndex I) (view : I → Edge → Option Usize)
    (storage : IndexAt operations view) (leaves : Vec (Option Usize)) (edges : I)
    (parent : Usize) (cell : KeyCell) (ordered : Ordered (view edges) leaves.val.length) :
    descend operations leaves edges parent cell ⦃ result =>
      Ordered (view result.2.2) result.2.1.val.length ⦄ := by
  apply WP.spec_mono (descend_spec operations view storage leaves edges parent cell)
  rintro ⟨status, expanded, updated⟩ native
  cases status with
  | Err _ =>
    obtain ⟨retained, unchanged, _⟩ := native
    change expanded.val = leaves.val at retained
    change updated = edges at unchanged
    change Ordered (view updated) expanded.val.length
    rw [retained, unchanged]
    exact ordered
  | Ok child =>
    change Ordered (view updated) expanded.val.length
    obtain ⟨installed, _, parentAt, branch⟩ := native
    cases current : view edges (parent, cell) with
    | some _ =>
      rw [current] at branch
      obtain ⟨_, sameLeaves, sameEdges⟩ := branch
      change expanded.val = leaves.val at sameLeaves
      change updated = edges at sameEdges
      rw [sameLeaves, sameEdges]
      exact ordered
    | none =>
      rw [current] at branch
      obtain ⟨newChild, added, frame⟩ := branch
      have origin (edge : Edge) (addr : Usize) (read : view updated edge = some addr) :
          (edge = (parent, cell) ∧ addr = child) ∨ view edges edge = some addr := by
        classical
        by_cases newEdge : edge = (parent, cell)
        · exact Or.inl ⟨newEdge, Option.some.inj ((newEdge ▸ read).symm.trans installed)⟩
        · exact Or.inr ((frame edge newEdge).symm.trans read)
      have oldLength : expanded.val.length = leaves.val.length + 1 := by simp [added]
      constructor
      · intro edge addr read
        rcases origin edge addr read with ⟨rfl, equals⟩ | existing
        · subst addr
          exact ⟨by omega, by omega⟩
        · have previous := ordered.bounds _ _ existing
          exact ⟨previous.1, by omega⟩
      · intro first second addr hfirst hsecond
        rcases origin first addr hfirst with ⟨rfl, equals⟩ | existingFirst
        · subst addr
          rcases origin second child hsecond with ⟨same, _⟩ | existingSecond
          · exact same.symm
          · have impossible := (ordered.bounds _ _ existingSecond).2
            omega
        · rcases origin second addr hsecond with ⟨rfl, equals⟩ | existingSecond
          · subst addr
            have impossible := (ordered.bounds _ _ existingFirst).2
            omega
          · exact ordered.injective _ _ _ existingFirst existingSecond

inductive Walk (edges : Edge → Option Usize) : Usize → List KeyCell → Usize → Prop where
  | empty (start) : Walk edges start [] start
  | next {start child finish cell rest} : edges (start, cell) = some child →
      Walk edges child rest finish → Walk edges start (cell :: rest) finish

theorem Walk.extend {edges : Edge → Option Usize}
    {start finish : Usize} {key : List KeyCell} (walk : Walk edges start key finish)
    {cell : KeyCell} {child : Usize} (step : edges (finish, cell) = some child) :
    Walk edges start (key ++ [cell]) child := by
  induction walk with
  | empty start => exact .next step (.empty child)
  | next edge _ ih => exact .next edge (ih step)

theorem Walk.kept {before after : Edge → Option Usize} {start finish : Usize} {key : List KeyCell}
    (old : Walk before start key finish)
    (preserves : ∀ edge child, before edge = some child → after edge = some child) :
    Walk after start key finish := by
  induction old with
  | empty start => exact .empty start
  | next step _ ih => exact .next (preserves _ _ step) ih

theorem Walk.deterministic {edges : Edge → Option Usize} {start first second : Usize} {key : List KeyCell}
    (left : Walk edges start key first) (right : Walk edges start key second) : first = second := by
  induction left with
  | empty start => cases right; rfl
  | next read tail ih =>
    cases right with
    | next other rest =>
      cases Option.some.inj (read.symm.trans other)
      exact ih rest

theorem Walk.final_edge {edges : Edge → Option Usize} {start finish : Usize}
    {keyPrefix : List KeyCell} {cell : KeyCell} (path : Walk edges start (keyPrefix ++ [cell]) finish) :
    ∃ parent, Walk edges start keyPrefix parent ∧ edges (parent, cell) = some finish := by
  induction keyPrefix generalizing start with
  | nil =>
    cases path with
    | next reads suffix =>
      cases suffix
      exact ⟨start, .empty start, reads⟩
  | cons first rest ih =>
    cases path with
    | next reads suffix =>
      obtain ⟨parent, keyPrefixPath, last⟩ := ih suffix
      exact ⟨parent, .next reads keyPrefixPath, last⟩

/-- Rooted walks cannot give the same physical leaf to different keys. -/
theorem Walk.same_leaf {edges : Edge → Option Usize} {size : Nat} (ordered : Ordered edges size)
    {first second : List KeyCell} {finish : Usize}
    (walk : Walk edges 0#usize first finish) (other : Walk edges 0#usize second finish) :
    first = second := by
  have byKey (key : List KeyCell) : ∀ otherKey leaf, Walk edges 0#usize key leaf →
      Walk edges 0#usize otherKey leaf → key = otherKey := by
    refine List.reverseRecOn key ?_ ?_
    · intro otherKey leaf empty otherPath
      cases empty
      refine List.reverseRecOn (motive := fun k => Walk edges 0#usize k 0#usize → [] = k) otherKey
        (fun _ => rfl) ?_ otherPath
      intro _ _ _ path
      obtain ⟨_, _, step⟩ := path.final_edge
      have impossible := (ordered.bounds _ _ step).1
      scalar_tac
    · intro keyPrefix cell earlier otherKey leaf path otherPath
      refine List.reverseRecOn
        (motive := fun k => Walk edges 0#usize k leaf → keyPrefix ++ [cell] = k) otherKey ?_ ?_ otherPath
      · intro empty
        cases empty
        obtain ⟨_, _, step⟩ := path.final_edge
        have impossible := (ordered.bounds _ _ step).1
        scalar_tac
      · intro otherPrefix otherCell _ otherPath
        obtain ⟨parent, keyPrefixPath, step⟩ := path.final_edge
        obtain ⟨otherParent, otherPrefixPath, otherStep⟩ := otherPath.final_edge
        obtain ⟨sameParent, sameCell⟩ := Prod.mk.inj (ordered.injective _ _ _ step otherStep)
        subst otherParent
        subst otherCell
        rw [earlier otherPrefix parent keyPrefixPath otherPrefixPath]
  exact byKey first second finish walk other

/-- Interleaved publication extends a held trie prefix without moving
any of the paths that other publications already hold. -/
theorem descend_walk_spec {I : Type} (operations : EdgeIndex I) (view : I → Edge → Option Usize)
    (storage : IndexAt operations view) (leaves : Vec (Option Usize)) (edges : I)
    (parent : Usize) (cell : KeyCell) {key : List KeyCell}
    (path : Walk (view edges) 0#usize key parent) :
    descend operations leaves edges parent cell ⦃ result =>
      ∀ child, result.1 = .Ok child → Walk (view result.2.2) 0#usize (key ++ [cell]) child ∧
        ∀ other addr, Walk (view edges) 0#usize other addr → Walk (view result.2.2) 0#usize other addr ⦄ := by
  apply WP.spec_mono (descend_spec operations view storage leaves edges parent cell)
  rintro ⟨status, updatedLeaves, updatedEdges⟩ native child accepted
  change status = .Ok child at accepted
  subst status
  exact ⟨(path.kept native.2.1).extend native.1, fun _ _ old => old.kept native.2.1⟩

theorem Walk.in_bounds {edges : Edge → Option Usize} {size : Nat} (ordered : Ordered edges size)
    {start finish : Usize} {key : List KeyCell} (initial : start.val < size)
    (walk : Walk edges start key finish) : finish.val < size := by
  induction walk with
  | empty start => exact initial
  | next reads _ ih => exact ih (ordered.bounds _ _ reads).2

open RuntimeDelivery (PublicationAt)

/-- The production commit changes only the selected leaf and uses the
same row append and reader-debt operation as the delivery proof. -/
theorem commit_leaf_spec {Row : Type} (leaves : Vec (Option Usize)) (path : Usize)
    (rows : Vec Row) (readers : Usize) (row : Row) (debt : Outstanding)
    (inside : path.val < leaves.val.length) :
    commit_leaf leaves path rows readers row debt ⦃ result =>
      ∃ before after, leaves.val[path.val]? = some before ∧
        result.2.1.val = leaves.val.set path.val after ∧
        PublicationAt rows before readers row debt (result.1, result.2.2, after) ⦄ := by
  unfold commit_leaf
  dsimp only
  have ready : ¬ path ≥ Vec.len leaves := by scalar_tac
  simp only [ite_eq_right ready]
  step with alloc.vec.Vec.index_mut_usize_spec leaves path inside as ⟨before, put, read, putAt⟩
  step with RuntimeDelivery.commit_publication_spec rows before readers row debt as
    ⟨outcome, afterRows, after, published⟩
  refine ⟨before, after, List.getElem?_eq_some_iff.mpr ⟨inside, read.symm⟩, ?_, published⟩
  rw [putAt]
  exact Vec.set_val_eq _ _ _

structure RowsIndexed {Row : Type} (edges : Edge → Option Usize) (keyOf : Row → List KeyCell)
    (leaves : List (Option Usize)) (rows : List Row) : Prop where
  byRow : ∀ i row, rows[i]? = some row → ∃ place index : Usize, index.val = i ∧
    Walk edges 0#usize (keyOf row) place ∧ leaves[place.val]? = some (some index)
  byLeaf : ∀ (place index : Usize), leaves[place.val]? = some (some index) →
    ∃ row, rows[index.val]? = some row ∧ Walk edges 0#usize (keyOf row) place

theorem RowsIndexed.leafAt {Row : Type} {edges : Edge → Option Usize} {keyOf : Row → List KeyCell}
    {leaves : List (Option Usize)} {rows : List Row}
    (known : RowsIndexed edges keyOf leaves rows) (ordered : Ordered edges leaves.length)
    {path : Usize} {key : List KeyCell} {value : Option Usize}
    (walk : Walk edges 0#usize key path) (read : leaves[path.val]? = some value) :
    LeafAt keyOf rows key value := by
  cases value with
  | none =>
    intro present
    obtain ⟨row, member, rfl⟩ := List.mem_map.mp present
    obtain ⟨i, recorded⟩ := List.getElem?_of_mem member
    obtain ⟨other, _, _, reached, old⟩ := known.byRow i row recorded
    have same := walk.deterministic reached
    rw [← same, read] at old
    cases Option.some.inj old
  | some index =>
    obtain ⟨row, observed, oldWalk⟩ := known.byLeaf path index read
    simp [LeafAt, observed, oldWalk.same_leaf ordered walk]

theorem descend_indexed_spec {I Row : Type} (operations : EdgeIndex I) (view : I → Edge → Option Usize)
    (storage : IndexAt operations view) (leaves : Vec (Option Usize)) (edges : I)
    (parent : Usize) (cell : KeyCell) (keyOf : Row → List KeyCell) (rows : List Row)
    (known : RowsIndexed (view edges) keyOf leaves.val rows) :
    descend operations leaves edges parent cell ⦃ result =>
      RowsIndexed (view result.2.2) keyOf result.2.1.val rows ⦄ := by
  apply WP.spec_mono (descend_spec operations view storage leaves edges parent cell)
  rintro ⟨status, allocated, updated⟩ native
  cases status with
  | Err _ =>
    obtain ⟨sameLeaves, sameMap, _⟩ := native
    change allocated.val = leaves.val at sameLeaves
    change updated = edges at sameMap
    change RowsIndexed (view updated) keyOf allocated.val rows
    rw [sameLeaves, sameMap]
    exact known
  | Ok child =>
    obtain ⟨_, keepsPaths, _, branch⟩ := native
    change RowsIndexed (view updated) keyOf allocated.val rows
    cases found : view edges (parent, cell) with
    | some _ =>
      rw [found] at branch
      obtain ⟨_, sameLeaves, sameMap⟩ := branch
      change allocated.val = leaves.val at sameLeaves
      change updated = edges at sameMap
      rw [sameLeaves, sameMap]
      exact known
    | none =>
      rw [found] at branch
      obtain ⟨_, appended, _⟩ := branch
      change allocated.val = leaves.val ++ [none] at appended
      rw [appended]
      constructor
      · intro index row read
        obtain ⟨place, addr, unchangedId, walk, oldLeaf⟩ := known.byRow index row read
        have inside := (List.getElem?_eq_some_iff.mp oldLeaf).1
        refine ⟨place, addr, unchangedId, walk.kept keepsPaths, ?_⟩
        rwa [List.getElem?_append_left inside]
      · intro place addr read
        have inside : place.val < leaves.val.length := by
          by_contra beyond
          rw [List.getElem?_append_right (Nat.le_of_not_gt beyond)] at read
          have limit := (List.getElem?_eq_some_iff.mp read).1
          simp only [List.length_singleton] at limit
          have zero : place.val - leaves.val.length = 0 := by omega
          rw [zero] at read
          cases Option.some.inj read
        rw [List.getElem?_append_left inside] at read
        obtain ⟨row, retained, walk⟩ := known.byLeaf place addr read
        exact ⟨row, retained, walk.kept keepsPaths⟩

def KeyAdvanceAt {I Row : Type} (view : I → Edge → Option Usize) (keyOf : Row → List KeyCell)
    (rows : List Row) (leaves : Vec (Option Usize)) (edges : I) (path : Usize)
    (key : RowKey) (phase : PublishPhase) (visited : List KeyCell)
    (result : core.result.Result (Option (Usize × PublishPhase)) delivery.DeliveryError ×
      Vec (Option Usize) × I) : Prop :=
  leaves.val <+: result.2.1.val ∧
  (∀ edge addr, view edges edge = some addr → view result.2.2 edge = some addr) ∧
  Ordered (view result.2.2) result.2.1.val.length ∧
  RowsIndexed (view result.2.2) keyOf result.2.1.val rows ∧
  match result.1 with
  | .Err error => result.2.1.val = leaves.val ∧ result.2.2 = edges ∧
      ∃ cell next, Receipt key phase (.Cell cell next) ∧ DescentErrorAt (view edges) leaves.val.length (path, cell) error
  | .Ok none =>
      work key phase = 1 ∧ Walk (view result.2.2) 0#usize (remaining key .Width) path ∧
      result.2.1.val = leaves.val ∧ result.2.2 = edges
  | .Ok (some (child, next)) =>
      ∃ consumed : Option KeyCell,
        work key phase = work key next + 1 ∧
        Traversed key next (visited ++ consumed.toList) ∧
        Walk (view result.2.2) 0#usize (visited ++ consumed.toList) child ∧
        match consumed with
        | some cell => Receipt key phase (.Cell cell next)
        | none =>
            Receipt key phase (.Skip next) ∧ child = path ∧
            result.2.1.val = leaves.val ∧ result.2.2 = edges

/-- The live cursor consumes one cell or separator while retaining the
other publication paths. A ready leaf carries the whole structural key. -/
theorem advance_key_spec {I Row : Type} (operations : EdgeIndex I) (view : I → Edge → Option Usize)
    (storage : IndexAt operations view) (leaves : Vec (Option Usize)) (edges : I)
    (path width : Usize) (columns : Slice (Usize × Usize)) (constraints : Slice Usize)
    (phase : PublishPhase) (keyOf : Row → List KeyCell) (rows : List Row)
    (ordered : Ordered (view edges) leaves.val.length) (indexed : RowsIndexed (view edges) keyOf leaves.val rows)
    {visited : List KeyCell} (traversed : Traversed ⟨width, columns.val, constraints.val⟩ phase visited)
    (walk : Walk (view edges) 0#usize visited path) :
    publication.advance_key operations leaves edges path width columns constraints phase ⦃ result =>
      KeyAdvanceAt view keyOf rows leaves edges path ⟨width, columns.val, constraints.val⟩ phase visited result ⦄ := by
  unfold publication.advance_key
  step with next_cell_spec width columns constraints phase as ⟨result, receipt⟩
  have exactVisit := visited_of_receipt traversed receipt
  cases result with
  | Cell cell next =>
    have descended := WP.spec_and (descend_spec operations view storage leaves edges path cell)
      (WP.spec_and (descend_ordered_spec operations view storage leaves edges path cell ordered)
        (descend_indexed_spec operations view storage leaves edges path cell keyOf rows indexed))
    refine WP.spec_bind descended ?_
    rintro ⟨status, expanded, updated⟩ ⟨changeAt, orderedNext, indexedNext⟩
    change Std.bind _ _ ⦃ _ => _ ⦄
    cases status with
    | Err error =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        Std.bind_ok, bind_tc_ok, WP.spec_ok]
      obtain ⟨sameLeaves, sameEdges, failure⟩ := changeAt
      change expanded.val = leaves.val at sameLeaves
      change updated = edges at sameEdges
      exact ⟨⟨[], by simp [sameLeaves]⟩, fun edge addr stored => by simpa only [sameEdges] using stored,
        orderedNext, indexedNext, sameLeaves, sameEdges, cell, next, receipt, failure⟩
    | Ok child =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.spec_ok]
      obtain ⟨installed, stable, _, allocation⟩ := changeAt
      have leafPrefix : leaves.val <+: expanded.val := by
        cases readEdge : view edges (path, cell) with
        | none =>
          rw [readEdge] at allocation
          exact ⟨[none], allocation.2.1.symm⟩
        | some old =>
          rw [readEdge] at allocation
          have sameLeaves : expanded.val = leaves.val := allocation.2.1
          rw [sameLeaves]
      exact ⟨leafPrefix, stable, orderedNext, indexedNext,
        some cell, receipt.2, exactVisit, (walk.kept stable).extend installed, receipt⟩
  | Skip next =>
    exact (WP.spec_ok _).mpr ⟨List.prefix_refl _, fun _ _ stored => stored, ordered, indexed,
      none, receipt.2, by simpa using exactVisit, by simpa using walk, receipt, rfl, rfl, rfl⟩
  | Finish =>
    exact (WP.spec_ok _).mpr ⟨List.prefix_refl _, fun _ _ stored => stored, ordered, indexed,
      receipt.2, exactVisit ▸ walk, rfl, rfl⟩

/-- An in-bounds cursor with room for one new leaf cannot fail the key step. -/
theorem KeyAdvanceAt.no_error {I Row : Type} {view : I → Edge → Option Usize} {keyOf : Row → List KeyCell}
    {rows : List Row} {leaves : Vec (Option Usize)} {edges : I} {path : Usize}
    {key : RowKey} {phase : PublishPhase} {visited : List KeyCell}
    {result : core.result.Result (Option (Usize × PublishPhase)) delivery.DeliveryError ×
      Vec (Option Usize) × I}
    (advanced : KeyAdvanceAt view keyOf rows leaves edges path key phase visited result)
    (inside : path.val < leaves.val.length) (room : leaves.val.length < Usize.max) :
    ∃ continuation, result.1 = .Ok continuation := by
  obtain ⟨status, after, updated⟩ := result
  cases status with
  | Ok next => exact ⟨next, rfl⟩
  | Err error =>
    obtain ⟨_, _, _, _, _, _, _, _, _, cause⟩ := advanced
    cases error with
    | Invalid =>
      have outside : leaves.val.length ≤ path.val := cause
      omega
    | Capacity =>
      have full : leaves.val.length = Usize.max := cause.2.1
      omega

theorem RowsIndexed.append {Row : Type} {edges : Edge → Option Usize} {keyOf : Row → List KeyCell}
    {leaves : List (Option Usize)} {rows : List Row} {row : Row} {path index : Usize}
    (known : RowsIndexed edges keyOf leaves rows) (walk : Walk edges 0#usize (keyOf row) path)
    (vacant : leaves[path.val]? = some none) (atEnd : index.val = rows.length) :
    RowsIndexed edges keyOf (leaves.set path.val (some index)) (rows ++ [row]) := by
  have inside : path.val < leaves.length := (List.getElem?_eq_some_iff.mp vacant).1
  have installed : (leaves.set path.val (some index))[path.val]? = some (some index) :=
    List.getElem?_set_self inside
  have added : (rows ++ [row])[index.val]? = some row := by
    rw [atEnd, List.getElem?_append_right (Nat.le_refl _)]
    simp
  have framed (place : Usize) (distinct : place ≠ path) :
      (leaves.set path.val (some index))[place.val]? = leaves[place.val]? :=
    List.getElem?_set_ne (fun equal => distinct (UScalar.val_eq_imp _ _ equal.symm))
  constructor
  · intro i stored recorded
    by_cases existing : i < rows.length
    · rw [List.getElem?_append_left existing] at recorded
      obtain ⟨oldPlace, oldIndex, exactIndex, oldPath, prior⟩ := known.byRow i stored recorded
      have disjoint : oldPlace ≠ path := by
        rintro rfl
        rw [vacant] at prior
        cases Option.some.inj prior
      exact ⟨oldPlace, oldIndex, exactIndex, oldPath, (framed oldPlace disjoint).trans prior⟩
    · have reached := (List.getElem?_eq_some_iff.mp recorded).1
      have same : i = index.val := by simp at reached; omega
      subst i
      have exactRow : stored = row := Option.some.inj (recorded.symm.trans added)
      subst stored
      exact ⟨path, index, rfl, walk, installed⟩
  · intro place addr read
    by_cases same : place = path
    · subst place
      rw [installed] at read
      have sameIndex := Option.some.inj (Option.some.inj read)
      subst addr
      exact ⟨row, added, walk⟩
    · rw [framed place same] at read
      obtain ⟨stored, prior, reached⟩ := known.byLeaf place addr read
      have existing := (List.getElem?_eq_some_iff.mp prior).1
      exact ⟨stored, (List.getElem?_append_left existing).trans prior, reached⟩

def CommitRows {Row : Type} (keyOf : Row → List KeyCell) (before after : List Row)
    (candidate : Row) (outcome : core.result.Result delivery.Committed delivery.DeliveryError) : Prop :=
  match outcome with
  | .Err _ => after = before
  | .Ok record => match record.publication with
    | .Duplicate => after = before ∧ ∃ old ∈ before, keyOf old = keyOf candidate
    | .Appended index _ => after = before ++ [candidate] ∧ index.val = before.length

theorem indexed_write {Row : Type} (edges : Edge → Option Usize) (keyOf : Row → List KeyCell)
    (leaves newLeaves : Vec (Option Usize)) (path : Usize) (rows finalRows : Vec Row)
    (readers : Usize) (row : Row) (debt : Outstanding) (ordered : Ordered edges leaves.val.length)
    (known : RowsIndexed edges keyOf leaves.val rows.val) (walk : Walk edges 0#usize (keyOf row) path)
    (outcome : core.result.Result delivery.Committed delivery.DeliveryError) (before after : Option Usize)
    (read : leaves.val[path.val]? = some before) (written : newLeaves.val = leaves.val.set path.val after)
    (receipt : PublicationAt rows before readers row debt (outcome, finalRows, after)) :
    RowsIndexed edges keyOf newLeaves.val finalRows.val ∧
      CommitRows keyOf rows.val finalRows.val row outcome := by
  have inside := (List.getElem?_eq_some_iff.mp read).1
  change newLeaves.val = leaves.val.set path.val after at written
  have sameLeaf (same : after = before) : newLeaves.val = leaves.val := by
    rw [written, same, ← (List.getElem?_eq_some_iff.mp read).2, List.set_getElem_self inside]
  cases outcome with
  | Err error =>
    obtain ⟨retainedRows, retainedLeaf, _⟩ := receipt
    change finalRows.val = rows.val at retainedRows
    change RowsIndexed edges keyOf newLeaves.val finalRows.val ∧ finalRows.val = rows.val
    rw [sameLeaf retainedLeaf, retainedRows]
    exact ⟨known, rfl⟩
  | Ok committed =>
    obtain ⟨_, _, update⟩ := receipt
    cases event : committed.publication with
    | Duplicate =>
      rw [event] at update
      obtain ⟨present, _, retainedRows, retainedLeaf⟩ := update
      change finalRows.val = rows.val at retainedRows
      change RowsIndexed edges keyOf newLeaves.val finalRows.val ∧
        (match committed.publication with
        | .Duplicate => finalRows.val = rows.val ∧ ∃ old ∈ rows.val, keyOf old = keyOf row
        | .Appended index _ => finalRows.val = rows.val ++ [row] ∧ index.val = rows.val.length)
      rw [event, sameLeaf retainedLeaf, retainedRows]
      cases before with
      | none => simp at present
      | some index =>
        obtain ⟨old, retained, oldPath⟩ := known.byLeaf path index read
        exact ⟨known, rfl, old, List.mem_of_getElem? retained, oldPath.same_leaf ordered walk⟩
    | Appended index limit =>
      rw [event] at update
      obtain ⟨empty, exactIndex, _, _, appended, installed⟩ := update
      change finalRows.val = rows.val ++ [row] at appended
      change after = some index at installed
      change RowsIndexed edges keyOf newLeaves.val finalRows.val ∧
        (match committed.publication with
        | .Duplicate => finalRows.val = rows.val ∧ ∃ old ∈ rows.val, keyOf old = keyOf row
        | .Appended key _ => finalRows.val = rows.val ++ [row] ∧ key.val = rows.val.length)
      rw [event, written, installed, appended]
      exact ⟨known.append walk (empty ▸ read) exactIndex, rfl, exactIndex⟩

/-- With the completed path, the live commit preserves the correspondence
between retained rows and physical leaves in both directions. A reported
duplicate witnesses a retained row with the candidate's structural key. -/
theorem commit_indexed_spec {Row : Type} (edges : Edge → Option Usize) (keyOf : Row → List KeyCell)
    (leaves : Vec (Option Usize)) (path : Usize) (rows : Vec Row)
    (readers : Usize) (row : Row) (debt : Outstanding)
    (ordered : Ordered edges leaves.val.length) (root : 0 < leaves.val.length)
    (known : RowsIndexed edges keyOf leaves.val rows.val)
    (walk : Walk edges 0#usize (keyOf row) path) :
    commit_leaf leaves path rows readers row debt ⦃ result =>
      RowsIndexed edges keyOf result.2.1.val result.2.2.val ∧
      CommitRows keyOf rows.val result.2.2.val row result.1 ⦄ := by
  have rootAt : (0#usize : Usize).val < leaves.val.length := by simpa using root
  have inside : path.val < leaves.val.length := walk.in_bounds ordered rootAt
  apply WP.spec_mono (commit_leaf_spec leaves path rows readers row debt inside)
  rintro ⟨outcome, newLeaves, finalRows⟩ ⟨before, after, read, written, receipt⟩
  exact indexed_write edges keyOf leaves newLeaves path rows finalRows readers row debt ordered
    known walk outcome before after read written receipt

end RwLogVerified.RuntimePublicationKey
