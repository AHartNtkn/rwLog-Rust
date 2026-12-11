import RwLog.Optimized.Closure
import Mathlib.Data.List.Dedup

/-!
# Indexed joins on a decoded finite carrier

An index combines sparse adjacency rows and dense membership cells. Triangle
evaluation only emits a tuple after all three factors and coordinate filters
have accepted it. A finite path eliminates each internal coordinate using a
suffix row cached by both its stage and its concrete separator value.

The counters record logical operations of the algorithms in this module.
They include failed restrictions and membership tests, and charge a dense
projection merge for every cell examined. They are not a bit-complexity or
an input-plus-output bound for general relational composition.
-/

namespace RwLog.Optimized.IndexedJoins

abbrev Vertex (n : Nat) := Fin n
abbrev Edge (n : Nat) := Vertex n × Vertex n
abbrev VertexSet (n : Nat) := Vector Bool n

structure Work where
  rowReads : Nat := 0
  membershipTests : Nat := 0
  decodeTests : Nat := 0
  restrictions : Nat := 0
  candidates : Nat := 0
  rejected : Nat := 0
  cacheReads : Nat := 0
  cacheHits : Nat := 0
  cacheWrites : Nat := 0
  mergeCells : Nat := 0
  outputCells : Nat := 0
  deriving DecidableEq, Repr

def Work.add (a b : Work) : Work where
  rowReads := a.rowReads + b.rowReads
  membershipTests := a.membershipTests + b.membershipTests
  decodeTests := a.decodeTests + b.decodeTests
  restrictions := a.restrictions + b.restrictions
  candidates := a.candidates + b.candidates
  rejected := a.rejected + b.rejected
  cacheReads := a.cacheReads + b.cacheReads
  cacheHits := a.cacheHits + b.cacheHits
  cacheWrites := a.cacheWrites + b.cacheWrites
  mergeCells := a.mergeCells + b.mergeCells
  outputCells := a.outputCells + b.outputCells

instance : Add Work := ⟨Work.add⟩

@[simp] theorem Work.candidates_add (a b : Work) : (a + b).candidates = a.candidates + b.candidates := rfl
@[simp] theorem Work.membershipTests_add (a b : Work) :
    (a + b).membershipTests = a.membershipTests + b.membershipTests := rfl

structure Result (α : Type) where
  value : α
  work : Work

instance {α : Type} : Inhabited (Result (List α)) := ⟨⟨[], {}⟩⟩

section Index

variable {n : Nat}

def VertexSet.contains (s : VertexSet n) (v : Vertex n) : Bool := s.get v

def VertexSet.empty (n : Nat) : VertexSet n := Vector.replicate n false

def VertexSet.single (v : Vertex n) : VertexSet n :=
  (VertexSet.empty n).set v.val true v.isLt

def VertexSet.union (a b : VertexSet n) : VertexSet n := Vector.ofFn fun v =>
  a.contains v || b.contains v

private theorem vector_get_set {α : Type} (xs : Vector α n) (i j : Vertex n) (value : α) :
    (xs.set i.val value i.isLt).get j = if i = j then value else xs.get j := by
  change (xs.set i.val value i.isLt)[j.val] = _
  rw [Vector.getElem_set]
  by_cases h : i = j
  · subst j
    simp
  · have hn : i.val ≠ j.val := fun he => h (Fin.ext he)
    rw [ite_eq_right hn, ite_eq_right h]
    rfl

@[simp] theorem VertexSet.empty_contains (v : Vertex n) :
    (VertexSet.empty n).contains v = false := by
  change (VertexSet.empty n)[v.val] = _
  simp [VertexSet.empty]

@[simp] theorem VertexSet.single_contains (v u : Vertex n) :
    (VertexSet.single v).contains u = true ↔ u = v := by
  unfold VertexSet.single VertexSet.contains
  rw [vector_get_set]
  by_cases h : v = u
  · subst u
    simp
  · rw [ite_eq_right h]
    change (VertexSet.empty n).contains u = true ↔ u = v
    simp [Ne.symm h]

@[simp] theorem VertexSet.union_contains (a b : VertexSet n) (v : Vertex n) :
    (a.union b).contains v = true ↔ a.contains v = true ∨ b.contains v = true := by
  change (a.union b)[v.val] = true ↔ _
  rw [VertexSet.union, Vector.getElem_ofFn]
  exact Bool.or_eq_true_iff

def VertexSet.elements (s : VertexSet n) : List (Vertex n) :=
  (List.finRange n).filter s.contains

@[simp] theorem VertexSet.mem_elements (s : VertexSet n) (v : Vertex n) :
    v ∈ s.elements ↔ s.contains v = true := by
  simp [VertexSet.elements]

structure Adjacency (n : Nat) where
  vertices : List (Vertex n)
  degree : Nat
  validDegree : degree = vertices.length
  nodup : vertices.Nodup

def Adjacency.empty (n : Nat) : Adjacency n := ⟨[], 0, rfl, List.nodup_nil⟩

def Adjacency.insert (row : Adjacency n) (v : Vertex n) (new : v ∉ row.vertices) : Adjacency n :=
  ⟨v :: row.vertices, row.degree + 1, by simp [row.validDegree], List.nodup_cons.2 ⟨new, row.nodup⟩⟩

structure Index (n : Nat) where
  adjacency : Vector (Adjacency n) n
  membership : Vector (VertexSet n) n
  exact : ∀ x y, (membership.get x).contains y = true ↔ y ∈ (adjacency.get x).vertices

def Index.row (idx : Index n) (x : Vertex n) : Adjacency n := idx.adjacency.get x

def Index.has (idx : Index n) (x y : Vertex n) : Bool := (idx.membership.get x).contains y

@[simp] theorem Index.has_iff (idx : Index n) (x y : Vertex n) :
    idx.has x y = true ↔ y ∈ (idx.row x).vertices :=
  idx.exact x y

def Index.empty (n : Nat) : Index n where
  adjacency := Vector.replicate n (Adjacency.empty n)
  membership := Vector.replicate n (VertexSet.empty n)
  exact := by
    intro x y
    simp [Vector.get, Adjacency.empty]

def Index.insert (idx : Index n) (x y : Vertex n) : Index n :=
  if h : idx.has x y = true then idx
  else
    let adj := idx.adjacency.set x.val
      ((idx.row x).insert y (fun hm => h ((idx.has_iff _ _).2 hm))) x.isLt
    let bits := idx.membership.get x
    let dense := idx.membership.set x.val (bits.set y.val true y.isLt) x.isLt
    ⟨adj, dense, by
      intro xx yy
      by_cases hx : xx = x
      · subst xx
        have hd : dense.get x = bits.set y.val true y.isLt := by
          simp [dense, vector_get_set]
        have ha : adj.get x = (idx.row x).insert y (fun hm => h ((idx.has_iff _ _).2 hm)) := by
          simp [adj, vector_get_set]
        rw [hd, ha]
        change (bits.set y.val true y.isLt).get yy = true ↔ yy ∈ y :: (idx.row x).vertices
        rw [vector_get_set, List.mem_cons]
        by_cases hy : yy = y
        · subst yy
          simp
        · rw [ite_eq_right (Ne.symm hy), or_iff_right hy]
          exact idx.exact _ _
      · have hd : dense.get xx = idx.membership.get xx := by simp [dense, vector_get_set, Ne.symm hx]
        have ha : adj.get xx = idx.adjacency.get xx := by simp [adj, vector_get_set, Ne.symm hx]
        rw [hd, ha]
        exact idx.exact _ _⟩

theorem Index.insert_has (idx : Index n) (x y u v : Vertex n) :
    (idx.insert x y).has u v = true ↔ (u = x ∧ v = y) ∨ idx.has u v = true := by
  unfold Index.insert
  split
  · rename_i h
    exact ⟨Or.inr, fun he => he.elim (fun ⟨rfl, rfl⟩ => h) id⟩
  · rw [Index.has_iff, Index.has_iff]
    unfold Index.row
    dsimp only
    rw [vector_get_set]
    by_cases hx : u = x
    · subst u
      simp [Adjacency.insert]
    · simp [Ne.symm hx, hx]

/-- Compile the finite rows once. Each input pair performs one membership
probe during insertion, including pairs already in the index. -/
def Index.compile (n : Nat) : List (Edge n) → Result (Index n)
  | [] => ⟨Index.empty n, {}⟩
  | (x, y) :: rest =>
    let next := Index.compile n rest
    ⟨next.value.insert x y, next.work + { membershipTests := 1, candidates := 1 }⟩

@[simp] theorem Index.compile_has (edges : List (Edge n)) (x y : Vertex n) :
    (Index.compile n edges).value.has x y = true ↔ (x, y) ∈ edges := by
  induction edges with
  | nil => simp [Index.compile, Index.has, Index.empty, Vector.get]
  | cons e rest ih =>
    obtain ⟨u, v⟩ := e
    rw [Index.compile, Index.insert_has, ih]
    simp only [List.mem_cons, Prod.mk.injEq]

theorem Index.compile_probes (edges : List (Edge n)) :
    (Index.compile n edges).work.membershipTests = edges.length := by
  induction edges with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨u, v⟩ := p
    change (Index.compile n rest).work.membershipTests + 1 = rest.length + 1
    rw [ih]

end Index

section Triangle

variable {n : Nat}

structure TriangleDemand (n : Nat) where
  left : Vertex n → Bool
  separator : Vertex n → Bool
  right : Vertex n → Bool

def TriangleDemand.all (n : Nat) : TriangleDemand n := ⟨fun _ => true, fun _ => true, fun _ => true⟩

abbrev Triple (n : Nat) := Vertex n × Vertex n × Vertex n

/-- The closing factor uses the same orientation as the projected endpoints. -/
def Triangle (d : TriangleDemand n) (ab bc ac : Index n) (p : Triple n) : Prop :=
  d.left p.1 = true ∧ d.separator p.2.1 = true ∧ d.right p.2.2 = true ∧
    ab.has p.1 p.2.1 = true ∧ bc.has p.2.1 p.2.2 = true ∧ ac.has p.1 p.2.2 = true

private def intersectRows (allow test : Vertex n → Bool) : List (Vertex n) → Result (List (Vertex n))
  | [] => default
  | v :: rest =>
    let tail := intersectRows allow test rest
    if allow v then
      if test v then
        ⟨v :: tail.value, { candidates := 1, restrictions := 1, membershipTests := 1 } + tail.work⟩
      else ⟨tail.value, { candidates := 1, restrictions := 1, membershipTests := 1, rejected := 1 } + tail.work⟩
    else ⟨tail.value, { candidates := 1, restrictions := 1, rejected := 1 } + tail.work⟩

private theorem intersectRows_value (allow test : Vertex n → Bool) (choices : List (Vertex n)) :
    (intersectRows allow test choices).value = choices.filter (fun v => allow v && test v) := by
  induction choices with
  | nil => rfl
  | cons head rest ih =>
    cases ha : allow head <;> cases ht : test head <;>
      simp [intersectRows, ha, ht, ih]

private theorem intersectRows_correct (allow test : Vertex n → Bool) (choices : List (Vertex n))
    (v : Vertex n) :
    v ∈ (intersectRows allow test choices).value ↔ v ∈ choices ∧ allow v = true ∧ test v = true := by
  rw [intersectRows_value]
  simp only [List.mem_filter, Bool.and_eq_true_iff]

private theorem intersectRows_candidates (allow test : Vertex n → Bool) (choices : List (Vertex n)) :
    (intersectRows allow test choices).work.candidates = choices.length := by
  induction choices with
  | nil => rfl
  | cons head rest ih =>
    cases ha : allow head <;> cases ht : test head <;>
      simp [intersectRows, ha, ht, ih, Nat.add_comm]

private theorem intersectRows_probes (allow test : Vertex n → Bool) (choices : List (Vertex n)) :
    (intersectRows allow test choices).work.membershipTests = (choices.filter allow).length := by
  induction choices with
  | nil => rfl
  | cons head rest ih =>
    cases ha : allow head <;> cases ht : test head <;>
      simp [intersectRows, ha, ht, ih, Nat.add_comm]

/-- Bind the first two variables and probe the smaller indexed candidate row
against the third factor. The unprojected intermediate is never materialized. -/
def closeTriangle (d : TriangleDemand n) (bc ac : Index n) (x y : Vertex n) :
    Result (List (Vertex n)) :=
  let fromY := bc.row y
  let fromX := ac.row x
  let result := if fromY.degree ≤ fromX.degree then
      intersectRows d.right (ac.has x) fromY.vertices
    else intersectRows d.right (bc.has y) fromX.vertices
  ⟨result.value, { rowReads := 2 } + result.work⟩

theorem closeTriangle_correct (d : TriangleDemand n) (bc ac : Index n) (x y z : Vertex n) :
    z ∈ (closeTriangle d bc ac x y).value ↔ d.right z = true ∧ bc.has y z = true ∧ ac.has x z = true := by
  unfold closeTriangle
  dsimp only
  split
  · rw [intersectRows_correct, ← bc.has_iff]
    tauto
  · rw [intersectRows_correct, ← ac.has_iff]
    tauto

theorem closeTriangle_candidates (d : TriangleDemand n) (bc ac : Index n) (x y : Vertex n) :
    (closeTriangle d bc ac x y).work.candidates = min (bc.row y).degree (ac.row x).degree := by
  unfold closeTriangle
  dsimp only
  split
  · rename_i h
    rw [Work.candidates_add, zero_add, intersectRows_candidates, Nat.min_eq_left h, Adjacency.validDegree]
  · rename_i h
    rw [Work.candidates_add, zero_add, intersectRows_candidates,
      Nat.min_eq_right (Nat.le_of_not_ge h), Adjacency.validDegree]

theorem closeTriangle_membershipTests (d : TriangleDemand n) (bc ac : Index n) (x y : Vertex n) :
    (closeTriangle d bc ac x y).work.membershipTests =
      if (bc.row y).degree ≤ (ac.row x).degree then ((bc.row y).vertices.filter d.right).length
      else ((ac.row x).vertices.filter d.right).length := by
  unfold closeTriangle
  dsimp only
  by_cases h : (bc.row y).degree ≤ (ac.row x).degree
  · rw [ite_eq_left h, ite_eq_left h, Work.membershipTests_add, zero_add, intersectRows_probes]
  · rw [ite_eq_right h, ite_eq_right h, Work.membershipTests_add, zero_add, intersectRows_probes]

private def collect {α β : Type} (visit : α → Result (List β)) : List α → Result (List β)
  | [] => default
  | x :: rest =>
    let here := visit x
    let tail := collect visit rest
    ⟨here.value ++ tail.value, here.work + tail.work⟩

private theorem collect_correct {α β : Type} (visit : α → Result (List β))
    (input : List α) (output : β) :
    output ∈ (collect visit input).value ↔ ∃ x ∈ input, output ∈ (visit x).value := by
  induction input with
  | nil => simp [collect, default]
  | cons x rest ih => simp [collect, List.mem_append, ih]

private def triangleRow (d : TriangleDemand n) (bc ac : Index n) (x y : Vertex n) :
    Result (List (Triple n)) :=
  if d.separator y then
    let closed := closeTriangle d bc ac x y
    ⟨closed.value.map (fun z => (x, y, z)), { candidates := 1, restrictions := 1 } + closed.work⟩
  else ⟨[], { candidates := 1, restrictions := 1, rejected := 1 }⟩

private def triangleRows (d : TriangleDemand n) (ab bc ac : Index n) (x : Vertex n) :
    Result (List (Triple n)) :=
  if d.left x then
    let rows := collect (triangleRow d bc ac x) (ab.row x).vertices
    ⟨rows.value, { rowReads := 1, restrictions := 1 } + rows.work⟩
  else ⟨[], { restrictions := 1, rejected := 1 }⟩

def triangle (d : TriangleDemand n) (ab bc ac : Index n) : Result (List (Triple n)) :=
  collect (triangleRows d ab bc ac) (List.finRange n)

theorem triangle_correct (d : TriangleDemand n) (ab bc ac : Index n) (p : Triple n) :
    p ∈ (triangle d ab bc ac).value ↔ Triangle d ab bc ac p := by
  obtain ⟨x, y, z⟩ := p
  rw [triangle, collect_correct]
  simp only [List.mem_finRange, true_and]
  constructor
  · rintro ⟨u, hu⟩
    unfold triangleRows at hu
    split at hu
    · rename_i hx
      rw [collect_correct] at hu
      obtain ⟨v, hab, hv⟩ := hu
      unfold triangleRow at hv
      split at hv
      · rename_i hy
        obtain ⟨w, hw, hpair⟩ := List.mem_map.1 hv
        have hp : u = x ∧ v = y ∧ w = z := by
          simpa only [Prod.mk.injEq] using hpair
        obtain ⟨rfl, rfl, rfl⟩ := hp
        obtain ⟨hz, hbc, hac⟩ := (closeTriangle_correct d bc ac u v w).1 hw
        exact ⟨hx, hy, hz, (ab.has_iff _ _).2 hab, hbc, hac⟩
      · simp at hv
    · simp at hu
  · rintro ⟨hx, hy, hz, hab, hbc, hac⟩
    refine ⟨x, ?_⟩
    rw [triangleRows, ite_eq_left hx]
    apply (collect_correct _ _ _).2
    refine ⟨y, (ab.has_iff _ _).1 hab, ?_⟩
    rw [triangleRow, ite_eq_left hy]
    exact List.mem_map_of_mem ((closeTriangle_correct d bc ac x y z).2 ⟨hz, hbc, hac⟩)

private def anyCounted {α : Type} (visit : α → Result Bool) : List α → Result Bool
  | [] => ⟨false, {}⟩
  | x :: rest =>
    let head := visit x
    if head.value then head
    else
      let tail := anyCounted visit rest
      ⟨tail.value, head.work + tail.work⟩

private theorem anyCounted_correct {α : Type} (visit : α → Result Bool) (xs : List α) :
    (anyCounted visit xs).value = true ↔ ∃ x ∈ xs, (visit x).value = true := by
  induction xs with
  | nil => simp [anyCounted]
  | cons x rest ih =>
    unfold anyCounted
    by_cases h : (visit x).value = true
    · rw [ite_eq_left h]
      exact ⟨fun _ => ⟨x, List.mem_cons_self .., h⟩, fun _ => h⟩
    · rw [ite_eq_right h, ih]
      constructor
      · rintro ⟨y, hy, hm⟩
        exact ⟨y, List.mem_cons_of_mem _ hy, hm⟩
      · rintro ⟨y, hy, hm⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · exact (h hm).elim
        · exact ⟨y, hy, hm⟩

private def probeClosing (allow test : Vertex n → Bool) (v : Vertex n) : Result Bool :=
  if allow v then
    let value := test v
    let failed := if value then 0 else 1
    ⟨value, { candidates := 1, restrictions := 1, membershipTests := 1, rejected := failed }⟩
  else ⟨false, { candidates := 1, restrictions := 1, rejected := 1 }⟩

private theorem probeClosing_correct (allow test : Vertex n → Bool) (v : Vertex n) :
    (probeClosing allow test v).value = true ↔ allow v = true ∧ test v = true := by
  cases h : allow v <;> simp [probeClosing, h]

def closeTriangleExists (d : TriangleDemand n) (bc ac : Index n) (x y : Vertex n) : Result Bool :=
  let fromY := bc.row y
  let fromX := ac.row x
  let result := if fromY.degree ≤ fromX.degree then
      anyCounted (probeClosing d.right (ac.has x)) fromY.vertices
    else anyCounted (probeClosing d.right (bc.has y)) fromX.vertices
  ⟨result.value, { rowReads := 2 } + result.work⟩

theorem closeTriangleExists_correct (d : TriangleDemand n) (bc ac : Index n) (x y : Vertex n) :
    (closeTriangleExists d bc ac x y).value = true ↔
      ∃ z, d.right z = true ∧ bc.has y z = true ∧ ac.has x z = true := by
  unfold closeTriangleExists
  dsimp only
  split
  · rw [anyCounted_correct]
    simp only [probeClosing_correct, ← bc.has_iff]
    exact exists_congr (fun _ => and_left_comm)
  · rw [anyCounted_correct]
    simp only [probeClosing_correct, ← ac.has_iff]
    exact exists_congr (fun _ => ⟨fun h => ⟨h.2.1, h.2.2, h.1⟩, fun h => ⟨h.2.2, h.1, h.2.1⟩⟩)

private def existsForSeparator (d : TriangleDemand n) (bc ac : Index n) (x y : Vertex n) : Result Bool :=
  if d.separator y then
    let closed := closeTriangleExists d bc ac x y
    ⟨closed.value, { candidates := 1, restrictions := 1 } + closed.work⟩
  else ⟨false, { candidates := 1, restrictions := 1, rejected := 1 }⟩

private def existsForLeft (d : TriangleDemand n) (ab bc ac : Index n) (x : Vertex n) : Result Bool :=
  if d.left x then
    let rows := anyCounted (existsForSeparator d bc ac x) (ab.row x).vertices
    ⟨rows.value, { rowReads := 1, restrictions := 1 } + rows.work⟩
  else ⟨false, { restrictions := 1, rejected := 1 }⟩

private theorem existsForSeparator_correct (d : TriangleDemand n) (bc ac : Index n) (x y : Vertex n) :
    (existsForSeparator d bc ac x y).value = true ↔ d.separator y = true ∧
      ∃ z, d.right z = true ∧ bc.has y z = true ∧ ac.has x z = true := by
  cases h : d.separator y <;> simp [existsForSeparator, h, closeTriangleExists_correct]

private theorem existsForLeft_correct (d : TriangleDemand n) (ab bc ac : Index n) (x : Vertex n) :
    (existsForLeft d ab bc ac x).value = true ↔ d.left x = true ∧
      ∃ y, ab.has x y = true ∧ d.separator y = true ∧
        ∃ z, d.right z = true ∧ bc.has y z = true ∧ ac.has x z = true := by
  cases h : d.left x <;>
    simp only [existsForLeft, h, Bool.false_eq_true, ite_false, false_and, ite_true, true_and,
      anyCounted_correct, existsForSeparator_correct, ← ab.has_iff]

/-- Decide triangle existence without constructing witness triples. Stop
probing as soon as all factors accept an assignment. -/
def triangleExists (d : TriangleDemand n) (ab bc ac : Index n) : Result Bool :=
  anyCounted (existsForLeft d ab bc ac) (List.finRange n)

theorem triangleExists_correct (d : TriangleDemand n) (ab bc ac : Index n) :
    (triangleExists d ab bc ac).value = true ↔ ∃ p, Triangle d ab bc ac p := by
  simp only [triangleExists, anyCounted_correct, List.mem_finRange, true_and, existsForLeft_correct]
  constructor
  · rintro ⟨x, hx, y, hab, hy, z, hz, hbc, hac⟩
    exact ⟨(x, y, z), hx, hy, hz, hab, hbc, hac⟩
  · rintro ⟨⟨x, y, z⟩, hx, hy, hz, hab, hbc, hac⟩
    exact ⟨x, hx, y, hab, hy, z, hz, hbc, hac⟩

end Triangle

section Paths

variable {n : Nat}

structure Step (n : Nat) where
  edges : Index n
  allow : Vertex n → Bool

/-- Ordered finite-path semantics with a restriction at each variable. -/
def Reach (finish : Vertex n → Bool) : List (Step n) → Vertex n → Vertex n → Prop
  | [], x, z => x = z ∧ finish z = true
  | step :: rest, x, z =>
    step.allow x = true ∧ ∃ y, step.edges.has x y = true ∧ Reach finish rest y z

theorem reach_append (finish : Vertex n → Bool) (early suffix : List (Step n)) (x z : Vertex n) :
    Reach finish (early ++ suffix) x z ↔
      ∃ y, Reach (fun _ => true) early x y ∧ Reach finish suffix y z := by
  induction early generalizing x with
  | nil => simp [Reach]
  | cons step early ih =>
    simp only [List.cons_append, Reach, ih]
    constructor
    · rintro ⟨ha, a, hm, y, hp, hs⟩
      exact ⟨y, ⟨ha, a, hm, hp⟩, hs⟩
    · rintro ⟨y, ⟨ha, a, hm, hp⟩, hs⟩
      exact ⟨ha, a, hm, y, hp, hs⟩

/-- A projected endpoint mask with its exact row meaning. -/
structure EndRow (denotes : Vertex n → Prop) where
  mask : VertexSet n
  exact : ∀ z, mask.contains z = true ↔ denotes z

def EndRow.empty {denotes : Vertex n → Prop} (miss : ∀ z, ¬ denotes z) : EndRow denotes :=
  ⟨VertexSet.empty n, fun z => by simp [miss z]⟩

def EndRow.congr {a b : Vertex n → Prop} (row : EndRow a) (h : ∀ z, a z ↔ b z) : EndRow b :=
  ⟨row.mask, fun z => (row.exact z).trans (h z)⟩

structure RowCache (meaning : Vertex n → Vertex n → Prop) where
  stored : Vector (Option (VertexSet n)) n
  exact : ∀ x bits, stored.get x = some bits → ∀ z, bits.contains z = true ↔ meaning x z

def RowCache.empty (meaning : Vertex n → Vertex n → Prop) : RowCache meaning :=
  ⟨Vector.replicate n none, by
    intro x bits h
    change (Vector.replicate n (none : Option (VertexSet n)))[x.val] = some bits at h
    simp at h⟩

def RowCache.read {meaning : Vertex n → Vertex n → Prop} (cache : RowCache meaning) (x : Vertex n) :
    Option (EndRow (meaning x)) :=
  match h : cache.stored.get x with
  | none => none
  | some bits => some ⟨bits, cache.exact x bits h⟩

def RowCache.write {meaning : Vertex n → Vertex n → Prop} (cache : RowCache meaning) (x : Vertex n)
    (row : EndRow (meaning x)) : RowCache meaning :=
  ⟨cache.stored.set x.val (some row.mask) x.isLt, by
    intro y bits hy
    rw [vector_get_set] at hy
    by_cases he : x = y
    · subst y
      obtain rfl : row.mask = bits := Option.some.inj (by simpa using hy)
      exact row.exact
    · rw [ite_eq_right he] at hy
      exact cache.exact y bits hy⟩

theorem RowCache.write_other {meaning : Vertex n → Vertex n → Prop} (cache : RowCache meaning)
    {x y : Vertex n} (row : EndRow (meaning x)) (h : x ≠ y) :
    (cache.write x row).stored.get y = cache.stored.get y := by
  change (cache.stored.set x.val (some row.mask) x.isLt).get y = _
  rw [vector_get_set, ite_eq_right h]

@[simp] theorem RowCache.write_here {meaning : Vertex n → Vertex n → Prop} (cache : RowCache meaning)
    (x : Vertex n) (row : EndRow (meaning x)) :
    (cache.write x row).read x = some row := by
  unfold RowCache.read
  have h : (cache.write x row).stored.get x = some row.mask := by
    change (cache.stored.set x.val (some row.mask) x.isLt).get x = _
    rw [vector_get_set, ite_eq_left rfl]
  split
  · rename_i eq
    rw [h] at eq
    contradiction
  · rename_i bits eq
    rw [h] at eq
    obtain rfl : row.mask = bits := Option.some.inj eq
    cases row
    rfl

/-- Distinct stages have distinct cache rows, indexed by the corresponding
suffix. The final restriction is part of the cache type. -/
inductive PathCache (finish : Vertex n → Bool) : List (Step n) → Type where
  | terminal (rows : RowCache (Reach finish [])) : PathCache finish []
  | stage {step : Step n} {tail : List (Step n)}
      (rows : RowCache (Reach finish (step :: tail))) (later : PathCache finish tail) :
      PathCache finish (step :: tail)

def PathCache.empty (finish : Vertex n → Bool) : (steps : List (Step n)) → PathCache finish steps
  | [] => .terminal (RowCache.empty _)
  | _step :: rest => .stage (RowCache.empty _) (empty finish rest)

def PathCache.top {finish : Vertex n → Bool} {steps : List (Step n)}
    (cache : PathCache finish steps) : RowCache (Reach finish steps) :=
  match cache with
  | .terminal rows => rows
  | .stage rows _ => rows

private def terminalRow (finish : Vertex n → Bool) (x : Vertex n) (accepted : Bool)
    (he : finish x = accepted) : EndRow (Reach finish [] x) :=
  if h : accepted = true then
    ⟨VertexSet.single x, by
      intro z
      rw [VertexSet.single_contains]
      constructor
      · rintro rfl
        exact ⟨rfl, he.trans h⟩
      · exact fun hz => hz.1.symm⟩
  else
    EndRow.empty fun _ hz => h (he.symm.trans (hz.1 ▸ hz.2))

private def appendEndpointRows {meaning : Vertex n → Vertex n → Prop} {choice : Vertex n}
    {choices : List (Vertex n)} (head : EndRow (meaning choice))
    (tail : EndRow fun z => ∃ y ∈ choices, meaning y z) :
    EndRow (fun z => ∃ y ∈ choice :: choices, meaning y z) :=
  ⟨head.mask.union tail.mask, by
    intro z
    rw [VertexSet.union_contains, head.exact, tail.exact]
    constructor
    · rintro (h | ⟨y, hy, hm⟩)
      · exact ⟨choice, List.mem_cons_self .., h⟩
      · exact ⟨y, List.mem_cons_of_mem _ hy, hm⟩
    · rintro ⟨y, hy, hm⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact Or.inl hm
      · exact Or.inr ⟨y, hy, hm⟩⟩

private def fanout {meaning : Vertex n → Vertex n → Prop} {State : Type}
    (visit : State → (y : Vertex n) → Result (EndRow (meaning y) × State))
    (state : State) : (choices : List (Vertex n)) →
      Result (EndRow (fun z => ∃ y ∈ choices, meaning y z) × State)
  | [] => ⟨(EndRow.empty (by simp), state), {}⟩
  | y :: rest =>
    let head := visit state y
    let tail := fanout visit head.value.2 rest
    ⟨(appendEndpointRows head.value.1 tail.value.1, tail.value.2),
      { candidates := 1, mergeCells := n } + head.work + tail.work⟩

/-- Resolve one bound start or separator, preserving completed rows for
later requests. Rejected restrictions also cache an exact empty row. -/
def runFrom (finish : Vertex n → Bool) (steps : List (Step n))
    (cache : PathCache finish steps) (x : Vertex n) :
    Result (EndRow (Reach finish steps x) × PathCache finish steps) :=
  match steps with
  | [] =>
    match cache with
    | .terminal rows =>
      match rows.read x with
      | some hit => ⟨(hit, cache), { cacheReads := 1, cacheHits := 1 }⟩
      | none =>
        let accepted := finish x
        let row := terminalRow finish x accepted rfl
        ⟨(row, .terminal (rows.write x row)),
          { restrictions := 1, cacheReads := 1, cacheWrites := 1,
            rejected := if accepted then 0 else 1 }⟩
  | step :: tail =>
    match cache with
    | .stage rows suffix =>
      match rows.read x with
      | some hit => ⟨(hit, cache), { cacheReads := 1, cacheHits := 1 }⟩
      | none =>
        if allowed : step.allow x = true then
          let next := fanout (runFrom finish tail) suffix (step.edges.row x).vertices
          let row := next.value.1.congr fun z => by
            simp only [Reach, allowed, true_and, Index.has_iff]
          ⟨(row, .stage (rows.write x row) next.value.2),
            { cacheReads := 1, cacheWrites := 1, restrictions := 1, rowReads := 1 } + next.work⟩
        else
          let row := EndRow.empty fun _ h => allowed h.1
          ⟨(row, .stage (rows.write x row) suffix),
            { cacheReads := 1, cacheWrites := 1, restrictions := 1, rejected := 1 }⟩
termination_by structural steps

theorem runFrom_hit (finish : Vertex n → Bool) (steps : List (Step n))
    (cache : PathCache finish steps) (x : Vertex n) (row : EndRow (Reach finish steps x))
    (h : cache.top.read x = some row) :
    runFrom finish steps cache x = ⟨(row, cache), { cacheReads := 1, cacheHits := 1 }⟩ := by
  cases cache with
  | terminal rows =>
    change rows.read x = some row at h
    simp only [runFrom, h]
  | stage rows later =>
    change rows.read x = some row at h
    simp only [runFrom, h]

theorem runFrom_keeps_row (finish : Vertex n → Bool) (steps : List (Step n))
    (cache : PathCache finish steps) (x : Vertex n) :
    (runFrom finish steps cache x).value.2.top.read x =
      some (runFrom finish steps cache x).value.1 := by
  cases cache with
  | terminal rows =>
    rw [runFrom]
    cases h : rows.read x with
    | none => exact RowCache.write_here rows x _
    | some hit => exact h
  | stage rows later =>
    rw [runFrom]
    cases h : rows.read x with
    | some hit => exact h
    | none =>
      dsimp only
      split
      · exact RowCache.write_here rows x _
      · exact RowCache.write_here rows x _

theorem runFrom_reuses (finish : Vertex n → Bool) (steps : List (Step n))
    (cache : PathCache finish steps) (x : Vertex n) :
    (runFrom finish steps (runFrom finish steps cache x).value.2 x).work =
      { cacheReads := 1, cacheHits := 1 } := by
  rw [runFrom_hit finish steps _ _ _ (runFrom_keeps_row finish steps cache x)]

private def enumerateRows {meaning : Vertex n → Vertex n → Prop} {State : Type}
    (visit : State → (x : Vertex n) → Result (EndRow (meaning x) × State))
    (state : State) : List (Vertex n) → Result (List (Edge n) × State)
  | [] => ⟨([], state), {}⟩
  | x :: rest =>
    let current := visit state x
    let tail := enumerateRows visit current.value.2 rest
    let emitted := current.value.1.mask.elements.map (fun z => (x, z))
    ⟨(emitted ++ tail.value.1, tail.value.2), { outputCells := n } + current.work + tail.work⟩

private theorem enumerateRows_correct {meaning : Vertex n → Vertex n → Prop} {State : Type}
    (visit : State → (x : Vertex n) → Result (EndRow (meaning x) × State))
    (state : State) (starts : List (Vertex n)) (x z : Vertex n) :
    (x, z) ∈ (enumerateRows visit state starts).value.1 ↔ x ∈ starts ∧ meaning x z := by
  induction starts generalizing state with
  | nil => simp [enumerateRows]
  | cons u rest ih =>
    simp only [enumerateRows, List.mem_append, List.mem_map, List.mem_cons, Prod.mk.injEq,
      VertexSet.mem_elements, EndRow.exact, ih]
    constructor
    · rintro (⟨v, hv, rfl, rfl⟩ | ⟨hx, hz⟩)
      · exact ⟨Or.inl rfl, hv⟩
      · exact ⟨Or.inr hx, hz⟩
    · rintro ⟨rfl | hx, hz⟩
      · exact Or.inl ⟨z, hz, rfl, rfl⟩
      · exact Or.inr ⟨hx, hz⟩

def project (finish : Vertex n → Bool) (steps : List (Step n)) (cache : PathCache finish steps)
    (starts : List (Vertex n)) : Result (List (Edge n) × PathCache finish steps) :=
  enumerateRows (runFrom finish steps) cache starts

theorem project_correct (finish : Vertex n → Bool) (steps : List (Step n))
    (cache : PathCache finish steps) (starts : List (Vertex n)) (x z : Vertex n) :
    (x, z) ∈ (project finish steps cache starts).value.1 ↔ x ∈ starts ∧ Reach finish steps x z :=
  enumerateRows_correct (runFrom finish steps) cache starts x z

abbrev SplitCache (finish : Vertex n → Bool) (early late : List (Step n)) :=
  PathCache (fun _ => true) early × PathCache finish late

/-- Use the chosen cut as an existential separator. The cached suffix still
depends on its concrete assignment after projecting that variable away. -/
def runSplit (finish : Vertex n → Bool) (early late : List (Step n))
    (cache : SplitCache finish early late) (x : Vertex n) :
    Result (EndRow (Reach finish (early ++ late) x) × SplitCache finish early late) :=
  let earlier := runFrom (fun _ => true) early cache.1 x
  let suffix := fanout (runFrom finish late) cache.2 earlier.value.1.mask.elements
  let row := suffix.value.1.congr fun z => by
    simp only [VertexSet.mem_elements, EndRow.exact, reach_append]
  ⟨(row, earlier.value.2, suffix.value.2), { outputCells := n } + earlier.work + suffix.work⟩

def projectSplit (finish : Vertex n → Bool) (early late : List (Step n))
    (cache : SplitCache finish early late) (starts : List (Vertex n)) :
    Result (List (Edge n) × SplitCache finish early late) :=
  enumerateRows (runSplit finish early late) cache starts

theorem projectSplit_correct (finish : Vertex n → Bool) (early late : List (Step n))
    (cache : SplitCache finish early late) (starts : List (Vertex n)) (x z : Vertex n) :
    (x, z) ∈ (projectSplit finish early late cache starts).value.1 ↔
      x ∈ starts ∧ Reach finish (early ++ late) x z :=
  enumerateRows_correct (runSplit finish early late) cache starts x z

end Paths

section SourceBridge

variable {n : Nat}

/-- Decode only the certified finite carrier into source ground pairs. -/
def decode (terms : Vertex n ↪ GTerm) (relation : Vertex n → Vertex n → Prop) : PRel :=
  {p | ∃ x z, p = (terms x, terms z) ∧ relation x z}

theorem decode_comp (terms : Vertex n ↪ GTerm) (a b : Vertex n → Vertex n → Prop) :
    (decode terms a).comp (decode terms b) =
      decode terms (fun x z => ∃ y, a x y ∧ b y z) := by
  ext ⟨x, z⟩
  constructor
  · rintro ⟨middle, ⟨a₀, a₁, ha, hap⟩, ⟨b₀, b₁, hb, hbp⟩⟩
    have ha' := Prod.mk.inj ha
    have hb' := Prod.mk.inj hb
    have he : a₁ = b₀ := terms.injective (ha'.2.symm.trans hb'.1)
    subst b₀
    exact ⟨a₀, b₁, Prod.ext ha'.1 hb'.2, a₁, hap, hbp⟩
  · rintro ⟨a₀, b₁, he, a₁, ha, hb⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨terms a₁, ⟨a₀, a₁, rfl, ha⟩, ⟨a₁, b₁, rfl, hb⟩⟩

theorem decode_inter (terms : Vertex n ↪ GTerm) (a b : Vertex n → Vertex n → Prop) :
    decode terms a ∩ decode terms b = decode terms (fun x z => a x z ∧ b x z) := by
  ext p
  constructor
  · rintro ⟨⟨x, z, hx, ha⟩, ⟨u, v, hu, hb⟩⟩
    have he := Prod.mk.inj (hx.symm.trans hu)
    have h₁ := terms.injective he.1
    have h₂ := terms.injective he.2
    subst u v
    exact ⟨x, z, hx, ha, hb⟩
  · rintro ⟨x, z, he, ha, hb⟩
    exact ⟨⟨x, z, he, ha⟩, ⟨x, z, he, hb⟩⟩

theorem compile_decode (P : Program) (terms : Vertex n ↪ GTerm) (edges : List (Edge n)) :
    decode terms (fun x z => (Index.compile n edges).value.has x z = true) =
      P.pairs (Closure.groundRelation (edges.map fun (x, z) => (terms x, terms z))) := by
  rw [Closure.pairs_groundRelation]
  ext p
  simp only [decode, Set.mem_ofPred_eq, Index.compile_has, Finset.mem_coe, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨x, z, he, hm⟩
    exact ⟨(x, z), hm, he.symm⟩
  · rintro ⟨⟨x, z⟩, hm, rfl⟩
    exact ⟨x, z, rfl, hm⟩

private def locateAmong (terms : Vertex n ↪ GTerm) (term : GTerm) :
    List (Vertex n) → Result (Option (Vertex n))
  | [] => ⟨none, {}⟩
  | vertex :: rest =>
    if terms vertex = term then ⟨some vertex, { decodeTests := 1 }⟩
    else
      let next := locateAmong terms term rest
      ⟨next.value, { decodeTests := 1 } + next.work⟩

private theorem locateAmong_exact (terms : Vertex n ↪ GTerm) (term : GTerm)
    (candidates : List (Vertex n)) (x : Vertex n) :
    (locateAmong terms term candidates).value = some x ↔ x ∈ candidates ∧ terms x = term := by
  induction candidates with
  | nil => simp [locateAmong]
  | cons y rest ih =>
    unfold locateAmong
    by_cases h : terms y = term
    · rw [ite_eq_left h]
      constructor
      · intro he
        have heq : y = x := Option.some.inj he
        subst x
        exact ⟨List.mem_cons_self .., h⟩
      · intro hx
        exact congrArg some (terms.injective (h.trans hx.2.symm))
    · rw [ite_eq_right h]
      change (locateAmong terms term rest).value = some x ↔ _
      rw [ih]
      constructor
      · rintro ⟨hr, ht⟩
        exact ⟨List.mem_cons_of_mem _ hr, ht⟩
      · rintro ⟨hr, ht⟩
        rcases List.mem_cons.1 hr with rfl | hr
        · exact (h ht).elim
        · exact ⟨hr, ht⟩

/-- A finite-carrier lookup charges every ground equality test up to the
first match, including unsuccessful tests. -/
def locate (terms : Vertex n ↪ GTerm) (term : GTerm) : Result (Option (Vertex n)) :=
  locateAmong terms term (List.finRange n)

@[simp] theorem locate_exact (terms : Vertex n ↪ GTerm) (term : GTerm) (x : Vertex n) :
    (locate terms term).value = some x ↔ terms x = term := by
  simp only [locate, locateAmong_exact, List.mem_finRange, true_and]

private theorem locateAmong_miss_work (terms : Vertex n ↪ GTerm) (term : GTerm)
    (candidates : List (Vertex n)) (h : (locateAmong terms term candidates).value = none) :
    (locateAmong terms term candidates).work.decodeTests = candidates.length := by
  induction candidates with
  | nil => rfl
  | cons x rest ih =>
    unfold locateAmong at h ⊢
    by_cases he : terms x = term
    · simp [he] at h
    · have ht : (locateAmong terms term rest).value = none := by simpa [he] using h
      rw [ite_eq_right he]
      change 1 + (locateAmong terms term rest).work.decodeTests = rest.length + 1
      rw [ih ht, Nat.add_comm]

theorem locate_miss_work (terms : Vertex n ↪ GTerm) (term : GTerm)
    (h : (locate terms term).value = none) : (locate terms term).work.decodeTests = n := by
  have hr := locateAmong_miss_work terms term (List.finRange n) h
  simpa only [locate, List.length_finRange] using hr

def encodeEdges (terms : Vertex n ↪ GTerm) (edges : List (Edge n)) : List (GTerm × GTerm) :=
  edges.map fun (x, z) => (terms x, terms z)

/-- Check every endpoint rather than silently omitting a pair outside the
carrier. Failure still returns all decoding work performed before rejection. -/
def decodeEdges (terms : Vertex n ↪ GTerm) : List (GTerm × GTerm) → Result (Option (List (Edge n)))
  | [] => ⟨some [], {}⟩
  | (first, last) :: rest =>
    let a := locate terms first
    match a.value with
    | none => ⟨none, a.work⟩
    | some x =>
      let b := locate terms last
      match b.value with
      | none => ⟨none, a.work + b.work⟩
      | some z =>
        let next := decodeEdges terms rest
        ⟨next.value.map ((x, z) :: ·), a.work + b.work + next.work⟩

private theorem decodeEdges_encoded (terms : Vertex n ↪ GTerm) (edges : List (Edge n)) :
    (decodeEdges terms (encodeEdges terms edges)).value = some edges := by
  induction edges with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨x, z⟩ := head
    rw [encodeEdges, List.map_cons, decodeEdges]
    have hx := (locate_exact terms (terms x) x).2 rfl
    have hz := (locate_exact terms (terms z) z).2 rfl
    simp only [hx, hz]
    exact congrArg (Option.map ((x, z) :: ·)) ih

private theorem decodeEdges_encoding (terms : Vertex n ↪ GTerm) (rows : List (GTerm × GTerm))
    (edges : List (Edge n)) (h : (decodeEdges terms rows).value = some edges) :
    encodeEdges terms edges = rows := by
  induction rows generalizing edges with
  | nil =>
    obtain rfl : ([] : List (Edge n)) = edges := Option.some.inj h
    rfl
  | cons head rest ih =>
    obtain ⟨first, last⟩ := head
    rw [decodeEdges] at h
    cases ha : (locate terms first).value with
    | none => simp [ha] at h
    | some x =>
      cases hb : (locate terms last).value with
      | none => simp [ha, hb] at h
      | some z =>
        simp only [ha, hb] at h
        obtain ⟨tail, htail, rfl⟩ := Option.map_eq_some_iff.1 h
        have hx := (locate_exact terms first x).1 ha
        have hz := (locate_exact terms last z).1 hb
        change (terms x, terms z) :: encodeEdges terms tail = _
        rw [hx, hz, ih tail htail]

theorem decodeEdges_roundtrip (terms : Vertex n ↪ GTerm) (rows : List (GTerm × GTerm))
    (edges : List (Edge n)) :
    (decodeEdges terms rows).value = some edges ↔ encodeEdges terms edges = rows := by
  exact ⟨decodeEdges_encoding terms rows edges, fun h => by rw [← h]; exact decodeEdges_encoded terms edges⟩

/-- Compile ground rows only when the checked decoder covers all input
terms. A missing carrier value yields a failure rather than a partial index. -/
def compileGround (terms : Vertex n ↪ GTerm) (rows : List (GTerm × GTerm)) :
    Result (Option (Index n)) :=
  let checked := decodeEdges terms rows
  match checked.value with
  | none => ⟨none, checked.work⟩
  | some edges =>
    let compiled := Index.compile n edges
    ⟨some compiled.value, checked.work + compiled.work⟩

theorem compileGround_source (P : Program) (terms : Vertex n ↪ GTerm) (rows : List (GTerm × GTerm))
    (index : Index n) (h : (compileGround terms rows).value = some index) :
    decode terms (fun x z => index.has x z = true) = P.pairs (Closure.groundRelation rows) := by
  unfold compileGround at h
  cases checked : (decodeEdges terms rows).value with
  | none => simp [checked] at h
  | some edges =>
    simp only [checked] at h
    obtain rfl : (Index.compile n edges).value = index := Option.some.inj h
    have henc := (decodeEdges_roundtrip terms rows edges).1 checked
    rw [compile_decode]
    change P.pairs (Closure.groundRelation (encodeEdges terms edges)) = _
    rw [henc]

def trianglePairs (d : TriangleDemand n) (ab bc ac : Index n) (terms : Vertex n ↪ GTerm) : PRel :=
  (decode terms (fun x y => d.left x = true ∧ d.separator y = true ∧ ab.has x y = true)).comp
    (decode terms (fun y z => d.right z = true ∧ bc.has y z = true)) ∩
      decode terms (fun x z => ac.has x z = true)

theorem trianglePairs_exact (d : TriangleDemand n) (ab bc ac : Index n) (terms : Vertex n ↪ GTerm) :
    trianglePairs d ab bc ac terms = decode terms (fun x z => ∃ y, Triangle d ab bc ac (x, y, z)) := by
  unfold trianglePairs
  rw [decode_comp, decode_inter]
  ext p
  constructor
  · rintro ⟨x, z, hp, ⟨y, ⟨hx, hy, hab⟩, hz, hbc⟩, hac⟩
    exact ⟨x, z, hp, y, hx, hy, hz, hab, hbc, hac⟩
  · rintro ⟨x, z, hp, y, hx, hy, hz, hab, hbc, hac⟩
    exact ⟨x, z, hp, ⟨y, ⟨hx, hy, hab⟩, hz, hbc⟩, hac⟩

theorem triangleExists_source (d : TriangleDemand n) (ab bc ac : Index n) (terms : Vertex n ↪ GTerm) :
    (triangleExists d ab bc ac).value = true ↔ (trianglePairs d ab bc ac terms).Nonempty := by
  rw [triangleExists_correct, trianglePairs_exact]
  constructor
  · rintro ⟨⟨x, y, z⟩, h⟩
    exact ⟨_, x, z, rfl, y, h⟩
  · rintro ⟨_, x, z, _, y, h⟩
    exact ⟨(x, y, z), h⟩

def decodedPath (terms : Vertex n ↪ GTerm) (finish : Vertex n → Bool) : List (Step n) → PRel
  | [] => decode terms (fun x z => x = z ∧ finish z = true)
  | step :: rest =>
    (decode terms (fun x y => step.allow x = true ∧ step.edges.has x y = true)).comp
      (decodedPath terms finish rest)

theorem decodedPath_exact (terms : Vertex n ↪ GTerm) (finish : Vertex n → Bool) (steps : List (Step n)) :
    decodedPath terms finish steps = decode terms (Reach finish steps) := by
  induction steps with
  | nil => rfl
  | cons step rest ih =>
    rw [decodedPath, ih, decode_comp]
    ext p
    constructor
    · rintro ⟨x, z, hp, y, ⟨allow, hedge⟩, htail⟩
      exact ⟨x, z, hp, allow, y, hedge, htail⟩
    · rintro ⟨x, z, hp, allow, y, hedge, htail⟩
      exact ⟨x, z, hp, y, ⟨allow, hedge⟩, htail⟩

theorem projectSplit_source (terms : Vertex n ↪ GTerm) (finish : Vertex n → Bool)
    (early late : List (Step n)) (cache : SplitCache finish early late) :
    decode terms (fun x z => (x, z) ∈ (projectSplit finish early late cache (List.finRange n)).value.1) =
      decodedPath terms finish (early ++ late) := by
  rw [decodedPath_exact]
  ext p
  simp only [decode, Set.mem_ofPred_eq, projectSplit_correct, List.mem_finRange, true_and]

end SourceBridge

section Acceptance

private def origin (k : Nat) : Vertex (k + 2) := ⟨0, by omega⟩
private def blocked (k : Nat) : Vertex (k + 2) := ⟨1, by omega⟩
private def last (k : Nat) : Vertex (k + 2) := ⟨k + 1, by omega⟩
private def firstK (k : Nat) (v : Vertex k) : Vertex (k + 2) := ⟨v.val, by omega⟩

private def spread (k : Nat) : List (Edge (k + 2)) :=
  (List.finRange k).map (fun y => (origin k, firstK k y))

private def spreadsIndex (k : Nat) : Index (k + 2) := (Index.compile _ (spread k)).value
private def closingLast (k : Nat) : Index (k + 2) := (Index.compile _ [(origin k, last k)]).value
private def firstChoice (k : Nat) : Index (k + 2) := (Index.compile _ [(origin k, origin k)]).value

/-- A growing binary intermediate of size `k` is rejected via a single
closing-row candidate at the bound separator. -/
theorem triangle_sparse_closing (k : Nat) :
    (closeTriangle (TriangleDemand.all _) (spreadsIndex k) (closingLast k)
      (origin k) (origin k)).work.candidates ≤ 1 := by
  rw [closeTriangle_candidates]
  have hr : ((closingLast k).row (origin k)).degree = 1 := by
    have hnew : ¬ (Index.empty (k + 2)).has (origin k) (last k) = true := by
      simp [Index.has, Index.empty, Vector.get]
    change (((Index.empty (k + 2)).insert (origin k) (last k)).row (origin k)).degree = 1
    unfold Index.insert
    rw [dite_eq_right hnew]
    unfold Index.row
    dsimp only
    rw [vector_get_set, ite_eq_left rfl]
    simp [Adjacency.insert, Index.empty, Vector.get, Adjacency.empty]
  rw [hr]
  exact Nat.min_le_right ..

theorem triangle_sparse_closing_empty (k : Nat) :
    (triangleExists (TriangleDemand.all _) (firstChoice k) (spreadsIndex k) (closingLast k)).value = false := by
  apply Bool.eq_false_of_not_eq_true
  intro ht
  obtain ⟨⟨x, y, z⟩, ht⟩ := (triangleExists_correct _ _ _ _).1 ht
  obtain ⟨_, _, _, hab, hbc, hac⟩ := ht
  have hright : z = last k := by
    have h := (Index.compile_has [(origin k, last k)] x z).1 hac
    exact (Prod.mk.inj (List.mem_singleton.1 h)).2
  rw [hright] at hbc
  have bad : (y, last k) ∈ spread k := (Index.compile_has _ _ _).1 hbc
  obtain ⟨smaller, _, he⟩ := List.mem_map.1 bad
  have hval := congrArg Fin.val (Prod.mk.inj he).2
  have hl := smaller.isLt
  change smaller.val = k + 1 at hval
  omega

private def denseStarts (k : Nat) : Index (k + 2) :=
  (Index.compile _ ((List.finRange (k + 2)).flatMap fun x =>
    (List.finRange (k + 2)).map (fun y => (x, y)))).value

private def identityIndex (m : Nat) : Index m :=
  (Index.compile m ((List.finRange m).map fun x => (x, x))).value

private def idStep (m : Nat) : Step m := ⟨identityIndex m, fun _ => true⟩
private def startStep (k : Nat) : Step (k + 2) := ⟨denseStarts k, fun _ => true⟩
private def finishExcept (k : Nat) (x : Vertex (k + 2)) : Bool := decide (x ≠ blocked k)

private theorem identity_has {m : Nat} (x y : Vertex m) :
    (identityIndex m).has x y = true ↔ x = y := by
  simp only [identityIndex, Index.compile_has, List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq]
  exact ⟨fun ⟨u, hu, hv⟩ => hu.symm.trans hv, fun h => ⟨x, rfl, h⟩⟩

private theorem denseStarts_has {k : Nat} (x y : Vertex (k + 2)) :
    (denseStarts k).has x y = true := by
  apply (Index.compile_has _ _ _).2
  exact List.mem_flatMap.2 ⟨x, List.mem_finRange x, List.mem_map_of_mem (List.mem_finRange y)⟩

private theorem reach_id_steps {m : Nat} (finish : Vertex m → Bool) (d : Nat)
    (x z : Vertex m) :
    Reach finish (List.replicate d (idStep m)) x z ↔ x = z ∧ finish z = true := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    rw [List.replicate_succ, Reach]
    change ((true = true) ∧ ∃ y, (identityIndex m).has x y = true ∧
      Reach finish (List.replicate d (idStep m)) y z) ↔ _
    simp only [identity_has, eq_self, true_and, ih]
    constructor
    · rintro ⟨y, hxy, hyz, hfinish⟩
      exact ⟨hxy.trans hyz, hfinish⟩
    · rintro ⟨hx, h⟩
      exact ⟨x, rfl, hx, h⟩

/-- The single cut admits all separator assignments. The cached suffix
retains the right restriction for every horizon without merging those
assignments. -/
theorem indexed_path_projection (k horizon : Nat) (x z : Vertex (k + 2)) :
    let bound := finishExcept k
    let early := [startStep k]
    let late := List.replicate horizon (idStep (k + 2))
    let cache := (PathCache.empty (fun _ => true) early, PathCache.empty bound late)
    (x, z) ∈ (projectSplit bound early late cache [x]).value.1 ↔ z ≠ blocked k := by
  dsimp only
  rw [projectSplit_correct]
  simp only [List.mem_singleton, List.cons_append, List.nil_append, Reach, startStep,
    denseStarts_has, true_and, reach_id_steps, finishExcept, decide_eq_true_eq]
  constructor
  · rintro ⟨y, rfl, h⟩
    exact h
  · intro h
    exact ⟨z, rfl, h⟩

private def sampleEarly := [startStep 1]
private def sampleLate := List.replicate 2 (idStep 3)
private def sampleFinish := finishExcept 1
private def sampleCache : SplitCache sampleFinish sampleEarly sampleLate :=
  (PathCache.empty (fun _ => true) sampleEarly, PathCache.empty sampleFinish sampleLate)
private def sampleFirst := projectSplit sampleFinish sampleEarly sampleLate sampleCache [origin 1]
private def sampleLater := projectSplit sampleFinish sampleEarly sampleLate sampleFirst.value.2 [blocked 1]

-- Different separators return different rows, even when one is cached empty.
example : sampleFirst.value.1 = [(origin 1, origin 1), (origin 1, last 1)] := by decide
example : sampleLater.value.1 = [(blocked 1, origin 1), (blocked 1, last 1)] := by decide
example : sampleLater.work.cacheHits = 6 := by decide
example : sampleLater.work.rowReads = 1 := by decide

-- The negative case still charges its rejected closing membership test.
example : (triangleExists (TriangleDemand.all _) (firstChoice 8) (spreadsIndex 8) (closingLast 8)).work.membershipTests =
    1 := by decide
example : (triangleExists (TriangleDemand.all _) (firstChoice 8) (spreadsIndex 8) (closingLast 8)).work.rejected =
    1 := by decide
example : (triangleExists (TriangleDemand.all _) (firstChoice 8) (spreadsIndex 8) (firstChoice 8)).value =
    true := by decide

private def triangleNoSeparator : TriangleDemand 10 :=
  { TriangleDemand.all 10 with separator := fun y => decide (y ≠ origin 8) }
private def triangleNoRight : TriangleDemand 10 :=
  { TriangleDemand.all 10 with right := fun z => decide (z ≠ origin 8) }

-- Restricting the bound separator or the closing variable rejects the
-- candidate before touching the closing membership cell.
example : (triangleExists triangleNoSeparator (firstChoice 8) (spreadsIndex 8) (firstChoice 8)).value =
    false := by decide
example : (triangleExists triangleNoSeparator (firstChoice 8) (spreadsIndex 8) (firstChoice 8)).work.membershipTests =
    0 := by decide
example : (triangleExists triangleNoRight (firstChoice 8) (spreadsIndex 8) (firstChoice 8)).work.restrictions =
    12 := by decide
example : (triangleExists triangleNoRight (firstChoice 8) (spreadsIndex 8) (firstChoice 8)).work.membershipTests =
    0 := by decide

private def twoSymbols : Vertex 2 ↪ GTerm where
  toFun i := if i.val = 0 then .sym "zero" else .sym "one"
  inj' := by
    intro i j h
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    by_cases hz : i.val = 0 <;> by_cases hw : j.val = 0 <;> simp [hz, hw] at h <;> omega

-- An out-of-carrier endpoint is rejected after scanning the whole carrier.
-- Earlier successful comparisons are still charged.
example : (compileGround twoSymbols [(.sym "zero", .sym "outside")]).value.isNone = true := by decide
example : (compileGround twoSymbols [(.sym "zero", .sym "outside")]).work.decodeTests = 3 := by decide
example : (compileGround twoSymbols [(.sym "zero", .sym "outside")]).work.membershipTests = 0 := by decide
example : (compileGround twoSymbols [(.sym "zero", .sym "one")]).work.decodeTests = 3 := by decide
example : (compileGround twoSymbols [(.sym "zero", .sym "one")]).work.membershipTests = 1 := by decide

end Acceptance

end RwLog.Optimized.IndexedJoins
