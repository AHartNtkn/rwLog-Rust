import RwLog.Optimized.GroundCanonicalMaps

/-! # Shared-key joins of canonical ground source maps -/

namespace RwLog.Optimized.CanonicalMapJoin

open GroundCanonicalMaps (Map compareGround compareGround_eq mapCodec)
open CanonicalMaps (Codec binary)

abbrev Row := GTerm × GTerm
abbrev JoinedRow := GTerm × GTerm × GTerm
abbrev GroundMap := Map GTerm GTerm

/-- A matching key contributes one row and both original payloads. -/
def joinRows (left right : List Row) : List JoinedRow :=
  match left, right with
  | a :: left, b :: right =>
    match compareGround a.1 b.1 with
    | .lt => joinRows left (b :: right)
    | .eq => (a.1, a.2, b.2) :: joinRows left right
    | .gt => joinRows (a :: left) right
  | _, _ => []
termination_by left.length + right.length

@[simp] theorem joinRows_nil_left (right : List Row) : joinRows [] right = [] := by
  cases right <;> simp [joinRows]

@[simp] theorem joinRows_nil_right (left : List Row) : joinRows left [] = [] := by
  cases left <;> simp [joinRows]

theorem joinRows_cons (a b : Row) (left right : List Row) :
    joinRows (a :: left) (b :: right) =
      match compareGround a.1 b.1 with
      | .lt => joinRows left (b :: right)
      | .eq => (a.1, a.2, b.2) :: joinRows left right
      | .gt => joinRows (a :: left) right := by
  rw [joinRows]

structure RowsProject (left right : List Row) (joined : List JoinedRow) : Prop where
  leftRows : List.Sublist (joined.map fun row => (row.1, row.2.1)) left
  rightRows : List.Sublist (joined.map fun row => (row.1, row.2.2)) right
  keys : joined.map Prod.fst = (Map.intersectionRows left right).map Prod.fst

theorem joinRows_project (left right : List Row) : RowsProject left right (joinRows left right) := by
  cases left with
  | nil =>
    rw [joinRows_nil_left]
    exact ⟨.slnil, List.nil_sublist _, by simp⟩
  | cons a left =>
    cases right with
    | nil =>
      rw [joinRows_nil_right]
      exact ⟨List.nil_sublist _, .slnil, by simp⟩
    | cons b right =>
      have hintersection := Map.intersectionRows_cons a b left right
      change Map.intersectionRows (a :: left) (b :: right) =
        (match compareGround a.1 b.1 with
        | .lt => Map.intersectionRows left (b :: right)
        | .eq => b :: Map.intersectionRows left right
        | .gt => Map.intersectionRows (a :: left) right) at hintersection
      rw [joinRows_cons]
      cases h : compareGround a.1 b.1 with
      | lt =>
        have ih := joinRows_project left (b :: right)
        refine ⟨ih.leftRows.cons a, ih.rightRows, ?_⟩
        rw [hintersection, h, ih.keys]
      | gt =>
        have ih := joinRows_project (a :: left) right
        refine ⟨ih.leftRows, ih.rightRows.cons b, ?_⟩
        rw [hintersection, h, ih.keys]
      | eq =>
        have ih := joinRows_project left right
        have hkey := (compareGround_eq a.1 b.1).mp h
        constructor
        · simpa only [List.map_cons] using ih.leftRows.cons_cons a
        · simpa only [List.map_cons, hkey] using ih.rightRows.cons_cons b
        · rw [hintersection, h]
          simp only [List.map_cons, hkey, ih.keys]
termination_by left.length + right.length

theorem joinRows_length (left right : List Row) :
    (joinRows left right).length ≤ min left.length right.length := by
  have h := joinRows_project left right
  exact le_min (by simpa only [List.length_map] using h.leftRows.length_le)
    (by simpa only [List.length_map] using h.rightRows.length_le)

def renderedRows (rows : List JoinedRow) : List Row :=
  rows.map fun row => (row.1, binary "pair" row.2.1 row.2.2)

/-- Join the common keys and retain the left and right payloads in order. -/
def join (left right : GroundMap) : GroundMap := by
  refine ⟨renderedRows (joinRows left.rows right.rows), ?_⟩
  have hkeys := (joinRows_project left.rows right.rows).keys
  have hsorted : (((left.intersection right).rows).map Prod.fst).Pairwise
      (fun a b => compareGround a b = .lt) :=
    (left.intersection right).sorted.map _ fun _ _ h => h
  rw [Map.rows_intersection, ← hkeys] at hsorted
  exact (List.pairwise_map.mp hsorted).map _ fun _ _ h => h

theorem lookup_join (left right : GroundMap) (key : GTerm) :
    (join left right).lookup key = (do
      let l ← left.lookup key
      let r ← right.lookup key
      some (binary "pair" l r)) := by
  let joined := joinRows left.rows right.rows
  have hproject := joinRows_project left.rows right.rows
  cases hjoin : (join left right).lookup key with
  | some value =>
    have hm : (key, value) ∈ renderedRows joined := (Map.lookup_iff_mem _ _ _).mp hjoin
    obtain ⟨⟨k, a, b⟩, hrow, he⟩ := List.mem_map.mp hm
    have hk : k = key := congrArg Prod.fst he
    have hv : binary "pair" a b = value := congrArg Prod.snd he
    subst k value
    have hl : (key, a) ∈ left.rows := hproject.leftRows.subset (List.mem_map.mpr ⟨_, hrow, rfl⟩)
    have hr : (key, b) ∈ right.rows := hproject.rightRows.subset (List.mem_map.mpr ⟨_, hrow, rfl⟩)
    rw [(Map.lookup_iff_mem _ _ _).mpr hl, (Map.lookup_iff_mem _ _ _).mpr hr]
    rfl
  | none =>
    cases hl : left.lookup key with
    | none => rfl
    | some a =>
      cases hr : right.lookup key with
      | none => rfl
      | some b =>
        have hboth : (left.intersection right).lookup key = some b := by
          rw [Map.lookup_intersection, hl, hr]
          rfl
        have hmem := (Map.lookup_iff_mem _ _ _).mp hboth
        have hk : key ∈ ((left.intersection right).rows.map Prod.fst) :=
          List.mem_map.mpr ⟨(key, b), hmem, rfl⟩
        rw [Map.rows_intersection, ← hproject.keys] at hk
        obtain ⟨⟨k, c, d⟩, hrow, he⟩ := List.mem_map.mp hk
        change k = key at he
        subst k
        have hm : (key, binary "pair" c d) ∈ (join left right).rows :=
          List.mem_map.mpr ⟨_, hrow, rfl⟩
        have hc := (Map.lookup_iff_mem _ _ _).mpr hm
        rw [hjoin] at hc
        cases hc

def source (left right : GTerm) : Option GTerm :=
  Codec.onPair mapCodec (fun lhs rhs => mapCodec.encode (join lhs rhs)) left right

theorem source_exact {left right out : GTerm} :
    source left right = some out ↔
      ∃ lhs rhs, mapCodec.encode lhs = left ∧ mapCodec.encode rhs = right ∧
        mapCodec.encode (join lhs rhs) = out :=
  Codec.onPair_exact mapCodec _

end RwLog.Optimized.CanonicalMapJoin
