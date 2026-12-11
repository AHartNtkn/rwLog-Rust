import RwLog.Optimized.Compiler

/-!
# Canonical converse-related demands

Choose between the two normalized directions with collision-free keys.
The selected graph is shared by both demands. Each consumer retains its
own orientation when observing the canonical relation.
-/

namespace RwLog.Optimized.CanonicalDemand

private def compareList {α : Type} (cmp : α → α → Ordering) : List α → List α → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: left, b :: right =>
    match cmp a b with
    | .eq => compareList cmp left right
    | order => order

private theorem compareList_swap {α : Type} (cmp : α → α → Ordering)
    (hcmp : ∀ a b, (cmp a b).swap = cmp b a) (a b : List α) :
    (compareList cmp a b).swap = compareList cmp b a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons a as ih =>
    cases b with
    | nil => rfl
    | cons b bs =>
      rw [compareList, compareList, ← hcmp a b]
      cases cmp a b with
      | eq => exact ih bs
      | lt | gt => rfl

private theorem compareList_eq {α : Type} (cmp : α → α → Ordering)
    (hcmp : ∀ a b, cmp a b = .eq ↔ a = b) (a b : List α) :
    compareList cmp a b = .eq ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [compareList]
  | cons a as ih =>
    cases b with
    | nil => simp [compareList]
    | cons b bs =>
      have he := hcmp a b
      rw [compareList]
      cases h : cmp a b with
      | eq =>
        have heq := he.mp h
        simp [heq, ih]
      | lt | gt =>
        have hn : a ≠ b := fun heq => by
          have hz := he.mpr heq
          rw [h] at hz
          cases hz
        simp [hn]

private def keyPart (part : Nat × Nat × String) : List Nat :=
  part.1 :: part.2.1 :: part.2.2.toList.map Char.toNat

private theorem keyPart_injective : Function.Injective keyPart := by
  rintro ⟨a, b, s⟩ ⟨a', b', s'⟩ h
  simp only [keyPart, List.cons.injEq] at h
  obtain ⟨rfl, rfl, hchars⟩ := h
  have hchar : Function.Injective Char.toNat := fun _ _ h => Char.ext (UInt32.toNat_inj.mp h)
  have he : s = s' := String.toList_injective ((List.map_injective_iff.mpr hchar) hchars)
  subst s'
  rfl

private def exactKey (q : Rel) : List (List Nat) := (structuralKey q).map keyPart

private def compareExpr (a b : Rel) : Ordering :=
  compareList (compareList (compare : Nat → Nat → Ordering)) (exactKey a) (exactKey b)

private theorem compareExpr_swap (a b : Rel) : (compareExpr a b).swap = compareExpr b a :=
  compareList_swap _ (compareList_swap _ Nat.compare_swap) _ _

private theorem compareExpr_eq (a b : Rel) : compareExpr a b = .eq ↔ a = b := by
  unfold compareExpr
  rw [compareList_eq _ (compareList_eq _ (fun _ _ => Nat.compare_eq_eq))]
  constructor
  · intro h
    exact structuralKey_injective ((List.map_injective_iff.mpr keyPart_injective) h)
  · rintro rfl
    rfl

structure Facing where
  goal : Rel
  flipped : Bool
  selfConverse : Bool
  deriving DecidableEq, Repr

def choose (q : Rel) : Facing :=
  let forward := normalize q
  let backward := normalize (.conv q)
  match compareExpr forward backward with
  | .lt => ⟨forward, false, false⟩
  | .eq => ⟨forward, false, true⟩
  | .gt => ⟨backward, true, false⟩

theorem choose_same_key (q : Rel) : (choose (.conv q)).goal = (choose q).goal := by
  simp only [choose, normalize_double_converse, ← compareExpr_swap (normalize q) (normalize (.conv q))]
  cases h : compareExpr (normalize q) (normalize (.conv q)) <;> simp [Ordering.swap]
  exact (compareExpr_eq _ _).mp h |>.symm

theorem choose_swap_view (q : Rel) : (choose (.conv q)).flipped =
    (!(choose q).selfConverse && !(choose q).flipped) := by
  simp only [choose, normalize_double_converse, ← compareExpr_swap (normalize q) (normalize (.conv q))]
  cases h : compareExpr (normalize q) (normalize (.conv q)) <;> simp [Ordering.swap]

theorem choose_same_selfConverse (q : Rel) :
    (choose (.conv q)).selfConverse = (choose q).selfConverse := by
  simp only [choose, normalize_double_converse, ← compareExpr_swap (normalize q) (normalize (.conv q))]
  cases compareExpr (normalize q) (normalize (.conv q)) <;> rfl

def observe (facing : Facing) (relation : PRel) : PRel :=
  if facing.flipped then relation.inv else relation

private theorem normalized_pairs (P : Program) (q : Rel) : P.pairs (normalize q) = P.pairs q :=
  normalize_denoteAt P.sorts.interp (P.meaningAt P.sorts.interp) q

theorem normalize_converse_pairs (P : Program) (q : Rel) :
    P.pairs (normalize (.conv q)) = (P.pairs q).inv :=
  normalized_pairs P (.conv q)

theorem choose_exact (P : Program) (q : Rel) :
    observe (choose q) (P.pairs (choose q).goal) = P.pairs q := by
  cases h : compareExpr (normalize q) (normalize (.conv q)) with
  | lt | eq => simpa [choose, h, observe] using normalized_pairs P q
  | gt =>
    simp only [choose, h, observe, ite_true, normalize_converse_pairs]
    rfl

theorem choose_self_converse (P : Program) (q : Rel) (h : (choose q).selfConverse = true) :
    (P.pairs (choose q).goal).inv = P.pairs (choose q).goal := by
  cases hc : compareExpr (normalize q) (normalize (.conv q)) with
  | lt | gt => simp [choose, hc] at h
  | eq =>
    have he := (compareExpr_eq _ _).mp hc
    simp only [choose, hc]
    calc
      (P.pairs (normalize q)).inv = P.pairs (normalize (.conv q)) := by
        rw [normalized_pairs, normalize_converse_pairs]
      _ = P.pairs (normalize q) := congrArg (P.pairs) he.symm

def compileFacing (P : Program) (q : Rel) : Facing × CompiledQuery :=
  let facing := choose q
  (facing, compile P facing.goal)

theorem compileFacing_exact (P : Program) (q : Rel) :
    observe (compileFacing P q).1 (compileFacing P q).2.pairs = P.pairs q := by
  simp only [compileFacing, compile_pairs, choose_exact]

theorem compileFacing_same_graph (P : Program) (q : Rel) :
    (compileFacing P (.conv q)).2 = (compileFacing P q).2 := by
  simp only [compileFacing, choose_same_key]

private def forward : Rel := RelOf.rw (.sym "a") (.sym "b")

#guard (choose forward).goal == (choose (.conv forward)).goal
#guard (choose forward).flipped != (choose (.conv forward)).flipped
#guard (choose (.span Span.idSpan)).selfConverse

end RwLog.Optimized.CanonicalDemand
