import RwLogVerified.Eval
import RwLog.Optimized.GradeBuckets

/-!
# Joining exact-weight Rust buckets

The machine visits the positive splits in descending order. Prepending each
completed row yields the ascending split order of the source bucket model.
-/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_core alloc.vec RwLog

namespace RwLogVerified.GradeBuckets

variable {nm : Option Nat → Sym}

private abbrev splits := RwLog.Optimized.GradeBuckets.splits

private theorem splits_succ (n : Nat) (hpos : 0 < n) : splits (n + 1) = splits n ++ [n] := by
  change (List.range (n + 1)).filter (fun k => decide (0 < k)) =
    (List.range n).filter (fun k => decide (0 < k)) ++ [n]
  rw [List.range_succ, List.filter_append]
  simp [hpos]

private theorem splits_small (n : Nat) (hsmall : n ≤ 1) : splits n = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro k hk
  obtain ⟨_, _⟩ := RwLog.Optimized.GradeBuckets.mem_splits.mp hk
  omega

private def joinRow (op : eval.Operation) (read : Nat → Nat → List Span)
    (weight left right split : Nat) : List Span :=
  (read split left).flatMap fun x => (read (weight - split) right).filterMap (combine op x)

private def joinPrefix (op : eval.Operation) (read : Nat → Nat → List Span)
    (weight left right split : Nat) : List Span :=
  (splits split).flatMap (joinRow op read weight left right)

/-- The exact symbolic span list for all positive splits of a source weight. -/
def joinSpans (op : eval.Operation) (read : Nat → Nat → List Span)
    (weight left right : Nat) : List Span :=
  joinPrefix op read weight left right weight

theorem mem_joinSpans (op : eval.Operation) (read : Nat → Nat → List Span)
    (weight left right : Nat) (span : Span) :
    span ∈ joinSpans op read weight left right ↔
      ∃ k, 0 < k ∧ k < weight ∧ ∃ x ∈ read k left,
        ∃ y ∈ read (weight - k) right, combine op x y = some span := by
  simp only [joinSpans, joinPrefix, joinRow, List.mem_flatMap, List.mem_filterMap,
    RwLog.Optimized.GradeBuckets.mem_splits, and_assoc]

private def joinBudgetRow (op : eval.Operation) (nil : Sym) (read : Nat → Nat → List Span)
    (weight left right split : Nat) : Nat :=
  productBudget op nil (read (weight - split) right) (read split left)

private def joinBudgetPrefix (op : eval.Operation) (nil : Sym) (read : Nat → Nat → List Span)
    (weight left right split : Nat) : Nat :=
  ((splits split).map (joinBudgetRow op nil read weight left right)).sum

/-- An arena tick bound for the native join at one exact source weight. -/
def joinBudget (op : eval.Operation) (nil : Sym) (read : Nat → Nat → List Span)
    (weight left right : Nat) : Nat :=
  joinBudgetPrefix op nil read weight left right weight

private theorem prefix_succ (op : eval.Operation) (read : Nat → Nat → List Span)
    (weight left right k : Nat) (hpos : 0 < k) :
    joinPrefix op read weight left right (k + 1) =
      joinPrefix op read weight left right k ++ joinRow op read weight left right k := by
  simp [joinPrefix, splits_succ k hpos]

private theorem budget_prefix_succ (op : eval.Operation) (nil : Sym)
    (read : Nat → Nat → List Span) (weight left right k : Nat) (hpos : 0 < k) :
    joinBudgetPrefix op nil read weight left right (k + 1) =
      joinBudgetPrefix op nil read weight left right k + joinBudgetRow op nil read weight left right k := by
  simp [joinBudgetPrefix, splits_succ k hpos]

private theorem join_loop_spec (hnm : Function.Injective nm) (arena : store.Store)
    (history : Slice (Vec eval.Answers)) (weight left right split : Usize)
    (op : eval.Operation) (read : Nat → Nat → List Span) (out : eval.Answers) (suffix : List Span)
    (hi : Inv arena) (hw : weight.val = history.val.length) (hsplit : split.val ≤ weight.val)
    (hshape : ∀ (k : Nat) (row : Vec eval.Answers), history.val[k]? = some row →
      left.val < row.val.length ∧ right.val < row.val.length)
    (hread : ∀ (k j : Nat) (row : Vec eval.Answers) raw, history.val[k]? = some row →
      row.val[j]? = some raw → AnswersAt nm arena raw (read k j))
    (hout : AnswersAt nm arena out suffix)
    (hroom : Room arena (joinBudgetPrefix op (nm none) read weight.val left.val right.val split.val)) :
    grade_buckets.join_loop arena history weight op left right split out ⦃ result next =>
      Inv next ∧ Extends arena next ∧
      AnswersAt nm next result (joinPrefix op read weight.val left.val right.val split.val ++ suffix) ∧
      next.ticks.val ≤ arena.ticks.val +
        joinBudgetPrefix op (nm none) read weight.val left.val right.val split.val ⦄ := by
  rw [grade_buckets.join_loop, loop]
  simp only [grade_buckets.join_loop.body]
  by_cases hs : split > 1#usize
  · rw [ite_eq_left hs]
    have hsNat : 1 < split.val := by scalar_tac
    step with Usize.sub_spec (x := split) (y := 1#usize) (by scalar_tac) as ⟨k, hk⟩
    have hsplit' : split.val = k.val + 1 := by scalar_tac
    have hkpos : 0 < k.val := by omega
    have hkBound : k.val < history.val.length := by omega
    step with Slice.index_usize_spec history k hkBound as ⟨leftRow, hleftRow⟩
    have hleftLookup : history.val[k.val]? = some leftRow := by
      rw [List.getElem?_eq_getElem hkBound, hleftRow]
    have hleftBound := (hshape _ _ hleftLookup).1
    step with Vec.index_usize_spec leftRow left hleftBound as ⟨a, ha⟩
    have hlookupA : leftRow.val[left.val]? = some a := by
      rw [List.getElem?_eq_getElem hleftBound, ha]
    have hA := hread _ _ _ _ hleftLookup hlookupA
    have hkWeight : k.val ≤ weight.val := by omega
    step with Usize.sub_spec (x := weight) (y := k) hkWeight as ⟨j, hj⟩
    have hjVal : j.val = weight.val - k.val := hj
    have hjBound : j.val < history.val.length := by omega
    step with Slice.index_usize_spec history j hjBound as ⟨rightRow, hrightRow⟩
    have hrightLookup : history.val[j.val]? = some rightRow := by
      rw [List.getElem?_eq_getElem hjBound, hrightRow]
    have hrightBound := (hshape _ _ hrightLookup).2
    step with Vec.index_usize_spec rightRow right hrightBound as ⟨b, hb⟩
    have hlookupB : rightRow.val[right.val]? = some b := by
      rw [List.getElem?_eq_getElem hrightBound, hb]
    have hB := hread _ _ _ _ hrightLookup hlookupB
    rw [hjVal] at hB
    have hcost :
        joinBudgetPrefix op (nm none) read weight.val left.val right.val split.val =
          joinBudgetPrefix op (nm none) read weight.val left.val right.val k.val +
            productBudget op (nm none) (read (weight.val - k.val) right.val) (read k.val left.val) := by
      rw [hsplit', budget_prefix_succ _ _ _ _ _ _ _ hkpos, joinBudgetRow]
    have hroomRow : Room arena
        (productBudget op (nm none) (read (weight.val - k.val) right.val) (read k.val left.val)) :=
      hroom.mono (by rw [hcost]; omega)
    step with product_spec hnm op arena hi hA hB hroomRow as ⟨pair, hi₁, he₁, hrow, ht₁⟩
    obtain ⟨row, arena₁⟩ := pair
    change arena₁.ticks.val ≤ arena.ticks.val +
      productBudget op (nm none) (read (weight.val - k.val) right.val) (read k.val left.val) at ht₁
    step with append_answers hrow (hout.extends he₁) as ⟨out₁, ho₁⟩
    have hroom₁ : Room arena₁ (joinBudgetPrefix op (nm none) read weight.val left.val right.val k.val) := by
      unfold Room at hroom ⊢
      rw [hcost] at hroom
      omega
    have hread₁ : ∀ (k j : Nat) (row : Vec eval.Answers) raw, history.val[k]? = some row →
        row.val[j]? = some raw → AnswersAt nm arena₁ raw (read k j) :=
      fun k j row raw hrow hraw => (hread k j row raw hrow hraw).extends he₁
    have hnext := join_loop_spec hnm arena₁ history weight left right k op read out₁
      (joinRow op read weight.val left.val right.val k.val ++ suffix)
      hi₁ hw (by omega) hshape hread₁ ho₁ hroom₁
    refine WP.spec_mono hnext ?_
    rintro ⟨result, next⟩ ⟨hi', he', hr', ht'⟩
    refine ⟨hi', he₁.trans he', ?_, ?_⟩
    · rw [hsplit', prefix_succ _ _ _ _ _ _ hkpos, List.append_assoc]
      exact hr'
    · rw [hcost]
      omega
  · rw [ite_eq_right hs]
    simp only [bind_ok, WP.spec_ok]
    have hsmall : split.val ≤ 1 := by scalar_tac
    have hnone := splits_small split.val hsmall
    refine ⟨hi, Extends.refl arena, ?_, ?_⟩
    · simpa only [joinPrefix, hnone, List.flatMap_nil, List.nil_append] using hout
    · simp [joinBudgetPrefix, hnone]
termination_by split.val

/-- The extracted join returns the exact source list in ascending split order.
Every attempted native match counts toward the arena bound, including failure. -/
theorem join_spec (hnm : Function.Injective nm) (arena : store.Store)
    (history : Slice (Vec eval.Answers)) (weight left right : Usize)
    (op : eval.Operation) (read : Nat → Nat → List Span) (hi : Inv arena)
    (hw : weight.val = history.val.length)
    (hshape : ∀ (k : Nat) (row : Vec eval.Answers), history.val[k]? = some row →
      left.val < row.val.length ∧ right.val < row.val.length)
    (hread : ∀ (k j : Nat) (row : Vec eval.Answers) raw, history.val[k]? = some row →
      row.val[j]? = some raw → AnswersAt nm arena raw (read k j))
    (hroom : Room arena (joinBudget op (nm none) read weight.val left.val right.val)) :
    grade_buckets.join arena history weight op left right ⦃ out next =>
      Inv next ∧ Extends arena next ∧
      AnswersAt nm next out (joinSpans op read weight.val left.val right.val) ∧
      next.ticks.val ≤ arena.ticks.val + joinBudget op (nm none) read weight.val left.val right.val ⦄ := by
  rw [grade_buckets.join]
  simpa only [joinSpans, joinBudget, List.append_nil] using join_loop_spec hnm arena history
    weight left right weight op read .Nil [] hi hw (Nat.le_refl _) hshape hread .nil hroom

end RwLogVerified.GradeBuckets
