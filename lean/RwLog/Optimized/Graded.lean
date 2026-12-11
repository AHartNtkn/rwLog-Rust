import RwLog.Optimized.Observation

/-!
# Source derivation budgets

A grade counts span leaves and unfolded calls in a source proof. The two
premises of composition and intersection both contribute to the grade.
-/

namespace RwLog.Optimized

inductive GradedDerives (P : Program) : Nat → Rel → Span → Prop
  | span (s : Span) : GradedDerives P 1 (.span s) s
  | orl {w : Nat} {a b : Rel} {s : Span} :
      GradedDerives P w a s → GradedDerives P w (.or a b) s
  | orr {w : Nat} {a b : Rel} {s : Span} :
      GradedDerives P w b s → GradedDerives P w (.or a b) s
  | seq {u v : Nat} {a b : Rel} {x y s : Span} :
      GradedDerives P u a x → GradedDerives P v b y → x.compose y = some s →
      GradedDerives P (u + v) (.seq a b) s
  | and {u v : Nat} {a b : Rel} {x y s : Span} :
      GradedDerives P u a x → GradedDerives P v b y → x.meet y = some s →
      GradedDerives P (u + v) (.and a b) s
  | conv {w : Nat} {a : Rel} {s : Span} :
      GradedDerives P w a s → GradedDerives P w (.conv a) s.swap
  | call {w : Nat} {n : Name} {s : Span} :
      GradedDerives P w (P.body n) s → GradedDerives P (w + 1) (.call n) s

theorem GradedDerives.derives {P : Program} {w : Nat} {q : Rel} {s : Span}
    (h : GradedDerives P w q s) : Derives P q s := by
  induction h with
  | span s => exact .span s
  | orl _ ih => exact .orl ih
  | orr _ ih => exact .orr ih
  | seq _ _ hc ih₁ ih₂ => exact .seq ih₁ ih₂ hc
  | and _ _ hc ih₁ ih₂ => exact .and ih₁ ih₂ hc
  | conv _ ih => exact .conv ih
  | call _ ih => exact .call ih

theorem exists_grade {P : Program} {q : Rel} {s : Span} (h : Derives P q s) :
    ∃ w, GradedDerives P w q s := by
  induction h with
  | span s => exact ⟨1, .span s⟩
  | orl _ ih => obtain ⟨w, h⟩ := ih; exact ⟨w, .orl h⟩
  | orr _ ih => obtain ⟨w, h⟩ := ih; exact ⟨w, .orr h⟩
  | seq _ _ hc ih₁ ih₂ =>
    obtain ⟨u, ha⟩ := ih₁
    obtain ⟨v, hb⟩ := ih₂
    exact ⟨u + v, .seq ha hb hc⟩
  | and _ _ hc ih₁ ih₂ =>
    obtain ⟨u, ha⟩ := ih₁
    obtain ⟨v, hb⟩ := ih₂
    exact ⟨u + v, .and ha hb hc⟩
  | conv _ ih => obtain ⟨w, h⟩ := ih; exact ⟨w, .conv h⟩
  | call _ ih => obtain ⟨w, h⟩ := ih; exact ⟨w + 1, .call h⟩

abbrev GradedSpan := Nat × Span

/-- Check the joint weight before matching or constructing a combined span. -/
def combineGraded (budget : Nat) (op : Span → Span → Option Span)
    (left right : List GradedSpan) : List GradedSpan :=
  left.flatMap fun a => right.filterMap fun b =>
    let w := a.1 + b.1
    if w ≤ budget then (op a.2 b.2).map (fun s => (w, s)) else none

private theorem mem_combineGraded {budget : Nat} {op : Span → Span → Option Span}
    {left right : List GradedSpan} {w : Nat} {s : Span} :
    (w, s) ∈ combineGraded budget op left right ↔
      ∃ a ∈ left, ∃ b ∈ right, a.1 + b.1 = w ∧ w ≤ budget ∧ op a.2 b.2 = some s := by
  simp only [combineGraded, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    split at h
    · rename_i hw
      cases hOp : op a.2 b.2 with
      | none => simp [hOp] at h
      | some r =>
        simp only [hOp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨a, ha, b, hb, rfl, hw, hOp⟩
    · simp at h
  · rintro ⟨a, ha, b, hb, rfl, hw, hOp⟩
    exact ⟨a, ha, b, hb, by simp [hw, hOp]⟩

/-- Enumerate the finite family of span proofs admitted at a source budget,
retaining each proof's weight for subsequent combinations and restrictions. -/
def gradedAnswers (P : Program) (budget : Nat) (q : Rel) : List GradedSpan :=
  match q with
  | .zero => []
  | .span s => if 1 ≤ budget then [(1, s)] else []
  | .or a b => gradedAnswers P budget a ++ gradedAnswers P budget b
  | .seq a b => combineGraded budget Span.compose (gradedAnswers P budget a) (gradedAnswers P budget b)
  | .and a b => combineGraded budget Span.meet (gradedAnswers P budget a) (gradedAnswers P budget b)
  | .conv a => (gradedAnswers P budget a).map fun x => (x.1, x.2.swap)
  | .call n =>
    match budget with
    | 0 => []
    | k + 1 => (gradedAnswers P k (P.body n)).map fun x => (x.1 + 1, x.2)
termination_by (budget, sizeOf q)

theorem mem_gradedAnswers (P : Program) (budget : Nat) (q : Rel) (w : Nat) (s : Span) :
    (w, s) ∈ gradedAnswers P budget q ↔ GradedDerives P w q s ∧ w ≤ budget := by
  cases q with
  | zero =>
    rw [gradedAnswers]
    exact ⟨by simp, fun ⟨h, _⟩ => by cases h⟩
  | span a =>
    rw [gradedAnswers]
    constructor
    · intro h
      split at h
      · rename_i hw
        simp only [List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨.span _, hw⟩
      · simp at h
    · rintro ⟨h, hw⟩
      cases h
      simp [hw]
  | or a b =>
    rw [gradedAnswers]
    simp only [List.mem_append, mem_gradedAnswers P budget a, mem_gradedAnswers P budget b]
    constructor
    · rintro (⟨h, hw⟩ | ⟨h, hw⟩)
      · exact ⟨.orl h, hw⟩
      · exact ⟨.orr h, hw⟩
    · rintro ⟨h, hw⟩
      cases h with
      | orl h => exact Or.inl ⟨h, hw⟩
      | orr h => exact Or.inr ⟨h, hw⟩
  | seq a b =>
    rw [gradedAnswers, mem_combineGraded]
    constructor
    · rintro ⟨⟨u, x⟩, ha, ⟨v, y⟩, hb, rfl, hw, hs⟩
      exact ⟨.seq ((mem_gradedAnswers P budget a u x).1 ha).1
        ((mem_gradedAnswers P budget b v y).1 hb).1 hs, hw⟩
    · rintro ⟨h, hw⟩
      cases h with
      | @seq u v _ _ x y _ ha hb hs =>
        exact ⟨(u, x), (mem_gradedAnswers P budget a u x).2 ⟨ha, by omega⟩,
          (v, y), (mem_gradedAnswers P budget b v y).2 ⟨hb, by omega⟩, rfl, hw, hs⟩
  | and a b =>
    rw [gradedAnswers, mem_combineGraded]
    constructor
    · rintro ⟨⟨u, x⟩, ha, ⟨v, y⟩, hb, rfl, hw, hs⟩
      exact ⟨.and ((mem_gradedAnswers P budget a u x).1 ha).1
        ((mem_gradedAnswers P budget b v y).1 hb).1 hs, hw⟩
    · rintro ⟨h, hw⟩
      cases h with
      | @and u v _ _ x y _ ha hb hs =>
        exact ⟨(u, x), (mem_gradedAnswers P budget a u x).2 ⟨ha, by omega⟩,
          (v, y), (mem_gradedAnswers P budget b v y).2 ⟨hb, by omega⟩, rfl, hw, hs⟩
  | conv a =>
    rw [gradedAnswers, List.mem_map]
    constructor
    · rintro ⟨⟨u, x⟩, ha, heq⟩
      cases heq
      obtain ⟨h, hw⟩ := (mem_gradedAnswers P budget a u x).1 ha
      exact ⟨.conv h, hw⟩
    · rintro ⟨h, hw⟩
      cases h with
      | conv h => exact ⟨_, (mem_gradedAnswers P budget a _ _).2 ⟨h, hw⟩, rfl⟩
  | call n =>
    cases budget with
    | zero =>
      rw [gradedAnswers]
      exact ⟨by simp, fun ⟨h, hw⟩ => by cases h; omega⟩
    | succ k =>
      rw [gradedAnswers, List.mem_map]
      constructor
      · rintro ⟨⟨u, x⟩, ha, heq⟩
        cases heq
        obtain ⟨h, hw⟩ := (mem_gradedAnswers P k (P.body n) u x).1 ha
        exact ⟨.call h, by omega⟩
      · rintro ⟨h, hw⟩
        cases h with
        | call h => exact ⟨_, (mem_gradedAnswers P k (P.body n) _ _).2 ⟨h, by omega⟩, rfl⟩
termination_by (budget, sizeOf q)

/-- A completed table can answer a smaller budget by restricting proven grades. -/
theorem mem_gradedAnswers_weaken {P : Program} {lo hi : Nat} {q : Rel} {x : GradedSpan}
    (hbound : lo ≤ hi) :
    x ∈ gradedAnswers P lo q ↔ x ∈ gradedAnswers P hi q ∧ x.1 ≤ lo := by
  obtain ⟨w, s⟩ := x
  simp only [mem_gradedAnswers]
  exact ⟨fun ⟨h, hw⟩ => ⟨⟨h, hw.trans hbound⟩, hw⟩, fun ⟨⟨h, _⟩, hw⟩ => ⟨h, hw⟩⟩

/-- Reuse a completed higher budget by selecting its proven grades in order. -/
def selectGrade (budget : Nat) (spans : List GradedSpan) : List GradedSpan :=
  spans.filter fun entry => decide (entry.1 ≤ budget)

private def combineRow (budget : Nat) (op : Span → Span → Option Span)
    (a : GradedSpan) (right : List GradedSpan) : List GradedSpan :=
  combineGraded budget op [a] right

private theorem selectGrade_row {lo hi : Nat} (hbound : lo ≤ hi)
    (op : Span → Span → Option Span) (a : GradedSpan) (bs : List GradedSpan) :
    selectGrade lo (combineRow hi op a bs) =
      if a.1 ≤ lo then combineRow lo op a (selectGrade lo bs) else [] := by
  induction bs with
  | nil => simp [selectGrade, combineRow, combineGraded]
  | cons b bs ih =>
    unfold combineRow combineGraded at ih ⊢
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at ih ⊢
    by_cases ha : a.1 ≤ lo
    · rw [ite_eq_left ha] at ih ⊢
      unfold selectGrade at ih ⊢
      by_cases hb : b.1 ≤ lo <;>
        by_cases hw : a.1 + b.1 ≤ lo <;> by_cases hv : a.1 + b.1 ≤ hi <;>
        try omega
      all_goals
        cases hOp : op a.2 b.2 <;> simp [hb, hw, hv, hOp, ih]
    · rw [ite_eq_right ha] at ih ⊢
      unfold selectGrade at ih ⊢
      have hn : ¬ a.1 + b.1 ≤ lo := by omega
      by_cases hv : a.1 + b.1 ≤ hi <;>
        cases hOp : op a.2 b.2 <;> simp [hv, hn, hOp, ih]

private theorem selectGrade_combine {lo hi : Nat} (hbound : lo ≤ hi)
    (op : Span → Span → Option Span) (as₁ as₂ : List GradedSpan) :
    selectGrade lo (combineGraded hi op as₁ as₂) =
      combineGraded lo op (selectGrade lo as₁) (selectGrade lo as₂) := by
  induction as₁ with
  | nil => rfl
  | cons a rest ih =>
    have h := selectGrade_row hbound op a as₂
    unfold combineRow combineGraded at h
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
    unfold combineGraded at ih ⊢
    simp only [List.flatMap_cons]
    dsimp [selectGrade] at h ih ⊢
    rw [List.filter_append, h, ih]
    by_cases ha : a.1 ≤ lo <;> simp [ha]

theorem selectGrade_gradedAnswers (P : Program) (lo hi : Nat) (q : Rel) (hbound : lo ≤ hi) :
    selectGrade lo (gradedAnswers P hi q) = gradedAnswers P lo q := by
  cases q with
  | zero => simp [gradedAnswers, selectGrade]
  | span s =>
    simp only [gradedAnswers]
    by_cases hl : 1 ≤ lo
    · have hh := hl.trans hbound
      simp [hl, hh, selectGrade]
    · by_cases hh : 1 ≤ hi <;> simp [hl, hh, selectGrade]
  | or a b =>
    simp only [gradedAnswers, selectGrade, List.filter_append]
    congr 1
    · exact selectGrade_gradedAnswers P lo hi a hbound
    · exact selectGrade_gradedAnswers P lo hi b hbound
  | seq a b =>
    rw [gradedAnswers, gradedAnswers, selectGrade_combine hbound,
      selectGrade_gradedAnswers P lo hi a hbound, selectGrade_gradedAnswers P lo hi b hbound]
  | and a b =>
    rw [gradedAnswers, gradedAnswers, selectGrade_combine hbound,
      selectGrade_gradedAnswers P lo hi a hbound, selectGrade_gradedAnswers P lo hi b hbound]
  | conv a =>
    simp only [gradedAnswers, selectGrade, List.filter_map, Function.comp_def]
    exact congrArg (List.map fun (x : GradedSpan) => (x.1, x.2.swap))
      (selectGrade_gradedAnswers P lo hi a hbound)
  | call n =>
    cases hi with
    | zero =>
      have : lo = 0 := by omega
      simp [this, gradedAnswers, selectGrade]
    | succ hi =>
      cases lo with
      | zero =>
        simp [gradedAnswers, selectGrade, List.filter_map, Function.comp_def]
      | succ lo =>
        simp only [gradedAnswers, selectGrade, List.filter_map, Function.comp_def, Nat.succ_le_succ_iff]
        exact congrArg (List.map fun (x : GradedSpan) => (x.1 + 1, x.2))
          (selectGrade_gradedAnswers P lo hi (P.body n) (by omega))
termination_by (hi, sizeOf q)

def levelPairs (P : Program) (budget : Nat) (q : Rel) : PRel :=
  Answer.pairs P.sorts.interp ((gradedAnswers P budget q).map Prod.snd)

theorem levelPairs_mono (P : Program) (q : Rel) : Monotone fun budget => levelPairs P budget q := by
  intro lo hi hbound p hp
  simp only [levelPairs, Answer.pairs, Set.mem_iUnion, List.mem_map] at hp ⊢
  obtain ⟨s, ⟨grade, hmem, rfl⟩, hden⟩ := hp
  exact ⟨_, ⟨grade, (mem_gradedAnswers_weaken hbound).1 hmem |>.1, rfl⟩, hden⟩

theorem iUnion_levelPairs (P : Program) (q : Rel) : (⋃ budget, levelPairs P budget q) = P.pairs q := by
  ext p
  simp only [levelPairs, Answer.pairs, Set.mem_iUnion, List.mem_map, mem_pairs_iff_derives]
  constructor
  · rintro ⟨budget, _, ⟨⟨w, s⟩, hw, rfl⟩, hden⟩
    exact ⟨s, ((mem_gradedAnswers P budget q w s).1 hw).1.derives, hden⟩
  · rintro ⟨s, h, hden⟩
    obtain ⟨w, hw⟩ := exists_grade h
    exact ⟨w, s, ⟨(w, s), (mem_gradedAnswers P w q w s).2 ⟨hw, le_rfl⟩, rfl⟩, hden⟩

end RwLog.Optimized
