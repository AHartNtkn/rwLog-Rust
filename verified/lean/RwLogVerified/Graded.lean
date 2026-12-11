import RwLogVerified.MemoObservation
import RwLog.Optimized.Graded

/-!
# Verified source-budget evaluation

Each extracted answer carries the weight of its source derivation. The
arena bound accounts for matches attempted within the budget. It does not
measure list traversal or machine-word comparisons.
-/

open Aeneas Aeneas.Std Result

namespace RwLogVerified

open rwlog_core RwLog RwLog.Optimized

variable {nm : Option Nat → Sym} {names : Nat → Name}

/-- Rust grades retain the exact natural-number weight of their source span. -/
inductive GradedAnswersAt (nm : Option Nat → Sym) (s : store.Store) :
    graded.GradedAnswers → List GradedSpan → Prop where
  | nil : GradedAnswersAt nm s .Nil []
  | cons {w : Usize} {a : span.Span} {tail : graded.GradedAnswers} {x : Span}
      {xs : List GradedSpan} :
      SpanAt nm s.nodes.val a x → GradedAnswersAt nm s tail xs →
      GradedAnswersAt nm s (.Cons w a tail) ((w.val, x) :: xs)

theorem GradedAnswersAt.extends {s s' : store.Store} {a : graded.GradedAnswers}
    {xs : List GradedSpan} (h : GradedAnswersAt nm s a xs) (he : Extends s s') :
    GradedAnswersAt nm s' a xs := by
  induction h with
  | nil => exact .nil
  | cons ha _ ih => exact .cons (ha.extends he) ih

private theorem grades_fit (P : Program) (budget : Nat) (q : Rel) :
    ∀ a ∈ gradedAnswers P budget q, a.1 ≤ budget := by
  rintro ⟨w, s⟩ h
  exact ((mem_gradedAnswers P budget q w s).1 h).2

private theorem graded_append_spec {s : store.Store} {a b : graded.GradedAnswers}
    {xs ys : List GradedSpan} (ha : GradedAnswersAt nm s a xs)
    (hb : GradedAnswersAt nm s b ys) :
    graded.append a b ⦃ out => GradedAnswersAt nm s out (xs ++ ys) ⦄ := by
  induction ha with
  | nil =>
    rw [graded.append, WP.spec_ok]
    exact hb
  | cons hx _ ih =>
    rw [graded.append]
    step with ih as ⟨tail, ht⟩
    exact .cons hx ht

private theorem graded_converse_spec {s : store.Store} {a : graded.GradedAnswers}
    {xs : List GradedSpan} (ha : GradedAnswersAt nm s a xs) :
    graded.converse a ⦃ out => GradedAnswersAt nm s out (xs.map fun x => (x.1, x.2.swap)) ⦄ := by
  induction ha with
  | nil =>
    rw [graded.converse, WP.spec_ok]
    exact .nil
  | cons hx _ ih =>
    rw [graded.converse]
    step with ih as ⟨tail, ht⟩
    exact .cons ⟨hx.r, hx.l, hx.c⟩ ht

private theorem charge_call_spec {s : store.Store} {a : graded.GradedAnswers}
    {xs : List GradedSpan} (budget : Usize) (ha : GradedAnswersAt nm s a xs)
    (hfit : ∀ x ∈ xs, x.1 < budget.val) :
    graded.charge_call budget a ⦃ out =>
      GradedAnswersAt nm s out (xs.map fun x => (x.1 + 1, x.2)) ⦄ := by
  induction ha with
  | nil =>
    rw [graded.charge_call, WP.spec_ok]
    exact .nil
  | @cons w a tail x xs hx hxs ih =>
    rw [graded.charge_call]
    have htail : ∀ y ∈ xs, y.1 < budget.val := fun y hy => hfit y (List.mem_cons_of_mem _ hy)
    step with ih htail as ⟨tail', ht⟩
    have hw : w.val < budget.val := hfit _ (List.mem_cons_self ..)
    have hw' : w < budget := by scalar_tac
    rw [ite_eq_left hw']
    step with Usize.add_spec (x := w) (y := 1#usize) (by scalar_tac) as ⟨charged, hcharged⟩
    simp only [List.map_cons]
    rw [← hcharged]
    exact .cons hx ht

private theorem joint_grade_spec (budget left right : Usize) :
    graded.joint_grade budget left right ⦃ out =>
      out.map (fun w => w.val) =
        if left.val + right.val ≤ budget.val then some (left.val + right.val) else none ⦄ := by
  rw [graded.joint_grade]
  split
  · have hfit : ¬left.val + right.val ≤ budget.val := by scalar_tac
    rw [ite_eq_right hfit, WP.spec_ok]
    rfl
  · have hl : left.val ≤ budget.val := by scalar_tac
    step with Usize.sub_spec (x := budget) (y := left) (by scalar_tac) as ⟨remaining, hr⟩
    split
    · have hfit : ¬left.val + right.val ≤ budget.val := by scalar_tac
      rw [ite_eq_right hfit, WP.spec_ok]
      rfl
    · have hfit : left.val + right.val ≤ budget.val := by scalar_tac
      rw [ite_eq_left hfit]
      step with Usize.add_spec (x := left) (y := right) (by scalar_tac) as ⟨joint, hjoint⟩
      simp only [Option.map_some, Option.some.injEq]
      exact hjoint

private def gradeCombine (op : graded.Operation) : Span → Span → Option Span :=
  match op with
  | .Compose => Span.compose
  | .Meet => Span.meet

private def gradePairBudget (op : graded.Operation) (nil : Sym) : Span → Span → Nat :=
  match op with
  | .Compose => composeCost nil
  | .Meet => meetCost nil

private def gradeRowBudget (op : graded.Operation) (nil : Sym) (cap : Nat) (x : GradedSpan) :
    List GradedSpan → Nat
  | [] => 0
  | y :: tail => (if x.1 + y.1 ≤ cap then gradePairBudget op nil x.2 y.2 else 0) +
      gradeRowBudget op nil cap x tail

private def gradeProductBudget (op : graded.Operation) (nil : Sym) (cap : Nat)
    (ys : List GradedSpan) : List GradedSpan → Nat
  | [] => 0
  | x :: tail => gradeRowBudget op nil cap x ys + gradeProductBudget op nil cap ys tail

private def gradeRow (op : graded.Operation) (bound : Nat) (a : GradedSpan)
    (right : List GradedSpan) : List GradedSpan :=
  right.filterMap fun b =>
    let w := a.1 + b.1
    if w ≤ bound then (gradeCombine op a.2 b.2).map (fun s => (w, s)) else none

private theorem grade_op_spec (hnm : Function.Injective nm) (op : graded.Operation)
    (s : store.Store) {a b : span.Span} {x y : Span} (hi : Inv s)
    (ha : SpanAt nm s.nodes.val a x) (hb : SpanAt nm s.nodes.val b y)
    (hr : Room s (gradePairBudget op (nm none) x y)) :
    graded.apply_operation s op a b ⦃ out s' =>
      Inv s' ∧ Extends s s' ∧ OptSpanAt nm s'.nodes.val out (gradeCombine op x y) ∧
        s'.ticks.val ≤ s.ticks.val + gradePairBudget op (nm none) x y ⦄ := by
  cases op
  · rw [graded.apply_operation]
    exact compose_spec hnm s a b hi ha hb hr
  · rw [graded.apply_operation]
    exact meet_spec hnm s a b hi ha hb hr


private theorem grade_row_spec (hnm : Function.Injective nm) (op : graded.Operation)
    (s : store.Store) (budget leftGrade : Usize)
    {a : span.Span} {b : graded.GradedAnswers} {x : Span} {ys : List GradedSpan}
    (hi : Inv s) (ha : SpanAt nm s.nodes.val a x) (hb : GradedAnswersAt nm s b ys)
    (hroom : Room s (gradeRowBudget op (nm none) budget.val (leftGrade.val, x) ys)) :
    graded.row s op budget leftGrade a b ⦃ out s' =>
      Inv s' ∧ Extends s s' ∧
      GradedAnswersAt nm s' out (gradeRow op budget.val (leftGrade.val, x) ys) ∧
      s'.ticks.val ≤ s.ticks.val + gradeRowBudget op (nm none) budget.val (leftGrade.val, x) ys ⦄ := by
  cases hb with
  | nil =>
    rw [graded.row.eq_def, WP.spec_ok]
    exact ⟨hi, Extends.refl s, .nil, Nat.le_refl _⟩
  | @cons w b tail y ys hy hys =>
    rw [graded.row.eq_def]
    step with joint_grade_spec budget leftGrade w as ⟨weight, hweight⟩
    cases weight with
    | none =>
      have hfit : ¬leftGrade.val + w.val ≤ budget.val := by
        intro hfit
        simp [hfit] at hweight
      have hr : Room s (gradeRowBudget op (nm none) budget.val (leftGrade.val, x) ys) := by
        simpa [gradeRowBudget, hfit] using hroom
      have hTail := grade_row_spec hnm op s budget leftGrade hi ha hys hr
      refine WP.spec_mono hTail ?_
      rintro ⟨out, s'⟩ ⟨hi', he, hout, ht⟩
      exact ⟨hi', he, by simpa [gradeRow, hfit] using hout, by simpa [gradeRowBudget, hfit] using ht⟩
    | some joint =>
      have hfit : leftGrade.val + w.val ≤ budget.val := by
        by_contra hn
        simp [hn] at hweight
      have hgrade : joint.val = leftGrade.val + w.val := by
        simpa [hfit] using hweight
      have hbgt : (gradeRowBudget op (nm none) budget.val (leftGrade.val, x) ((w.val, y) :: ys)) =
          gradePairBudget op (nm none) x y + gradeRowBudget op (nm none) budget.val (leftGrade.val, x) ys := by
        simp [gradeRowBudget, hfit]
      have hp : Room s (gradePairBudget op (nm none) x y) := hroom.mono (by rw [hbgt]; omega)
      step with grade_op_spec hnm op s hi ha hy hp as ⟨candidate, s₁, hi₁, he₁, hc, ht₁⟩
      have htail : Room s₁ (gradeRowBudget op (nm none) budget.val (leftGrade.val, x) ys) := by
        rw [hbgt] at hroom
        unfold Room at hroom ⊢
        omega
      step with grade_row_spec hnm op s₁ budget leftGrade hi₁ (ha.extends he₁) (hys.extends he₁) htail
        as ⟨tail', s₂, hi₂, he₂, hout, ht₂⟩
      have htime : s₂.ticks.val ≤ s.ticks.val +
          gradeRowBudget op (nm none) budget.val (leftGrade.val, x) ((w.val, y) :: ys) := by
        rw [hbgt]
        omega
      cases hxy : gradeCombine op x y with
      | none =>
        cases candidate with
        | none =>
          simp only [WP.spec_ok]
          exact ⟨hi₂, he₁.trans he₂, by simpa [gradeRow, hfit, hxy] using hout, htime⟩
        | some _ => simp [OptSpanAt, hxy] at hc
      | some z =>
        cases candidate with
        | none => simp [OptSpanAt, hxy] at hc
        | some out =>
          have hz : SpanAt nm s₁.nodes.val out z := by simpa [OptSpanAt, hxy] using hc
          simp only [WP.spec_ok]
          exact ⟨hi₂, he₁.trans he₂, by
            simpa [gradeRow, hfit, hxy, hgrade] using GradedAnswersAt.cons (w := joint) (hz.extends he₂) hout,
            htime⟩
termination_by ys.length

private theorem grade_product_spec (hnm : Function.Injective nm) (op : graded.Operation)
    (s : store.Store) (budget : Usize)
    {a b : graded.GradedAnswers} {xs ys : List GradedSpan}
    (hi : Inv s) (ha : GradedAnswersAt nm s a xs) (hb : GradedAnswersAt nm s b ys)
    (hroom : Room s (gradeProductBudget op (nm none) budget.val ys xs)) :
    graded.product s op budget a b ⦃ out s' =>
      Inv s' ∧ Extends s s' ∧
      GradedAnswersAt nm s' out (combineGraded budget.val (gradeCombine op) xs ys) ∧
      s'.ticks.val ≤ s.ticks.val + gradeProductBudget op (nm none) budget.val ys xs ⦄ := by
  cases ha with
  | nil =>
    rw [graded.product, WP.spec_ok]
    exact ⟨hi, Extends.refl s, .nil, Nat.le_refl _⟩
  | @cons w a tail x xs hx hxs =>
    rw [graded.product]
    have hr : Room s (gradeRowBudget op (nm none) budget.val (w.val, x) ys) :=
      hroom.mono (by rw [gradeProductBudget]; omega)
    step with grade_row_spec hnm op s budget w hi hx hb hr
      as ⟨head, s₁, hi₁, he₁, hhead, ht₁⟩
    have ht : Room s₁ (gradeProductBudget op (nm none) budget.val ys xs) := by
      unfold Room at hroom ⊢
      rw [gradeProductBudget] at hroom
      omega
    step with grade_product_spec hnm op s₁ budget hi₁ (hxs.extends he₁) (hb.extends he₁) ht
      as ⟨tail', s₂, hi₂, he₂, htail, ht₂⟩
    step with graded_append_spec (hhead.extends he₂) htail as ⟨out, hout⟩
    exact ⟨hi₂, he₁.trans he₂, by simpa [combineGraded, gradeRow] using hout, by rw [gradeProductBudget]; omega⟩
termination_by xs.length

/-- Upper bound on the term-arena ticks used by one bounded evaluation. -/
def gradedBudget (nil : Sym) (P : Program) (budget : Nat) (q : Rel) : Nat :=
  match q with
  | .zero | .span _ => 0
  | .or a b => gradedBudget nil P budget a + gradedBudget nil P budget b
  | .seq a b =>
    gradedBudget nil P budget a + gradedBudget nil P budget b +
      gradeProductBudget .Compose nil budget (gradedAnswers P budget b) (gradedAnswers P budget a)
  | .and a b =>
    gradedBudget nil P budget a + gradedBudget nil P budget b +
      gradeProductBudget .Meet nil budget (gradedAnswers P budget b) (gradedAnswers P budget a)
  | .conv a => gradedBudget nil P budget a
  | .call n =>
    match budget with
    | 0 => 0
    | k + 1 => gradedBudget nil P k (P.body n)
termination_by (budget, sizeOf q)

/-- The extracted Rust bounded evaluator enumerates exactly the graded source
list, including multiplicity and the grade of every symbolic result. -/
theorem graded_answers_spec (hnm : Function.Injective nm) (s : store.Store)
    (defs : Slice eval.Expr) (P : Program) (budget : Usize) (q : Rel) (e : eval.Expr)
    (hi : Inv s) (hP : ProgramAt nm names s defs P) (hq : ExprAt nm names s e q)
    (hroom : Room s (gradedBudget (nm none) P budget.val q)) :
    graded.graded_answers s defs budget e ⦃ out s' =>
      Inv s' ∧ Extends s s' ∧ GradedAnswersAt nm s' out (gradedAnswers P budget.val q) ∧
      s'.ticks.val ≤ s.ticks.val + gradedBudget (nm none) P budget.val q ⦄ := by
  cases hq with
  | zero =>
    rw [graded.graded_answers, gradedAnswers, gradedBudget, WP.spec_ok]
    exact ⟨hi, Extends.refl s, .nil, Nat.le_refl _⟩
  | span ha =>
    rw [graded.graded_answers, gradedAnswers, gradedBudget]
    split
    · have h0 : ¬1 ≤ budget.val := by scalar_tac
      rw [ite_eq_right h0, WP.spec_ok]
      exact ⟨hi, Extends.refl s, .nil, Nat.le_refl _⟩
    · have h1 : 1 ≤ budget.val := by scalar_tac
      rw [ite_eq_left h1, WP.spec_ok]
      have hw : (1#usize).val = 1 := by scalar_tac
      exact ⟨hi, Extends.refl s, by simpa only [hw] using GradedAnswersAt.cons (w := 1#usize) ha .nil,
        Nat.le_refl _⟩
  | @or a b x y hx hy =>
    rw [graded.graded_answers, gradedAnswers, gradedBudget]
    rw [gradedBudget] at hroom
    have hxroom : Room s (gradedBudget (nm none) P budget.val x) := hroom.mono (by omega)
    step with graded_answers_spec hnm s defs P budget x a hi hP hx hxroom
      as ⟨a', s₁, hi₁, he₁, ha, ht₁⟩
    have hyroom : Room s₁ (gradedBudget (nm none) P budget.val y) := by
      unfold Room at hroom ⊢
      omega
    step with graded_answers_spec hnm s₁ defs P budget y b hi₁ (hP.extends he₁)
      (hy.extends he₁) hyroom as ⟨b', s₂, hi₂, he₂, hb, ht₂⟩
    step with graded_append_spec (ha.extends he₂) hb as ⟨out, hout⟩
    exact ⟨hi₂, he₁.trans he₂, hout, by omega⟩
  | @seq a b x y hx hy =>
    rw [graded.graded_answers, gradedAnswers, gradedBudget]
    rw [gradedBudget] at hroom
    have hxroom : Room s (gradedBudget (nm none) P budget.val x) := hroom.mono (by omega)
    step with graded_answers_spec hnm s defs P budget x a hi hP hx hxroom
      as ⟨a', s₁, hi₁, he₁, ha, ht₁⟩
    have hyroom : Room s₁ (gradedBudget (nm none) P budget.val y) := by
      unfold Room at hroom ⊢
      omega
    step with graded_answers_spec hnm s₁ defs P budget y b hi₁ (hP.extends he₁)
      (hy.extends he₁) hyroom as ⟨b', s₂, hi₂, he₂, hb, ht₂⟩
    have hprod : Room s₂ (gradeProductBudget .Compose (nm none) budget.val
        (gradedAnswers P budget.val y) (gradedAnswers P budget.val x)) := by
      unfold Room at hroom ⊢
      omega
    step with grade_product_spec hnm .Compose s₂ budget hi₂ (ha.extends he₂) hb hprod
      as ⟨out, s₃, hi₃, he₃, hout, ht₃⟩
    exact ⟨hi₃, he₁.trans (he₂.trans he₃), hout, by omega⟩
  | @and a b x y hx hy =>
    rw [graded.graded_answers, gradedAnswers, gradedBudget]
    rw [gradedBudget] at hroom
    have hxroom : Room s (gradedBudget (nm none) P budget.val x) := hroom.mono (by omega)
    step with graded_answers_spec hnm s defs P budget x a hi hP hx hxroom
      as ⟨a', s₁, hi₁, he₁, ha, ht₁⟩
    have hyroom : Room s₁ (gradedBudget (nm none) P budget.val y) := by
      unfold Room at hroom ⊢
      omega
    step with graded_answers_spec hnm s₁ defs P budget y b hi₁ (hP.extends he₁)
      (hy.extends he₁) hyroom as ⟨b', s₂, hi₂, he₂, hb, ht₂⟩
    have hprod : Room s₂ (gradeProductBudget .Meet (nm none) budget.val
        (gradedAnswers P budget.val y) (gradedAnswers P budget.val x)) := by
      unfold Room at hroom ⊢
      omega
    step with grade_product_spec hnm .Meet s₂ budget hi₂ (ha.extends he₂) hb hprod
      as ⟨out, s₃, hi₃, he₃, hout, ht₃⟩
    exact ⟨hi₃, he₁.trans (he₂.trans he₃), hout, by omega⟩
  | @conv a x hx =>
    rw [graded.graded_answers, gradedAnswers, gradedBudget]
    rw [gradedBudget] at hroom
    step with graded_answers_spec hnm s defs P budget x a hi hP hx hroom
      as ⟨a', s₁, hi₁, he₁, ha, ht₁⟩
    step with graded_converse_spec ha as ⟨out, hout⟩
    exact ⟨hi₁, he₁, hout, ht₁⟩
  | call i =>
    rw [graded.graded_answers]
    split
    · have hz : budget.val = 0 := by scalar_tac
      rw [hz, gradedAnswers, gradedBudget, WP.spec_ok]
      exact ⟨hi, Extends.refl s, .nil, Nat.le_refl _⟩
    · have hpos : 0 < budget.val := by scalar_tac
      dsimp only
      split
      · have hlt : i.val < defs.val.length := by scalar_tac
        have hb := hP i.val
        rw [List.getElem?_eq_getElem hlt] at hb
        step with Usize.sub_spec (x := budget) (y := 1#usize) (by scalar_tac) as ⟨k, hk⟩
        step with Slice.index_usize_spec defs i hlt as ⟨body, he⟩
        subst body
        have hd : budget.val = k.val + 1 := by scalar_tac
        have hr : Room s (gradedBudget (nm none) P k.val (P.body (names i.val))) := by
          rwa [hd, gradedBudget] at hroom
        step with graded_answers_spec hnm s defs P k _ _ hi hP hb hr
          as ⟨out, s₁, hi₁, he₁, hout, ht⟩
        have hfit : ∀ x ∈ gradedAnswers P k.val (P.body (names i.val)), x.1 < budget.val :=
          fun x hx => by
            have hgrade := grades_fit P k.val _ x hx
            omega
        step with charge_call_spec budget hout hfit as ⟨shifted, hshifted⟩
        rw [hd, gradedAnswers, gradedBudget]
        exact ⟨hi₁, he₁, hshifted, ht⟩
      · have hge : defs.val.length ≤ i.val := by scalar_tac
        have hb := hP i.val
        rw [List.getElem?_eq_none hge] at hb
        have hd : budget.val = (budget.val - 1) + 1 := by omega
        rw [hd, gradedAnswers, gradedBudget, hb, gradedAnswers, gradedBudget, WP.spec_ok]
        exact ⟨hi, Extends.refl s, .nil, Nat.le_refl _⟩
termination_by (budget.val, sizeOf q)


theorem GradedAnswersAt.unique {s : store.Store} {a : graded.GradedAnswers}
    {xs ys : List GradedSpan} (hx : GradedAnswersAt nm s a xs)
    (hy : GradedAnswersAt nm s a ys) : xs = ys := by
  induction hx generalizing ys with
  | nil =>
    cases hy
    rfl
  | cons hx _ ih =>
    cases hy with
    | cons hy ht => rw [hx.unique hy, ih ht]

/-- Ground pairs denoted by the machine's graded answer list. -/
def rustGradedPairs (nm : Option Nat → Sym) (arena : store.Store) (M : Interp)
    (raw : graded.GradedAnswers) : PRel :=
  {p | ∃ xs, GradedAnswersAt nm arena raw xs ∧ p ∈ Answer.pairs M (xs.map Prod.snd)}

theorem GradedAnswersAt.pairs_eq {s : store.Store} {a : graded.GradedAnswers}
    {xs : List GradedSpan} (h : GradedAnswersAt nm s a xs) (M : Interp) :
    rustGradedPairs nm s M a = Answer.pairs M (xs.map Prod.snd) := by
  ext p
  constructor
  · rintro ⟨other, ho, hp⟩
    simpa only [ho.unique h] using hp
  · intro hp
    exact ⟨xs, h, hp⟩

/-- A bounded source evaluation leaves the existing depth cache intact. Its
graded result denotes exactly the requested level in the same program. -/
theorem unfolding_evaluate_graded_spec (hnm : Function.Injective nm) (session : eval.Unfolding)
    (P : Program) (budget : Usize) (q : Rel) (e : eval.Expr)
    (hs : UnfoldingAt nm names P session) (hq : ExprAt nm names session.arena e q)
    (hroom : Room session.arena (gradedBudget (nm none) P budget.val q)) :
    eval.Unfolding.evaluate_graded session budget e ⦃ out next =>
      UnfoldingAt nm names P next ∧ next.definitions = session.definitions ∧
      next.memo = session.memo ∧ Extends session.arena next.arena ∧
      GradedAnswersAt nm next.arena out (gradedAnswers P budget.val q) ∧
      rustGradedPairs nm next.arena P.sorts.interp out = levelPairs P budget.val q ∧
      next.arena.ticks.val ≤ session.arena.ticks.val + gradedBudget (nm none) P budget.val q ⦄ := by
  rw [eval.Unfolding.evaluate_graded]
  step with graded_answers_spec hnm session.arena session.definitions.deref P budget q e
    hs.arena hs.definitions hq hroom as ⟨out, arena, hi, he, ha, ht⟩
  exact ⟨⟨hi, hs.definitions.extends he, hs.memo.extends he⟩, he, ha, ha.pairs_eq _, ht⟩

end RwLogVerified
