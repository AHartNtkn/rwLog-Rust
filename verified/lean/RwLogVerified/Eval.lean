import RwLogVerified.Compose
import RwLog.Naive.Correct

open Aeneas Aeneas.Std Result

namespace RwLogVerified

open rwlog_core RwLog

variable {nm : Option Nat → Sym} {names : Nat → Name}

/-- The relation between a Rust query and the syntax of the specification. -/
inductive ExprAt (nm : Option Nat → Sym) (names : Nat → Name) (s : store.Store) :
    eval.Expr → Rel → Prop where
  | zero : ExprAt nm names s .Zero .zero
  | span {a : span.Span} {b : Span} : SpanAt nm s.nodes.val a b → ExprAt nm names s (.Span a) (.span b)
  | or {a b : eval.Expr} {x y : Rel} : ExprAt nm names s a x → ExprAt nm names s b y →
      ExprAt nm names s (.Or a b) (.or x y)
  | seq {a b : eval.Expr} {x y : Rel} : ExprAt nm names s a x → ExprAt nm names s b y →
      ExprAt nm names s (.Seq a b) (.seq x y)
  | and {a b : eval.Expr} {x y : Rel} : ExprAt nm names s a x → ExprAt nm names s b y →
      ExprAt nm names s (.And a b) (.and x y)
  | conv {a : eval.Expr} {x : Rel} : ExprAt nm names s a x → ExprAt nm names s (.Conv a) (.conv x)
  | call (i : Usize) : ExprAt nm names s (.Call i) (.call (names i.val))

theorem ExprAt.extends {s s' : store.Store} {e : eval.Expr} {q : Rel}
    (h : ExprAt nm names s e q) (hs : Extends s s') : ExprAt nm names s' e q := by
  induction h with
  | zero => exact .zero
  | span ha => exact .span (ha.extends hs)
  | or _ _ ih₁ ih₂ => exact .or ih₁ ih₂
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | conv _ ih => exact .conv ih
  | call i => exact .call i

/-- The Rust definition table interprets each index as a relation name. -/
def ProgramAt (nm : Option Nat → Sym) (names : Nat → Name) (s : store.Store)
    (defs : Slice eval.Expr) (P : Program) : Prop :=
  ∀ i : Nat, match defs.val[i]? with
    | none => P.body (names i) = .zero
    | some e => ExprAt nm names s e (P.body (names i))

theorem ProgramAt.extends {s s' : store.Store} {defs : Slice eval.Expr} {P : Program}
    (h : ProgramAt nm names s defs P) (hs : Extends s s') : ProgramAt nm names s' defs P := by
  intro i
  have hi := h i
  cases hd : defs.val[i]? with
  | none => simpa only [hd] using hi
  | some e =>
    simp only [hd] at hi ⊢
    exact hi.extends hs

/-- A list of Rust answers represents exactly this list of Lean spans. -/
inductive AnswersAt (nm : Option Nat → Sym) (s : store.Store) :
    eval.Answers → List Span → Prop where
  | nil : AnswersAt nm s .Nil []
  | cons {a : span.Span} {b : eval.Answers} {x : Span} {xs : List Span} : SpanAt nm s.nodes.val a x → AnswersAt nm s b xs →
      AnswersAt nm s (.Cons a b) (x :: xs)

theorem AnswersAt.extends {s s' : store.Store} {a : eval.Answers} {xs : List Span}
    (h : AnswersAt nm s a xs) (hs : Extends s s') : AnswersAt nm s' a xs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (h.extends hs) ih

private theorem append_answers {s : store.Store} {a b : eval.Answers} {xs ys : List Span}
    (ha : AnswersAt nm s a xs) (hb : AnswersAt nm s b ys) :
    eval.append a b ⦃ out => AnswersAt nm s out (xs ++ ys) ⦄ := by
  induction ha with
  | nil => rw [eval.append, WP.spec_ok]; exact hb
  | cons hx _ ih =>
    rw [eval.append]
    step with ih as ⟨tail, ht⟩
    exact .cons hx ht

private theorem converse_answers {s : store.Store} {a : eval.Answers} {xs : List Span}
    (ha : AnswersAt nm s a xs) :
    eval.converse a ⦃ out => AnswersAt nm s out (xs.map Span.swap) ⦄ := by
  induction ha with
  | nil => rw [eval.converse, WP.spec_ok]; exact .nil
  | cons hx _ ih =>
    rw [eval.converse]
    step with ih as ⟨tail, ht⟩
    exact .cons ⟨hx.r, hx.l, hx.c⟩ ht

private def combine (op : eval.Operation) : Span → Span → Option Span :=
  match op with
  | .Compose => Span.compose
  | .Meet => Span.meet

private def pairBudget (op : eval.Operation) (nil : Sym) : Span → Span → Nat :=
  match op with
  | .Compose => composeCost nil
  | .Meet => meetCost nil

private def rowBudget (op : eval.Operation) (nil : Sym) (a : Span) : List Span → Nat
  | [] => 0
  | b :: bs => pairBudget op nil a b + rowBudget op nil a bs

private def productBudget (op : eval.Operation) (nil : Sym) (bs : List Span) : List Span → Nat
  | [] => 0
  | a :: rest => rowBudget op nil a bs + productBudget op nil bs rest

private theorem row_spec (hnm : Function.Injective nm) (op : eval.Operation) (s : store.Store)
    {a : span.Span} {b : eval.Answers} {x : Span} {ys : List Span}
    (hi : Inv s) (ha : SpanAt nm s.nodes.val a x) (hb : AnswersAt nm s b ys)
    (hroom : Room s (rowBudget op (nm none) x ys)) :
    eval.row s op a b ⦃ out s' =>
      Inv s' ∧ Extends s s' ∧ AnswersAt nm s' out (ys.filterMap (combine op x)) ∧
        s'.ticks.val ≤ s.ticks.val + rowBudget op (nm none) x ys ⦄ := by
  cases hb with
  | nil =>
    rw [eval.row.eq_def, WP.spec_ok]
    exact ⟨hi, Extends.refl s, .nil, Nat.le_refl _⟩
  | @cons b bs y ys hy hys =>
    have hp : Room s (pairBudget op (nm none) x y) := hroom.mono (by rw [rowBudget]; omega)
    have runTail (s₁ : store.Store) (o : Option span.Span) (hi₁ : Inv s₁) (he₁ : Extends s s₁)
        (ho : OptSpanAt nm s₁.nodes.val o (combine op x y))
        (ht₁ : s₁.ticks.val ≤ s.ticks.val + pairBudget op (nm none) x y) :
        (do
          let (tail, s₂) ← eval.row s₁ op a bs
          match o with
          | none => ok (tail, s₂)
          | some r => ok (.Cons r tail, s₂)) ⦃ out s' =>
          Inv s' ∧ Extends s s' ∧ AnswersAt nm s' out ((y :: ys).filterMap (combine op x)) ∧
            s'.ticks.val ≤ s.ticks.val + rowBudget op (nm none) x (y :: ys) ⦄ := by
      have hr : Room s₁ (rowBudget op (nm none) x ys) := by
        unfold Room at hroom ⊢
        rw [rowBudget] at hroom
        omega
      step with row_spec hnm op s₁ hi₁ (ha.extends he₁) (hys.extends he₁) hr
        as ⟨tail, s₂, hi₂, he₂, htail, ht₂⟩
      have ht : s₂.ticks.val ≤ s.ticks.val + rowBudget op (nm none) x (y :: ys) := by
        rw [rowBudget]
        omega
      cases hh : combine op x y with
      | none =>
        cases o with
        | none =>
          simp only [WP.spec_ok]
          exact ⟨hi₂, he₁.trans he₂, by simpa [hh] using htail, ht⟩
        | some _ => simp [OptSpanAt, hh] at ho
      | some z =>
        cases o with
        | none => simp [OptSpanAt, hh] at ho
        | some r =>
          have hr : SpanAt nm s₁.nodes.val r z := by simpa [OptSpanAt, hh] using ho
          simp only [WP.spec_ok]
          exact ⟨hi₂, he₁.trans he₂, by simpa [hh] using AnswersAt.cons (hr.extends he₂) htail, ht⟩
    rw [eval.row.eq_def]
    cases op
    · step with compose_spec hnm s a b hi ha hy hp as ⟨pair, hi₁, he₁, ho, ht₁⟩
      obtain ⟨o, s₁⟩ := pair
      change WP.spec (Bind.bind (ok (s₁, o)) _) _
      rw [Aeneas.Std.bind_tc_ok]
      exact runTail s₁ o hi₁ he₁ ho ht₁
    · step with meet_spec hnm s a b hi ha hy hp as ⟨pair, hi₁, he₁, ho, ht₁⟩
      obtain ⟨o, s₁⟩ := pair
      change WP.spec (Bind.bind (ok (s₁, o)) _) _
      rw [Aeneas.Std.bind_tc_ok]
      exact runTail s₁ o hi₁ he₁ ho ht₁
termination_by ys.length

private theorem product_spec (hnm : Function.Injective nm) (op : eval.Operation) (s : store.Store)
    {a b : eval.Answers} {xs ys : List Span}
    (hi : Inv s) (ha : AnswersAt nm s a xs) (hb : AnswersAt nm s b ys)
    (hroom : Room s (productBudget op (nm none) ys xs)) :
    eval.product s op a b ⦃ out s' =>
      Inv s' ∧ Extends s s' ∧ AnswersAt nm s' out (xs.flatMap fun x => ys.filterMap (combine op x)) ∧
        s'.ticks.val ≤ s.ticks.val + productBudget op (nm none) ys xs ⦄ := by
  cases ha with
  | nil =>
    rw [eval.product, WP.spec_ok]
    exact ⟨hi, Extends.refl s, .nil, Nat.le_refl _⟩
  | @cons a rest x xs hx hxs =>
    rw [eval.product]
    have hrow : Room s (rowBudget op (nm none) x ys) := hroom.mono (by rw [productBudget]; omega)
    step with row_spec hnm op s hi hx hb hrow as ⟨head, s₁, hi₁, he₁, hhead, ht₁⟩
    have htail : Room s₁ (productBudget op (nm none) ys xs) := by
      unfold Room at hroom ⊢
      rw [productBudget] at hroom
      omega
    step with product_spec hnm op s₁ hi₁ (hxs.extends he₁) (hb.extends he₁) htail
      as ⟨tail, s₂, hi₂, he₂, hmem, ht₂⟩
    step with append_answers (hhead.extends he₂) hmem as ⟨out, hout⟩
    exact ⟨hi₂, he₁.trans he₂, hout, by rw [productBudget]; omega⟩
termination_by xs.length

/-- An upper bound used to exclude machine integer overflow in the verified arena. -/
def roundBudget (nil : Sym) (P : Program) (depth : Nat) (q : Rel) : Nat :=
  match q with
  | .zero | .span _ => 0
  | .or a b => roundBudget nil P depth a + roundBudget nil P depth b
  | .seq a b =>
    roundBudget nil P depth a + roundBudget nil P depth b +
      productBudget .Compose nil (Naive.round P depth b).1 (Naive.round P depth a).1
  | .and a b =>
    roundBudget nil P depth a + roundBudget nil P depth b +
      productBudget .Meet nil (Naive.round P depth b).1 (Naive.round P depth a).1
  | .conv a => roundBudget nil P depth a
  | .call n =>
    match depth with
    | 0 => 0
    | k + 1 => roundBudget nil P k (P.body n)
termination_by (depth, sizeOf q)

/-- The extracted Rust evaluator returns exactly the reference round's spans
and completion flag for the represented program and query. -/
theorem round_spec (hnm : Function.Injective nm) (s : store.Store)
    (defs : Slice eval.Expr) (P : Program) (depth : Usize) (q : Rel) (e : eval.Expr)
    (hi : Inv s) (hP : ProgramAt nm names s defs P) (hq : ExprAt nm names s e q)
    (hroom : Room s (roundBudget (nm none) P depth.val q)) :
    eval.round s defs depth e ⦃ result s' =>
      Inv s' ∧ Extends s s' ∧
      AnswersAt nm s' result.1 (Naive.round P depth.val q).1 ∧
      result.2 = (Naive.round P depth.val q).2 ∧
      s'.ticks.val ≤ s.ticks.val + roundBudget (nm none) P depth.val q ⦄ := by
  cases hq with
  | zero =>
    rw [eval.round, Naive.round, roundBudget, WP.spec_ok]
    exact ⟨hi, Extends.refl s, .nil, rfl, Nat.le_refl _⟩
  | span ha =>
    rw [eval.round, Naive.round, roundBudget, WP.spec_ok]
    exact ⟨hi, Extends.refl s, .cons ha .nil, rfl, Nat.le_refl _⟩
  | @or a b x y hx hy =>
    rw [eval.round, Naive.round, roundBudget]
    rw [roundBudget] at hroom
    have hxroom : Room s (roundBudget (nm none) P depth.val x) := hroom.mono (by omega)
    step with round_spec hnm s defs P depth x a hi hP hx hxroom
      as ⟨a', ac, s₁, hi₁, he₁, ha, hca, ht₁⟩
    have hyroom : Room s₁ (roundBudget (nm none) P depth.val y) := by
      unfold Room at hroom ⊢
      omega
    step with round_spec hnm s₁ defs P depth y b hi₁ (hP.extends he₁) (hy.extends he₁) hyroom
      as ⟨b', bc, s₂, hi₂, he₂, hb, hcb, ht₂⟩
    step with append_answers (ha.extends he₂) hb as ⟨out, hout⟩
    cases ac <;> simp only [Bool.false_eq_true, ite_false, ite_true, WP.spec_ok] <;>
      exact ⟨hi₂, he₁.trans he₂, hout, by rw [← hca, ← hcb]; rfl, by omega⟩
  | @seq a b x y hx hy =>
    rw [eval.round, Naive.round, roundBudget]
    rw [roundBudget] at hroom
    have hxroom : Room s (roundBudget (nm none) P depth.val x) := hroom.mono (by omega)
    step with round_spec hnm s defs P depth x a hi hP hx hxroom
      as ⟨a', ac, s₁, hi₁, he₁, ha, hca, ht₁⟩
    have hyroom : Room s₁ (roundBudget (nm none) P depth.val y) := by
      unfold Room at hroom ⊢
      omega
    step with round_spec hnm s₁ defs P depth y b hi₁ (hP.extends he₁) (hy.extends he₁) hyroom
      as ⟨b', bc, s₂, hi₂, he₂, hb, hcb, ht₂⟩
    have hprod : Room s₂ (productBudget .Compose (nm none)
        (Naive.round P depth.val y).1 (Naive.round P depth.val x).1) := by
      unfold Room at hroom ⊢
      omega
    step with product_spec hnm .Compose s₂ hi₂ (ha.extends he₂) hb hprod
      as ⟨out, s₃, hi₃, he₃, hout, ht₃⟩
    cases ac <;> simp only [Bool.false_eq_true, ite_false, ite_true, WP.spec_ok] <;>
      exact ⟨hi₃, he₁.trans (he₂.trans he₃), hout, by rw [← hca, ← hcb]; rfl, by omega⟩
  | @and a b x y hx hy =>
    rw [eval.round, Naive.round, roundBudget]
    rw [roundBudget] at hroom
    have hxroom : Room s (roundBudget (nm none) P depth.val x) := hroom.mono (by omega)
    step with round_spec hnm s defs P depth x a hi hP hx hxroom
      as ⟨a', ac, s₁, hi₁, he₁, ha, hca, ht₁⟩
    have hyroom : Room s₁ (roundBudget (nm none) P depth.val y) := by
      unfold Room at hroom ⊢
      omega
    step with round_spec hnm s₁ defs P depth y b hi₁ (hP.extends he₁) (hy.extends he₁) hyroom
      as ⟨b', bc, s₂, hi₂, he₂, hb, hcb, ht₂⟩
    have hprod : Room s₂ (productBudget .Meet (nm none)
        (Naive.round P depth.val y).1 (Naive.round P depth.val x).1) := by
      unfold Room at hroom ⊢
      omega
    step with product_spec hnm .Meet s₂ hi₂ (ha.extends he₂) hb hprod
      as ⟨out, s₃, hi₃, he₃, hout, ht₃⟩
    cases ac <;> simp only [Bool.false_eq_true, ite_false, ite_true, WP.spec_ok] <;>
      exact ⟨hi₃, he₁.trans (he₂.trans he₃), hout, by rw [← hca, ← hcb]; rfl, by omega⟩
  | @conv a x hx =>
    rw [eval.round, Naive.round, roundBudget]
    rw [roundBudget] at hroom
    step with round_spec hnm s defs P depth x a hi hP hx hroom
      as ⟨a', ac, s₁, hi₁, he₁, ha, hca, ht₁⟩
    step with converse_answers ha as ⟨out, hout⟩
    exact ⟨hi₁, he₁, hout, hca, ht₁⟩
  | call i =>
    rw [eval.round]
    split
    · have hz : depth.val = 0 := by scalar_tac
      rw [hz, Naive.round, roundBudget, WP.spec_ok]
      exact ⟨hi, Extends.refl s, .nil, rfl, Nat.le_refl _⟩
    · rename_i hne
      have hpos : 0 < depth.val := by scalar_tac
      dsimp only
      split
      · rename_i hbound
        have hlt : i.val < defs.val.length := by scalar_tac
        have hb := hP i.val
        rw [List.getElem?_eq_getElem hlt] at hb
        step with Usize.sub_spec (x := depth) (y := 1#usize) (by scalar_tac) as ⟨k, hk⟩
        step with Slice.index_usize_spec defs i hlt as ⟨body, he⟩
        subst body
        have hd : depth.val = k.val + 1 := by scalar_tac
        rw [hd, Naive.round, roundBudget]
        have hr : Room s (roundBudget (nm none) P k.val (P.body (names i.val))) := by
          rwa [hd, roundBudget] at hroom
        exact round_spec hnm s defs P k _ _ hi hP hb hr
      · rename_i hbound
        have hge : defs.val.length ≤ i.val := by scalar_tac
        have hb := hP i.val
        rw [List.getElem?_eq_none hge] at hb
        have hd : depth.val = (depth.val - 1) + 1 := by omega
        rw [hd, Naive.round, roundBudget, hb, Naive.round, roundBudget, WP.spec_ok]
        exact ⟨hi, Extends.refl s, .nil, rfl, Nat.le_refl _⟩
termination_by (depth.val, sizeOf q)

end RwLogVerified
