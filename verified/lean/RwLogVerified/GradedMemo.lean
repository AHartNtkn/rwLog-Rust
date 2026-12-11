import RwLogVerified.Graded

/-!
# Memoized source budgets

A completed cache entry retains the ordered list of symbolic derivations
for its budget. Restricting that list by grade answers a smaller request.
-/

open Aeneas Aeneas.Std Result

namespace RwLogVerified

open rwlog_core RwLog RwLog.Optimized

variable {nm : Option Nat → Sym} {names : Nat → Name}

theorem select_grade_spec {s : store.Store} {a : graded.GradedAnswers}
    {xs : List GradedSpan} (budget : Usize) (ha : GradedAnswersAt nm s a xs) :
    graded_memo.select_grade budget a ⦃ out =>
      GradedAnswersAt nm s out (selectGrade budget.val xs) ⦄ := by
  induction ha with
  | nil =>
    rw [graded_memo.select_grade, WP.spec_ok]
    exact .nil
  | @cons w a tail x xs hx hxs ih =>
    rw [graded_memo.select_grade]
    step with ih as ⟨tail', ht⟩
    by_cases h : w ≤ budget
    · have hv : w.val ≤ budget.val := by scalar_tac
      rw [ite_eq_left h, WP.spec_ok]
      simpa [selectGrade, hv] using GradedAnswersAt.cons hx ht
    · have hv : ¬ w.val ≤ budget.val := by scalar_tac
      rw [ite_eq_right h, WP.spec_ok]
      simpa [selectGrade, hv] using ht

theorem select_grade_graded_answers_spec {s : store.Store} {a : graded.GradedAnswers}
    {P : Program} {q : Rel} {hi : Usize} (lo : Usize) (hbound : lo.val ≤ hi.val)
    (ha : GradedAnswersAt nm s a (gradedAnswers P hi.val q)) :
    graded_memo.select_grade lo a ⦃ out =>
      GradedAnswersAt nm s out (gradedAnswers P lo.val q) ⦄ := by
  simpa only [selectGrade_gradedAnswers P lo.val hi.val q hbound] using
    select_grade_spec lo ha

/-- Every entry stores the exact graded result of the charged call. -/
inductive GradedMemoAt (nm : Option Nat → Sym) (names : Nat → Name)
    (s : store.Store) (P : Program) : graded_memo.CallMemo → Prop where
  | empty : GradedMemoAt nm names s P .Empty
  | entry {index budget : Usize} {out : graded.GradedAnswers} {tail : graded_memo.CallMemo} :
      GradedAnswersAt nm s out (gradedAnswers P budget.val (.call (names index.val))) →
      GradedMemoAt nm names s P tail →
      GradedMemoAt nm names s P (.Entry index budget out tail)

theorem GradedMemoAt.extends {s s' : store.Store} {P : Program} {memo : graded_memo.CallMemo}
    (h : GradedMemoAt nm names s P memo) (he : Extends s s') :
    GradedMemoAt nm names s' P memo := by
  induction h with
  | empty => exact .empty
  | entry h _ ih => exact .entry (h.extends he) ih

/-- A memo contains a completed call that can serve the requested budget. -/
def CanServeCall (index budget : Usize) : graded_memo.CallMemo → Prop
  | .Empty => False
  | .Entry i b _ tail => (i = index ∧ budget ≤ b) ∨ CanServeCall index budget tail

private def LookupCallAt (nm : Option Nat → Sym) (names : Nat → Name) (s : store.Store)
    (P : Program) (memo : graded_memo.CallMemo) (index budget : Usize) :
    Option graded.GradedAnswers → Prop
  | none => ¬ CanServeCall index budget memo
  | some out => CanServeCall index budget memo ∧
      GradedAnswersAt nm s out (gradedAnswers P budget.val (.call (names index.val)))

private theorem lookup_call_spec {s : store.Store} {P : Program} {memo : graded_memo.CallMemo}
    (h : GradedMemoAt nm names s P memo) (index budget : Usize) :
    graded_memo.lookup_call memo index budget ⦃ out =>
      LookupCallAt nm names s P memo index budget out ⦄ := by
  induction h with
  | empty =>
    rw [graded_memo.lookup_call, WP.spec_ok]
    simp [LookupCallAt, CanServeCall]
  | @entry i b answers tail hResult _ ih =>
    rw [graded_memo.lookup_call]
    by_cases hi : i = index
    · subst i
      rw [ite_eq_left rfl]
      by_cases hb : budget ≤ b
      · rw [ite_eq_left hb]
        have hbound : budget.val ≤ b.val := by scalar_tac
        step with select_grade_graded_answers_spec budget hbound hResult as ⟨out, hout⟩
        exact ⟨Or.inl ⟨rfl, hb⟩, hout⟩
      · rw [ite_eq_right hb]
        refine WP.spec_mono ih ?_
        intro out hout
        cases out with
        | none => simpa [LookupCallAt, CanServeCall, hb] using hout
        | some a => exact ⟨Or.inr hout.1, hout.2⟩
    · rw [ite_eq_right hi]
      refine WP.spec_mono ih ?_
      intro out hout
      cases out with
      | none => simpa [LookupCallAt, CanServeCall, hi] using hout
      | some a => exact ⟨Or.inr hout.1, hout.2⟩

/-- The cache keeps prior records. Each new entry is for a valid definition
and a positive budget that no existing entry can serve. -/
inductive GradedMemoGrows (definitions bound : Nat) :
    graded_memo.CallMemo → graded_memo.CallMemo → Prop where
  | refl (memo : graded_memo.CallMemo) : GradedMemoGrows definitions bound memo memo
  | insert {before after : graded_memo.CallMemo} {index budget : Usize}
      {out : graded.GradedAnswers} :
      GradedMemoGrows definitions bound before after →
      index.val < definitions → 0 < budget.val → budget.val ≤ bound →
      (¬ CanServeCall index budget after) →
      GradedMemoGrows definitions bound before (.Entry index budget out after)

theorem GradedMemoGrows.trans {definitions bound : Nat} {a b c : graded_memo.CallMemo}
    (left : GradedMemoGrows definitions bound a b) (right : GradedMemoGrows definitions bound b c) :
    GradedMemoGrows definitions bound a c := by
  induction right with
  | refl => exact left
  | insert _ hi hb hbound hf ih => exact .insert ih hi hb hbound hf

theorem GradedMemoGrows.weakenBound {definitions bound larger : Nat}
    {a b : graded_memo.CallMemo}
    (h : GradedMemoGrows definitions bound a b) (hle : bound ≤ larger) :
    GradedMemoGrows definitions larger a b := by
  induction h with
  | refl => exact .refl _
  | insert _ hi hb hbound hf ih => exact .insert ih hi hb (hbound.trans hle) hf

theorem GradedMemoGrows.preserves {definitions bound : Nat} {a b : graded_memo.CallMemo}
    {index budget : Usize} (h : GradedMemoGrows definitions bound a b)
    (ha : CanServeCall index budget a) : CanServeCall index budget b := by
  induction h with
  | refl => exact ha
  | insert _ _ _ _ _ ih => exact Or.inr ih

theorem GradedMemoGrows.served_before_or_bounded {definitions bound : Nat}
    {a b : graded_memo.CallMemo} {index budget : Usize}
    (h : GradedMemoGrows definitions bound a b) (hb : CanServeCall index budget b) :
    CanServeCall index budget a ∨ budget.val ≤ bound := by
  induction h with
  | refl => exact Or.inl hb
  | insert _ _ _ hbound _ ih =>
    rcases hb with ⟨_, hle⟩ | ht
    · exact Or.inr ((by scalar_tac : budget.val ≤ _).trans hbound)
    · exact ih ht

/-- The extracted evaluator preserves cached derivations and adds exact results
for newly explored calls. Its arena work is bounded by uncached evaluation. -/
theorem run_graded_memo_spec (hnm : Function.Injective nm) (s : store.Store)
    (defs : Slice eval.Expr) (P : Program) (budget : Usize) (q : Rel) (e : eval.Expr)
    (memo : graded_memo.CallMemo) (hi : Inv s) (hP : ProgramAt nm names s defs P)
    (hq : ExprAt nm names s e q) (hm : GradedMemoAt nm names s P memo)
    (hroom : Room s (gradedBudget (nm none) P budget.val q)) :
    graded_memo.run s defs budget e memo ⦃ result s' =>
      Inv s' ∧ Extends s s' ∧ GradedAnswersAt nm s' result.1 (gradedAnswers P budget.val q) ∧
      GradedMemoAt nm names s' P result.2 ∧
      GradedMemoGrows defs.val.length budget.val memo result.2 ∧
      s'.ticks.val ≤ s.ticks.val + gradedBudget (nm none) P budget.val q ⦄ := by
  cases hq with
  | zero =>
    rw [graded_memo.run, gradedAnswers, gradedBudget, WP.spec_ok]
    exact ⟨hi, Extends.refl s, .nil, hm, .refl memo, Nat.le_refl _⟩
  | span ha =>
    rw [graded_memo.run, gradedAnswers, gradedBudget]
    split
    · have h0 : ¬1 ≤ budget.val := by scalar_tac
      rw [ite_eq_right h0, WP.spec_ok]
      exact ⟨hi, Extends.refl s, .nil, hm, .refl memo, Nat.le_refl _⟩
    · have h1 : 1 ≤ budget.val := by scalar_tac
      rw [ite_eq_left h1, WP.spec_ok]
      have hw : (1#usize).val = 1 := by scalar_tac
      exact ⟨hi, Extends.refl s, by simpa only [hw] using GradedAnswersAt.cons (w := 1#usize) ha .nil,
        hm, .refl memo, Nat.le_refl _⟩
  | @or a b x y hx hy =>
    rw [graded_memo.run, gradedAnswers, gradedBudget]
    rw [gradedBudget] at hroom
    have hxroom : Room s (gradedBudget (nm none) P budget.val x) := hroom.mono (by omega)
    step with run_graded_memo_spec hnm s defs P budget x a memo hi hP hx hm hxroom
      as ⟨a', m₁, s₁, hi₁, he₁, ha, hm₁, hg₁, ht₁⟩
    have hyroom : Room s₁ (gradedBudget (nm none) P budget.val y) := by
      unfold Room at hroom ⊢
      omega
    step with run_graded_memo_spec hnm s₁ defs P budget y b m₁ hi₁ (hP.extends he₁)
      (hy.extends he₁) hm₁ hyroom as ⟨b', m₂, s₂, hi₂, he₂, hb, hm₂, hg₂, ht₂⟩
    step with graded_append_spec (ha.extends he₂) hb as ⟨out, hout⟩
    exact ⟨hi₂, he₁.trans he₂, hout, hm₂, hg₁.trans hg₂, by omega⟩
  | @seq a b x y hx hy =>
    rw [graded_memo.run, gradedAnswers, gradedBudget]
    rw [gradedBudget] at hroom
    have hxroom : Room s (gradedBudget (nm none) P budget.val x) := hroom.mono (by omega)
    step with run_graded_memo_spec hnm s defs P budget x a memo hi hP hx hm hxroom
      as ⟨a', m₁, s₁, hi₁, he₁, ha, hm₁, hg₁, ht₁⟩
    have hyroom : Room s₁ (gradedBudget (nm none) P budget.val y) := by
      unfold Room at hroom ⊢
      omega
    step with run_graded_memo_spec hnm s₁ defs P budget y b m₁ hi₁ (hP.extends he₁)
      (hy.extends he₁) hm₁ hyroom as ⟨b', m₂, s₂, hi₂, he₂, hb, hm₂, hg₂, ht₂⟩
    have hprod : Room s₂ (gradeProductBudget .Compose (nm none) budget.val
        (gradedAnswers P budget.val y) (gradedAnswers P budget.val x)) := by
      unfold Room at hroom ⊢
      omega
    step with grade_product_spec hnm .Compose s₂ budget hi₂ (ha.extends he₂) hb hprod
      as ⟨out, s₃, hi₃, he₃, hout, ht₃⟩
    exact ⟨hi₃, he₁.trans (he₂.trans he₃), hout, hm₂.extends he₃, hg₁.trans hg₂, by omega⟩
  | @and a b x y hx hy =>
    rw [graded_memo.run, gradedAnswers, gradedBudget]
    rw [gradedBudget] at hroom
    have hxroom : Room s (gradedBudget (nm none) P budget.val x) := hroom.mono (by omega)
    step with run_graded_memo_spec hnm s defs P budget x a memo hi hP hx hm hxroom
      as ⟨a', m₁, s₁, hi₁, he₁, ha, hm₁, hg₁, ht₁⟩
    have hyroom : Room s₁ (gradedBudget (nm none) P budget.val y) := by
      unfold Room at hroom ⊢
      omega
    step with run_graded_memo_spec hnm s₁ defs P budget y b m₁ hi₁ (hP.extends he₁)
      (hy.extends he₁) hm₁ hyroom as ⟨b', m₂, s₂, hi₂, he₂, hb, hm₂, hg₂, ht₂⟩
    have hprod : Room s₂ (gradeProductBudget .Meet (nm none) budget.val
        (gradedAnswers P budget.val y) (gradedAnswers P budget.val x)) := by
      unfold Room at hroom ⊢
      omega
    step with grade_product_spec hnm .Meet s₂ budget hi₂ (ha.extends he₂) hb hprod
      as ⟨out, s₃, hi₃, he₃, hout, ht₃⟩
    exact ⟨hi₃, he₁.trans (he₂.trans he₃), hout, hm₂.extends he₃, hg₁.trans hg₂, by omega⟩
  | @conv a x hx =>
    rw [graded_memo.run, gradedAnswers, gradedBudget]
    rw [gradedBudget] at hroom
    step with run_graded_memo_spec hnm s defs P budget x a memo hi hP hx hm hroom
      as ⟨a', m₁, s₁, hi₁, he₁, ha, hm₁, hg₁, ht₁⟩
    step with graded_converse_spec ha as ⟨out, hout⟩
    exact ⟨hi₁, he₁, hout, hm₁, hg₁, ht₁⟩
  | call i =>
    rw [graded_memo.run]
    split
    · have hz : budget.val = 0 := by scalar_tac
      rw [hz, gradedAnswers, gradedBudget, WP.spec_ok]
      exact ⟨hi, Extends.refl s, .nil, hm, .refl memo, Nat.le_refl _⟩
    · have hpos : 0 < budget.val := by scalar_tac
      dsimp only
      split
      · have hge : defs.val.length ≤ i.val := by scalar_tac
        have hb := hP i.val
        rw [List.getElem?_eq_none hge] at hb
        have hd : budget.val = (budget.val - 1) + 1 := by omega
        rw [hd, gradedAnswers, gradedBudget, hb, gradedAnswers, gradedBudget, WP.spec_ok]
        exact ⟨hi, Extends.refl s, .nil, hm, .refl memo, Nat.le_refl _⟩
      · have hlt : i.val < defs.val.length := by scalar_tac
        step with lookup_call_spec hm i budget as ⟨found, hfound⟩
        cases found with
        | some hit =>
          rw [WP.spec_ok]
          exact ⟨hi, Extends.refl s, hfound.2, hm, .refl memo, Nat.le_add_right _ _⟩
        | none =>
          have hb := hP i.val
          rw [List.getElem?_eq_getElem hlt] at hb
          step with Usize.sub_spec (x := budget) (y := 1#usize) (by scalar_tac) as ⟨k, hk⟩
          step with Slice.index_usize_spec defs i hlt as ⟨body, he⟩
          subst body
          have hd : budget.val = k.val + 1 := by scalar_tac
          have hr : Room s (gradedBudget (nm none) P k.val (P.body (names i.val))) := by
            rwa [hd, gradedBudget] at hroom
          step with run_graded_memo_spec hnm s defs P k _ _ memo hi hP hb hm hr
            as ⟨out, m₁, s₁, hi₁, he₁, hout, hm₁, hg₁, ht⟩
          have hfit : ∀ x ∈ gradedAnswers P k.val (P.body (names i.val)), x.1 < budget.val :=
            fun x hx => by
              have hgrade := grades_fit P k.val _ x hx
              omega
          step with charge_call_spec budget hout hfit as ⟨shifted, hshifted⟩
          have hexact : GradedAnswersAt nm s₁ shifted
              (gradedAnswers P budget.val (.call (names i.val))) := by
            rwa [hd, gradedAnswers]
          step with select_grade_graded_answers_spec budget (Nat.le_refl _) hexact as ⟨stored, hstored⟩
          have hfresh : ¬ CanServeCall i budget m₁ := by
            intro hserve
            rcases hg₁.served_before_or_bounded hserve with hold | hle
            · exact hfound hold
            · omega
          have hg : GradedMemoGrows defs.val.length budget.val memo
              (.Entry i budget stored m₁) :=
            .insert (hg₁.weakenBound (by omega)) hlt hpos (Nat.le_refl _) hfresh
          refine ⟨hi₁, he₁, hexact, .entry hstored hm₁, hg, ?_⟩
          rwa [hd, gradedBudget]
termination_by (budget.val, sizeOf q)

/-- A completed root stores the exact graded list at its recorded budget. -/
def GradedRootAt (nm : Option Nat → Sym) (s : store.Store) (P : Program) (q : Rel) :
    Option (Usize × graded.GradedAnswers) → Prop
  | none => True
  | some (b, out) => GradedAnswersAt nm s out (gradedAnswers P b.val q)

/-- A completed root can serve any request up to its recorded budget. -/
def CanServeRoot (budget : Usize) : Option (Usize × graded.GradedAnswers) → Prop
  | none => False
  | some (cached, _) => budget ≤ cached

private def LookupRootAt (nm : Option Nat → Sym) (s : store.Store)
    (P : Program) (q : Rel) (root : Option (Usize × graded.GradedAnswers)) (budget : Usize) :
    Option graded.GradedAnswers → Prop
  | none => ¬ CanServeRoot budget root
  | some out => CanServeRoot budget root ∧
      GradedAnswersAt nm s out (gradedAnswers P budget.val q)

private theorem lookup_root_spec {s : store.Store} {P : Program} {q : Rel}
    {root : Option (Usize × graded.GradedAnswers)} (h : GradedRootAt nm s P q root)
    (budget : Usize) :
    graded_memo.lookup_root root budget ⦃ out => LookupRootAt nm s P q root budget out ⦄ := by
  cases root with
  | none =>
    rw [graded_memo.lookup_root, WP.spec_ok]
    simp [LookupRootAt, CanServeRoot]
  | some record =>
    obtain ⟨cached, out⟩ := record
    rw [graded_memo.lookup_root]
    change (if budget ≤ cached then do
      let selected ← graded_memo.select_grade budget out
      ok (some selected)
    else ok none) ⦃ result => LookupRootAt nm s P q (some (cached, out)) budget result ⦄
    by_cases hbound : budget ≤ cached
    · rw [ite_eq_left hbound]
      have hle : budget.val ≤ cached.val := by scalar_tac
      step with select_grade_graded_answers_spec budget hle h as ⟨out', hout⟩
      exact ⟨hbound, hout⟩
    · rw [ite_eq_right hbound, WP.spec_ok]
      exact hbound

/-- The arena, the immutable program and query, and both memo tables have a
single interpretation across successive requests. -/
structure GradedUnfoldingAt (nm : Option Nat → Sym) (names : Nat → Name)
    (P : Program) (q : Rel) (session : graded_memo.GradedUnfolding) : Prop where
  arena : Inv session.arena
  definitions : ProgramAt nm names session.arena session.definitions.deref P
  query : ExprAt nm names session.arena session.query q
  root : GradedRootAt nm session.arena P q session.root
  calls : GradedMemoAt nm names session.arena P session.calls

theorem graded_unfolding_new_spec (s : store.Store) (defs : alloc.vec.Vec eval.Expr)
    (P : Program) (q : Rel) (e : eval.Expr)
    (hi : Inv s) (hP : ProgramAt nm names s defs.deref P) (hq : ExprAt nm names s e q) :
    graded_memo.GradedUnfolding.new s defs e ⦃ session =>
      GradedUnfoldingAt nm names P q session ∧
      session.arena = s ∧ session.definitions = defs ∧ session.query = e ∧
      session.root = none ∧ session.calls = .Empty ⦄ := by
  rw [graded_memo.GradedUnfolding.new, WP.spec_ok]
  exact ⟨⟨hi, hP, hq, trivial, .empty⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- A cached root request needs only the root derivations. A hit
leaves the entire session, including its arena, unchanged. -/
theorem graded_unfolding_evaluate_hit_spec {session : graded_memo.GradedUnfolding}
    {P : Program} {q : Rel} (budget : Usize)
    (hr : GradedRootAt nm session.arena P q session.root)
    (hready : CanServeRoot budget session.root) :
    graded_memo.GradedUnfolding.evaluate session budget ⦃ out next =>
      next = session ∧ GradedAnswersAt nm next.arena out (gradedAnswers P budget.val q) ⦄ := by
  rw [graded_memo.GradedUnfolding.evaluate]
  step with lookup_root_spec hr budget as ⟨found, hfound⟩
  cases found with
  | none => exact (hfound hready).elim
  | some hit =>
    rw [WP.spec_ok]
    exact ⟨rfl, hfound.2⟩

/-- A memoized request returns exactly the symbolic source level. Cache hits
preserve the whole session and need no additional room in the term arena.
A miss stores a new largest budget and keeps every earlier call record. -/
theorem graded_unfolding_evaluate_spec (hnm : Function.Injective nm)
    (session : graded_memo.GradedUnfolding) (P : Program) (budget : Usize) (q : Rel)
    (hs : GradedUnfoldingAt nm names P q session)
    (hroom : ¬ CanServeRoot budget session.root →
      Room session.arena (gradedBudget (nm none) P budget.val q)) :
    graded_memo.GradedUnfolding.evaluate session budget ⦃ out next =>
      GradedUnfoldingAt nm names P q next ∧
      next.definitions = session.definitions ∧ next.query = session.query ∧
      Extends session.arena next.arena ∧
      GradedAnswersAt nm next.arena out (gradedAnswers P budget.val q) ∧
      rustGradedPairs nm next.arena P.sorts.interp out = levelPairs P budget.val q ∧
      (CanServeRoot budget session.root → next = session) ∧
      (¬ CanServeRoot budget session.root → ∃ stored, next.root = some (budget, stored)) ∧
      CanServeRoot budget next.root ∧
      GradedMemoGrows session.definitions.deref.val.length budget.val session.calls next.calls ∧
      next.arena.ticks.val ≤ session.arena.ticks.val + gradedBudget (nm none) P budget.val q ⦄ := by
  rw [graded_memo.GradedUnfolding.evaluate]
  step with lookup_root_spec hs.root budget as ⟨found, hfound⟩
  cases found with
  | some hit =>
    rw [WP.spec_ok]
    exact ⟨hs, rfl, rfl, Extends.refl _, hfound.2, hfound.2.pairs_eq _,
      fun _ => rfl, fun hn => (hn hfound.1).elim, hfound.1, .refl _, Nat.le_add_right _ _⟩
  | none =>
    step with run_graded_memo_spec hnm session.arena session.definitions.deref P budget q
      session.query session.calls hs.arena hs.definitions hs.query hs.calls (hroom hfound)
      as ⟨out, calls, arena, hi, he, ha, hm, hg, ht⟩
    step with select_grade_graded_answers_spec budget (Nat.le_refl _) ha as ⟨stored, hstored⟩
    have hserve : CanServeRoot budget (some (budget, stored)) := le_rfl
    exact ⟨⟨hi, hs.definitions.extends he, hs.query.extends he, hstored, hm⟩,
      he, ha, ha.pairs_eq _, fun hy => (hfound hy).elim, fun _ => ⟨stored, rfl⟩,
      hserve, hg, ht⟩

end RwLogVerified
