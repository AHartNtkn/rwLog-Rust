import RwLogVerified.Eval

/-!
# Memoized unfolding

The cache is local to a fixed program and relates each stored result to
the reference round for its call and its requested depth. Growth of the
term arena preserves this interpretation.
-/

open Aeneas Aeneas.Std Result

namespace RwLogVerified

open rwlog_core RwLog

variable {nm : Option Nat → Sym} {names : Nat → Name}

/-- The exact result of a cached call. -/
private def cachedRound (names : Nat → Name) (P : Program) (index depth : Usize) :
    List Span × Bool :=
  Naive.round P depth.val (.call (names index.val))

/-- An answer and completion flag have their reference interpretation. -/
private def ResultAt (nm : Option Nat → Sym) (s : store.Store) (result : eval.Answers × Bool)
    (reference : List Span × Bool) : Prop :=
  AnswersAt nm s result.1 reference.1 ∧ result.2 = reference.2

/-- Cache entries are scoped to the fixed program, name map, and term arena. -/
inductive MemoAt (nm : Option Nat → Sym) (names : Nat → Name) (s : store.Store) (P : Program) :
    eval.Memo → Prop where
  | empty : MemoAt nm names s P .Empty
  | entry {index depth : Usize} {answers : eval.Answers} {closed : Bool} {tail : eval.Memo} :
      ResultAt nm s (answers, closed) (cachedRound names P index depth) →
      MemoAt nm names s P tail → MemoAt nm names s P (.Entry index depth answers closed tail)

theorem MemoAt.extends {s s' : store.Store} {P : Program} {memo : eval.Memo}
    (h : MemoAt nm names s P memo) (he : Extends s s') : MemoAt nm names s' P memo := by
  induction h with
  | empty => exact .empty
  | entry h _ ih => exact .entry ⟨h.1.extends he, h.2⟩ ih

/-- Whether the cache has a record for a given call and requested depth. -/
def MemoHasKey (index depth : Usize) : eval.Memo → Prop
  | .Empty => False
  | .Entry i d _ _ tail => (index = i ∧ depth = d) ∨ MemoHasKey index depth tail

/-- A round preserves its cache entries and prepends only fresh, in-range
definition/depth keys. The depth bound applies to newly inserted keys. -/
inductive MemoGrows (definitions bound : Nat) : eval.Memo → eval.Memo → Prop where
  | refl (memo : eval.Memo) : MemoGrows definitions bound memo memo
  | insert {before after : eval.Memo} {index depth : Usize}
      {answers : eval.Answers} {closed : Bool} :
      MemoGrows definitions bound before after →
      index.val < definitions →
      0 < depth.val →
      depth.val ≤ bound →
      (¬ MemoHasKey index depth after) →
      MemoGrows definitions bound before (.Entry index depth answers closed after)

theorem MemoGrows.trans {definitions bound : Nat} {a b c : eval.Memo}
    (left : MemoGrows definitions bound a b) (right : MemoGrows definitions bound b c) :
    MemoGrows definitions bound a c := by
  induction right with
  | refl => exact left
  | insert _ hi hd hb hf ih => exact .insert ih hi hd hb hf

theorem MemoGrows.weakenBound {definitions bound larger : Nat} {a b : eval.Memo}
    (h : MemoGrows definitions bound a b) (hle : bound ≤ larger) :
    MemoGrows definitions larger a b := by
  induction h with
  | refl => exact .refl _
  | insert _ hi hd hb hf ih => exact .insert ih hi hd (hb.trans hle) hf

theorem MemoGrows.key_preserved {definitions bound : Nat} {a b : eval.Memo} {i d : Usize}
    (h : MemoGrows definitions bound a b) (hkey : MemoHasKey i d a) :
    MemoHasKey i d b := by
  induction h with
  | refl => exact hkey
  | insert _ _ _ _ _ ih => exact Or.inr ih

theorem MemoGrows.key_old_or_bounded {definitions bound : Nat} {a b : eval.Memo} {i d : Usize}
    (h : MemoGrows definitions bound a b) (hkey : MemoHasKey i d b) :
    MemoHasKey i d a ∨ (i.val < definitions ∧ 0 < d.val ∧ d.val ≤ bound) := by
  induction h with
  | refl => exact Or.inl hkey
  | insert _ hi hd hb _ ih =>
    rcases hkey with ⟨he, hf⟩ | ht
    · exact Or.inr (by simpa only [he, hf] using And.intro hi (And.intro hd hb))
    · exact ih ht

private theorem copy_answers_spec {s : store.Store} {a : eval.Answers} {xs : List Span}
    (h : AnswersAt nm s a xs) :
    eval.copy_answers a ⦃ out => AnswersAt nm s out xs ⦄ := by
  induction h with
  | nil =>
    rw [eval.copy_answers, WP.spec_ok]
    exact .nil
  | cons hx _ ih =>
    rw [eval.copy_answers]
    step with ih as ⟨tail, ht⟩
    exact .cons hx ht

private def LookupAt (nm : Option Nat → Sym) (names : Nat → Name) (s : store.Store)
    (P : Program) (memo : eval.Memo) (index depth : Usize) :
    Option (eval.Answers × Bool) → Prop
  | none => ¬ MemoHasKey index depth memo
  | some result => MemoHasKey index depth memo ∧
      ResultAt nm s result (cachedRound names P index depth)

private theorem lookup_memo_spec {s : store.Store} {P : Program} {memo : eval.Memo}
    (h : MemoAt nm names s P memo) (index depth : Usize) :
    eval.lookup memo index depth ⦃ out => LookupAt nm names s P memo index depth out ⦄ := by
  induction h with
  | empty =>
    rw [eval.lookup, WP.spec_ok]
    simp [LookupAt, MemoHasKey]
  | @entry i d answers closed tail hResult _ ih =>
    rw [eval.lookup]
    by_cases hi : i = index
    · subst i
      rw [ite_eq_left rfl]
      by_cases hd : d = depth
      · subst d
        rw [ite_eq_left rfl]
        step with copy_answers_spec hResult.1 as ⟨copy, hcopy⟩
        exact ⟨Or.inl ⟨rfl, rfl⟩, hcopy, hResult.2⟩
      · rw [ite_eq_right hd]
        refine WP.spec_mono ih ?_
        intro out hout
        cases out with
        | none => simpa [LookupAt, MemoHasKey, Ne.symm hd] using hout
        | some r => exact ⟨Or.inr hout.1, hout.2⟩
    · rw [ite_eq_right hi]
      refine WP.spec_mono ih ?_
      intro out hout
      cases out with
      | none => simpa [LookupAt, MemoHasKey, Ne.symm hi] using hout
      | some r => exact ⟨Or.inr hout.1, hout.2⟩

/-- The internal evaluator preserves result meaning and cache integrity.
Every insertion records a key absent before the insertion. -/
theorem run_memoized_spec (hnm : Function.Injective nm) (s : store.Store)
    (defs : Slice eval.Expr) (P : Program) (depth : Usize) (q : Rel) (e : eval.Expr)
    (memo : eval.Memo) (hi : Inv s) (hP : ProgramAt nm names s defs P)
    (hq : ExprAt nm names s e q) (hm : MemoAt nm names s P memo)
    (hroom : Room s (roundBudget (nm none) P depth.val q)) :
    eval.run_memoized s defs depth e memo ⦃ result s' =>
      Inv s' ∧ Extends s s' ∧
      AnswersAt nm s' result.1 (Naive.round P depth.val q).1 ∧
      result.2.1 = (Naive.round P depth.val q).2 ∧
      MemoAt nm names s' P result.2.2 ∧
      MemoGrows defs.val.length depth.val memo result.2.2 ∧
      s'.ticks.val ≤ s.ticks.val + roundBudget (nm none) P depth.val q ⦄ := by
  cases hq with
  | zero =>
    rw [eval.run_memoized, Naive.round, roundBudget, WP.spec_ok]
    exact ⟨hi, Extends.refl s, .nil, rfl, hm, .refl memo, Nat.le_refl _⟩
  | span ha =>
    rw [eval.run_memoized, Naive.round, roundBudget, WP.spec_ok]
    exact ⟨hi, Extends.refl s, .cons ha .nil, rfl, hm, .refl memo, Nat.le_refl _⟩
  | @or a b x y hx hy =>
    rw [eval.run_memoized, Naive.round, roundBudget]
    rw [roundBudget] at hroom
    have hxroom : Room s (roundBudget (nm none) P depth.val x) := hroom.mono (by omega)
    step with run_memoized_spec hnm s defs P depth x a memo hi hP hx hm hxroom
      as ⟨a', ac, m₁, s₁, hi₁, he₁, ha, hca, hm₁, hg₁, ht₁⟩
    have hyroom : Room s₁ (roundBudget (nm none) P depth.val y) := by
      unfold Room at hroom ⊢
      omega
    step with run_memoized_spec hnm s₁ defs P depth y b m₁ hi₁ (hP.extends he₁)
      (hy.extends he₁) hm₁ hyroom as ⟨b', bc, m₂, s₂, hi₂, he₂, hb, hcb, hm₂, hg₂, ht₂⟩
    step with append_answers (ha.extends he₂) hb as ⟨out, hout⟩
    cases ac <;> simp only [Bool.false_eq_true, ite_false, ite_true, WP.spec_ok] <;>
      exact ⟨hi₂, he₁.trans he₂, hout, by rw [← hca, ← hcb]; rfl, hm₂, hg₁.trans hg₂, by omega⟩
  | @seq a b x y hx hy =>
    rw [eval.run_memoized, Naive.round, roundBudget]
    rw [roundBudget] at hroom
    have hxroom : Room s (roundBudget (nm none) P depth.val x) := hroom.mono (by omega)
    step with run_memoized_spec hnm s defs P depth x a memo hi hP hx hm hxroom
      as ⟨a', ac, m₁, s₁, hi₁, he₁, ha, hca, hm₁, hg₁, ht₁⟩
    have hyroom : Room s₁ (roundBudget (nm none) P depth.val y) := by
      unfold Room at hroom ⊢
      omega
    step with run_memoized_spec hnm s₁ defs P depth y b m₁ hi₁ (hP.extends he₁)
      (hy.extends he₁) hm₁ hyroom as ⟨b', bc, m₂, s₂, hi₂, he₂, hb, hcb, hm₂, hg₂, ht₂⟩
    have hprod : Room s₂ (productBudget .Compose (nm none)
        (Naive.round P depth.val y).1 (Naive.round P depth.val x).1) := by
      unfold Room at hroom ⊢
      omega
    step with product_spec hnm .Compose s₂ hi₂ (ha.extends he₂) hb hprod
      as ⟨out, s₃, hi₃, he₃, hout, ht₃⟩
    cases ac <;> simp only [Bool.false_eq_true, ite_false, ite_true, WP.spec_ok] <;>
      exact ⟨hi₃, he₁.trans (he₂.trans he₃), hout, by rw [← hca, ← hcb]; rfl,
        hm₂.extends he₃, hg₁.trans hg₂, by omega⟩
  | @and a b x y hx hy =>
    rw [eval.run_memoized, Naive.round, roundBudget]
    rw [roundBudget] at hroom
    have hxroom : Room s (roundBudget (nm none) P depth.val x) := hroom.mono (by omega)
    step with run_memoized_spec hnm s defs P depth x a memo hi hP hx hm hxroom
      as ⟨a', ac, m₁, s₁, hi₁, he₁, ha, hca, hm₁, hg₁, ht₁⟩
    have hyroom : Room s₁ (roundBudget (nm none) P depth.val y) := by
      unfold Room at hroom ⊢
      omega
    step with run_memoized_spec hnm s₁ defs P depth y b m₁ hi₁ (hP.extends he₁)
      (hy.extends he₁) hm₁ hyroom as ⟨b', bc, m₂, s₂, hi₂, he₂, hb, hcb, hm₂, hg₂, ht₂⟩
    have hprod : Room s₂ (productBudget .Meet (nm none)
        (Naive.round P depth.val y).1 (Naive.round P depth.val x).1) := by
      unfold Room at hroom ⊢
      omega
    step with product_spec hnm .Meet s₂ hi₂ (ha.extends he₂) hb hprod
      as ⟨out, s₃, hi₃, he₃, hout, ht₃⟩
    cases ac <;> simp only [Bool.false_eq_true, ite_false, ite_true, WP.spec_ok] <;>
      exact ⟨hi₃, he₁.trans (he₂.trans he₃), hout, by rw [← hca, ← hcb]; rfl,
        hm₂.extends he₃, hg₁.trans hg₂, by omega⟩
  | @conv a x hx =>
    rw [eval.run_memoized, Naive.round, roundBudget]
    rw [roundBudget] at hroom
    step with run_memoized_spec hnm s defs P depth x a memo hi hP hx hm hroom
      as ⟨a', ac, m₁, s₁, hi₁, he₁, ha, hca, hm₁, hg₁, ht₁⟩
    step with converse_answers ha as ⟨out, hout⟩
    exact ⟨hi₁, he₁, hout, hca, hm₁, hg₁, ht₁⟩
  | call i =>
    rw [eval.run_memoized]
    split
    · have hz : depth.val = 0 := by scalar_tac
      rw [hz, Naive.round, roundBudget, WP.spec_ok]
      exact ⟨hi, Extends.refl s, .nil, rfl, hm, .refl memo, Nat.le_refl _⟩
    · have hpos : 0 < depth.val := by scalar_tac
      dsimp only
      split
      · rename_i hbound
        have hge : defs.val.length ≤ i.val := by scalar_tac
        have hb := hP i.val
        rw [List.getElem?_eq_none hge] at hb
        have hd : depth.val = (depth.val - 1) + 1 := by omega
        rw [hd, Naive.round, roundBudget, hb, Naive.round, roundBudget, WP.spec_ok]
        exact ⟨hi, Extends.refl s, .nil, rfl, hm, .refl memo, Nat.le_refl _⟩
      · rename_i hbound
        have hlt : i.val < defs.val.length := by scalar_tac
        step with lookup_memo_spec hm i depth as ⟨found, hfound⟩
        cases found with
        | some hit =>
          obtain ⟨aspan, closed⟩ := hit
          change WP.spec (ok ((aspan, closed, memo), s)) _
          rw [WP.spec_ok]
          exact ⟨hi, Extends.refl s, hfound.2.1, hfound.2.2, hm, .refl memo, Nat.le_add_right _ _⟩
        | none =>
          have hb := hP i.val
          rw [List.getElem?_eq_getElem hlt] at hb
          step with Usize.sub_spec (x := depth) (y := 1#usize) (by scalar_tac) as ⟨k, hk⟩
          step with Slice.index_usize_spec defs i hlt as ⟨body, he⟩
          subst body
          have hd : depth.val = k.val + 1 := by scalar_tac
          have hr : Room s (roundBudget (nm none) P k.val (P.body (names i.val))) := by
            rwa [hd, roundBudget] at hroom
          step with run_memoized_spec hnm s defs P k _ _ memo hi hP hb hm hr
            as ⟨out, closed, m₁, s₁, hi₁, he₁, hout, hclosed, hm₁, hg₁, ht⟩
          step with copy_answers_spec hout as ⟨copy, hcopy⟩
          have hentry : ResultAt nm s₁ (copy, closed) (cachedRound names P i depth) := by
            simp only [ResultAt, cachedRound, hd, Naive.round]
            exact ⟨hcopy, hclosed⟩
          have hfresh : ¬ MemoHasKey i depth m₁ := by
            intro hkey
            rcases hg₁.key_old_or_bounded hkey with hold | ⟨_, _, hle⟩
            · exact hfound hold
            · omega
          have hg : MemoGrows defs.val.length depth.val memo
              (.Entry i depth copy closed m₁) :=
            .insert (hg₁.weakenBound (by omega)) hlt hpos (Nat.le_refl _) hfresh
          rw [hd, Naive.round, roundBudget]
          exact ⟨hi₁, he₁, hout, hclosed, .entry hentry hm₁, by simpa only [hd] using hg, ht⟩
termination_by (depth.val, sizeOf q)

/-- A memoized Rust round returns exactly the reference round's spans and
completion flag, within the same arena budget as uncached unfolding. -/
theorem memoized_round_spec (hnm : Function.Injective nm) (s : store.Store)
    (defs : Slice eval.Expr) (P : Program) (depth : Usize) (q : Rel) (e : eval.Expr)
    (hi : Inv s) (hP : ProgramAt nm names s defs P) (hq : ExprAt nm names s e q)
    (hroom : Room s (roundBudget (nm none) P depth.val q)) :
    eval.memoized_round s defs depth e ⦃ result s' =>
      Inv s' ∧ Extends s s' ∧
      AnswersAt nm s' result.1 (Naive.round P depth.val q).1 ∧
      result.2 = (Naive.round P depth.val q).2 ∧
      s'.ticks.val ≤ s.ticks.val + roundBudget (nm none) P depth.val q ⦄ := by
  rw [eval.memoized_round]
  step with run_memoized_spec hnm s defs P depth q e .Empty hi hP hq .empty hroom
    as ⟨out, closed, _, s', hi', he, ha, hc, _, _, ht⟩
  exact ⟨hi', he, ha, hc, ht⟩


/-- A persistent unfolding session represents one immutable program, with a
well-formed arena and a cache valid for every stored depth. -/
structure UnfoldingAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program)
    (session : eval.Unfolding) : Prop where
  arena : Inv session.arena
  definitions : ProgramAt nm names session.arena session.definitions.deref P
  memo : MemoAt nm names session.arena P session.memo

theorem unfolding_new_spec {arena : store.Store} {defs : alloc.vec.Vec eval.Expr}
    {P : Program} (hi : Inv arena) (hdefs : ProgramAt nm names arena defs.deref P) :
    eval.Unfolding.new arena defs ⦃ session =>
      UnfoldingAt nm names P session ∧ session.arena = arena ∧
      session.definitions = defs ∧ session.memo = .Empty ⦄ := by
  rw [eval.Unfolding.new, WP.spec_ok]
  exact ⟨⟨hi, hdefs, .empty⟩, rfl, rfl, rfl⟩

/-- Evaluating any represented demand returns the exact reference round and
preserves the session invariant. Existing cache keys and the definition vector
survive even when the next call requests a smaller depth or a different query. -/
theorem unfolding_evaluate_spec (hnm : Function.Injective nm) (session : eval.Unfolding)
    (P : Program) (depth : Usize) (q : Rel) (e : eval.Expr)
    (hs : UnfoldingAt nm names P session) (hq : ExprAt nm names session.arena e q)
    (hroom : Room session.arena (roundBudget (nm none) P depth.val q)) :
    eval.Unfolding.evaluate session depth e ⦃ result next =>
      UnfoldingAt nm names P next ∧ next.definitions = session.definitions ∧
      Extends session.arena next.arena ∧
      AnswersAt nm next.arena result.1 (Naive.round P depth.val q).1 ∧
      result.2 = (Naive.round P depth.val q).2 ∧
      MemoGrows session.definitions.val.length depth.val session.memo next.memo ∧
      next.arena.ticks.val ≤ session.arena.ticks.val + roundBudget (nm none) P depth.val q ⦄ := by
  rw [eval.Unfolding.evaluate]
  step with run_memoized_spec hnm session.arena session.definitions.deref P depth q e
    session.memo hs.arena hs.definitions hq hs.memo hroom
    as ⟨out, closed, memo, arena, hi, he, ha, hc, hm, hg, ht⟩
  exact ⟨⟨hi, hs.definitions.extends he, hm⟩, he, ha, hc, by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hg, ht⟩

theorem unfolding_ticks_spec (session : eval.Unfolding) :
    eval.Unfolding.ticks session ⦃ ticks => ticks = session.arena.ticks ⦄ := by
  rw [eval.Unfolding.ticks, store.Store.impl.ticks, WP.spec_ok]

theorem unfolding_into_arena_spec (session : eval.Unfolding) :
    eval.Unfolding.into_arena session ⦃ arena => arena = session.arena ⦄ := by
  rw [eval.Unfolding.into_arena, WP.spec_ok]

end RwLogVerified
