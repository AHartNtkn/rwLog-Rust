import RwLog.Optimized.Dependency
import RwLogVerified.Eval
import RwLogVerified.RevisionReuseSorts

/-!
# Native revision reuse

The Rust checker compares actual encoded definitions in the old query's
transitive dependency closure. The selected indices are unique, and calls
outside both tables denote zero in both revisions. Ordered sort equality
and a verified worklist certificate justify reuse at the source denotation.
-/

open Aeneas Aeneas.Std Result ControlFlow rwlog_core alloc.vec RwLog RwLog.Optimized

namespace RwLogVerified.RevisionReuse

variable {nm : Option Nat → Sym} {names : Nat → Name} {s : store.Store}

def calls : eval.Expr → List Nat
  | .Zero | .Span _ => []
  | .Or left right | .Seq left right | .And left right => calls left ++ calls right
  | .Conv inner => calls inner
  | .Call index => [index.val]

theorem calls_eq_map {expr : eval.Expr} {r : Rel} (h : ExprAt nm names s expr r) :
    r.calls = (calls expr).map names := by
  induction h <;> simp_all [calls, RelOf.calls, List.map_append]

private theorem spanAt_unique {nodes : List store.Node} {raw : span.Span} {a b : Span}
    (ha : SpanAt nm nodes raw a) (hb : SpanAt nm nodes raw b) : a = b := by
  have hl := ha.l.unique hb.l
  have hr := ha.r.unique hb.r
  have hc := encList_inj (nm none) (ha.c.unique hb.c)
  cases a; cases b; simp_all

theorem exprAt_unique {expr : eval.Expr} {a b : Rel} (h : ExprAt nm names s expr a)
    (h' : ExprAt nm names s expr b) : a = b := by
  induction h generalizing b with
  | zero => cases h'; rfl
  | span h => cases h' with | span h' => rw [spanAt_unique h h']
  | or _ _ ih₁ ih₂ => cases h' with | or h₁ h₂ => rw [ih₁ h₁, ih₂ h₂]
  | seq _ _ ih₁ ih₂ => cases h' with | seq h₁ h₂ => rw [ih₁ h₁, ih₂ h₂]
  | and _ _ ih₁ ih₂ => cases h' with | and h₁ h₂ => rw [ih₁ h₁, ih₂ h₂]
  | conv _ ih => cases h' with | conv h' => rw [ih h']
  | call _ => cases h'; rfl

def body (definitions : Slice eval.Expr) (index : Nat) : eval.Expr :=
  definitions.val[index]?.getD .Zero

theorem body_missing (definitions : Slice eval.Expr) {index : Nat} (h : definitions.val.length ≤ index) :
    body definitions index = .Zero := by simp [body, List.getElem?_eq_none h]

theorem body_at {definitions : Slice eval.Expr} {P : Program}
    (h : ProgramAt nm names s definitions P) (i : Nat) :
    ExprAt nm names s (body definitions i) (P.body (names i)) := by
  have hi := h i
  cases he : definitions.val[i]? with
  | none =>
    simp only [he] at hi
    rw [body, he, Option.getD_none, hi]
    exact .zero
  | some expr =>
    simp only [he] at hi
    simpa only [body, he, Option.getD_some] using hi

def width (old current : Slice eval.Expr) : Nat := max old.val.length current.val.length

/-- Checked numeric names cover each root and are closed under old calls.
Each checked body agrees structurally across the two revisions. -/
structure ClosedChecked (old current : Slice eval.Expr) (query : eval.Expr) (checked : List Nat) : Prop where
  roots : ∀ i ∈ calls query, i < width old current → i ∈ checked
  closed : ∀ j ∈ checked, ∀ i ∈ calls (body old j), i < width old current → i ∈ checked
  agree : ∀ i ∈ checked, body old i = body current i

private theorem reach_checked {old current : Slice eval.Expr} {P : Program}
    {query : eval.Expr} {r : Rel} {checked : List Nat} (hP : ProgramAt nm names s old P)
    (hq : ExprAt nm names s query r) (h : ClosedChecked old current query checked)
    {key : Name} (hn : key ∈ Dependency.discover P r) :
    ∃ index : Nat, names index = key ∧ (index ∈ checked ∨ width old current ≤ index) := by
  have hr := (Dependency.discover_exact P r key).1 hn
  clear hn
  induction hr with
  | seed hs =>
    have hname := List.mem_toFinset.1 hs
    rw [calls_eq_map hq] at hname
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hname
    by_cases hb : i < width old current
    · exact ⟨i, rfl, Or.inl (h.roots i hi hb)⟩
    · exact ⟨i, rfl, Or.inr (Nat.le_of_not_gt hb)⟩
  | step _ hnext ih =>
    obtain ⟨j, rfl, hj⟩ := ih
    have hsource := calls_eq_map (body_at hP j)
    have hname := List.mem_toFinset.1 hnext
    rw [hsource] at hname
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hname
    by_cases hb : i < width old current
    · rcases hj with hj | hj
      · exact ⟨i, rfl, Or.inl (h.closed j hj i hi hb)⟩
      · have he : body old j = .Zero := body_missing old ((Nat.le_max_left _ _).trans hj)
        simp [he, calls] at hi
    · exact ⟨i, rfl, Or.inr (Nat.le_of_not_gt hb)⟩

/-- The certificate supplies exactly the hypotheses of the source reuse
checker. This includes calls to absent definitions and recursive cycles. -/
theorem checked_agrees {old current : Slice eval.Expr} {P Q : Program}
    {query : eval.Expr} {r : Rel} {checked : List Nat}
    (hP : ProgramAt nm names s old P) (hQ : ProgramAt nm names s current Q)
    (hq : ExprAt nm names s query r) (h : ClosedChecked old current query checked)
    (hSorts : P.sorts = Q.sorts) : Dependency.checkReuse P Q r = true := by
  apply (Dependency.checkReuse_eq_true_iff P Q r).2
  refine ⟨hSorts, ?_⟩
  intro key hn
  obtain ⟨i, rfl, hi⟩ := reach_checked hP hq h hn
  have hP' := body_at hP i
  have hQ' := body_at hQ i
  rcases hi with hi | hi
  · rw [h.agree i hi] at hP'
    exact exprAt_unique hP' hQ'
  · rw [body_missing old ((Nat.le_max_left _ _).trans hi)] at hP'
    rw [body_missing current ((Nat.le_max_right _ _).trans hi)] at hQ'
    exact exprAt_unique hP' hQ'

theorem checked_preserves_pairs {old current : Slice eval.Expr} {P Q : Program}
    {query : eval.Expr} {r : Rel} {checked : List Nat}
    (hP : ProgramAt nm names s old P) (hQ : ProgramAt nm names s current Q)
    (hq : ExprAt nm names s query r) (h : ClosedChecked old current query checked)
    (hSorts : P.sorts = Q.sorts) : P.pairs r = Q.pairs r :=
  Dependency.checkReuse_sound (checked_agrees hP hQ hq h hSorts)

def CompareAt (before after : store.Store) (budget : Nat) (bit : Bool) (same : Prop) : Prop :=
  (bit = true ↔ same) ∧ ∃ spent ≤ budget, Kept before after spent

theorem kept_refl (s : store.Store) (h : Inv s) : Kept s s 0 :=
  ⟨rfl, rfl, by simp, h⟩

theorem kept_trans {s t u : store.Store} {a b : Nat} (h₁ : Kept s t a) (h₂ : Kept t u b) :
    Kept s u (a + b) :=
  ⟨h₂.nodes.trans h₁.nodes, h₂.tbl.trans h₁.tbl, by rw [h₂.ticks, h₁.ticks, Nat.add_assoc], h₂.inv⟩

private theorem immediate {s : store.Store} {same : Prop} {bit : Bool} {budget : Nat}
    (h : Inv s) (he : bit = true ↔ same) : (ok (bit, s) : Result _) ⦃ b out =>
      CompareAt s out budget b same ⦄ := by
  rw [WP.spec_ok]
  exact ⟨he, 0, Nat.zero_le _, kept_refl _ h⟩

private theorem compare_then (s : store.Store) (first : Result (Bool × store.Store))
    (second : store.Store → Result (Bool × store.Store)) (a b : Nat) (p q : Prop)
    (hroom : Room s (a + b))
    (hfirst : first ⦃ bit out => CompareAt s out a bit p ⦄)
    (hsecond : ∀ t, Inv t → Room t b → second t ⦃ bit out => CompareAt t out b bit q ⦄) :
    (do
      let (bit, t) ← first
      if bit then second t else ok (false, t)) ⦃ bit out => CompareAt s out (a + b) bit (p ∧ q) ⦄ := by
  apply WP.spec_bind hfirst
  rintro ⟨bit, t⟩ ⟨hbit, spent, hspent, hk⟩
  cases bit
  · change (ok (false, t) : Result _) ⦃ accepted out => CompareAt s out (a + b) accepted (p ∧ q) ⦄
    rw [WP.spec_ok]
    exact ⟨by simp [← hbit], spent, by omega, hk⟩
  · change second t ⦃ accepted out => CompareAt s out (a + b) accepted (p ∧ q) ⦄
    have hclock := hk.ticks
    have hroom' : Room t b := by unfold Room at hroom ⊢; omega
    step with hsecond t hk.inv hroom' as ⟨accepted, u, hfinal⟩
    obtain ⟨he, more, hmore, hk'⟩ := hfinal
    exact ⟨by simpa only [hbit.1 rfl, true_and] using he, spent + more, by omega, kept_trans hk hk'⟩

private theorem compare_id (s : store.Store) (a b : store.TermId) (h : Inv s) (hr : Room s 1) :
    store.Store.same s a b ⦃ bit out => CompareAt s out 1 bit (a = b) ⦄ := by
  step with same_spec s a b h hr as ⟨bit, out, hb, hk⟩
  refine ⟨?_, 1, le_rfl, hk⟩
  rw [hb, decide_eq_true_eq]
  exact ⟨UScalar.eq_of_val_eq, congrArg (fun id : store.TermId => id.val)⟩

private theorem compare_span (s : store.Store) (a b : span.Span) (h : Inv s) (hr : Room s 3) :
    (do
      let (l, s₁) ← store.Store.same s a.l b.l
      if l then do
        let (r, s₂) ← store.Store.same s₁ a.r b.r
        if r then store.Store.same s₂ a.c b.c else ok (false, s₂)
      else ok (false, s₁)) ⦃ bit out => CompareAt s out 3 bit (a = b) ⦄ := by
  have hcond : a = b ↔ a.l = b.l ∧ a.r = b.r ∧ a.c = b.c := by
    cases a; cases b; simp only [span.Span.mk.injEq]
  unfold CompareAt at *
  rw [hcond]
  exact compare_then s (store.Store.same s a.l b.l) (fun t => do
    let (r, u) ← store.Store.same t a.r b.r
    if r then store.Store.same u a.c b.c else ok (false, u))
    1 2 (a.l = b.l) (a.r = b.r ∧ a.c = b.c) hr (compare_id s _ _ h (hr.mono (by omega)))
    (fun t ht hroom => compare_then t (store.Store.same t a.r b.r)
      (fun u => store.Store.same u a.c b.c) 1 1 (a.r = b.r) (a.c = b.c) hroom
      (compare_id t _ _ ht (hroom.mono (by omega))) (fun u hu hroom' => compare_id u _ _ hu hroom'))

def comparisonCost : eval.Expr → Nat
  | .Zero | .Call _ => 0
  | .Span _ => 3
  | .Conv e => comparisonCost e
  | .Or a b | .Seq a b | .And a b => comparisonCost a + comparisonCost b

/-- The actual Rust comparator uses the arena's stable span handles and
checks equality of all other syntax fields directly. Its only store effect
is the ordinary comparison charge. -/
theorem same_expr_spec (arena : store.Store) (left right : eval.Expr)
    (h : Inv arena) (hr : Room arena (comparisonCost left)) :
    revision_reuse.same_expr arena left right ⦃ bit out =>
      CompareAt arena out (comparisonCost left) bit (left = right) ⦄ := by
  induction left generalizing arena right with
  | Zero =>
    rw [revision_reuse.same_expr.eq_def]
    cases right <;> exact immediate h (by simp)
  | Span a =>
    rw [revision_reuse.same_expr.eq_def]
    cases right <;> try exact immediate h (by simp)
    rename_i b
    simpa only [comparisonCost, eval.Expr.Span.injEq, CompareAt] using compare_span arena a b h hr
  | Conv a ih =>
    rw [revision_reuse.same_expr.eq_def]
    cases right <;> try exact immediate h (by simp)
    rename_i b
    simpa only [comparisonCost, eval.Expr.Conv.injEq, CompareAt] using ih arena b h hr
  | Call a =>
    rw [revision_reuse.same_expr.eq_def]
    cases right <;> try exact immediate h (by simp)
    rename_i b
    simp only [core.cmp.impls.PartialEqUsize.eq, lift, bind_ok]
    exact immediate h (by simp)
  | Or a b ih₁ ih₂ =>
    rw [revision_reuse.same_expr.eq_def]
    cases right <;> try exact immediate h (by simp)
    rename_i c d
    simpa only [comparisonCost, eval.Expr.Or.injEq, CompareAt] using
      compare_then arena (revision_reuse.same_expr arena a c) (fun t => revision_reuse.same_expr t b d)
        (comparisonCost a) (comparisonCost b) (a = c) (b = d) hr
        (ih₁ arena c h (hr.mono (Nat.le_add_right _ _))) (fun t ht htRoom => ih₂ t d ht htRoom)
  | Seq a b ih₁ ih₂ =>
    rw [revision_reuse.same_expr.eq_def]
    cases right <;> try exact immediate h (by simp)
    rename_i c d
    simpa only [comparisonCost, eval.Expr.Seq.injEq, CompareAt] using
      compare_then arena (revision_reuse.same_expr arena a c) (fun t => revision_reuse.same_expr t b d)
        (comparisonCost a) (comparisonCost b) (a = c) (b = d) hr
        (ih₁ arena c h (hr.mono (Nat.le_add_right _ _))) (fun t ht htRoom => ih₂ t d ht htRoom)
  | And a b ih₁ ih₂ =>
    rw [revision_reuse.same_expr.eq_def]
    cases right <;> try exact immediate h (by simp)
    rename_i c d
    simpa only [comparisonCost, eval.Expr.And.injEq, CompareAt] using
      compare_then arena (revision_reuse.same_expr arena a c) (fun t => revision_reuse.same_expr t b d)
        (comparisonCost a) (comparisonCost b) (a = c) (b = d) hr
        (ih₁ arena c h (hr.mono (Nat.le_add_right _ _))) (fun t ht htRoom => ih₂ t d ht htRoom)

private theorem body_read_spec (defs : Slice eval.Expr) (i : Usize) :
    (if i < defs.len then Slice.index_usize defs i else ok eval.Expr.Zero) ⦃ e => e = body defs i.val ⦄ := by
  split
  · rename_i h
    have hi : i.val < defs.val.length := by scalar_tac
    step with Slice.index_usize_spec defs i hi as ⟨e, he⟩
    simpa only [body, List.getElem?_eq_getElem hi, Option.getD_some] using he
  · rename_i h
    have hi : defs.val.length ≤ i.val := by scalar_tac
    rw [WP.spec_ok, body_missing _ hi]

theorem same_body_spec (arena : store.Store) (left right : Slice eval.Expr) (index : Usize)
    (h : Inv arena) (hr : Room arena (comparisonCost (body left index.val))) :
    revision_reuse.same_body arena left right index ⦃ bit out =>
      CompareAt arena out (comparisonCost (body left index.val)) bit
        (body left index.val = body right index.val) ⦄ := by
  unfold revision_reuse.same_body
  step with body_read_spec left index as ⟨a, ha⟩
  step with body_read_spec right index as ⟨b, hb⟩
  rw [ha, hb]
  exact same_expr_spec arena _ _ h hr

def keys (work : List Usize) : List Nat := work.map (fun id => id.val)

structure Queued (seen : List Bool) (work : List Usize) : Prop where
  unique : (keys work).Nodup
  within : ∀ k ∈ keys work, k < seen.length
  marked : ∀ k : Nat, seen[k]?.getD false = true ↔ k ∈ keys work

theorem Queued.length_le {seen : List Bool} {work : List Usize} (h : Queued seen work) :
    work.length ≤ seen.length := by
  have hm : (keys work).toFinset ⊆ Finset.range seen.length := fun k hk =>
    Finset.mem_range.2 (h.within k (List.mem_toFinset.1 hk))
  have hcard := Finset.card_le_card hm
  rwa [Finset.card_range, List.toFinset_card_of_nodup h.unique, show (keys work).length = work.length by simp [keys]] at hcard

theorem Queued.empty (width : Nat) : Queued (List.replicate width false) [] := by
  refine ⟨.nil, by simp [keys], ?_⟩
  intro id
  by_cases h : id < width
  · have hi : id < (List.replicate width false).length := by simpa using h
    rw [List.getElem?_eq_getElem hi]
    simp [keys]
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt h)]
    simp [keys]

structure Marked (seen : List Bool) (work : List Usize) (targets : List Nat)
    (outSeen : List Bool) (outWork : List Usize) : Prop where
  queue : Queued outSeen outWork
  width : outSeen.length = seen.length
  append_only : ∃ extra, outWork = work ++ extra
  membership : ∀ i, i ∈ keys outWork ↔ i ∈ keys work ∨ i < seen.length ∧ i ∈ targets

theorem Marked.keep {seen work targets outSeen outWork} (h : Marked seen work targets outSeen outWork) :
    keys work ⊆ keys outWork := fun i hi => (h.membership i).2 (Or.inl hi)

private theorem mark_unchanged {seen : List Bool} {work : List Usize} {targets : List Nat}
    (h : Queued seen work) (he : ∀ i ∈ targets, i < seen.length → i ∈ keys work) :
    Marked seen work targets seen work := by
  refine ⟨h, rfl, ⟨[], by simp⟩, ?_⟩
  intro i; exact ⟨Or.inl, fun hi => hi.elim id fun hx => he i hx.2 hx.1⟩

private theorem mark_call_insert (seen : Slice Bool) (work : Vec Usize) (key : Usize)
    (h : Queued seen.val work.val) (hin : key.val < seen.val.length) (hnot : key.val ∉ keys work.val)
    (hcap : seen.val.length < Usize.max) :
    (do
      let s ← seen.update key true
      let w ← work.push key
      ok (s, w)) ⦃ outSeen outWork => Marked seen.val work.val [key.val] outSeen.val outWork.val ⦄ := by
  have hpush := h.length_le.trans_lt hcap
  step with Slice.update_spec seen key true hin as ⟨bits, hbits⟩
  step with Vec.push_spec work key hpush as ⟨out, hout⟩
  have hnew : keys out.val = keys work.val ++ [key.val] := by simp [keys, hout]
  have hset : bits.val = seen.val.set key.val true := by rw [hbits, Slice.set_val_eq]
  have hl : bits.val.length = seen.val.length := by rw [hset, List.length_set]
  refine ⟨⟨?_, ?_, ?_⟩, hl, ⟨[key], hout⟩, ?_⟩
  · rw [hnew, List.nodup_append]
    refine ⟨h.unique, by simp, ?_⟩
    intro i hi j hj he
    have hj' := List.mem_singleton.1 hj
    exact hnot ((he.trans hj') ▸ hi)
  · intro i hi
    rw [hl]
    rw [hnew, List.mem_append, List.mem_singleton] at hi
    exact hi.elim (h.within i) (fun e => e.symm ▸ hin)
  · intro i
    rw [hset, hnew, List.mem_append, List.mem_singleton]
    by_cases e : i = key.val
    · subst i; simp [List.getElem?_set_self hin]
    · rw [List.getElem?_set_ne (Ne.symm e), h.marked]
      simp [e]
  · intro i
    simp only [hnew, List.mem_append, List.mem_singleton]
    exact ⟨fun hi => hi.elim Or.inl (fun e => Or.inr ⟨e.symm ▸ hin, e⟩),
      fun hi => hi.elim Or.inl (fun h => Or.inr h.2)⟩

private theorem mark_call_spec (seen : Slice Bool) (work : Vec Usize) (key : Usize)
    (h : Queued seen.val work.val) (hcap : seen.val.length < Usize.max) :
    revision_reuse.mark_calls (.Call key) seen work ⦃ outSeen outWork =>
      Marked seen.val work.val [key.val] outSeen.val outWork.val ⦄ := by
  rw [revision_reuse.mark_calls.eq_def]
  dsimp only
  split
  · rename_i hlt
    have hin : key.val < seen.val.length := by scalar_tac
    step with Slice.index_usize_spec seen key hin as ⟨bit, hbit⟩
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnot : key.val ∉ keys work.val := by
        intro hkey
        have hk := (h.marked key.val).2 hkey
        simp only [List.getElem?_eq_getElem hin, ← hbit, Option.getD_some] at hk
        exact Bool.false_ne_true hk
      exact mark_call_insert seen work key h hin hnot hcap
    · simp only [↓reduceIte, WP.spec_ok]
      apply mark_unchanged h
      intro i hi _
      rw [List.mem_singleton] at hi
      subst i
      apply (h.marked key.val).1
      simp only [List.getElem?_eq_getElem hin, ← hbit, Option.getD_some]
  · rename_i hge
    rw [WP.spec_ok]
    apply mark_unchanged h
    intro i hi hs
    rw [List.mem_singleton] at hi
    subst i
    have hbad : seen.val.length ≤ key.val := by scalar_tac
    omega

private theorem marked_then {seen work first next b₁ w₁ b₂ w₂}
    (h₁ : Marked seen work first b₁ w₁) (h₂ : Marked b₁ w₁ next b₂ w₂) :
    Marked seen work (first ++ next) b₂ w₂ := by
  obtain ⟨a, ha⟩ := h₁.append_only
  obtain ⟨b, hb⟩ := h₂.append_only
  refine ⟨h₂.queue, h₂.width.trans h₁.width, ⟨a ++ b, by rw [hb, ha, List.append_assoc]⟩, ?_⟩
  intro i
  rw [h₂.membership, h₁.membership, h₁.width, List.mem_append]
  grind

private theorem mark_twice (a b : eval.Expr) (seen : Slice Bool) (work : Vec Usize)
    (h : Queued seen.val work.val) (hcap : seen.val.length < Usize.max)
    (ih₁ : ∀ seen work, Queued seen.val work.val → seen.val.length < Usize.max →
      revision_reuse.mark_calls a seen work ⦃ outSeen outWork => Marked seen.val work.val (calls a) outSeen.val outWork.val ⦄)
    (ih₂ : ∀ seen work, Queued seen.val work.val → seen.val.length < Usize.max →
      revision_reuse.mark_calls b seen work ⦃ outSeen outWork => Marked seen.val work.val (calls b) outSeen.val outWork.val ⦄) :
    (do
      let (b₁, w₁) ← revision_reuse.mark_calls a seen work
      revision_reuse.mark_calls b b₁ w₁) ⦃ outSeen outWork =>
      Marked seen.val work.val (calls a ++ calls b) outSeen.val outWork.val ⦄ := by
  step with ih₁ seen work h hcap as ⟨b₁, w₁, h₁⟩
  step with ih₂ b₁ w₁ h₁.queue (by rw [h₁.width]; exact hcap) as ⟨b₂, w₂, h₂⟩
  exact marked_then h₁ h₂

/-- Native call collection keeps producer order and marks each in-range raw
call index at most once. -/
theorem mark_calls_spec (expression : eval.Expr) (seen : Slice Bool) (work : Vec Usize)
    (h : Queued seen.val work.val) (hcap : seen.val.length < Usize.max) :
    revision_reuse.mark_calls expression seen work ⦃ outSeen outWork =>
      Marked seen.val work.val (calls expression) outSeen.val outWork.val ⦄ := by
  induction expression generalizing seen work with
  | Zero | Span _ =>
    rw [revision_reuse.mark_calls.eq_def, WP.spec_ok]
    exact mark_unchanged h (by simp [calls])
  | Call key => exact mark_call_spec seen work key h hcap
  | Conv a ih =>
    rw [revision_reuse.mark_calls.eq_def]
    exact ih seen work h hcap
  | Or a b ih₁ ih₂ | Seq a b ih₁ ih₂ | And a b ih₁ ih₂ =>
    rw [revision_reuse.mark_calls.eq_def]
    exact mark_twice a b seen work h hcap ih₁ ih₂

theorem mark_vec_spec (expression : eval.Expr) (seen : Vec Bool) (work : Vec Usize)
    (h : Queued seen.val work.val) (hcap : seen.val.length < Usize.max) :
    (do
      let (bits, finish) ← lift (seen.deref_mut)
      let (bits', work') ← revision_reuse.mark_calls expression bits work
      ok (work', finish bits')) ⦃ work' seen' =>
      Marked seen.val work.val (calls expression) seen'.val work'.val ⦄ := by
  simp only [Vec.deref_mut, lift, bind_ok, uncurry_apply_pair]
  step with mark_calls_spec expression seen.slice work h hcap as ⟨bits', work', hm⟩
  exact hm

theorem mark_body_spec (old : Slice eval.Expr) (key : Usize) (seen : Vec Bool) (work : Vec Usize)
    (h : Queued seen.val work.val) (hcap : seen.val.length < Usize.max) :
    (if key < old.len then do
      let expr ← Slice.index_usize old key
      let (bits, finish) ← lift (seen.deref_mut)
      let (bits', work') ← revision_reuse.mark_calls expr bits work
      ok (work', finish bits')
    else ok (work, seen)) ⦃ work' seen' =>
      Marked seen.val work.val (calls (body old key.val)) seen'.val work'.val ⦄ := by
  split
  · rename_i hin
    have hi : key.val < old.val.length := by scalar_tac
    step with Slice.index_usize_spec old key hi as ⟨expr, he⟩
    rw [body, List.getElem?_eq_getElem hi, Option.getD_some, ← he]
    exact mark_vec_spec expr seen work h hcap
  · rename_i hmissing
    have hi : old.val.length ≤ key.val := by scalar_tac
    rw [WP.spec_ok, body_missing old hi]
    exact mark_unchanged h (by simp [calls])

theorem empty_seen_spec (count : Usize) : revision_reuse.empty_seen count ⦃ bits =>
    bits.val = List.replicate count.val false ⦄ := by
  unfold revision_reuse.empty_seen revision_reuse.empty_seen_loop
  apply loop.spec_decr_nat (fun v : Vec Bool => count.val - v.val.length)
    (fun v => v.val.length ≤ count.val ∧ ∀ x ∈ v.val, x = false)
  · intro v ⟨hbounded, hall⟩
    unfold revision_reuse.empty_seen_loop.body
    dsimp only
    split
    · rename_i hlt
      have hcapacity : v.val.length < Usize.max := by scalar_tac
      step with Vec.push_spec v false hcapacity as ⟨more, hmore⟩
      have hlen : more.val.length = v.val.length + 1 := by simp [hmore]
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro bit hb
      rw [hmore, List.mem_append, List.mem_singleton] at hb
      exact hb.elim (hall _) id
    · rename_i hge
      have hsize : v.val.length = count.val := by scalar_tac
      rw [WP.spec_ok, ← hsize]
      exact List.eq_replicate_of_mem hall
  · simp

/-- Syntactic reachability visits exactly the old, in-range dependency graph.
Out-of-range calls denote zero in both compared revisions. -/
inductive Reachable (old current : Slice eval.Expr) (query : eval.Expr) : Nat → Prop where
  | root {key : Nat} : key ∈ calls query → key < width old current → Reachable old current query key
  | next {parent key : Nat} : Reachable old current query parent → key ∈ calls (body old parent) →
      key < width old current → Reachable old current query key

theorem ClosedChecked.reachable {old current : Slice eval.Expr} {query : eval.Expr} {checked : List Nat}
    (h : ClosedChecked old current query checked) {i : Nat} (hi : Reachable old current query i) : i ∈ checked := by
  induction hi with
  | root hm hb => exact h.roots _ hm hb
  | next _ hm hb ih => exact h.closed _ ih _ hm hb

structure FrontierAt (old current : Slice eval.Expr) (query : eval.Expr)
    (seen : List Bool) (work : List Usize) (cursor : Nat) : Prop where
  queued : Queued seen work
  dimensions : seen.length = width old current
  position : cursor ≤ work.length
  roots : ∀ i ∈ calls query, i < width old current → i ∈ keys work
  reachable : ∀ i ∈ keys work, Reachable old current query i
  agree : ∀ i ∈ keys (work.take cursor), body old i = body current i
  closed : ∀ j ∈ keys (work.take cursor), ∀ i ∈ calls (body old j), i < width old current → i ∈ keys work

theorem FrontierAt.initial {old current : Slice eval.Expr} {query : eval.Expr}
    {seen outSeen : List Bool} {outWork : List Usize} (hd : seen.length = width old current)
    (h : Marked seen [] (calls query) outSeen outWork) : FrontierAt old current query outSeen outWork 0 := by
  refine ⟨h.queue, h.width.trans hd, Nat.zero_le _, ?_, ?_, ?_, ?_⟩
  · intro i hi hb
    exact (h.membership i).2 (Or.inr ⟨by rwa [hd], hi⟩)
  · intro i hi
    have hm := (h.membership i).1 hi
    simp only [keys, List.map_nil, List.not_mem_nil, false_or, hd] at hm
    exact .root hm.2 hm.1
  · simp [keys]
  · simp [keys]

theorem FrontierAt.advance {old current : Slice eval.Expr} {query : eval.Expr}
    {seen newSeen : List Bool} {work newWork : List Usize} {cursor : Nat} {key : Usize}
    (h : FrontierAt old current query seen work cursor) (hkey : work[cursor]? = some key)
    (hm : Marked seen work (calls (body old key.val)) newSeen newWork)
    (he : body old key.val = body current key.val) :
    FrontierAt old current query newSeen newWork (cursor + 1) := by
  obtain ⟨extra, hw⟩ := hm.append_only
  obtain ⟨hin, hi⟩ := List.getElem?_eq_some_iff.1 hkey
  have hPrefix : keys (newWork.take (cursor + 1)) = keys (work.take cursor) ++ [key.val] := by
    rw [hw, List.take_append_of_le_length (by omega), List.take_succ_eq_append_getElem hin, hi]
    simp [keys]
  have hkeyMem : key.val ∈ keys work := List.mem_map_of_mem (List.mem_of_getElem? hkey)
  have hkeyReach := h.reachable _ hkeyMem
  refine ⟨hm.queue, hm.width.trans h.dimensions, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hw, List.length_append]
    omega
  · intro i hi hb
    exact hm.keep (h.roots i hi hb)
  · intro i hi
    rcases (hm.membership i).1 hi with hi | ⟨hb, hcall⟩
    · exact h.reachable i hi
    · exact .next hkeyReach hcall (h.dimensions ▸ hb)
  · intro i hi
    rw [hPrefix, List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | rfl
    · exact h.agree i hi
    · exact he
  · intro j hj i hi hb
    rw [hPrefix, List.mem_append, List.mem_singleton] at hj
    rcases hj with hj | rfl
    · exact hm.keep (h.closed j hj i hi hb)
    · exact (hm.membership i).2 (Or.inr ⟨by rwa [h.dimensions], hi⟩)

theorem FrontierAt.checked {old current : Slice eval.Expr} {query : eval.Expr}
    {seen : List Bool} {work : List Usize} (h : FrontierAt old current query seen work work.length) :
    ClosedChecked old current query (keys work) :=
  ⟨h.roots, by simpa only [List.take_length] using h.closed, by simpa only [List.take_length] using h.agree⟩

def LoopOutcome (old current : Slice eval.Expr) (query : eval.Expr) : revision_reuse.Reuse → Prop
  | .Reusable work => ClosedChecked old current query (keys work.val) ∧ (keys work.val).Nodup ∧
      ∀ i, i ∈ keys work.val ↔ Reachable old current query i
  | .ChangedDefinition id => Reachable old current query id.val ∧ body old id.val ≠ body current id.val
  | _ => False

private theorem spend_le {i total budget : Nat} (hi : i < total) : i * budget + budget ≤ total * budget := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ hi

private theorem reserve_body {original current : store.Store} {cursor width budget spent : Nat}
    (hroom : Room original (width * budget)) (hk : Kept original current spent)
    (hspent : spent ≤ cursor * budget) (hi : cursor < width) : Room current budget := by
  have hclock := hk.ticks
  have enough := spend_le (budget := budget) hi
  unfold Room at hroom ⊢
  omega

private theorem checked_loop_spec (original : store.Store) (old current : Slice eval.Expr)
    (query : eval.Expr) (work : Vec Usize) (seen : Vec Bool)
    (maxCost : Nat) (hcost : ∀ i < width old current, comparisonCost (body old i) ≤ maxCost)
    (hwidth : width old current < Usize.max)
    (hs : Inv original) (hroom : Room original (width old current * maxCost))
    (hinit : FrontierAt old current query seen.val work.val 0) :
    revision_reuse.check_reuse_loop original old current work seen 0#usize ⦃ out arena =>
      LoopOutcome old current query out ∧ ∃ spent ≤ width old current * maxCost, Kept original arena spent ⦄ := by
  let total := width old current
  let State := store.Store × Vec Usize × Vec Bool × Usize
  let Good : State → Prop := fun (s, w, b, index) =>
    FrontierAt old current query b.val w.val index.val ∧
      ∃ spent ≤ index.val * maxCost, Kept original s spent
  unfold revision_reuse.check_reuse_loop
  apply loop.spec_decr_nat (fun state : State => total - state.2.2.2.val) Good
  · rintro ⟨s, work, seen, index⟩ ⟨hfrontier, spent, hspent, hkeep⟩
    unfold revision_reuse.check_reuse_loop.body
    dsimp only at hfrontier hspent hkeep ⊢
    have hwork := hfrontier.queued.length_le
    rw [hfrontier.dimensions] at hwork
    split
    · rename_i hlt
      have hin : index.val < work.val.length := by scalar_tac
      have hindex : index.val < width old current := by omega
      step with Vec.index_usize_spec work index hin as ⟨n, hn⟩
      have hkey : work.val[index.val]? = some n := by rw [List.getElem?_eq_getElem hin, ← hn]
      have hmem : n.val ∈ keys work.val := List.mem_map_of_mem (List.mem_of_getElem? hkey)
      have hname := hfrontier.queued.within _ hmem
      rw [hfrontier.dimensions] at hname
      have hmax := hcost _ hname
      have hsroom := (reserve_body hroom hkeep hspent hindex).mono hmax
      step with same_body_spec s old current n hkeep.inv hsroom as ⟨bit, arena, hcomparison⟩
      obtain ⟨hresult, cost, hused, hconst⟩ := hcomparison
      have htotal : spent + cost ≤ width old current * maxCost := by
        have enough := spend_le (budget := maxCost) hindex
        omega
      cases bit
      · change WP.spec (ok (done (revision_reuse.Reuse.ChangedDefinition n, arena))) _
        rw [WP.spec_ok]
        exact ⟨⟨hfrontier.reachable _ hmem, fun he => Bool.false_ne_true (hresult.2 he)⟩,
          spent + cost, htotal, kept_trans hkeep hconst⟩
      · simp only [↓reduceIte]
        have hcap : seen.val.length < Usize.max := hfrontier.dimensions.symm ▸ hwidth
        step with mark_body_spec old n seen work hfrontier.queued hcap as ⟨nextWork, nextSeen, hmarked⟩
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
        have hnext' : next.val = index.val + 1 := by scalar_tac
        have hbound : spent + cost ≤ next.val * maxCost := by
          rw [hnext', Nat.succ_mul]
          omega
        refine ⟨⟨?_, spent + cost, hbound, kept_trans hkeep hconst⟩, ?_⟩
        · rw [hnext']
          exact hfrontier.advance hkey hmarked (hresult.1 rfl)
        · change width old current - next.val < width old current - index.val
          omega
    · rename_i hge
      have hend : index.val = work.val.length := by have := hfrontier.position; scalar_tac
      have hfinished : FrontierAt old current query seen.val work.val work.val.length := hend ▸ hfrontier
      rw [WP.spec_ok]
      have hine : index.val ≤ width old current := by omega
      have hspent' := hspent.trans (Nat.mul_le_mul_right _ hine)
      exact ⟨⟨hfinished.checked, hfinished.queued.unique, fun i =>
        ⟨hfinished.reachable i, hfinished.checked.reachable⟩⟩, spent, hspent', hkeep⟩
  · exact ⟨hinit, 0, by simp, kept_refl _ hs⟩

def maxNames : Nat := core.num.Isize.MAX.val.toNat / (System.Platform.numBits / 8)

private theorem max_names_spec : revision_reuse.MAX_NAMES ⦃ out => out.val = maxNames ⦄ := by
  unfold revision_reuse.MAX_NAMES
  have hs : 0 ≤ core.num.Isize.MAX.val ∧ core.num.Isize.MAX.val ≤ UScalar.max .Usize := by
    rcases System.Platform.numBits_eq with h | h <;>
      norm_num [core.num.Isize.MAX, UScalar.max_USize_eq, Isize.max, Isize.numBits,
        IScalarTy.Isize_numBits_eq, Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq, h]
  step with IScalar.hcast_inBounds_spec .Usize core.num.Isize.MAX hs as ⟨signedMax, hsigned⟩
  have hb : core.num.Usize.BITS.val ≤ UScalar.max .Usize := by
    rcases System.Platform.numBits_eq with h | h <;>
      norm_num [core.num.Usize.BITS, Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq,
        UScalar.max_USize_eq, h]
  step with UScalar.cast_inBounds_spec .Usize core.num.Usize.BITS hb as ⟨bits, hcast⟩
  step with Usize.div_spec bits (y := 8#usize) (by decide) as ⟨bytes, hbytes⟩
  have hb' : bytes.val = System.Platform.numBits / 8 := by
    simpa only [hcast, UScalarTy.Usize_numBits_eq] using hbytes
  have hnz : bytes.val ≠ 0 := by rw [hb']; rcases System.Platform.numBits_eq with h | h <;> simp [h]
  step with Usize.div_spec signedMax (y := bytes) hnz as ⟨slots, hslots⟩
  have hsign : signedMax.val = core.num.Isize.MAX.val.toNat := by
    simpa [core.num.Isize.MAX] using congrArg Int.toNat hsigned
  rw [hslots, hsign, hb', maxNames]

private theorem max_names_lt : maxNames < Usize.max := by
  rcases System.Platform.numBits_eq with h | h <;>
    norm_num [maxNames, core.num.Isize.MAX, Isize.max, Isize.numBits,
      IScalarTy.Isize_numBits_eq, Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq, h]

private theorem max_width_spec (old current : Slice eval.Expr) :
    (if old.len < current.len then ok current.len else ok old.len) ⦃ n => n.val = width old current ⦄ := by
  unfold width
  split
  · rename_i h
    have hd : old.val.length ≤ current.val.length := by scalar_tac
    rw [WP.spec_ok, Nat.max_eq_right hd]
    simp
  · rename_i h
    have hd : current.val.length ≤ old.val.length := by scalar_tac
    rw [WP.spec_ok, Nat.max_eq_left hd]
    simp

def HasCapacity (old current : Slice eval.Expr) (requested : Nat) : Prop :=
  width old current ≤ requested ∧ width old current ≤ maxNames

def CheckOutcome (old current : revision_reuse.Revision) (query : eval.Expr) (capacity : Nat) :
    revision_reuse.Reuse → Prop
  | .CapacityLimit => ¬ HasCapacity old.definitions current.definitions capacity
  | .ChangedSorts => HasCapacity old.definitions current.definitions capacity ∧ old.sorts.val ≠ current.sorts.val
  | result => HasCapacity old.definitions current.definitions capacity ∧ old.sorts.val = current.sorts.val ∧
      LoopOutcome old.definitions current.definitions query result

/-- The native checker distinguishes exact structural reuse, a reachable
changed body, a changed declaration table, and capacity exhaustion. -/
theorem check_reuse_spec (arena : store.Store) (old current : revision_reuse.Revision)
    (query : eval.Expr) (capacity : Usize) (maxCost : Nat) (h : Inv arena)
    (hcost : ∀ i < width old.definitions current.definitions,
      comparisonCost (body old.definitions i) ≤ maxCost)
    (hroom : Room arena (width old.definitions current.definitions * maxCost)) :
    revision_reuse.check_reuse arena old current query capacity ⦃ result out =>
      CheckOutcome old current query capacity.val result ∧
        ∃ spent ≤ width old.definitions current.definitions * maxCost, Kept arena out spent ⦄ := by
  unfold revision_reuse.check_reuse
  step with max_width_spec old.definitions current.definitions as ⟨n, hn⟩
  split
  · rename_i hbad
    rw [WP.spec_ok]
    refine ⟨?_, 0, Nat.zero_le _, kept_refl _ h⟩
    change ¬ HasCapacity old.definitions current.definitions capacity.val
    intro he
    have := he.1
    scalar_tac
  · rename_i hCap
    step with max_names_spec as ⟨limit, hlimit⟩
    split
    · rename_i hbad
      rw [WP.spec_ok]
      refine ⟨?_, 0, Nat.zero_le _, kept_refl _ h⟩
      change ¬ HasCapacity old.definitions current.definitions capacity.val
      intro he
      have := he.2
      scalar_tac
    · rename_i hBound
      have hcap : HasCapacity old.definitions current.definitions capacity.val :=
        ⟨by scalar_tac, by scalar_tac⟩
      have hwidth := hcap.2.trans_lt max_names_lt
      step with same_sorts_spec old.sorts current.sorts as ⟨b, hb⟩
      cases b
      · change WP.spec (ok (revision_reuse.Reuse.ChangedSorts, arena)) _
        rw [WP.spec_ok]
        exact ⟨⟨hcap, fun he => Bool.false_ne_true (hb.2 he)⟩, 0, Nat.zero_le _, kept_refl _ h⟩
      · simp only [↓reduceIte]
        step with empty_seen_spec n as ⟨seen, hseen⟩
        have hqueued : Queued seen.val (Vec.new Usize).val := by
          rw [hseen]
          exact Queued.empty _
        have hlen : seen.val.length = width old.definitions current.definitions := by
          simp [hseen, hn]
        have hc : seen.val.length < Usize.max := hlen.symm ▸ hwidth
        simp only [Vec.deref_mut, lift, bind_ok, uncurry_apply_pair]
        step with mark_calls_spec query seen.slice (Vec.new Usize) hqueued hc as ⟨bits, work, hm⟩
        let seen' : Vec Bool := {slice := bits}
        have hinit : FrontierAt old.definitions current.definitions query seen'.val work.val 0 :=
          FrontierAt.initial hlen hm
        step with checked_loop_spec arena old.definitions current.definitions query work seen' maxCost hcost
          hwidth h hroom hinit as ⟨result, out, hl, spent, hspent, hkeep⟩
        refine ⟨?_, spent, hspent, hkeep⟩
        cases result with
        | Reusable _ | ChangedDefinition _ => exact ⟨hcap, hb.1 rfl, hl⟩
        | CapacityLimit | ChangedSorts => exact hl.elim

/-- A reusable native result certifies equality of the actual source query
relations across the immutable revisions. -/
theorem check_reuse_source_spec {nm : Option Nat → Sym} {names : Nat → Name}
    (arena : store.Store) (old current : revision_reuse.Revision) (query : eval.Expr)
    (capacity : Usize) (maxCost : Nat) (P Q : Program) (r : Rel)
    (hP : ProgramAt nm names arena old.definitions P)
    (hQ : ProgramAt nm names arena current.definitions Q)
    (hasQuery : ExprAt nm names arena query r)
    (oldSorts : SortDecision.SortsAt nm old.sorts P.sorts)
    (currentSorts : SortDecision.SortsAt nm current.sorts Q.sorts)
    (h : Inv arena)
    (hcost : ∀ i < width old.definitions current.definitions,
      comparisonCost (body old.definitions i) ≤ maxCost)
    (hroom : Room arena (width old.definitions current.definitions * maxCost)) :
    revision_reuse.check_reuse arena old current query capacity ⦃ result out =>
      CheckOutcome old current query capacity.val result ∧
        (∃ spent ≤ width old.definitions current.definitions * maxCost, Kept arena out spent) ∧
        ∀ work, result = .Reusable work → P.pairs r = Q.pairs r ⦄ := by
  step with check_reuse_spec arena old current query capacity maxCost h hcost hroom
    as ⟨result, out, hstatus, spent, hbound, hkeep⟩
  refine ⟨hstatus, ⟨spent, hbound, hkeep⟩, ?_⟩
  intro work hworked
  subst result
  have hsorts := sortsAt_eq_of_tables_eq oldSorts currentSorts hstatus.2.1
  exact checked_preserves_pairs hP hQ hasQuery hstatus.2.2.1 hsorts

end RwLogVerified.RevisionReuse
