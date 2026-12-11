import RwLogVerified.Eval
import RwLog.Optimized.EpochCollect

/-!
# Extracted epoch-1 rounds

The evaluator unfolds calls while normalizing products. Residual calls retain
only their pending status. The arena bound charges each span operation to its
ordered product in the fused source normalizer.
-/

open Aeneas Aeneas.Std Result

namespace RwLogVerified

open rwlog_core RwLog RwLog.Optimized

private def productJoin (op : epoch_complete.Operation) : List Rel → List Rel → Option (List Rel) :=
  match op with
  | .Seq => EpochNormalize.joinSeq
  | .And => EpochNormalize.mkAnd

private def boundaryBudget (op : epoch_complete.Operation) (nil : Sym) (left right : List Rel) : Nat :=
  match op with
  | .Seq =>
    match left.getLast?, right with
    | some (.span a), .span b :: _ => composeCost nil a b
    | _, _ => 0
  | .And =>
    match left, right with
    | [.span a], [.span b] => meetCost nil a b
    | _, _ => 0

private def productRowBudget (op : epoch_complete.Operation) (nil : Sym) (left : List Rel) :
    List (List Rel) → Nat
  | [] => 0
  | right :: rest => boundaryBudget op nil left right + productRowBudget op nil left rest

private def productsBudget (op : epoch_complete.Operation) (nil : Sym) (right : List (List Rel)) :
    List (List Rel) → Nat
  | [] => 0
  | left :: rest => productRowBudget op nil left right + productsBudget op nil right rest

open EpochNormalize (normalize) in
private def normalizeBudget (nil : Sym) (P : Program) (depth : Nat) (neg : Bool) (q : Rel) : Nat :=
  match q with
  | .zero | .span _ => 0
  | .or a b => normalizeBudget nil P depth neg a + normalizeBudget nil P depth neg b
  | .seq a b =>
    if neg then
      normalizeBudget nil P depth true b + normalizeBudget nil P depth true a +
        productsBudget .Seq nil (normalize P depth true a) (normalize P depth true b)
    else
      normalizeBudget nil P depth false a + normalizeBudget nil P depth false b +
        productsBudget .Seq nil (normalize P depth false b) (normalize P depth false a)
  | .and a b => normalizeBudget nil P depth neg a + normalizeBudget nil P depth neg b +
      productsBudget .And nil (normalize P depth neg b) (normalize P depth neg a)
  | .conv a => normalizeBudget nil P depth (!neg) a
  | .call n =>
    match depth with
    | 0 => 0
    | k + 1 => normalizeBudget nil P k neg (P.body n)
termination_by (depth, sizeOf q)

/-- Arena tick bound from the span operations in the pinned round. -/
def epochRoundBudget (nil : Sym) (P : Program) (depth : Nat) (q : Rel) : Nat :=
  normalizeBudget nil P depth false q

variable {nm : Option Nat → Sym} {names : Nat → Name}

mutual

private inductive FactorAt (nm : Option Nat → Sym) (s : store.Store) :
    epoch_complete.Factor → Rel → Prop where
  | span {x : span.Span} {a : Span} : SpanAt nm s.nodes.val x a → FactorAt nm s (.Span x) (.span a)
  | pending (n : Name) : FactorAt nm s .Pending (.call n)
  | reversePending (n : Name) : FactorAt nm s .Pending (.conv (.call n))
  | both {left right : epoch_complete.Chain} {xs ys : List Rel} :
      ChainAt nm s left xs → ChainAt nm s right ys →
      FactorAt nm s (.Both left right) (.and (EpochNormalize.toRel xs) (EpochNormalize.toRel ys))

private inductive ChainAt (nm : Option Nat → Sym) (s : store.Store) :
    epoch_complete.Chain → List Rel → Prop where
  | last {f : epoch_complete.Factor} {p : Rel} : FactorAt nm s f p → ChainAt nm s (.Last f) [p]
  | more {f : epoch_complete.Factor} {p : Rel} {rest : epoch_complete.Chain} {ps : List Rel} :
      FactorAt nm s f p → ChainAt nm s rest ps → ChainAt nm s (.More f rest) (p :: ps)

end

private inductive ProductsAt (nm : Option Nat → Sym) (s : store.Store) :
    epoch_complete.Products → List (List Rel) → Prop where
  | nil : ProductsAt nm s .Nil []
  | cons {chain : epoch_complete.Chain} {rest : epoch_complete.Products} {p : List Rel} {ps : List (List Rel)} :
      ChainAt nm s chain p → ProductsAt nm s rest ps → ProductsAt nm s (.Cons chain rest) (p :: ps)

private theorem ChainAt.ne_nil {s : store.Store} {x : epoch_complete.Chain} {xs : List Rel}
    (h : ChainAt nm s x xs) : xs ≠ [] := by
  cases h <;> simp

private theorem FactorAt.extends {s s' : store.Store} {x : epoch_complete.Factor} {p : Rel}
    (h : FactorAt nm s x p) (he : Extends s s') : FactorAt nm s' x p :=
  FactorAt.rec (motive_1 := fun f q _ => FactorAt nm s' f q)
    (motive_2 := fun c qs _ => ChainAt nm s' c qs)
    (fun hx => .span (hx.extends he)) .pending .reversePending
    (fun _ _ hl hr => .both hl hr) (fun _ hf => .last hf) (fun _ _ hf hr => .more hf hr) h

private theorem ChainAt.extends {s s' : store.Store} {x : epoch_complete.Chain} {p : List Rel}
    (h : ChainAt nm s x p) (he : Extends s s') : ChainAt nm s' x p :=
  ChainAt.rec (motive_1 := fun f q _ => FactorAt nm s' f q)
    (motive_2 := fun c qs _ => ChainAt nm s' c qs)
    (fun hx => .span (hx.extends he)) .pending .reversePending
    (fun _ _ hl hr => .both hl hr) (fun _ hf => .last hf) (fun _ _ hf hr => .more hf hr) h

private theorem ProductsAt.extends {s s' : store.Store} {x : epoch_complete.Products} {ps : List (List Rel)}
    (h : ProductsAt nm s x ps) (he : Extends s s') : ProductsAt nm s' x ps := by
  induction h with
  | nil => exact .nil
  | cons hp _ ih => exact .cons (hp.extends he) ih

mutual

private theorem copy_factor_eq (factor : epoch_complete.Factor) :
    epoch_complete.copy_factor factor = ok factor := by
  rw [epoch_complete.copy_factor.eq_def]
  cases factor with
  | Span _ | Pending => rfl
  | Both left right => dsimp only; rw [copy_chain_eq left, copy_chain_eq right]; simp only [bind_ok]
termination_by structural factor

private theorem copy_chain_eq (chain : epoch_complete.Chain) :
    epoch_complete.copy_chain chain = ok chain := by
  rw [epoch_complete.copy_chain.eq_def]
  cases chain with
  | Last factor => dsimp only; rw [copy_factor_eq factor]; simp only [bind_ok]
  | More factor rest => dsimp only; rw [copy_factor_eq factor, copy_chain_eq rest]; simp only [bind_ok]
termination_by structural chain

end

private theorem append_products {s : store.Store} {a b : epoch_complete.Products} {xs ys : List (List Rel)}
    (ha : ProductsAt nm s a xs) (hb : ProductsAt nm s b ys) :
    epoch_complete.append a b ⦃ out => ProductsAt nm s out (xs ++ ys) ⦄ := by
  induction ha with
  | nil => rw [epoch_complete.append, WP.spec_ok]; exact hb
  | cons hp _ ih =>
    rw [epoch_complete.append]
    step with ih as ⟨tail, ht⟩
    exact .cons hp ht

private def OptChainAt (nm : Option Nat → Sym) (s : store.Store) :
    Option epoch_complete.Chain → Option (List Rel) → Prop
  | none, none => True
  | some x, some xs => ChainAt nm s x xs
  | _, _ => False

private theorem optChainAt_map_cons {s : store.Store} {out : Option epoch_complete.Chain} {ps : Option (List Rel)}
    {f : epoch_complete.Factor} {p : Rel} (ho : OptChainAt nm s out ps) (hf : FactorAt nm s f p) :
    OptChainAt nm s (out.map (epoch_complete.Chain.More f)) (ps.map (p :: ·)) := by
  cases out <;> cases ps <;> simp only [Option.map_none, Option.map_some, OptChainAt] at *
  exact .more hf ho

private theorem finish_fusion {s' : store.Store} {out : Option span.Span} {source : Option Span}
    (h : OptSpanAt nm s'.nodes.val out source)
    (make : span.Span → epoch_complete.Chain) (specify : Span → List Rel)
    (hmake : ∀ {r a}, SpanAt nm s'.nodes.val r a → ChainAt nm s' (make r) (specify a)) :
    OptChainAt nm s' (out.map make) (source.map specify) := by
  cases out <;> cases source <;> simp only [OptSpanAt, Option.map_none, Option.map_some, OptChainAt] at *
  exact hmake h

private theorem join_seq_spec (hnm : Function.Injective nm) (s : store.Store)
    {left right : epoch_complete.Chain} {ps qs : List Rel}
    (hi : Inv s) (hl : ChainAt nm s left ps) (hr : ChainAt nm s right qs)
    (hroom : Room s (boundaryBudget .Seq (nm none) ps qs)) :
    epoch_complete.join_seq s left right ⦃ out s' =>
      Inv s' ∧ Extends s s' ∧ OptChainAt nm s' out (EpochNormalize.joinSeq ps qs) ∧
        s'.ticks.val ≤ s.ticks.val + boundaryBudget .Seq (nm none) ps qs ⦄ := by
  cases hl with
  | @last f p hf =>
    cases hr with
    | @last g q hg =>
      cases hf <;> cases hg <;>
        simp only [epoch_complete.join_seq.eq_def, copy_factor_eq, copy_chain_eq,
          boundaryBudget, EpochNormalize.joinSeq, List.getLast?_singleton, bind_ok, WP.spec_ok] at hroom ⊢
      all_goals try
        refine ⟨hi, Extends.refl _, ChainAt.more ?_ (.last ?_), Nat.le_refl _⟩ <;>
          solve_by_elim [FactorAt.span, FactorAt.pending, FactorAt.reversePending, FactorAt.both]
      rename_i a x hx b y hy
      step with compose_spec hnm s a b hi hx hy hroom as ⟨out, s', hi', he, ho, ht⟩
      have hout := finish_fusion ho (fun r => .Last (.Span r)) (fun t => [.span t])
        (fun hh => .last (.span hh))
      cases out <;> simp only [WP.spec_ok] <;> exact ⟨hi', he, hout, ht⟩
    | @more g q tail qs hg htail =>
      cases hf <;> cases hg <;>
        simp only [epoch_complete.join_seq.eq_def, copy_factor_eq, copy_chain_eq,
          boundaryBudget, EpochNormalize.joinSeq, List.getLast?_singleton, bind_ok, WP.spec_ok] at hroom ⊢
      all_goals try
        refine ⟨hi, Extends.refl _, ChainAt.more ?_ (.more ?_ htail), Nat.le_refl _⟩ <;>
          solve_by_elim [FactorAt.span, FactorAt.pending, FactorAt.reversePending, FactorAt.both]
      rename_i a x hx b y hy
      step with compose_spec hnm s a b hi hx hy hroom as ⟨out, s', hi', he, ho, ht⟩
      have hout := finish_fusion ho (fun r => .More (.Span r) tail) (fun t => .span t :: qs)
        (fun hh => .more (.span hh) (htail.extends he))
      cases out <;> simp only [WP.spec_ok] <;> exact ⟨hi', he, hout, ht⟩
  | @more f p tail ps hf htail =>
    have hne := htail.ne_nil
    have hb : boundaryBudget .Seq (nm none) (p :: ps) qs = boundaryBudget .Seq (nm none) ps qs := by
      simp only [boundaryBudget, List.getLast?_cons_of_ne_nil hne]
    rw [epoch_complete.join_seq.eq_def, hb, EpochNormalize.joinSeq_prepend p hne qs]
    rw [hb] at hroom
    step with join_seq_spec hnm s hi htail hr hroom as ⟨out, s', hi', he, ho, ht⟩
    have hout := optChainAt_map_cons ho (hf.extends he)
    cases out with
    | none => rw [WP.spec_ok]; exact ⟨hi', he, hout, ht⟩
    | some r =>
      simp only [copy_factor_eq, bind_ok, WP.spec_ok]
      exact ⟨hi', he, hout, ht⟩
termination_by ps.length

private theorem mk_and_spec (hnm : Function.Injective nm) (s : store.Store)
    {left right : epoch_complete.Chain} {ps qs : List Rel}
    (hi : Inv s) (hl : ChainAt nm s left ps) (hr : ChainAt nm s right qs)
    (hroom : Room s (boundaryBudget .And (nm none) ps qs)) :
    epoch_complete.mk_and s left right ⦃ out s' =>
      Inv s' ∧ Extends s s' ∧ OptChainAt nm s' out (EpochNormalize.mkAnd ps qs) ∧
        s'.ticks.val ≤ s.ticks.val + boundaryBudget .And (nm none) ps qs ⦄ := by
  cases hl with
  | @last f p hf =>
    cases hr with
    | @last g q hg =>
      cases hf <;> cases hg <;>
        simp only [epoch_complete.mk_and, copy_chain_eq, boundaryBudget, EpochNormalize.mkAnd, bind_ok, WP.spec_ok] at hroom ⊢
      all_goals try
        refine ⟨hi, Extends.refl _, ChainAt.last (.both (.last ?_) (.last ?_)), Nat.le_refl _⟩ <;>
          solve_by_elim [FactorAt.span, FactorAt.pending, FactorAt.reversePending, FactorAt.both]
      rename_i a x hx b y hy
      step with meet_spec hnm s a b hi hx hy hroom as ⟨out, s', hi', he, ho, ht⟩
      have hout := finish_fusion ho (fun r => .Last (.Span r)) (fun t => [.span t])
        (fun hh => .last (.span hh))
      cases out <;> simp only [WP.spec_ok] <;> exact ⟨hi', he, hout, ht⟩
    | @more g q tail qs hg htail =>
      cases qs with
      | nil => exact False.elim (htail.ne_nil rfl)
      | cons q' qs =>
        simp only [epoch_complete.mk_and, copy_chain_eq, boundaryBudget, EpochNormalize.mkAnd, bind_ok, WP.spec_ok]
        exact ⟨hi, Extends.refl _, .last (.both (.last hf) (.more hg htail)), Nat.le_refl _⟩
  | @more f p tail ps hf htail =>
    cases ps with
    | nil => exact False.elim (htail.ne_nil rfl)
    | cons p' ps =>
      simp only [epoch_complete.mk_and, copy_chain_eq, boundaryBudget, EpochNormalize.mkAnd, bind_ok, WP.spec_ok]
      exact ⟨hi, Extends.refl _, .last (.both (.more hf htail) hr), Nat.le_refl _⟩

private theorem epoch_row_spec (hnm : Function.Injective nm) (op : epoch_complete.Operation) (s : store.Store)
    {a : epoch_complete.Chain} {b : epoch_complete.Products} {x : List Rel} {ys : List (List Rel)}
    (hi : Inv s) (ha : ChainAt nm s a x) (hb : ProductsAt nm s b ys)
    (hroom : Room s (productRowBudget op (nm none) x ys)) :
    epoch_complete.row s op a b ⦃ out s' =>
      Inv s' ∧ Extends s s' ∧ ProductsAt nm s' out (ys.filterMap (productJoin op x)) ∧
        s'.ticks.val ≤ s.ticks.val + productRowBudget op (nm none) x ys ⦄ := by
  cases hb with
  | nil =>
    rw [epoch_complete.row, WP.spec_ok]
    exact ⟨hi, Extends.refl _, .nil, Nat.le_refl _⟩
  | @cons b bs y ys hy hys =>
    have hp : Room s (boundaryBudget op (nm none) x y) := hroom.mono (by rw [productRowBudget]; omega)
    have runTail (s₁ : store.Store) (o : Option epoch_complete.Chain) (hi₁ : Inv s₁) (he₁ : Extends s s₁)
        (ho : OptChainAt nm s₁ o (productJoin op x y))
        (ht₁ : s₁.ticks.val ≤ s.ticks.val + boundaryBudget op (nm none) x y) :
        (do
          let (tail, s₂) ← epoch_complete.row s₁ op a bs
          match o with
          | none => ok (tail, s₂)
          | some r => ok (.Cons r tail, s₂)) ⦃ out s' =>
          Inv s' ∧ Extends s s' ∧ ProductsAt nm s' out ((y :: ys).filterMap (productJoin op x)) ∧
            s'.ticks.val ≤ s.ticks.val + productRowBudget op (nm none) x (y :: ys) ⦄ := by
      have hr : Room s₁ (productRowBudget op (nm none) x ys) := by
        unfold Room at hroom ⊢
        rw [productRowBudget] at hroom
        omega
      step with epoch_row_spec hnm op s₁ hi₁ (ha.extends he₁) (hys.extends he₁) hr
        as ⟨tail, s₂, hi₂, he₂, htail, ht₂⟩
      have ht : s₂.ticks.val ≤ s.ticks.val + productRowBudget op (nm none) x (y :: ys) := by
        rw [productRowBudget]
        omega
      cases hh : productJoin op x y with
      | none =>
        cases o with
        | none =>
          rw [WP.spec_ok]
          exact ⟨hi₂, he₁.trans he₂, by simpa [hh] using htail, ht⟩
        | some _ => simp [OptChainAt, hh] at ho
      | some z =>
        cases o with
        | none => simp [OptChainAt, hh] at ho
        | some r =>
          have hr : ChainAt nm s₁ r z := by simpa [OptChainAt, hh] using ho
          rw [WP.spec_ok]
          exact ⟨hi₂, he₁.trans he₂, by simpa [hh] using ProductsAt.cons (hr.extends he₂) htail, ht⟩
    rw [epoch_complete.row.eq_def]
    cases op
    · step with join_seq_spec hnm s hi ha hy hp as ⟨pair, hi₁, he₁, ho, ht₁⟩
      obtain ⟨o, s₁⟩ := pair
      change WP.spec (Bind.bind (ok (s₁, o)) _) _
      rw [Aeneas.Std.bind_tc_ok]
      exact runTail s₁ o hi₁ he₁ ho ht₁
    · step with mk_and_spec hnm s hi ha hy hp as ⟨pair, hi₁, he₁, ho, ht₁⟩
      obtain ⟨o, s₁⟩ := pair
      change WP.spec (Bind.bind (ok (s₁, o)) _) _
      rw [Aeneas.Std.bind_tc_ok]
      exact runTail s₁ o hi₁ he₁ ho ht₁
termination_by ys.length

private theorem epoch_product_spec (hnm : Function.Injective nm) (op : epoch_complete.Operation) (s : store.Store)
    {a b : epoch_complete.Products} {xs ys : List (List Rel)}
    (hi : Inv s) (ha : ProductsAt nm s a xs) (hb : ProductsAt nm s b ys)
    (hroom : Room s (productsBudget op (nm none) ys xs)) :
    epoch_complete.product s op a b ⦃ out s' =>
      Inv s' ∧ Extends s s' ∧ ProductsAt nm s' out (xs.flatMap fun x => ys.filterMap (productJoin op x)) ∧
        s'.ticks.val ≤ s.ticks.val + productsBudget op (nm none) ys xs ⦄ := by
  cases ha with
  | nil =>
    rw [epoch_complete.product, WP.spec_ok]
    exact ⟨hi, Extends.refl _, .nil, Nat.le_refl _⟩
  | @cons a rest x xs hx hxs =>
    rw [epoch_complete.product]
    have hrow : Room s (productRowBudget op (nm none) x ys) := hroom.mono (by rw [productsBudget]; omega)
    step with epoch_row_spec hnm op s hi hx hb hrow as ⟨head, s₁, hi₁, he₁, hhead, ht₁⟩
    have htail : Room s₁ (productsBudget op (nm none) ys xs) := by
      unfold Room at hroom ⊢
      rw [productsBudget] at hroom
      omega
    step with epoch_product_spec hnm op s₁ hi₁ (hxs.extends he₁) (hb.extends he₁) htail
      as ⟨tail, s₂, hi₂, he₂, hmem, ht₂⟩
    step with append_products (hhead.extends he₂) hmem as ⟨out, hout⟩
    exact ⟨hi₂, he₁.trans he₂, hout, by rw [productsBudget]; omega⟩
termination_by xs.length

private theorem normalize_spec (hnm : Function.Injective nm) (s : store.Store)
    (defs : Slice eval.Expr) (P : Program) (depth : Usize) (neg : Bool) (q : Rel) (e : eval.Expr)
    (hi : Inv s) (hP : ProgramAt nm names s defs P) (hq : ExprAt nm names s e q)
    (hroom : Room s (normalizeBudget (nm none) P depth.val neg q)) :
    epoch_complete.normalize s defs depth neg e ⦃ result s' =>
      Inv s' ∧ Extends s s' ∧ ProductsAt nm s' result (EpochNormalize.normalize P depth.val neg q) ∧
      s'.ticks.val ≤ s.ticks.val + normalizeBudget (nm none) P depth.val neg q ⦄ := by
  cases hq with
  | zero =>
    rw [epoch_complete.normalize, EpochNormalize.normalize, normalizeBudget, WP.spec_ok]
    exact ⟨hi, Extends.refl s, .nil, Nat.le_refl _⟩
  | span ha =>
    cases neg with
    | false =>
      rw [epoch_complete.normalize, EpochNormalize.normalize, normalizeBudget]
      simp only [Bool.false_eq_true, ite_false]
      rw [bind_ok, WP.spec_ok]
      exact ⟨hi, Extends.refl s, .cons (.last (.span ha)) .nil, Nat.le_refl _⟩
    | true =>
      rw [epoch_complete.normalize, EpochNormalize.normalize, normalizeBudget]
      simp only [ite_true]
      rw [bind_ok, WP.spec_ok]
      exact ⟨hi, Extends.refl s, .cons (.last (.span ⟨ha.r, ha.l, ha.c⟩)) .nil, Nat.le_refl _⟩
  | @or a b x y hx hy =>
    rw [epoch_complete.normalize, EpochNormalize.normalize, normalizeBudget]
    rw [normalizeBudget] at hroom
    have hxroom : Room s (normalizeBudget (nm none) P depth.val neg x) := hroom.mono (by omega)
    step with normalize_spec hnm s defs P depth neg x a hi hP hx hxroom
      as ⟨a', s₁, hi₁, he₁, ha, ht₁⟩
    have hyroom : Room s₁ (normalizeBudget (nm none) P depth.val neg y) := by
      unfold Room at hroom ⊢
      omega
    step with normalize_spec hnm s₁ defs P depth neg y b hi₁ (hP.extends he₁)
      (hy.extends he₁) hyroom as ⟨b', s₂, hi₂, he₂, hb, ht₂⟩
    step with append_products (ha.extends he₂) hb as ⟨out, hout⟩
    exact ⟨hi₂, he₁.trans he₂, hout, by omega⟩
  | @seq a b x y hx hy =>
    rw [epoch_complete.normalize, EpochNormalize.normalize, normalizeBudget]
    rw [normalizeBudget] at hroom
    cases neg with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hroom ⊢
      have hxroom : Room s (normalizeBudget (nm none) P depth.val false x) := hroom.mono (by omega)
      step with normalize_spec hnm s defs P depth false x a hi hP hx hxroom
        as ⟨a', s₁, hi₁, he₁, ha, ht₁⟩
      have hyroom : Room s₁ (normalizeBudget (nm none) P depth.val false y) := by
        unfold Room at hroom ⊢
        omega
      step with normalize_spec hnm s₁ defs P depth false y b hi₁ (hP.extends he₁)
        (hy.extends he₁) hyroom as ⟨b', s₂, hi₂, he₂, hb, ht₂⟩
      have hprod : Room s₂ (productsBudget .Seq (nm none)
          (EpochNormalize.normalize P depth.val false y) (EpochNormalize.normalize P depth.val false x)) := by
        unfold Room at hroom ⊢
        omega
      refine WP.spec_mono (epoch_product_spec hnm .Seq s₂ hi₂ (ha.extends he₂) hb hprod) ?_
      rintro ⟨out, s₃⟩ ⟨hi₃, he₃, hout, ht₃⟩
      exact ⟨hi₃, he₁.trans (he₂.trans he₃), hout, by omega⟩
    | true =>
      simp only [ite_true] at hroom ⊢
      have hyroom : Room s (normalizeBudget (nm none) P depth.val true y) := hroom.mono (by omega)
      step with normalize_spec hnm s defs P depth true y b hi hP hy hyroom
        as ⟨b', s₁, hi₁, he₁, hb, ht₁⟩
      have hxroom : Room s₁ (normalizeBudget (nm none) P depth.val true x) := by
        unfold Room at hroom ⊢
        omega
      step with normalize_spec hnm s₁ defs P depth true x a hi₁ (hP.extends he₁)
        (hx.extends he₁) hxroom as ⟨a', s₂, hi₂, he₂, ha, ht₂⟩
      have hprod : Room s₂ (productsBudget .Seq (nm none)
          (EpochNormalize.normalize P depth.val true x) (EpochNormalize.normalize P depth.val true y)) := by
        unfold Room at hroom ⊢
        omega
      refine WP.spec_mono (epoch_product_spec hnm .Seq s₂ hi₂ (hb.extends he₂) ha hprod) ?_
      rintro ⟨out, s₃⟩ ⟨hi₃, he₃, hout, ht₃⟩
      exact ⟨hi₃, he₁.trans (he₂.trans he₃), hout, by omega⟩
  | @and a b x y hx hy =>
    rw [epoch_complete.normalize, EpochNormalize.normalize, normalizeBudget]
    rw [normalizeBudget] at hroom
    have hxroom : Room s (normalizeBudget (nm none) P depth.val neg x) := hroom.mono (by omega)
    step with normalize_spec hnm s defs P depth neg x a hi hP hx hxroom
      as ⟨a', s₁, hi₁, he₁, ha, ht₁⟩
    have hyroom : Room s₁ (normalizeBudget (nm none) P depth.val neg y) := by
      unfold Room at hroom ⊢
      omega
    step with normalize_spec hnm s₁ defs P depth neg y b hi₁ (hP.extends he₁)
      (hy.extends he₁) hyroom as ⟨b', s₂, hi₂, he₂, hb, ht₂⟩
    have hprod : Room s₂ (productsBudget .And (nm none)
        (EpochNormalize.normalize P depth.val neg y) (EpochNormalize.normalize P depth.val neg x)) := by
      unfold Room at hroom ⊢
      omega
    refine WP.spec_mono (epoch_product_spec hnm .And s₂ hi₂ (ha.extends he₂) hb hprod) ?_
    rintro ⟨out, s₃⟩ ⟨hi₃, he₃, hout, ht₃⟩
    exact ⟨hi₃, he₁.trans (he₂.trans he₃), hout, by omega⟩
  | @conv a x hx =>
    rw [epoch_complete.normalize, EpochNormalize.normalize, normalizeBudget]
    rw [normalizeBudget] at hroom
    exact normalize_spec hnm s defs P depth (!neg) x a hi hP hx hroom
  | call i =>
    rw [epoch_complete.normalize]
    split
    · have hz : depth.val = 0 := by scalar_tac
      rw [hz, EpochNormalize.normalize, normalizeBudget, WP.spec_ok]
      cases neg
      · exact ⟨hi, Extends.refl s, .cons (.last (.pending _)) .nil, Nat.le_refl _⟩
      · exact ⟨hi, Extends.refl s, .cons (.last (.reversePending _)) .nil, Nat.le_refl _⟩
    · have hpos : 0 < depth.val := by scalar_tac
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
        have hr : Room s (normalizeBudget (nm none) P k.val neg (P.body (names i.val))) := by
          rwa [hd, normalizeBudget] at hroom
        rw [hd, EpochNormalize.normalize, normalizeBudget]
        exact normalize_spec hnm s defs P k neg _ _ hi hP hb hr
      · rename_i hbound
        have hge : defs.val.length ≤ i.val := by scalar_tac
        have hb := hP i.val
        rw [List.getElem?_eq_none hge] at hb
        have hd : depth.val = (depth.val - 1) + 1 := by omega
        rw [hd, EpochNormalize.normalize, normalizeBudget, hb, EpochNormalize.normalize,
          normalizeBudget, WP.spec_ok]
        exact ⟨hi, Extends.refl s, .nil, Nat.le_refl _⟩
termination_by (depth.val, sizeOf q)

private theorem collect_spec {s : store.Store} {p : epoch_complete.Products} {ps : List (List Rel)}
    (hp : ProductsAt nm s p ps) :
    epoch_complete.collect p ⦃ result =>
      AnswersAt nm s result.1 (EpochNormalize.collect ps).1 ∧
      result.2 = (EpochNormalize.collect ps).2 ⦄ := by
  induction hp with
  | nil =>
    rw [epoch_complete.collect, EpochNormalize.collect, WP.spec_ok]
    exact ⟨.nil, rfl⟩
  | cons hc _ ih =>
    rw [epoch_complete.collect, EpochNormalize.collect]
    step with ih as ⟨answers, closed, ha, hclosed⟩
    cases hc with
    | last hf =>
      cases hf with
      | span hspan =>
        rw [WP.spec_ok]
        exact ⟨.cons hspan ha, hclosed⟩
      | pending n =>
        rw [WP.spec_ok]
        exact ⟨ha, rfl⟩
      | reversePending n =>
        rw [WP.spec_ok]
        exact ⟨ha, rfl⟩
      | both hx hy =>
        rw [WP.spec_ok]
        exact ⟨ha, rfl⟩
    | more hf hr =>
      cases hf <;> cases hr <;> rw [WP.spec_ok] <;> exact ⟨ha, rfl⟩

theorem epoch_round_spec (hnm : Function.Injective nm) (s : store.Store)
    (defs : Slice eval.Expr) (P : Program) (depth : Usize) (q : Rel) (e : eval.Expr)
    (hi : Inv s) (hP : ProgramAt nm names s defs P) (hq : ExprAt nm names s e q)
    (hroom : Room s (epochRoundBudget (nm none) P depth.val q)) :
    epoch_complete.round s defs depth e ⦃ result s' =>
      Inv s' ∧ Extends s s' ∧
      AnswersAt nm s' result.1 (EpochNormalize.roundSpans P q depth.val) ∧
      result.2 = EpochNormalize.roundFinal P q depth.val ∧
      s'.ticks.val ≤ s.ticks.val + epochRoundBudget (nm none) P depth.val q ⦄ := by
  rw [epoch_complete.round]
  step with normalize_spec hnm s defs P depth false q e hi hP hq hroom
    as ⟨products, s', hi', hex, hp, ht⟩
  step with collect_spec hp as ⟨out, ha, hc⟩
  rw [EpochNormalize.collect_normalize_eq_round] at ha hc
  exact ⟨hi', hex, ha, hc, ht⟩

end RwLogVerified
