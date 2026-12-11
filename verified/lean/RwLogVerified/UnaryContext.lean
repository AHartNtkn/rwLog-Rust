import RwLog.Optimized.UnaryContext
import RwlogCore.Funs

/-!
# Refinement for compressed unary contexts

The Rust descriptor uses bounded depths and interned constructor identifiers.
Depth arithmetic is exact within that representation. Composition reports
failure when the result is not uniform or its depth exceeds the word bound.
-/

open Aeneas Aeneas.Std Result
open rwlog_core RwLog

namespace RwLogVerified.UnaryContext

open RwLog.Optimized

abbrev RefContext := RwLog.Optimized.UnaryContext.Context

/-- Interpret a constructor identifier through an intern table and retain
the mathematical value of the depth word. -/
def decode (symbols : Nat → Sym) (c : unary_context.Context) : RefContext :=
  ⟨symbols c.constructor.val, c.depth.val⟩

private theorem val_eq_iff {ty : UScalarTy} (x y : UScalar ty) :
    x.val = y.val ↔ x = y :=
  ⟨UScalar.eq_of_val_eq, UScalar.val_eq_of_eq⟩

private theorem depth_zero_iff (x : U64) : x.val = 0 ↔ x = 0#u64 := by
  simpa using val_eq_iff x 0#u64

private theorem constructor_eq_iff {symbols : Nat → Sym} (hi : Function.Injective symbols)
    (a b : U32) : symbols a.val = symbols b.val ↔ a = b :=
  hi.eq_iff.trans (val_eq_iff a b)

theorem same_spec {symbols : Nat → Sym} (hi : Function.Injective symbols)
    (a b : unary_context.Context) :
    unary_context.same a b ⦃ out =>
      out = UnaryContext.same (decode symbols a) (decode symbols b) ⦄ := by
  unfold unary_context.same
  by_cases hd : a.depth = b.depth
  · by_cases hz : b.depth = 0#u64
    · simp [hd, hz, UnaryContext.same, decode]
    · simp [hd, hz, UnaryContext.same, decode, depth_zero_iff, constructor_eq_iff hi]
  · simp [hd, UnaryContext.same, decode, val_eq_iff]

theorem same_denote_spec {symbols : Nat → Sym} (hi : Function.Injective symbols)
    (a b : unary_context.Context) {V : Type} (t : Term V) :
    unary_context.same a b ⦃ out =>
      out = true ↔ UnaryContext.denote (decode symbols a) t =
        UnaryContext.denote (decode symbols b) t ⦄ := by
  refine WP.spec_mono (same_spec hi a b) ?_
  intro out h
  rw [h]
  exact UnaryContext.same_iff _ _ _

theorem root_spec (symbols : Nat → Sym) (c : unary_context.Context) :
    unary_context.root c ⦃ out =>
      out.map (fun id => symbols id.val) = UnaryContext.root (decode symbols c) ⦄ := by
  unfold unary_context.root
  by_cases hz : c.depth = 0#u64 <;>
    simp [hz, UnaryContext.root, decode, depth_zero_iff]

theorem child_spec (symbols : Nat → Sym) (c : unary_context.Context) :
    unary_context.child c ⦃ out =>
      out.map (decode symbols) = UnaryContext.child (decode symbols c) ⦄ := by
  unfold unary_context.child
  split
  · rename_i hz
    simp [UnaryContext.child, decode, hz]
  · rename_i hz
    have hle : (1#u64).val ≤ c.depth.val := by scalar_tac
    step with U64.sub_spec hle as ⟨d, hd, _⟩
    simp [UnaryContext.child, decode, depth_zero_iff, hz, hd]

/-- The word bound is the only extra restriction on abstract uniform composition. -/
def boundedCompose (outer inner : RefContext) : Option RefContext :=
  if outer.depth + inner.depth ≤ U64.max then UnaryContext.compose outer inner else none

theorem compose_spec {symbols : Nat → Sym} (hi : Function.Injective symbols)
    (outer inner : unary_context.Context) :
    unary_context.compose outer inner ⦃ out =>
      out.map (decode symbols) = boundedCompose (decode symbols outer) (decode symbols inner) ⦄ := by
  have houter : outer.depth.val ≤ U64.max := by scalar_tac
  have hinner : inner.depth.val ≤ U64.max := by scalar_tac
  unfold unary_context.compose
  split
  · rename_i hz
    simp [boundedCompose, UnaryContext.compose, decode, (depth_zero_iff _).2 hz, hinner]
  · rename_i ho
    split
    · rename_i hz
      simp [boundedCompose, UnaryContext.compose, decode, (depth_zero_iff _).2 hz,
        houter, depth_zero_iff, ho]
    · rename_i hi'
      split
      · rename_i hne
        have hne' : outer.constructor.val ≠ inner.constructor.val := by simpa using hne
        by_cases hsum : outer.depth.val + inner.depth.val ≤ U64.max <;>
          simp [boundedCompose, UnaryContext.compose, decode, depth_zero_iff,
            ho, hi', constructor_eq_iff hi, hne', hsum]
      · rename_i hsame
        have hsame' : outer.constructor.val = inner.constructor.val := by simpa using hsame
        have hm : core.num.U64.MAX.val = U64.max := by
          simp [core.num.U64.MAX, U64.rMax, U64.max_eq]
        have hlim : inner.depth.val ≤ core.num.U64.MAX.val := hm ▸ hinner
        step with U64.sub_spec hlim as ⟨limit, hl, _⟩
        split
        · rename_i hlarge
          have hsum : ¬ outer.depth.val + inner.depth.val ≤ U64.max := by scalar_tac
          simp [boundedCompose, decode, hsum]
        · rename_i hok
          have hsum : outer.depth.val + inner.depth.val ≤ U64.max := by scalar_tac
          step with U64.add_spec hsum as ⟨d, hd⟩
          simp [boundedCompose, UnaryContext.compose, decode, depth_zero_iff,
            ho, hi', hsame', hsum, hd]

theorem prefixResidual_spec {symbols : Nat → Sym} (hi : Function.Injective symbols)
    (pat target : unary_context.Context) :
    unary_context.prefix_residual pat target ⦃ out =>
      out.map (decode symbols) =
        UnaryContext.prefixResidual (decode symbols pat) (decode symbols target) ⦄ := by
  have subtract (hconstructor : pat.depth = 0#u64 ∨ pat.constructor = target.constructor)
      (hdepth : pat.depth ≤ target.depth) :
      (do
        let n ← target.depth - pat.depth
        ok (some { target with depth := n })) ⦃ out =>
        out.map (decode symbols) =
          UnaryContext.prefixResidual (decode symbols pat) (decode symbols target) ⦄ := by
    have hle : pat.depth.val ≤ target.depth.val := hdepth
    step with U64.sub_spec hle as ⟨d, hd, _⟩
    simp [UnaryContext.prefixResidual, decode, depth_zero_iff, constructor_eq_iff hi,
      hconstructor, hle, hd]
  unfold unary_context.prefix_residual
  split
  · rename_i hz
    split
    · rename_i hdepth
      exact subtract (Or.inl hz) hdepth
    · rename_i hdepth
      have hn : ¬ pat.depth.val ≤ target.depth.val := hdepth
      simp [UnaryContext.prefixResidual, decode, hn]
  · rename_i hz
    split
    · rename_i hconstructor
      split
      · rename_i hdepth
        exact subtract (Or.inr hconstructor) hdepth
      · rename_i hdepth
        have hn : ¬ pat.depth.val ≤ target.depth.val := hdepth
        simp [UnaryContext.prefixResidual, decode, hn]
    · rename_i hconstructor
      simp [UnaryContext.prefixResidual, decode, depth_zero_iff, constructor_eq_iff hi,
        hz, hconstructor]

/-- The extracted prefix matcher returns exactly the residual for every
finite ground solution at the atomic tail. -/
theorem prefixResidual_denote_spec {symbols : Nat → Sym} (hi : Function.Injective symbols)
    (pat target : unary_context.Context) (atom : Sym) :
    unary_context.prefix_residual pat target ⦃ out =>
      ∀ t : GTerm, UnaryContext.denote (decode symbols pat) t =
          UnaryContext.denote (decode symbols target) (.sym atom) ↔
        ∃ rest, out = some rest ∧ t = UnaryContext.denote (decode symbols rest) (.sym atom) ⦄ := by
  refine WP.spec_mono (prefixResidual_spec hi pat target) ?_
  intro out h t
  rw [UnaryContext.prefixResidual_iff, ← h]
  cases out <;> simp

end RwLogVerified.UnaryContext
