import RwLog.Optimized.ClosureLinearization
import RwLogVerified.SourceValidation

/-!
# Verified native closure linearization

The Rust edit replaces one body in a dense source table, before memo creation.
The changed definition may be mutually recursive with its seed. Every
query has the same denotation in the edited table and the original table.
-/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_core RwLog alloc.vec
open RwLogVerified.SourceValidation
open RwLog.Optimized.ClosureLinearization

namespace RwLogVerified.ClosureCompile

private def binaryExpr (index seed : Usize) : eval.Expr :=
  .Or (.Call seed) (.Seq (.Call index) (.Call index))

private def linearExpr (index seed : Usize) : eval.Expr :=
  .Or (.Call seed) (.Seq (.Call seed) (.Call index))

private inductive BodyResult (index : Usize) (original : eval.Expr) : Option eval.Expr → Prop
  | declined (reason : ¬ ∃ seed, seed ≠ index ∧ original = binaryExpr index seed) :
      BodyResult index original none
  | changed (seed : Usize) (distinct : seed ≠ index)
      (before : original = binaryExpr index seed) :
      BodyResult index original (some (linearExpr index seed))

private theorem linear_body_spec (index : Usize) (original : eval.Expr) :
    closure_compile.linear_body index original ⦃ out => BodyResult index original out ⦄ := by
  unfold closure_compile.linear_body
  cases original <;> simp only
  all_goals try solve
    | rw [WP.spec_ok]
      exact .declined (by simp [binaryExpr])
  rename_i seed branch
  cases seed <;> simp only
  all_goals try solve
    | rw [WP.spec_ok]
      exact .declined (by simp [binaryExpr])
  rename_i seed
  cases branch <;> simp only
  all_goals try solve
    | rw [WP.spec_ok]
      exact .declined (by simp [binaryExpr])
  rename_i left right
  cases left <;> simp only
  all_goals try solve
    | rw [WP.spec_ok]
      exact .declined (by simp [binaryExpr])
  rename_i left
  cases right <;> simp only
  all_goals try solve
    | rw [WP.spec_ok]
      exact .declined (by simp [binaryExpr])
  rename_i right
  by_cases hl : left = index <;> by_cases hr : right = index <;> by_cases hs : seed = index
  all_goals simp [bne_iff_ne, hl, hr, hs]
  all_goals first
    | exact .declined (by simp [binaryExpr, *])
    | exact .changed seed hs rfl

variable {nm : Option Nat → Sym} {names : Nat → Name} {arena : store.Store}

private theorem eq_binary_of_at {index seed : Usize} {body : Rel}
    (h : ExprAt nm names arena (binaryExpr index seed) body) :
    body = binaryBody (names index.val) (.call (names seed.val)) := by
  cases h with
  | or hs hs' =>
    cases hs
    cases hs' with
    | seq ha hb => cases ha; cases hb; rfl

private theorem linear_at (index seed : Usize) :
    ExprAt nm names arena (linearExpr index seed)
      (linearBody (names index.val) (.call (names seed.val))) :=
  .or (.call seed) (.seq (.call seed) (.call index))

private theorem dense_entry_name {defs : Slice eval.Expr} {P : Program}
    (h : DenseProgramAt nm names arena defs P) (i : Nat) (hi : i < P.defs.length) :
    P.defs[i].1 = names i := by
  have hb := h.entries.length_eq ▸ hi
  have he := congrArg (fun rows : List Name => rows[i]?) h.names_eq
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem?_range hb] at he
  simpa using he

private theorem dense_replace {definitions : Vec eval.Expr} {P : Program}
    (h : DenseProgramAt nm names arena definitions.slice P)
    (index : Usize) (newExpr : eval.Expr) (newBody : Rel)
    (hn : ExprAt nm names arena newExpr newBody) :
    DenseProgramAt nm names arena (definitions.set index newExpr).slice
      (replaceBody P (names index.val) newBody) := by
  have hset : (definitions.set index newExpr).slice.val = definitions.slice.val.set index.val newExpr :=
    Vec.set_val_eq definitions index newExpr
  refine ⟨h.injective, ?_, ?_⟩
  · simpa only [replaceBody_names, hset, List.length_set] using h.names_eq
  · rw [List.forall₂_iff_get]
    constructor
    · simpa [replaceBody, hset] using h.entries.length_eq
    · intro i hi hc
      have hp : i < P.defs.length := by simpa [replaceBody] using hi
      have hb : i < definitions.val.length := h.entries.length_eq ▸ hp
      have hk := dense_entry_name h i hp
      have hentry := h.entries.get hp hb
      simp only [replaceBody, List.get_eq_getElem, List.getElem_map, hk, hset]
      by_cases he : i = index.val
      · subst i
        simpa [List.getElem_set, hb] using hn
      · have hne : names i ≠ names index.val := fun he' => he (h.injective he')
        simpa [List.getElem_set, he, Ne.symm he, hne] using hentry

/-- A refusal leaves the original table intact. A successful edit keeps
the source names, fixed sorts, well-formedness, and every ground pair. -/
theorem linearize_spec (definitions : Vec eval.Expr) (index : Usize) (P : Program)
    (h : DenseProgramAt nm names arena definitions.slice P) :
    closure_compile.linearize definitions index ⦃ changed next =>
      (changed = false → next = definitions) ∧
      (changed = true → ∃ seed : Usize,
        index.val < definitions.val.length ∧ seed ≠ index ∧
        P.body (names index.val) = binaryBody (names index.val) (.call (names seed.val)) ∧
        let compiled := replaceBody P (names index.val)
          (linearBody (names index.val) (.call (names seed.val)))
        DenseProgramAt nm names arena next.slice compiled ∧
          ∀ query, compiled.pairs query = P.pairs query ∧
            (P.WellFormed query → compiled.WellFormed query)) ⦄ := by
  unfold closure_compile.linearize
  dsimp only
  split
  · simp [WP.spec_ok]
  · rename_i hbound
    have hb : index.val < definitions.val.length := by scalar_tac
    simp only [Vec.index_slice_index, Vec.index_mut_slice_index]
    step with Vec.index_usize_spec definitions index hb as ⟨body, hbody⟩
    step with linear_body_spec index body as ⟨candidate, hresult⟩
    cases hresult with
    | declined => simp [WP.spec_ok]
    | changed seed distinct before =>
      step with Vec.index_mut_usize_spec definitions index hb as ⟨old, put, _, hput⟩
      have hsource := h.programAt index.val
      have hread : definitions.slice.val[index.val]? = some body := by
        change definitions.val[index.val]? = some body
        rw [List.getElem?_eq_getElem hb, hbody]
      rw [hread, before] at hsource
      have he := eq_binary_of_at hsource
      refine ⟨by simp, fun _ => ⟨seed, hb, distinct, he, ?_, ?_⟩⟩
      · rw [hput]
        exact dense_replace h index _ _ (linear_at index seed)
      · intro query
        exact ⟨replace_with_linear P _ _ query ((h.mem_names index.val).2 hb) he,
          fun hw => replace_with_linear_wellFormed hw he⟩

end RwLogVerified.ClosureCompile
