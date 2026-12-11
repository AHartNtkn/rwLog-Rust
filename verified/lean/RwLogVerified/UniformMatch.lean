import RwLogVerified.TermView

/-!
# Refinement of the uniform matcher

Recognition inspects compact descriptors. A supported match has one scoped
hole on the pattern side and an atomic tail on the ground side. A residual
keeps the target's original tail and its scope, and no-match is an exact
refutation on this fragment.
-/

open Aeneas Aeneas.Std Result
open rwlog_core RwLog
open RwLogVerified.TermView (Symbols Arena ViewAt TemplateAt HeadAt LocationAt ReadAt)

namespace RwLogVerified.UniformMatch

open RwLog.Optimized

abbrev RefContext := Optimized.UnaryContext.Context

private def under (v : TermView.View) (σ : TermView.ScopedVar → GTerm) : GTerm :=
  v.force.bind σ

private def identity (symbols : Symbols) : RefContext := ⟨symbols 0, 0⟩

/-- Inspect a single uniform wrapper, a bare slot, or a bare symbol. -/
def inspectShape (symbols : Symbols) (ref : TermView.View) :
    Option (RefContext × TermView.View) :=
  match ref.template with
  | .slot _ | .sym _ => some (identity symbols, ref)
  | .uniform c tail => some (c, ⟨tail, ref.scope⟩)
  | .app _ _ => none

private theorem inspectShape_under {symbols : Symbols} {ref tail : TermView.View}
    {c : RefContext} (h : inspectShape symbols ref = some (c, tail))
    (σ : TermView.ScopedVar → GTerm) :
    under ref σ = Optimized.UnaryContext.denote c (under tail σ) := by
  obtain ⟨ref, scope⟩ := ref
  cases ref with
  | slot i =>
    simp [inspectShape] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | sym f =>
    simp [inspectShape] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | app a b => simp [inspectShape] at h
  | uniform wrapper child =>
    simp [inspectShape] at h
    rcases h with ⟨rfl, rfl⟩
    exact Optimized.UnaryContext.denote_bind _ _ _

private theorem inspectShape_scope {symbols : Symbols} {ref tail : TermView.View}
    {c : RefContext} (h : inspectShape symbols ref = some (c, tail)) :
    tail.scope = ref.scope := by
  obtain ⟨ref, scope⟩ := ref
  cases ref <;> simp [inspectShape] at h <;> rcases h with ⟨rfl, rfl⟩ <;> rfl

private def IsIndexed (tail : term_view.View) : Prop :=
  ∃ index, tail.location = .Template index

private def InspectAt (symbols : Symbols) (arena : Arena) (ref : TermView.View) :
    Option uniform_match.UniformView → Prop
  | none => inspectShape symbols ref = none
  | some part => ∃ tail, ViewAt symbols arena part.tail tail ∧
      inspectShape symbols ref = some (UnaryContext.decode symbols part.context, tail) ∧
      (part.context.depth.val = 0 ∨ IsIndexed part.tail)

private theorem template_in_bounds {symbols : Symbols} {arena : Arena} {i : Nat}
    {t : TermView.Template} (h : TemplateAt symbols arena i t) : i < arena.val.length := by
  by_contra! hb
  cases h <;> rename_i hindex <;> simp [List.getElem?_eq_none hb] at *

private theorem index_spec {arena : Arena} {i : Usize} {node : term_view.Template}
    (h : arena.val[i.val]? = some node) :
    Slice.index_usize arena i ⦃ out => out = node ⦄ := by
  by_cases hb : i.val < arena.val.length
  · refine WP.spec_mono (Slice.index_usize_spec arena i hb) ?_
    intro out ho
    rw [List.getElem?_eq_getElem hb] at h
    exact ho.trans (Option.some.inj h)
  · rw [List.getElem?_eq_none (by omega)] at h
    contradiction

private theorem wrapped_spec (c : unary_context.Context) (i scope : Usize) :
    uniform_match.wrapped c i scope ⦃ out =>
      out = ⟨c, ⟨.Template i, scope⟩⟩ ⦄ := by
  rw [uniform_match.wrapped, WP.spec_ok]

private theorem inspect_spec {symbols : Symbols} {arena : Arena} {v : term_view.View}
    {ref : TermView.View} (h : ViewAt symbols arena v ref) :
    uniform_match.inspect arena v ⦃ out => InspectAt symbols arena ref out ⦄ := by
  obtain ⟨loc, sc⟩ := v
  obtain ⟨t, scope⟩ := ref
  obtain ⟨h, hs⟩ := h
  change sc.val = scope at hs
  subst scope
  unfold uniform_match.inspect
  cases h with
  | template h =>
    rename_i index
    have hb := template_in_bounds h
    have hge : ¬ index ≥ Slice.len arena := by scalar_tac
    simp only [hge, ↓reduceIte]
    cases h with
    | slot hix =>
      step with index_spec hix as ⟨node, hn⟩
      subst node
      rw [WP.spec_ok]
      exact ⟨_, ⟨.template (.slot hix), rfl⟩, rfl, Or.inl rfl⟩
    | sym hix =>
      step with index_spec hix as ⟨node, hn⟩
      subst node
      rw [WP.spec_ok]
      exact ⟨_, ⟨.template (.sym hix), rfl⟩, rfl, Or.inl rfl⟩
    | app hix _ _ _ _ =>
      step with index_spec hix as ⟨node, hn⟩
      subst node
      rw [WP.spec_ok]
      rfl
    | @uniform _ ctx tail _ hix hlt ht =>
      step with index_spec hix as ⟨node, hn⟩
      subst node
      have hgood : tail < index := by scalar_tac
      simp only [hgood, ↓reduceIte]
      step with wrapped_spec ctx tail sc as ⟨part, hp⟩
      subst part
      exact ⟨_, ⟨.template ht, rfl⟩, rfl, Or.inr ⟨tail, rfl⟩⟩
  | sym f =>
    rw [WP.spec_ok]
    exact ⟨_, ⟨.sym f, rfl⟩, rfl, Or.inl rfl⟩
  | @uniform ctx tail _ h =>
    have hb := template_in_bounds h
    have hgood : tail < Slice.len arena := by scalar_tac
    simp only [hgood, ↓reduceIte]
    step with wrapped_spec ctx tail sc as ⟨part, hp⟩
    subst part
    exact ⟨_, ⟨.template h, rfl⟩, rfl, Or.inr ⟨tail, rfl⟩⟩

private theorem can_index_residual {symbols : Symbols} {pat target res : unary_context.Context}
    {tail : term_view.View} (hidx : target.depth.val = 0 ∨ IsIndexed tail)
    (hres : (some res).map (UnaryContext.decode symbols) =
      Optimized.UnaryContext.prefixResidual (UnaryContext.decode symbols pat)
        (UnaryContext.decode symbols target)) :
    res.depth.val = 0 ∨ IsIndexed tail := by
  rcases hidx with hzero | hidx
  · left
    unfold Optimized.UnaryContext.prefixResidual at hres
    split at hres
    · simp only [Option.map_some, Option.some.injEq] at hres
      have hd := congrArg Optimized.UnaryContext.Context.depth hres
      simp [UnaryContext.decode, hzero] at hd
      exact hd
    · contradiction
  · exact Or.inr hidx

/-- A returned residual keeps the atom's scope. At depth zero it keeps the
whole atom view. At positive depth it reuses the same template index. -/
theorem residual_view_preserves_tail (ctx : unary_context.Context) (atom : term_view.View) :
    uniform_match.residual_view ctx atom ⦃ out =>
      ∀ value, out = some value → value.scope = atom.scope ∧
        (ctx.depth.val = 0 ∧ value = atom ∨
          ∃ index, atom.location = .Template index ∧ value.location = .Uniform ctx index) ⦄ := by
  unfold uniform_match.residual_view
  split
  · rename_i hz
    rw [WP.spec_ok]
    intro value he
    cases he
    exact ⟨rfl, Or.inl ⟨by scalar_tac, rfl⟩⟩
  · cases atom.location with
    | Template i =>
      rw [WP.spec_ok]
      intro value he
      cases he
      exact ⟨rfl, Or.inr ⟨i, rfl, rfl⟩⟩
    | Symbol _ =>
      rw [WP.spec_ok]
      intro _ he
      cases he
    | Uniform _ _ =>
      rw [WP.spec_ok]
      intro _ he
      cases he

private theorem residual_view_spec {symbols : Symbols} {arena : Arena} {atom : term_view.View}
    {ref : TermView.View} (h : ViewAt symbols arena atom ref) (ctx : unary_context.Context)
    (hidx : ctx.depth.val = 0 ∨ IsIndexed atom) :
    uniform_match.residual_view ctx atom ⦃ out =>
      ∃ value logical, out = some value ∧ ViewAt symbols arena value logical ∧
        logical.scope = ref.scope ∧ ∀ σ, under logical σ = Optimized.UnaryContext.denote (UnaryContext.decode symbols ctx)
          (under ref σ) ⦄ := by
  unfold uniform_match.residual_view
  split
  · rename_i hd
    rw [WP.spec_ok]
    refine ⟨atom, ref, rfl, h, rfl, ?_⟩
    intro σ
    have hz : ctx.depth.val = 0 := by scalar_tac
    simp [UnaryContext.decode, Optimized.UnaryContext.denote, Optimized.UnaryContext.wrap, hz]
  · rename_i hd
    have hn : ctx.depth.val ≠ 0 := by scalar_tac
    obtain ⟨i, hi⟩ := hidx.resolve_left hn
    obtain ⟨location, scope⟩ := atom
    obtain ⟨tem, logicalScope⟩ := ref
    have hloc := h.location
    have hs := h.scope
    change location = .Template i at hi
    change scope.val = logicalScope at hs
    subst location
    subst logicalScope
    cases hloc with
    | template ht =>
      rw [WP.spec_ok]
      refine ⟨_, ⟨.uniform (UnaryContext.decode symbols ctx) tem, scope.val⟩,
        rfl, ⟨.uniform ctx ht, rfl⟩, rfl, ?_⟩
      intro σ
      exact Optimized.UnaryContext.denote_bind _ _ _

private def scopedKey (v : term_view.ScopedVar) : TermView.ScopedVar :=
  ⟨v.scope.val, v.slot.val⟩

private theorem read_var_eq {symbols : Symbols} {arena : Arena} {v : term_view.ScopedVar}
    {head : TermView.Head} (h : HeadAt symbols arena (.Var v) head) :
    head = .var (scopedKey v) := by
  cases h
  rfl

private theorem read_sym_eq {symbols : Symbols} {arena : Arena} {f : U32}
    {head : TermView.Head} (h : HeadAt symbols arena (.Symbol f) head) :
    head = .sym (symbols f.val) := by
  cases h
  rfl

private theorem read_app_eq {symbols : Symbols} {arena : Arena} {a b : term_view.View}
    {head : TermView.Head} (h : HeadAt symbols arena (.App a b) head) :
    ∃ l r, head = .app l r := by
  cases h
  exact ⟨_, _, rfl⟩

private theorem under_var {view : TermView.View} {v : TermView.ScopedVar}
    (h : view.read = .var v) (σ : TermView.ScopedVar → GTerm) : under view σ = σ v := by
  unfold under
  rw [← view.read_force .identity, h]
  rfl

private theorem under_sym {view : TermView.View} {f : Sym}
    (h : view.read = .sym f) (σ : TermView.ScopedVar → GTerm) : under view σ = .sym f := by
  unfold under
  rw [← view.read_force .identity, h]
  rfl

private def hole (symbols : Symbols) (view : TermView.View) : Option TermView.ScopedVar := do
  let (_, tail) ← inspectShape symbols view
  match tail.read with
  | .var v => some v
  | _ => none

private def atom (symbols : Symbols) (view : TermView.View) : Option Sym := do
  let (_, tail) ← inspectShape symbols view
  match tail.read with
  | .sym f => some f
  | _ => none

/-- The checked fragment has a uniform pattern around one scoped hole and a
uniform target around an atomic tail. Bare holes and atoms have depth zero. -/
def Supported (symbols : Symbols) (pattern target : TermView.View) : Prop :=
  (hole symbols pattern).isSome ∧ (atom symbols target).isSome

/-- Unsupported is classification of an input representation. Exact failure
and exact residual binding are claims about all ground substitutions. -/
def OutcomeAt (symbols : Symbols) (arena : Arena) (pattern target : TermView.View) :
    uniform_match.Outcome → Prop
  | .Unsupported => ¬ Supported symbols pattern target
  | .NoMatch => Supported symbols pattern target ∧ ∀ σ, under pattern σ ≠ under target σ
  | .Bound binding => Supported symbols pattern target ∧
      ∃ value, ViewAt symbols arena binding.value value ∧ value.scope = target.scope ∧
        (∀ σ τ, under value σ = under value τ) ∧
        ∀ σ, under pattern σ = under target σ ↔ σ (scopedKey binding.variable) = under value σ

/-- The extracted matcher is exact on its checked fragment and signals
fallback outside that fragment. Its substitution denotes a single residual
at the target's existing atom. -/
theorem match_uniform_spec {symbols : Symbols} {arena : Arena} (hinj : Function.Injective symbols)
    {pat tgt : term_view.View} {pattern target : TermView.View}
    (hp : ViewAt symbols arena pat pattern) (ht : ViewAt symbols arena tgt target) :
    uniform_match.match_uniform arena pat tgt ⦃ out =>
      OutcomeAt symbols arena pattern target out ⦄ := by
  unfold uniform_match.match_uniform
  step with inspect_spec hp as ⟨p, hpi⟩
  cases p with
  | none =>
    rw [WP.spec_ok]
    simp [OutcomeAt, Supported, hole, show inspectShape symbols pattern = none from hpi]
  | some pp =>
    obtain ⟨pTail, hpTail, hpShape, _⟩ := hpi
    step with inspect_spec ht as ⟨t, hti⟩
    cases t with
    | none =>
      rw [WP.spec_ok]
      simp [OutcomeAt, Supported, atom, show inspectShape symbols target = none from hti]
    | some tt =>
      obtain ⟨tTail, htTail, htShape, hidx⟩ := hti
      step with RwLogVerified.TermView.read_spec hpTail as ⟨pHead, hpHead⟩
      cases pHead with
      | none => exact False.elim hpHead
      | some head =>
        cases head with
        | Symbol f =>
          rw [WP.spec_ok]
          have he := read_sym_eq hpHead
          simp [OutcomeAt, Supported, hole, hpShape, he]
        | App l r =>
          rw [WP.spec_ok]
          obtain ⟨a, b, he⟩ := read_app_eq hpHead
          simp [OutcomeAt, Supported, hole, hpShape, he]
        | Var key =>
          have hvar := read_var_eq hpHead
          step with RwLogVerified.TermView.read_spec htTail as ⟨tHead, htHead⟩
          cases tHead with
          | none => exact False.elim htHead
          | some head =>
            cases head with
            | Var x =>
              rw [WP.spec_ok]
              have he := read_var_eq htHead
              simp [OutcomeAt, Supported, atom, htShape, he]
            | App l r =>
              rw [WP.spec_ok]
              obtain ⟨a, b, he⟩ := read_app_eq htHead
              simp [OutcomeAt, Supported, atom, htShape, he]
            | Symbol f =>
              have hsym := read_sym_eq htHead
              have hs : Supported symbols pattern target := by
                simp [Supported, hole, atom, hpShape, htShape, hvar, hsym]
              have hpe (σ : TermView.ScopedVar → GTerm) :
                  under pattern σ = Optimized.UnaryContext.denote
                    (UnaryContext.decode symbols pp.context) (σ (scopedKey key)) :=
                (inspectShape_under hpShape σ).trans (congrArg _ (under_var hvar σ))
              have hte (σ : TermView.ScopedVar → GTerm) :
                  under target σ = Optimized.UnaryContext.denote
                    (UnaryContext.decode symbols tt.context) (.sym (symbols f.val)) :=
                (inspectShape_under htShape σ).trans (congrArg _ (under_sym hsym σ))
              step with UnaryContext.prefixResidual_spec hinj pp.context tt.context as ⟨res, hr⟩
              cases res with
              | none =>
                rw [WP.spec_ok]
                refine ⟨hs, ?_⟩
                intro σ
                rw [hpe σ, hte σ]
                intro he
                obtain ⟨leftover, hl, _⟩ :=
                  (Optimized.UnaryContext.prefixResidual_iff _ _ _ _).1 he
                rw [← hr] at hl
                cases hl
              | some residual =>
                have hop := can_index_residual hidx hr
                step with residual_view_spec htTail residual hop as
                  ⟨out, raw, logical, hraw, hval, hscope, hden⟩
                subst out
                rw [WP.spec_ok]
                refine ⟨hs, logical, hval, hscope.trans (inspectShape_scope htShape), ?_, ?_⟩
                · intro σ τ
                  rw [hden σ, hden τ, under_sym hsym σ, under_sym hsym τ]
                · intro σ
                  rw [hpe σ, hte σ, hden σ, under_sym hsym σ,
                    Optimized.UnaryContext.prefixResidual_iff, ← hr]
                  simp

end RwLogVerified.UniformMatch
