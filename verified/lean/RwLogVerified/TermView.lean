import RwLog.Optimized.TermView
import RwLogVerified.UnaryContext
import RwlogCore.Funs

/-!
# Refinement for scoped template reads

An encoded template is a finite tree stored with edges to earlier entries.
The layer for views distinguishes real template indices from synthetic
symbols and residual unary wrappers. The extracted reader follows only
zero-depth wrappers, using the decreasing index to justify termination.
-/

open Aeneas Aeneas.Std Result
open rwlog_core RwLog

namespace RwLogVerified.TermView

open RwLog.Optimized

abbrev Symbols := Nat → Sym
abbrev Arena := Slice term_view.Template

/-- The interpretation of a well-formed index in the immutable arena. -/
inductive TemplateAt (symbols : Symbols) (arena : Arena) : Nat → TermView.Template → Prop where
  | slot {i : Nat} {slot : U32}
      (h : arena.val[i]? = some (.Slot slot)) : TemplateAt symbols arena i (.slot slot.val)
  | sym {i : Nat} {symbol : U32}
      (h : arena.val[i]? = some (.Symbol symbol)) :
      TemplateAt symbols arena i (.sym (symbols symbol.val))
  | app {i : Nat} {lhs rhs : Usize} {a b : TermView.Template}
      (h : arena.val[i]? = some (.App lhs rhs))
      (hleft : lhs.val < i) (hright : rhs.val < i)
      (ha : TemplateAt symbols arena lhs.val a) (hb : TemplateAt symbols arena rhs.val b) :
      TemplateAt symbols arena i (.app a b)
  | uniform {i : Nat} {ctx : unary_context.Context} {tail : Usize} {t : TermView.Template}
      (h : arena.val[i]? = some (.Uniform ctx tail))
      (hlt : tail.val < i) (ht : TemplateAt symbols arena tail.val t) :
      TemplateAt symbols arena i (.uniform (UnaryContext.decode symbols ctx) t)

inductive LocationAt (symbols : Symbols) (arena : Arena) :
    term_view.Location → TermView.Template → Prop where
  | template {i : Usize} {t : TermView.Template} (h : TemplateAt symbols arena i.val t) :
      LocationAt symbols arena (.Template i) t
  | sym (symbol : U32) : LocationAt symbols arena (.Symbol symbol) (.sym (symbols symbol.val))
  | uniform (ctx : unary_context.Context) {tail : Usize} {t : TermView.Template}
      (h : TemplateAt symbols arena tail.val t) :
      LocationAt symbols arena (.Uniform ctx tail) (.uniform (UnaryContext.decode symbols ctx) t)

structure ViewAt (symbols : Symbols) (arena : Arena) (v : term_view.View) (ref : TermView.View) :
    Prop where
  location : LocationAt symbols arena v.location ref.template
  scope : v.scope.val = ref.scope

inductive HeadAt (symbols : Symbols) (arena : Arena) : term_view.Head → TermView.Head → Prop where
  | var (scope : Usize) (slot : U32) :
      HeadAt symbols arena (.Var ⟨scope, slot⟩) (.var ⟨scope.val, slot.val⟩)
  | sym (symbol : U32) : HeadAt symbols arena (.Symbol symbol) (.sym (symbols symbol.val))
  | app {lhs rhs : term_view.View} {a b : TermView.View}
      (ha : ViewAt symbols arena lhs a) (hb : ViewAt symbols arena rhs b) :
      HeadAt symbols arena (.App lhs rhs) (.app a b)

private theorem lookup_bound {arena : Arena} {i : Nat} {node : term_view.Template}
    (h : arena.val[i]? = some node) : i < arena.val.length := by
  by_contra! hge
  rw [List.getElem?_eq_none hge] at h
  contradiction

private theorem TemplateAt.inBounds {symbols : Symbols} {arena : Arena} {i : Nat}
    {t : TermView.Template} (h : TemplateAt symbols arena i t) : i < arena.val.length := by
  cases h <;> exact lookup_bound (by assumption)

private theorem index_spec {arena : Arena} {i : Usize} {node : term_view.Template}
    (h : arena.val[i.val]? = some node) :
    Slice.index_usize arena i ⦃ out => out = node ⦄ := by
  have hb := lookup_bound h
  refine WP.spec_mono (Slice.index_usize_spec arena i hb) ?_
  intro out ho
  rw [List.getElem?_eq_getElem hb] at h
  exact ho.trans (Option.some.inj h)

private theorem uniform_head_spec {symbols : Symbols} {arena : Arena} (res : unary_context.Context)
    (tail scope : Usize) {t : TermView.Template} (ht : TemplateAt symbols arena tail.val t) :
    term_view.uniform_head res tail scope ⦃ out =>
      HeadAt symbols arena out (.app ⟨.sym (symbols res.constructor.val), scope.val⟩
        ⟨.uniform (UnaryContext.decode symbols res) t, scope.val⟩) ⦄ := by
  rw [term_view.uniform_head, WP.spec_ok]
  exact .app ⟨.sym _, rfl⟩ ⟨.uniform _ ht, rfl⟩

private theorem child_none {symbols : Symbols} {ctx : unary_context.Context}
    (h : (none : Option unary_context.Context).map (UnaryContext.decode symbols) =
      Optimized.UnaryContext.child (UnaryContext.decode symbols ctx)) :
    (UnaryContext.decode symbols ctx).depth = 0 := by
  unfold Optimized.UnaryContext.child at h
  split at h
  · assumption
  · contradiction

private theorem child_some {symbols : Symbols} {ctx res : unary_context.Context}
    (h : (some res).map (UnaryContext.decode symbols) =
      Optimized.UnaryContext.child (UnaryContext.decode symbols ctx)) :
    UnaryContext.decode symbols ctx =
      ⟨(UnaryContext.decode symbols res).constructor, (UnaryContext.decode symbols res).depth + 1⟩ := by
  unfold Optimized.UnaryContext.child at h
  split at h
  · contradiction
  · rename_i hn
    have he := Option.some.inj h
    have hc := congrArg Optimized.UnaryContext.Context.constructor he
    have hd := congrArg Optimized.UnaryContext.Context.depth he
    simp only at hc hd
    rw [hc]
    rcases he' : UnaryContext.decode symbols ctx with ⟨ctor, depth⟩
    exact congrArg (Optimized.UnaryContext.Context.mk ctor) (by
      change (UnaryContext.decode symbols ctx).depth ≠ 0 at hn
      rw [he'] at hn hd
      simp only at hn hd
      omega)

private theorem zero_uniform_read {symbols : Symbols} {ctx : unary_context.Context}
    (h : (none : Option unary_context.Context).map (UnaryContext.decode symbols) =
      Optimized.UnaryContext.child (UnaryContext.decode symbols ctx))
    (t : TermView.Template) (scope : Nat) :
    TermView.View.read ⟨.uniform (UnaryContext.decode symbols ctx) t, scope⟩ =
      TermView.View.read ⟨t, scope⟩ := by
  have hz := child_none h
  rcases he : UnaryContext.decode symbols ctx with ⟨ctor, depth⟩
  rw [he] at hz
  simp only at hz
  subst depth
  rfl

private theorem uniform_head_read_spec {symbols : Symbols} {arena : Arena}
    {ctx res : unary_context.Context}
    (h : (some res).map (UnaryContext.decode symbols) =
      Optimized.UnaryContext.child (UnaryContext.decode symbols ctx))
    (tail scope : Usize) {t : TermView.Template} (ht : TemplateAt symbols arena tail.val t) :
    term_view.uniform_head res tail scope ⦃ out =>
      HeadAt symbols arena out
        (TermView.View.read ⟨.uniform (UnaryContext.decode symbols ctx) t, scope.val⟩) ⦄ := by
  rw [child_some h, TermView.View.read_uniform_succ]
  exact uniform_head_spec res tail scope ht

def ReadAt (symbols : Symbols) (arena : Arena) (ref : TermView.Head) :
    Option term_view.Head → Prop
  | none => False
  | some head => HeadAt symbols arena head ref

private theorem read_template_spec {symbols : Symbols} {arena : Arena} {index scope : Usize}
    {t : TermView.Template} (h : TemplateAt symbols arena index.val t) :
    term_view.read_template arena index scope ⦃ out =>
      ReadAt symbols arena (TermView.View.read ⟨t, scope.val⟩) out ⦄ := by
  unfold term_view.read_template term_view.read_template_loop
  refine loop.spec_decr_nat (fun i : Usize => i.val)
    (fun i => ∃ t', TemplateAt symbols arena i.val t' ∧
      TermView.View.read ⟨t', scope.val⟩ = TermView.View.read ⟨t, scope.val⟩)
    _ _ _ ?_ ⟨t, h, rfl⟩
  rintro i ⟨ref, hi, hread⟩
  have hbound := hi.inBounds
  have hoob : ¬ i ≥ Slice.len arena := by scalar_tac
  unfold term_view.read_template_loop.body
  simp only [hoob, ↓reduceIte]
  cases hi with
  | slot hix =>
    step with index_spec hix as ⟨node, hn⟩
    subst node
    rw [WP.spec_ok]
    unfold ReadAt
    rw [← hread]
    exact .var _ _
  | sym hix =>
    step with index_spec hix as ⟨node, hn⟩
    subst node
    rw [WP.spec_ok]
    unfold ReadAt
    rw [← hread]
    exact .sym _
  | @app _ lhs rhs a b hix hleft hright ha hb =>
    step with index_spec hix as ⟨node, hn⟩
    subst node
    have hl : ¬ lhs ≥ i := by scalar_tac
    have hr : ¬ rhs ≥ i := by scalar_tac
    simp only [hl, hr, ↓reduceIte, WP.spec_ok]
    unfold ReadAt
    rw [← hread]
    exact .app ⟨.template ha, rfl⟩ ⟨.template hb, rfl⟩
  | @uniform _ ctx tail body hix hlt ht =>
    step with index_spec hix as ⟨node, hn⟩
    subst node
    have htail : ¬ tail ≥ i := by scalar_tac
    simp only [htail, ↓reduceIte]
    step with UnaryContext.child_spec symbols _ as ⟨child, hc⟩
    cases child with
    | none =>
      rw [WP.spec_ok]
      exact ⟨⟨_, ht, (zero_uniform_read hc _ _).symm.trans hread⟩, hlt⟩
    | some res =>
      step with uniform_head_read_spec hc _ scope ht as ⟨head, hh⟩
      unfold ReadAt
      rw [← hread]
      exact hh

/-- One successful Rust head read returns precisely the corresponding
Lean head. Uniform children retain their compressed depth and scope. -/
theorem read_spec {symbols : Symbols} {arena : Arena} {v : term_view.View} {ref : TermView.View}
    (h : ViewAt symbols arena v ref) :
    term_view.read arena v ⦃ out => ReadAt symbols arena ref.read out ⦄ := by
  obtain ⟨loc, vs⟩ := v
  obtain ⟨t, s⟩ := ref
  obtain ⟨h, hs⟩ := h
  change vs.val = s at hs
  subst s
  unfold term_view.read
  cases h with
  | template ht => exact read_template_spec ht
  | sym symbol =>
    rw [WP.spec_ok]
    exact .sym symbol
  | @uniform ctx tail body ht =>
    have hb := ht.inBounds
    have htail : ¬ tail ≥ Slice.len arena := by scalar_tac
    simp only [htail, ↓reduceIte]
    step with UnaryContext.child_spec symbols ctx as ⟨child, hc⟩
    cases child with
    | none =>
      rw [zero_uniform_read hc]
      exact read_template_spec ht
    | some res =>
      step with uniform_head_read_spec hc _ vs ht as ⟨head, hh⟩
      exact hh

/-- Reading one head and then interpreting its views gives the same scoped
term as forcing the original view under any binding environment. -/
theorem read_force_spec {symbols : Symbols} {arena : Arena} {v : term_view.View}
    {ref : TermView.View} (h : ViewAt symbols arena v ref) (env : TermView.Environment) :
    term_view.read arena v ⦃ out =>
      ∃ raw logical, out = some raw ∧ HeadAt symbols arena raw logical ∧
        logical.force env = ref.force env ⦄ := by
  refine WP.spec_mono (read_spec h) ?_
  intro out hout
  cases out with
  | none => exact False.elim hout
  | some raw => exact ⟨raw, ref.read, rfl, hout, ref.read_force env⟩

end RwLogVerified.TermView
