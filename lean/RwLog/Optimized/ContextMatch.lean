import RwLog.Optimized.ContextGrammar

/-! One-way matching with one scoped hole in a periodic context. -/

namespace RwLog.Optimized.ContextMatch

open ContextGrammar
open TermView (ScopedVar ScopedTerm)

variable {V W : Type}

/-- The template has a single hole. The target variable, when present, is
    rigid and has a distinct scoped identity. -/
def Supported (pattern target : View) : Prop :=
  ∃ hole, pattern.leaf = .variable hole ∧ target.leaf ≠ .variable hole

private theorem plug_cancel (path : List Sym) (left right : Term V) :
    plug path left = plug path right ↔ left = right := by
  induction path with
  | nil => rfl
  | cons symbol path ih =>
    change Term.app (.sym symbol) (plug path left) =
      Term.app (.sym symbol) (plug path right) ↔ left = right
    rw [Term.app.injEq, ih]
    simp

private theorem plug_bind (path : List Sym) (tail : Term V) (σ : V → Term W) :
    (plug path tail).bind σ = plug path (tail.bind σ) := by
  induction path with
  | nil => rfl
  | cons symbol path ih =>
    change (Term.app (.sym symbol) (plug path tail)).bind σ =
      Term.app (.sym symbol) (plug path (tail.bind σ))
    rw [Term.bind, ih]
    rfl

private theorem plug_vars (path : List Sym) (tail : Term V) :
    (plug path tail).vars = tail.vars := by
  induction path with
  | nil => rfl
  | cons symbol path ih =>
    change (Term.app (.sym symbol) (plug path tail)).vars = _
    simpa [Term.vars] using ih

theorem instantiate_hole {pattern : View} {hole : ScopedVar}
    (h : pattern.leaf = .variable hole) (σ : ScopedVar → ScopedTerm) :
    pattern.denote.bind σ = plug (pattern.path.spell pattern.period) (σ hole) := by
  simp [View.denote, plug_bind, h, Leaf.denote, Term.bind]

theorem preserve_rigid_leaf {target value : View} {hole : ScopedVar}
    (h : target.leaf ≠ .variable hole) (hleaf : value.leaf = target.leaf) :
    hole ∉ value.denote.vars := by
  rw [View.denote, plug_vars, hleaf]
  cases ht : target.leaf with
  | atom symbol => simp [Leaf.denote, Term.vars]
  | «variable» v => simpa [Leaf.denote, Term.vars, ht, eq_comm] using h

private theorem equal_plug_paths (front rest : List Sym) (candidate : ScopedTerm) (tail : Leaf)
    (h : plug front candidate = plug rest tail.denote) :
    ∃ suffix, rest = front ++ suffix := by
  induction front generalizing rest with
  | nil => exact ⟨rest, rfl⟩
  | cons symbol front ih =>
    cases rest with
    | nil =>
      cases tail <;> contradiction
    | cons other rest =>
      change Term.app (.sym symbol) (plug front candidate) =
        Term.app (.sym other) (plug rest tail.denote) at h
      obtain ⟨he, ht⟩ := Term.app.inj h
      obtain ⟨suffix, rfl⟩ := ih rest ht
      exact ⟨suffix, by simp [Term.sym.inj he]⟩

theorem no_match {pattern target : View} {hole : ScopedVar}
    (hvar : pattern.leaf = .variable hole)
    (h : pattern.path.prefixResidual pattern.period target.period target.path = none) :
    ∀ σ : ScopedVar → ScopedTerm, pattern.denote.bind σ ≠ target.denote := by
  intro σ he
  rw [instantiate_hole hvar, View.denote] at he
  obtain ⟨suffix, hs⟩ := equal_plug_paths _ _ _ _ he
  have hlen := congrArg List.length hs
  simp only [List.length_append, Window.spell_length] at hlen
  have hpref : (target.path.spell target.period).take pattern.path.length =
       pattern.path.spell pattern.period := by
    rw [hs, ← Window.spell_length pattern.period pattern.path]
    simp
  have hp := (Window.prefixResidual_iff pattern.period target.period pattern.path target.path
    (target.path.drop target.period pattern.path.length)).mpr ⟨hpref.symm, by omega, rfl⟩
  rw [h] at hp
  contradiction

/-- The residual is the unique hole value. All symbols of the target, including
    its existing rigid leaf, denote exactly as before the match. -/
theorem matched_iff {pattern target value : View} {hole : ScopedVar}
    (hvar : pattern.leaf = .variable hole)
    (hpath : pattern.path.prefixResidual pattern.period target.period target.path = some value.path)
    (hperiod : value.period = target.period) (hleaf : value.leaf = target.leaf)
    (σ : ScopedVar → ScopedTerm) :
    pattern.denote.bind σ = target.denote ↔ σ hole = value.denote := by
  have h := Window.prefixResidual_spell _ _ _ _ _ hpath
  rw [instantiate_hole hvar]
  change plug (pattern.path.spell pattern.period) (σ hole) =
    plug (target.path.spell target.period) target.leaf.denote ↔
      σ hole = plug (value.path.spell value.period) value.leaf.denote
  rw [h, plug_append, plug_cancel, hperiod, hleaf]

end RwLog.Optimized.ContextMatch
