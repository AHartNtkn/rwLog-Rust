import RwLog.Optimized.SortShapeOutside

/-! Exact source reports for one restricted diagonal variable. -/

namespace RwLog.Optimized.SingleGuard

open SortEvidence (Shape)
open SortShapeOutside (atomMask includesOutside includesOutside_exact)

def sortGuard (sort : Name) : Pat := .app (.sym sort) (.var 0)

def literalDisequality (atom : Sym) : Pat :=
  .app (.app (.sym neSym) (.var 0)) (.sym atom)

def canonicalSpan (sort : Name) (barred : List Sym) : Span :=
  ⟨.var 0, .var 0, sortGuard sort :: barred.map literalDisequality⟩

def literals (barred : List Sym) : List GTerm := barred.map Term.sym

@[simp] theorem atomMask_literals (barred : List Sym) : atomMask (literals barred) = barred := by
  induction barred with
  | nil => rfl
  | cons atom rest ih =>
    change atom :: atomMask (literals rest) = atom :: rest
    rw [ih]

def restriction (S : Sorts) (sort : Name) (barred : List Sym) : Set GTerm :=
  {t | S.Mem sort t ∧ t ∉ literals barred}

def diagonal (language : Set GTerm) : PRel :=
  {p | p.1 = p.2 ∧ p.1 ∈ language}

theorem span_denote (S : Sorts) (sort : Name) (barred : List Sym) :
    (canonicalSpan sort barred).denAt S.interp = diagonal (restriction S sort barred) := by
  ext pair
  constructor
  · rintro ⟨σ, hl, hr, hs⟩
    change pair.1 = σ 0 at hl
    change pair.2 = σ 0 at hr
    refine ⟨hl.trans hr.symm, ?_, ?_⟩
    · have h := hs (sortGuard sort) List.mem_cons_self
      simpa [hl, sortGuard, Term.bind, Sorts.interp, Sorts.Holds] using h
    · intro he
      rcases List.mem_map.mp he with ⟨atom, hm, ha⟩
      have h := hs (literalDisequality atom) (List.mem_cons_of_mem _ (List.mem_map_of_mem hm))
      have hne : σ 0 ≠ .sym atom := by
        simpa [literalDisequality, Term.bind, Sorts.interp, Sorts.Holds] using h
      exact hne (hl.symm.trans ha.symm)
  · rintro ⟨he, hs, hn⟩
    refine ⟨fun _ => pair.1, rfl, he.symm, ?_⟩
    intro guard hguard
    rcases List.mem_cons.mp hguard with rfl | hm
    · exact hs
    · rcases List.mem_map.mp hm with ⟨atom, ha, rfl⟩
      have hne : pair.1 ≠ .sym atom :=
        fun he' => hn (he'.symm ▸ List.mem_map_of_mem ha)
      exact ⟨rfl, hne⟩

private theorem restriction_eq (S : Sorts) (sort : Name) (barred : List Sym)
    (shape : Shape) (h : SortEvidence.classifyName S sort = some shape) :
    restriction S sort barred = {t | t ∈ shape.den ∧ t ∉ literals barred} := by
  ext term
  exact and_congr_left' (SortEvidence.classifyName_correct h term)

inductive Report where
  | empty
  | singleton (symbol : Sym)
  deriving DecidableEq, Repr

def Report.den : Report → PRel
  | .empty => ∅
  | .singleton symbol => {(.sym symbol, .sym symbol)}

theorem empty_exact (P : Program) (sort : Name) (barred : List Sym)
    (shape : Shape) (h : SortEvidence.classifyName P.sorts sort = some shape)
    (he : includesOutside shape .empty barred = true) :
    P.pairs (.span (canonicalSpan sort barred)) = Report.empty.den := by
  change (canonicalSpan sort barred).denAt P.sorts.interp = _
  rw [span_denote, restriction_eq _ _ _ _ h]
  rw [← atomMask_literals barred, includesOutside_exact] at he
  ext pair
  constructor
  · rintro ⟨_, hs, hn⟩
    exact he pair.1 hs hn
  · simp [Report.den]

theorem singleton_exact (P : Program) (sort atom : Sym) (barred : List Sym)
    (h : SortEvidence.classifyName P.sorts sort = some (.singleton atom))
    (he : includesOutside (.singleton atom) .empty barred = false) :
    P.pairs (.span (canonicalSpan sort barred)) = (Report.singleton atom).den := by
  have hb : atom ∉ barred := by
    intro hm
    simp [includesOutside, hm] at he
  have hn : Term.sym atom ∉ literals barred := by
    rw [← SortShapeOutside.mem_atomMask, atomMask_literals]
    exact hb
  change (canonicalSpan sort barred).denAt P.sorts.interp = _
  rw [span_denote, restriction_eq _ _ _ _ h]
  ext ⟨left, right⟩
  simp only [diagonal, Set.mem_ofPred_eq, SortEvidence.Shape.den, Report.den,
    Set.mem_singleton_iff, Prod.mk.injEq]
  exact ⟨fun ⟨he, hl, _⟩ => ⟨hl, he.symm.trans hl⟩,
    fun ⟨hl, hr⟩ => ⟨hl.trans hr.symm, hl, hl.symm ▸ hn⟩⟩

end RwLog.Optimized.SingleGuard
