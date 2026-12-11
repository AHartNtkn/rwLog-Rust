import RwLog.Optimized.ClosureLinearization
import RwLog.Optimized.Normalize

/-! Factoring arbitrary ordered union trees of sequential rows. -/

namespace RwLog.Optimized.UnionFactor

open RwLog.Optimized.ClosureLinearization

inductive Direction where
  | prefix
  | suffix

def placement {α : Type} (compose : α → α → α) (direction : Direction) (common residual : α) : α :=
  match direction with
  | .prefix => compose common residual
  | .suffix => compose residual common

/-- Every leaf has the selected common operand. The residual retains the
entire ordered union tree, including its original association. -/
inductive Rows {α : Type} (union : α → α → α) (attach : α → α) : α → α → Prop where
  | row (part : α) : Rows union attach (attach part) part
  | union {a b a' b'} (left : Rows union attach a a') (right : Rows union attach b b') :
      Rows union attach (union a b) (union a' b')

abbrev SourceRows (direction : Direction) (common : Rel) :=
  Rows RelOf.or (placement RelOf.seq direction common)

theorem denote_eq (M : Interp) (valuation : Name → PRel) {direction : Direction} {common before after : Rel}
    (factor : SourceRows direction common before after) :
    denoteAt M valuation (placement RelOf.seq direction common after) = denoteAt M valuation before := by
  induction factor with
  | row => rfl
  | @union left right left' right' _ _ hl hr =>
    cases direction
    · simp only [placement, denoteAt] at hl hr ⊢
      rw [pcomp_union, hl, hr]
    · simp only [placement, denoteAt] at hl hr ⊢
      rw [union_pcomp, hl, hr]

private theorem collects_subset {Item : Type} (collect : Rel → List Item)
    (hUnion : ∀ a b, collect (.or a b) = collect a ++ collect b)
    (hSeq : ∀ a b, collect (.seq a b) = collect a ++ collect b)
    {direction : Direction} {common before after : Rel} (factor : SourceRows direction common before after) :
    collect (placement RelOf.seq direction common after) ⊆ collect before := by
  induction factor with
  | row => exact fun _ h => h
  | @union left right left' right' _ _ hl hr =>
    cases direction <;> simp only [placement, hSeq, hUnion] at hl hr ⊢
    · intro item h
      simp only [List.mem_append] at h
      rcases h with hc | ha | hb
      · exact List.mem_append_left _ (hl (List.mem_append_left _ hc))
      · exact List.mem_append_left _ (hl (List.mem_append_right _ ha))
      · exact List.mem_append_right _ (hr (List.mem_append_right _ hb))
    · intro item h
      simp only [List.mem_append] at h
      rcases h with (ha | hb) | hc
      · exact List.mem_append_left _ (hl (List.mem_append_left _ ha))
      · exact List.mem_append_right _ (hr (List.mem_append_left _ hb))
      · exact List.mem_append_left _ (hl (List.mem_append_right _ hc))

theorem calls_subset {direction : Direction} {common before after : Rel}
    (hf : SourceRows direction common before after) :
    (placement RelOf.seq direction common after).calls ⊆ before.calls :=
  collects_subset RelOf.calls (fun _ _ => rfl) (fun _ _ => rfl) hf

theorem spans_subset {direction : Direction} {common before after : Rel}
    (hf : SourceRows direction common before after) :
    (placement RelOf.seq direction common after).spans ⊆ before.spans :=
  collects_subset RelOf.spans (fun _ _ => rfl) (fun _ _ => rfl) hf

/-- A body that agrees in every valuation preserves the entire recursive
transfer operator, even through mutually recursive names. -/
theorem replace_preserves_meaning (P : Program) (key : Name) (newBody : Rel)
    (hk : key ∈ P.defs.map Prod.fst)
    (heq : ∀ interpretation valuation,
      denoteAt interpretation valuation newBody = denoteAt interpretation valuation (P.body key))
    (interpretation : Interp) :
    (replaceBody P key newBody).meaningAt interpretation = P.meaningAt interpretation := by
  have hstep : (replaceBody P key newBody).stepAt interpretation = P.stepAt interpretation := by
    apply OrderHom.ext
    funext valuation name
    change denoteAt interpretation valuation ((replaceBody P key newBody).body name) =
      denoteAt interpretation valuation (P.body name)
    by_cases hname : name = key
    · subst name
      rw [replaceBody_key P newBody hk]
      exact heq interpretation valuation
    · rw [replaceBody_other P newBody hname]
  simp only [ProgramOf.meaningAt, hstep]

theorem replace_pairs_eq (P : Program) (key : Name) (q : Rel)
    {direction : Direction} {common after : Rel}
    (hk : key ∈ P.defs.map Prod.fst)
    (hf : SourceRows direction common (P.body key) after) :
    (replaceBody P key (placement RelOf.seq direction common after)).pairs q = P.pairs q := by
  simp only [ProgramOf.pairs, ProgramOf.semAt, replaceBody_sorts,
    replace_preserves_meaning P key _ hk (fun M valuation => denote_eq M valuation hf)]

theorem replace_wellFormed {P : Program} {key : Name} {q : Rel}
    {direction : Direction} {common after : Rel}
    (hf : SourceRows direction common (P.body key) after) (hw : P.WellFormed q) :
    (replaceBody P key (placement RelOf.seq direction common after)).WellFormed q := by
  obtain ⟨hnames, hcalls, hsorts, hspans⟩ := hw
  refine ⟨by simpa only [replaceBody_names] using hnames, ?_, hsorts, ?_⟩
  · intro name hn
    rw [replaceBody_names]
    exact hcalls name (List.mem_append.mpr ((List.mem_append.mp hn).imp_right
      (fun h => replaceBody_dependencies RelOf.calls rfl P key _ (calls_subset hf) h)))
  · intro s hs
    exact hspans s (List.mem_append.mpr ((List.mem_append.mp hs).imp_right
      (fun h => replaceBody_dependencies RelOf.spans rfl P key _ (spans_subset hf) h)))

end RwLog.Optimized.UnionFactor
