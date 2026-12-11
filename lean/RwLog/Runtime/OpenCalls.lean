import RwLog.Runtime.DemandSemantics

/-! Replacement of unresolved calls by an upper relation separates the
derivations that still need a call from the call-free part. -/

namespace RwLog.Runtime.OpenCalls

open Optimized

/-- A satisfying branch may use an unresolved call. Its other premises
may use any values from unresolved calls and must use the same witnesses. -/
inductive Possible (M : Interp) : Graph → Assignment → Prop where
  | call {name left right σ} : Possible M (.call name left right) σ
  | choiceLeft {left right σ} : Possible M left σ → Possible M (.choice left right) σ
  | choiceRight {left right σ} : Possible M right σ → Possible M (.choice left right) σ
  | bothLeft {left right σ} : Possible M left σ → right.holds M ⊤ σ → Possible M (.both left right) σ
  | bothRight {left right σ} : left.holds M ⊤ σ → Possible M right σ → Possible M (.both left right) σ
  | hide {count body σ} {locals : Fin count → GTerm} : Possible M body (σ.enter locals) →
      Possible M (.hide count body) σ

theorem upper {M : Interp} {graph : Graph} {σ : Assignment} (possible : Possible M graph σ) :
    graph.holds M ⊤ σ := by
  induction possible with
  | call => trivial
  | choiceLeft _ proof => exact .inl proof
  | choiceRight _ proof => exact .inr proof
  | bothLeft _ right left => exact ⟨left, right⟩
  | bothRight left _ right => exact ⟨left, right⟩
  | hide _ proof => exact ⟨_, proof⟩

/-- Every satisfying assignment either has a call-free derivation or
belongs to the upper relation for branches using unresolved calls. -/
theorem split {M : Interp} (env : Name → PRel) (graph : Graph) (σ : Assignment)
    (member : graph.holds M env σ) : graph.holds M ⊥ σ ∨ Possible M graph σ := by
  induction graph generalizing σ with
  | empty | unit | equation | domain => exact .inl member
  | call => exact .inr .call
  | choice left right ihLeft ihRight =>
    rcases member with lhs | rhs
    · exact (ihLeft σ lhs).elim (fun clean => .inl (.inl clean)) (fun openCall => .inr (.choiceLeft openCall))
    · exact (ihRight σ rhs).elim (fun clean => .inl (.inr clean)) (fun openCall => .inr (.choiceRight openCall))
  | both left right ihLeft ihRight =>
    rcases ihLeft σ member.1 with cleanLeft | openLeft
    · rcases ihRight σ member.2 with cleanRight | openRight
      · exact .inl ⟨cleanLeft, cleanRight⟩
      · exact .inr (.bothRight (left.holds_mono M le_top σ member.1) openRight)
    · exact .inr (.bothLeft openLeft (right.holds_mono M le_top σ member.2))
  | hide count body ih =>
    obtain ⟨locals, found⟩ := member
    exact (ih (σ.enter locals) found).elim (fun clean => .inl ⟨locals, clean⟩) (fun openCall => .inr (.hide openCall))

/-- An empty upper observation of the call-dependent branches certifies
that the call-free producer covers the exact demand. -/
theorem exact_of_empty {M : Interp} (env : Name → PRel) (graph : Graph) (key : DemandSemantics.Bindings)
    (refuted : ∀ σ, DemandSemantics.Holds key σ → ¬ Possible M graph σ)
    (σ : Assignment) (requested : DemandSemantics.Holds key σ) :
    graph.holds M env σ ↔ graph.holds M ⊥ σ :=
  ⟨fun member => (split env graph σ member).resolve_right (refuted σ requested),
    fun clean => graph.holds_mono M bot_le σ clean⟩

end RwLog.Runtime.OpenCalls
