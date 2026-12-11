import RwLogVerified.CanonicalMap.Core

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog alloc.vec

namespace RwLogVerified.CanonicalMap

def HasRanked (nm : Option Nat → Sym) (ranks : Slice U32) (nodes : List store.Node)
    (term : store.TermId) : Prop :=
  ∃ value, RankedAt nm ranks nodes term.val value

def GroundCheck (nm : Option Nat → Sym) (ranks : Slice U32) (nodes : List store.Node)
    (term : store.TermId) : core.result.Result Unit canonical_map.Error → Prop
  | .Ok _ => HasRanked nm ranks nodes term
  | .Err .CapacityLimit => True
  | .Err _ => ¬HasRanked nm ranks nodes term

private theorem hasRanked_app {nm : Option Nat → Sym} {ranks : Slice U32} {nodes : List store.Node}
    {term a b : store.TermId} (h : nodes[term.val]? = some (.App a b)) :
    HasRanked nm ranks nodes term ↔ HasRanked nm ranks nodes a ∧ HasRanked nm ranks nodes b := by
  constructor
  · rintro ⟨g, hg⟩
    cases hg with
    | sym hh _ => simp [h] at hh
    | app hh hl hr =>
      rw [h] at hh
      cases hh
      exact ⟨⟨_, hl⟩, ⟨_, hr⟩⟩
  · rintro ⟨⟨l, hl⟩, ⟨r, hr⟩⟩
    exact ⟨.app l r, .app h hl hr⟩

private theorem hasRanked_sym {nm : Option Nat → Sym} {ranks : Slice U32} {nodes : List store.Node}
    {term : store.TermId} {symbol : U32} (h : nodes[term.val]? = some (.Sym symbol)) :
    HasRanked nm ranks nodes term ↔ symbol.val < ranks.val.length := by
  constructor
  · rintro ⟨g, hg⟩
    cases hg with
    | sym hh hi =>
      rw [h] at hh
      cases hh
      exact hi
    | app hh _ _ => simp [h] at hh
  · intro hi
    exact ⟨_, .sym h hi⟩

private theorem not_ranked_at_none {nm : Option Nat → Sym} {ranks : Slice U32}
    {nodes : List store.Node} {term : store.TermId} (h : nodes[term.val]? = none) :
    ¬ HasRanked nm ranks nodes term := by
  rintro ⟨g, hg⟩
  obtain ⟨node, hn⟩ := hg.node
  simp [h] at hn

private theorem not_ranked_at_other {nm : Option Nat → Sym} {ranks : Slice U32}
    {nodes : List store.Node} {term : store.TermId} {node : store.Node}
    (h : nodes[term.val]? = some node) (hn : node = .Nil ∨ IsVarNode node) :
    ¬ HasRanked nm ranks nodes term := by
  rintro ⟨g, hg⟩
  cases hg with
  | sym hh _ => rw [hh] at h; cases h; simp [IsVarNode] at hn
  | app hh _ _ => rw [hh] at h; cases h; simp [IsVarNode] at hn

private theorem ground_loop_spec (n : Nat) (nm : Option Nat → Sym) (ranks : Slice U32) :
    ∀ (s : store.Store) (term : store.TermId) (depth fuel : Usize), depth.val = n → Inv s →
      Room s fuel.val → canonical_map.ground s term ranks depth fuel ⦃ out next f =>
      Budget s next fuel f ∧ GroundCheck nm ranks s.nodes.val term out ⦄ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s term depth fuel hn hinv hroom
    rw [canonical_map.ground.eq_def]
    split
    · rw [WP.spec_ok]
      exact ⟨Budget.refl s fuel hinv, trivial⟩
    · rename_i hdepth
      step with inspect_spec s term fuel hinv hroom as ⟨out, s₁, f₁, hb₁, he⟩
      rw [he]
      split
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, residual_same, bind_ok, WP.spec_ok]
        exact ⟨hb₁, trivial⟩
      · cases hnode : s.nodes.val[term.val]? with
        | none =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, residual_same, bind_ok, WP.spec_ok]
          exact ⟨hb₁, not_ranked_at_none hnode⟩
        | some node =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          cases node with
          | V0 | VL _ | VR _ | Nil =>
            rw [WP.spec_ok]
            exact ⟨hb₁, not_ranked_at_other hnode (by simp [IsVarNode])⟩
          | Sym symbol =>
            step with rank_spec ranks symbol as ⟨found, hfound⟩
            rw [hfound]
            cases hslot : ranks.val[symbol.val]? with
            | none =>
              simp only [residual_same, bind_ok, WP.spec_ok]
              refine ⟨hb₁, fun h => ?_⟩
              have hi := (hasRanked_sym hnode).1 h
              rw [List.getElem?_eq_getElem hi] at hslot
              contradiction
            | some value =>
              simp only [bind_ok, WP.spec_ok]
              exact ⟨hb₁, (hasRanked_sym hnode).2 (List.getElem?_eq_some_iff.1 hslot).1⟩
          | App left right =>
            step with Usize.sub_spec (x := depth) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
            have hdec : next.val < n := by scalar_tac
            step with ih next.val hdec s₁ left next f₁ rfl hb₁.inv (hb₁.room hroom)
              as ⟨lresult, s₂, f₂, hb₂, hl⟩
            have hbudget := hb₁.trans hb₂
            rw [hb₁.nodes] at hl
            cases lresult with
            | Err err =>
              simp only [residual_same, bind_ok, WP.spec_ok]
              refine ⟨hbudget, ?_⟩
              cases err <;> simp only [GroundCheck, hasRanked_app hnode] at hl ⊢
              · exact fun h => hl h.1
              · exact fun h => hl h.1
            | Ok value =>
              simp only [bind_ok]
              step with ih next.val hdec s₂ right next f₂ rfl hbudget.inv (hbudget.room hroom)
                as ⟨rresult, s₃, f₃, hb₃, hr⟩
              rw [hbudget.nodes] at hr
              refine ⟨hbudget.trans hb₃, ?_⟩
              cases rresult with
              | Err err =>
                cases err <;> simp only [GroundCheck, hasRanked_app hnode] at hr ⊢
                · exact fun h => hr h.2
                · exact fun h => hr h.2
              | Ok value =>
                exact (hasRanked_app hnode).2 ⟨hl, hr⟩

theorem ground_spec (nm : Option Nat → Sym) (ranks : Slice U32) (s : store.Store)
    (term : store.TermId) (depth fuel : Usize) (hi : Inv s) (hr : Room s fuel.val) :
    canonical_map.ground s term ranks depth fuel ⦃ out next f =>
      Budget s next fuel f ∧ GroundCheck nm ranks s.nodes.val term out ⦄ :=
  ground_loop_spec depth.val nm ranks s term depth fuel rfl hi hr

def OperandAt (nodes : List store.Node) (applied : store.TermId) (expected : U32) (arg : store.TermId) : Prop :=
  ∃ head, nodes[applied.val]? = some (.App head arg) ∧ nodes[head.val]? = some (.Sym expected)

def OperandCheck (nodes : List store.Node) (applied : store.TermId) (expected : U32) :
    core.result.Result store.TermId canonical_map.Error → Prop
  | .Ok arg => OperandAt nodes applied expected arg
  | .Err .CapacityLimit => True
  | .Err _ => ∀ arg, ¬OperandAt nodes applied expected arg

theorem operand_spec (s : store.Store) (applied : store.TermId) (expected : U32) (fuel : Usize)
    (hi : Inv s) (hr : Room s fuel.val) :
    canonical_map.operand s applied expected fuel ⦃ out t f =>
      Budget s t fuel f ∧ OperandCheck s.nodes.val applied expected out ⦄ := by
  unfold canonical_map.operand
  step with inspect_spec s applied fuel hi hr as ⟨out, s₁, f₁, hb₁, he⟩
  rw [he]
  split
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, residual_same, bind_ok, WP.spec_ok]
    exact ⟨hb₁, trivial⟩
  · cases hn : s.nodes.val[applied.val]? with
    | none =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, residual_same, bind_ok, WP.spec_ok]
      exact ⟨hb₁, by simp [OperandCheck, OperandAt, hn]⟩
    | some node =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      cases node with
      | V0 | VL _ | VR _ | Sym _ | Nil =>
        rw [WP.spec_ok]
        exact ⟨hb₁, by simp [OperandCheck, OperandAt, hn]⟩
      | App head first =>
        step with inspect_spec s₁ head f₁ hb₁.inv (hb₁.room hr) as ⟨other, s₂, f₂, hb₂, hh⟩
        have hbudget := hb₁.trans hb₂
        rw [hh, hb₁.nodes]
        by_cases hz : f₁.val = 0
        · rw [ite_eq_left hz]
          simp [residual_same, WP.spec_ok, hbudget, OperandCheck]
        · rw [ite_eq_right hz]
          cases ht : s.nodes.val[head.val]? with
          | none =>
            simp only [residual_same, bind_ok, WP.spec_ok]
            exact ⟨hbudget, by simp [OperandCheck, OperandAt, hn, ht]⟩
          | some node =>
            simp only [bind_ok]
            cases node with
            | V0 | VL _ | VR _ | App _ _ | Nil =>
              rw [WP.spec_ok]
              exact ⟨hbudget, by simp [OperandCheck, OperandAt, hn, ht]⟩
            | Sym found =>
              dsimp only
              split
              · rename_i he
                subst found
                rw [WP.spec_ok]
                exact ⟨hbudget, ⟨head, hn, ht⟩⟩
              · rename_i he
                rw [WP.spec_ok]
                exact ⟨hbudget, by simp [OperandCheck, OperandAt, hn, ht, he]⟩

end RwLogVerified.CanonicalMap
