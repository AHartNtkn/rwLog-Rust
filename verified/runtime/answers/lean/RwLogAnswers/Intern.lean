import RwLogVerified.Runtime.Term.Model

/-! Check an actual arena result and transport its meaning across append-only allocations. -/

namespace RwLogAnswers

open Aeneas Aeneas.Std Result rwlog_term RwLog
open RwLogVerified.Runtime.Term

def ChildrenBefore (id : Usize) : Node → Prop
  | .App left right => left.val < id.val ∧ right.val < id.val
  | _ => True

def Stored (nodes : Slice Node) (id : Usize) (requested : Node) : Prop :=
  nodes.val[id.val]? = some requested ∧ ChildrenBefore id requested

theorem checks_interned_spec (nodes : Slice Node) (id : Usize) (requested : Node) :
    view.checks_interned nodes id requested ⦃ accepted => accepted = true ↔ Stored nodes id requested ⦄ := by
  rw [view.checks_interned, slice_get_list, bind_ok]
  cases loaded : nodes.val[id.val]? with
  | none => exact (WP.spec_ok _).mpr (by simp [Stored, loaded])
  | some actual =>
    dsimp only
    cases requested with
    | Var slot =>
      cases actual <;> exact (WP.spec_ok _).mpr (by simp [Stored, ChildrenBefore, loaded])
    | Sym symbol =>
      cases actual <;> exact (WP.spec_ok _).mpr (by simp [Stored, ChildrenBefore, loaded])
    | App left right =>
      cases actual with
      | Var _ => exact (WP.spec_ok _).mpr (by simp [Stored, loaded])
      | Sym _ => exact (WP.spec_ok _).mpr (by simp [Stored, loaded])
      | App oldLeft oldRight =>
        dsimp only
        split
        · split
          · split
            · have younger : left.val < id.val := by scalar_tac
              exact (WP.spec_ok _).mpr (by simp_all [Stored, ChildrenBefore])
            · have tooOld : ¬ left.val < id.val := by scalar_tac
              exact (WP.spec_ok _).mpr (by simp [Stored, loaded, ChildrenBefore, tooOld])
          · exact (WP.spec_ok _).mpr (by simp_all [Stored])
        · exact (WP.spec_ok _).mpr (by simp_all [Stored])

/-- Every stable arena handle reads the same raw node after publication. -/
def PrefixAt (prior next : Slice Node) : Prop :=
  ∀ (i : Nat) (node : Node), prior.val[i]? = some node → next.val[i]? = some node

theorem PrefixAt.refl (nodes : Slice Node) : PrefixAt nodes nodes :=
  fun _ _ read => read

theorem PrefixAt.trans {a b c : Slice Node} (ab : PrefixAt a b) (bc : PrefixAt b c) : PrefixAt a c :=
  fun i node read => bc i node (ab i node read)

theorem PrefixAt.of_append {prior next : Slice Node} (extra : List Node)
    (new : next.val = prior.val ++ extra) : PrefixAt prior next := by
  intro i node read
  rw [new, List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).1]
  exact read

theorem HeadAt.stable {prior next : Slice Node} {width : Nat} {start : View} {head : Head}
    (extension : PrefixAt prior next) (h : HeadAt prior width start head) : HeadAt next width start head := by
  cases head with
  | Var index =>
    obtain ⟨raw, found, add, fits⟩ := h
    exact ⟨raw, extension _ _ found, add, fits⟩
  | Sym symbol => exact extension _ _ h
  | App left right =>
    obtain ⟨found, leftOffset, rightOffset, l, r⟩ := h
    exact ⟨extension _ _ found, leftOffset, rightOffset, l, r⟩

theorem TermAt.stable {prior next : Slice Node} {symbol : Nat → Sym} {width : Nat} {start : View} {term : Pat}
    (extension : PrefixAt prior next) (h : TermAt prior symbol width start term) : TermAt next symbol width start term := by
  induction h with
  | var head => exact .var (HeadAt.stable extension head)
  | sym head => exact .sym (HeadAt.stable extension head)
  | app head _ _ left right => exact .app (HeadAt.stable extension head) left right

theorem Readiness_stable {prior next : Slice Node} {bindings : Slice (Option View)} {start : View} {head : Head}
    (extension : PrefixAt prior next) (h : Ready prior bindings start head) :
    Ready next bindings start head :=
  ⟨HeadAt.stable extension h.1, h.2⟩

theorem Link_stable {prior next : Slice Node} {bindings : Slice (Option View)} {start target : View}
    (extension : PrefixAt prior next) (h : Link prior bindings start target) :
    Link next bindings start target := by
  obtain ⟨slot, head, entry⟩ := h
  exact ⟨slot, HeadAt.stable extension head, entry⟩

theorem Stored.stable {prior next : Slice Node} {id : Usize} {requested : Node}
    (extension : PrefixAt prior next) (h : Stored prior id requested) : Stored next id requested :=
  ⟨extension _ _ h.1, h.2⟩

theorem model_stable {prior next : Slice Node} {symbol : Nat → Sym} {width : Nat} {env : Slots} {θ : Nat → Pat}
    (extension : PrefixAt prior next) (h : Model prior symbol width env θ) : Model next symbol width env θ := by
  refine ⟨h.identity, h.normal, ?_, ?_⟩
  · intro x rhs seen
    obtain ⟨term, decoded, exactTerm⟩ := h.solves x rhs seen
    exact ⟨term, TermAt.stable extension decoded, exactTerm⟩
  · intro W witness complete index
    apply h.factors witness ?_ index
    intro x rhs seen
    obtain ⟨priorTerm, decodedPrior, _⟩ := h.solves x rhs seen
    obtain ⟨term, decoded, exactTerm⟩ := complete x rhs seen
    have same := term_unique decoded (TermAt.stable extension decodedPrior)
    exact ⟨priorTerm, decodedPrior, same ▸ exactTerm⟩

end RwLogAnswers
