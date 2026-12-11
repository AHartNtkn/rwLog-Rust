import RwLog.Optimized.RootBoundary
import RwLogVerified.WordPlan

/-!
# Native bounded boundary checks

The shared allowance is consumed before an expression or arena node is read.
A refused check leaves the represented snapshot usable by general search.
-/

open Aeneas Aeneas.Std Result
open rwlog_core RwLog

namespace RwLogVerified.RootBoundary

open RwLog.Optimized.RootShape (head)
open RwLog.Optimized.RootBoundary (Bounds)
open RwLogVerified.WordPlan (Reads)

variable {nm : Option Nat → Sym} {names : Nat → Name}

def decode (nm : Option Nat → Sym) (key : root_boundary.Key) :
    RwLog.Optimized.RootShape.Key :=
  (nm (key.symbol.map (fun code => code.val)), key.arity.val)

def UnchangedWithin (before after : store.Store) (fuel remain : Usize) : Prop :=
  remain.val ≤ fuel.val ∧ Reads before after (fuel.val - remain.val)

theorem UnchangedWithin.refl (arena : store.Store) (hi : Inv arena) (fuel : Usize) :
    UnchangedWithin arena arena fuel fuel :=
  ⟨le_rfl, Reads.refl _ hi _⟩

theorem UnchangedWithin.trans {before middle after : store.Store} {fuel rem last : Usize}
    (h : UnchangedWithin before middle fuel rem) (g : UnchangedWithin middle after rem last) :
    UnchangedWithin before after fuel last := by
  refine ⟨g.1.trans h.1, (h.2.trans g.2).mono ?_⟩
  have h₁ := h.1
  have h₂ := g.1
  omega

theorem UnchangedWithin.room {before after : store.Store} {fuel rem : Usize}
    (h : UnchangedWithin before after fuel rem) (hr : Room before fuel.val) : Room after rem.val := by
  apply h.2.room
  have hle := h.1
  rwa [Nat.sub_add_cancel hle]

theorem inspect_spec (arena : store.Store) (term : store.TermId) (hi : Inv arena)
    (hr : Room arena 1) : store.Store.inspect arena term ⦃ node next =>
      node = arena.nodes.val[term.val]? ∧ Reads arena next 1 ⦄ := by
  unfold store.Store.inspect
  dsimp only
  split
  · rename_i hbound
    step with read_spec arena term hi (by scalar_tac) hr as ⟨node, next, hnode, kept⟩
    exact ⟨hnode.symm, ⟨kept.inv, kept.nodes, kept.tbl, kept.ticks.le⟩⟩
  · rw [WP.spec_ok]
    exact ⟨(List.getElem?_eq_none (by scalar_tac)).symm, Reads.refl arena hi 1⟩

private theorem spend_spec (fuel : Usize) :
    root_boundary.spend fuel ⦃ work remain =>
      (work = true → remain.val + 1 = fuel.val) ∧
      (work = false → remain = fuel) ⦄ := by
  unfold root_boundary.spend
  split
  · exact (WP.spec_ok _).mpr ⟨by simp, fun _ => rfl⟩
  · step as ⟨remain, hremain⟩
    exact ⟨by scalar_tac, by simp⟩

private theorem same_key_spec (hnm : Function.Injective nm)
    (left right : root_boundary.Key) :
    root_boundary.same_key left right ⦃ answer =>
      answer = true ↔ decode nm left = decode nm right ⦄ := by
  unfold root_boundary.same_key
  obtain ⟨ls, la⟩ := left
  obtain ⟨rs, ra⟩ := right
  simp only
  by_cases h : la = ra
  · subst ra
    cases ls <;> cases rs <;> simp [decode, hnm.eq_iff]
    scalar_tac
  · have hv : la.val ≠ ra.val := by scalar_tac
    simp [h, hv, decode]

def RootAt (nm : Option Nat → Sym) (pat : Pat) (result : Option root_boundary.Key) : Prop :=
  ∀ key, result = some key → head pat = some (decode nm key)

private theorem root_none (nm : Option Nat → Sym) (pat : Pat) : RootAt nm pat none := by
  simp [RootAt]

private theorem charge_spent {arena after : store.Store} {fuel remain : Usize}
    (h : remain.val + 1 = fuel.val) (hr : Reads arena after 1) :
    UnchangedWithin arena after fuel remain :=
  ⟨by omega, hr.mono (by omega)⟩

theorem read_root_spec (fuel : Usize) (arena : store.Store) (term : store.TermId)
    (pat : Pat) (hi : Inv arena) (hp : Repr nm arena.nodes.val term.val pat)
    (hr : Room arena fuel.val) : root_boundary.read_root arena term fuel
      ⦃ root out remain => UnchangedWithin arena out fuel remain ∧ RootAt nm pat root ⦄ := by
  induction hn : fuel.val using Nat.strong_induction_on generalizing fuel arena term pat with
  | h n ih =>
    rw [root_boundary.read_root.eq_def]
    step with spend_spec fuel as ⟨work, left, hwork, hempty⟩
    cases work with
    | false =>
      have he := hempty rfl
      subst left
      simp only [Bool.false_eq_true, ite_false]
      exact (WP.spec_ok _).mpr ⟨UnchangedWithin.refl _ hi _, root_none _ _⟩
    | true =>
      simp only [ite_true]
      have hleft := hwork rfl
      step with inspect_spec arena term hi (hr.mono (by omega)) as ⟨node, next, hnode, hread⟩
      have hcharged := charge_spent hleft hread
      have finish : UnchangedWithin arena next fuel left := hcharged
      rw [hnode]
      cases hp with
      | var hv =>
        obtain ⟨node, hn, hv⟩ := hv.node
        rw [hn]
        cases node <;> simp_all [IsVarNode, RootAt]
      | sym hs =>
        rw [hs]
        simp [RootAt, head, decode, finish]
      | nil hs =>
        rw [hs]
        simp [RootAt, head, decode, finish]
      | @app _ leftTerm rightTerm a b hnode ha _ =>
        rw [hnode]
        have ha' : Repr nm next.nodes.val leftTerm.val a := hread.nodes.symm ▸ ha
        step with ih left.val (by omega) left next leftTerm a hread.inv ha'
          (hcharged.room hr) rfl as ⟨value, after, remain, hcharge, hkey⟩
        have htotal := hcharged.trans hcharge
        cases value with
        | none => exact (WP.spec_ok _).mpr ⟨htotal, root_none _ _⟩
        | some root =>
          dsimp only
          split
          · exact (WP.spec_ok _).mpr ⟨htotal, root_none _ _⟩
          · rename_i hne
            step with Usize.add_spec (x := root.arity) (y := 1#usize) (by scalar_tac) as ⟨arity, ha⟩
            simp [RootAt, htotal, head, hkey root rfl, decode, ha]

open RwLog.Optimized.RootBoundary (bounds_none bounds_span bounds_meet bounds_choice
  bounds_seq_left bounds_seq_right bounds_conv bounds_of_subset clash clash_and clash_seq)

private theorem span_bounds (M : Interp) (side : Bool) (sp : Span)
    {value : Option root_boundary.Key}
    (h : RootAt nm (RwLog.Optimized.RootBoundary.endpoint side (sp.l, sp.r)) value) :
    Bounds side (sp.denAt M) (value.map (decode nm)) := by
  cases value with
  | none => exact bounds_none _ _
  | some key =>
    intro k hk
    obtain rfl := Option.some.inj hk
    exact bounds_span M side sp _ (h key rfl)

theorem endpoint_spec (hnm : Function.Injective nm) (M : Interp) (sem : Name → PRel)
    (arena : store.Store) (expr : eval.Expr) (q : Rel) (side : Bool) (fuel : Usize)
    (hi : Inv arena) (hq : ExprAt nm names arena expr q) (hr : Room arena fuel.val) :
    root_boundary.endpoint arena expr side fuel ⦃ value out remain =>
      UnchangedWithin arena out fuel remain ∧
        Bounds side (denoteAt M sem q) (value.map (decode nm)) ⦄ := by
  induction hn : fuel.val using Nat.strong_induction_on generalizing fuel arena expr q side with
  | h n ih =>
    rw [root_boundary.endpoint.eq_def]
    step with spend_spec fuel as ⟨work, left, hwork, hempty⟩
    cases work with
    | false =>
      have he := hempty rfl
      subst left
      simp only [Bool.false_eq_true, ite_false]
      exact (WP.spec_ok _).mpr ⟨UnchangedWithin.refl _ hi _, bounds_none _ _⟩
    | true =>
      simp only [ite_true]
      have hleft := hwork rfl
      have hspend := charge_spent hleft (Reads.refl arena hi 1)
      have child (state : store.Store) (rem : Usize) (e : eval.Expr) (p : Rel) (s : Bool)
          (he : ExprAt nm names arena e p)
          (hc : UnchangedWithin arena state fuel rem) (hlt : rem.val < fuel.val) :
          root_boundary.endpoint state e s rem ⦃ value out last =>
            UnchangedWithin arena out fuel last ∧ last.val ≤ rem.val ∧
              Bounds s (denoteAt M sem p) (value.map (decode nm)) ⦄ := by
        refine WP.spec_mono (ih rem.val (by omega) state e p s rem
          hc.2.inv (he.extends hc.2.extends) (hc.room hr) rfl) ?_
        rintro ⟨_, _, _⟩ ⟨hr, hb⟩
        exact ⟨hc.trans hr, hr.1, hb⟩
      cases hq with
      | zero | call _ =>
        exact (WP.spec_ok _).mpr ⟨hspend, bounds_none _ _⟩
      | @span raw source hspan =>
        cases side
        · simp only [Bool.false_eq_true, ite_false, bind_ok]
          step with read_root_spec left arena raw.l source.l hi hspan.l (hspend.room hr)
            as ⟨value, out, rem, hcharge, hvalue⟩
          exact ⟨hspend.trans hcharge, span_bounds M false source hvalue⟩
        · simp only [ite_true, bind_ok]
          step with read_root_spec left arena raw.r source.r hi hspan.r (hspend.room hr)
            as ⟨value, out, rem, hcharge, hvalue⟩
          exact ⟨hspend.trans hcharge, span_bounds M true source hvalue⟩
      | @seq a b x y hx hy =>
        cases side
        · simp only [Bool.false_eq_true, ite_false, bind_ok]
          step with child arena left a x false hx hspend (by omega)
            as ⟨value, out, rem, hcharge, _, hvalue⟩
          exact ⟨hcharge, bounds_seq_left hvalue⟩
        · simp only [ite_true, bind_ok]
          step with child arena left b y true hy hspend (by omega)
            as ⟨value, out, rem, hcharge, _, hvalue⟩
          exact ⟨hcharge, bounds_seq_right hvalue⟩
      | @conv a x hx =>
        cases side
        · have hneg : decide (¬ (false = true)) = true := rfl
          rw [hneg]
          step with child arena left a x true hx hspend (by omega)
            as ⟨value, out, rem, hcharge, _, hvalue⟩
          exact ⟨hcharge, bounds_conv hvalue⟩
        · have hneg : decide (¬ (true = true)) = false := rfl
          rw [hneg]
          step with child arena left a x false hx hspend (by omega)
            as ⟨value, out, rem, hcharge, _, hvalue⟩
          exact ⟨hcharge, bounds_conv hvalue⟩
      | @and a b x y hx hy =>
        step with child arena left a x side hx hspend (by omega)
          as ⟨value, first, rem, hfirst, hsub, hvalue⟩
        cases value with
        | some key =>
          exact (WP.spec_ok _).mpr ⟨hfirst, bounds_of_subset Set.inter_subset_left hvalue⟩
        | none =>
          step with child first rem b y side hy hfirst (Nat.lt_of_le_of_lt hsub (by omega))
            as ⟨last, out, rest, hcharge, _, hbound⟩
          exact ⟨hcharge, bounds_of_subset Set.inter_subset_right hbound⟩
      | @or a b x y hx hy =>
        step with child arena left a x side hx hspend (by omega)
          as ⟨value, first, rem, hfirst, hsub, hvalue⟩
        cases value with
        | none => exact (WP.spec_ok _).mpr ⟨hfirst, bounds_none _ _⟩
        | some k =>
          step with child first rem b y side hy hfirst (Nat.lt_of_le_of_lt hsub (by omega))
            as ⟨last, out, rest, hcharge, _, hbound⟩
          cases last with
          | none => exact (WP.spec_ok _).mpr ⟨hcharge, bounds_none _ _⟩
          | some j =>
            step with same_key_spec hnm k j as ⟨same, hsame⟩
            cases same with
            | false =>
              exact (WP.spec_ok _).mpr ⟨hcharge, bounds_none _ _⟩
            | true =>
              refine (WP.spec_ok _).mpr ⟨hcharge, ?_⟩
              simpa [RwLog.Optimized.RootBoundary.choice, hsame.mp rfl, denoteAt] using bounds_choice hvalue hbound

def Separated (left right : PRel) (side other : Bool) : Prop :=
  ∀ a ∈ left, ∀ b ∈ right,
    RwLog.Optimized.RootBoundary.endpoint side a ≠ RwLog.Optimized.RootBoundary.endpoint other b

theorem incompatible_spec (hnm : Function.Injective nm) (M : Interp) (env : Name → PRel)
    (arena : store.Store) (a : eval.Expr) (leftSide : Bool) (b : eval.Expr) (rightSide : Bool)
    (fuel : Usize) {x y : Rel} (hi : Inv arena) (hx : ExprAt nm names arena a x)
    (hy : ExprAt nm names arena b y) (hr : Room arena fuel.val) :
    root_boundary.incompatible arena a leftSide b rightSide fuel ⦃ separated out remain =>
      UnchangedWithin arena out fuel remain ∧
        (separated = true → Separated (denoteAt M env x) (denoteAt M env y) leftSide rightSide) ⦄ := by
  unfold root_boundary.incompatible
  step with endpoint_spec hnm M env arena a x leftSide fuel hi hx hr
    as ⟨first, middle, rem, hmiddle, hfirst⟩
  cases first with
  | none => exact (WP.spec_ok _).mpr ⟨hmiddle, Bool.noConfusion⟩
  | some k =>
    step with endpoint_spec hnm M env middle b y rightSide rem hmiddle.2.inv
      (hy.extends hmiddle.2.extends) (hmiddle.room hr) as ⟨second, out, last, hout, hsecond⟩
    have htotal := hmiddle.trans hout
    cases second with
    | none => exact (WP.spec_ok _).mpr ⟨htotal, Bool.noConfusion⟩
    | some j =>
      step with same_key_spec hnm k j as ⟨same, hsame⟩
      refine ⟨htotal, fun h p hp q hq he => ?_⟩
      have h₁ := hfirst _ rfl p hp
      have h₂ := hsecond _ rfl q hq
      rw [he, h₂] at h₁
      have heq := hsame.mpr (Option.some.inj h₁.symm)
      simp [heq] at h

private theorem separated_seq {left right : PRel} (h : Separated left right true false) :
    left.comp right = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro ⟨x, z⟩ ⟨y, hl, hr⟩
  exact h (x, y) hl (y, z) hr rfl

private theorem separated_and {side : Bool} {left right : PRel}
    (h : Separated left right side side) : left ∩ right = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro p ⟨hl, hr⟩
  exact h p hl p hr rfl

theorem refutes_spec (hnm : Function.Injective nm) {P : Program} {q : Rel}
    (arena : store.Store) (expr : eval.Expr) (fuel : Usize)
    (hi : Inv arena) (hq : ExprAt nm names arena expr q) (hr : Room arena fuel.val) :
    root_boundary.refutes arena expr fuel ⦃ rejected out =>
      Reads arena out fuel.val ∧ (rejected = true → P.pairs q = ∅) ⦄ := by
  unfold root_boundary.refutes
  let env := P.meaningAt P.sorts.interp
  cases hq with
  | zero | span _ | or _ _ | conv _ | call _ =>
    exact (WP.spec_ok _).mpr ⟨Reads.refl _ hi _, Bool.noConfusion⟩
  | @seq a b x y hx hy =>
    step with incompatible_spec hnm P.sorts.interp env arena a true b false fuel hi hx hy hr
      as ⟨rejected, out, remaining, hkeep, hsep⟩
    exact ⟨hkeep.2.mono (Nat.sub_le _ _), fun h => separated_seq (hsep h)⟩
  | @and a b x y hx hy =>
    step with incompatible_spec hnm P.sorts.interp env arena a false b false fuel hi hx hy hr
      as ⟨rejected, middle, remaining, hkeep, hsep⟩
    cases rejected with
    | true =>
      exact (WP.spec_ok _).mpr ⟨hkeep.2.mono (Nat.sub_le _ _), fun _ => separated_and (hsep rfl)⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      step with incompatible_spec hnm P.sorts.interp env middle a true b true remaining hkeep.2.inv
        (hx.extends hkeep.2.extends) (hy.extends hkeep.2.extends) (hkeep.room hr)
        as ⟨result, out, finalFuel, hlast, hfinal⟩
      exact ⟨(hkeep.trans hlast).2.mono (Nat.sub_le _ _), fun h => separated_and (hfinal h)⟩

end RwLogVerified.RootBoundary
