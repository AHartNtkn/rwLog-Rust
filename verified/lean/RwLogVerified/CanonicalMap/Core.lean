import RwlogCore.Funs
import RwLogVerified.Repr
import RwLog.Optimized.Closure
import RwLog.Optimized.GroundCanonicalMaps

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog
open RwLog.Optimized.Closure (groundPattern)

namespace RwLogVerified.CanonicalMap

open RwLog.Optimized.GroundCanonicalMaps (compareGround compareGround_lt compareGround_gt)

structure Budget (start finish : store.Store) (before after : Usize) : Prop where
  inv : Inv finish
  nodes : finish.nodes.val = start.nodes.val
  left : after.val ≤ before.val
  ticks : finish.ticks.val + after.val ≤ start.ticks.val + before.val

theorem Budget.refl (s : store.Store) (fuel : Usize) (h : Inv s) : Budget s s fuel fuel :=
  ⟨h, rfl, le_rfl, le_rfl⟩

theorem Budget.trans {s t u : store.Store} {fuel f g : Usize} (h : Budget s t fuel f)
    (h' : Budget t u f g) : Budget s u fuel g :=
  ⟨h'.inv, h'.nodes.trans h.nodes, h'.left.trans h.left, h'.ticks.trans h.ticks⟩

theorem Budget.room {s t : store.Store} {fuel f : Usize} (h : Budget s t fuel f)
    (hr : Room s fuel.val) : Room t f.val := by
  unfold Room at *
  have ht := h.ticks
  omega

/-- Ranks come from one immutable source symbol table. Numeric store handles
can appear in any order. -/
structure RankedSymbols (nm : Option Nat → Sym) (ranks : Slice U32) : Prop where
  injective : Function.Injective nm
  ordered : ∀ a b : U32, ∀ x y : U32,
    ranks.val[a.val]? = some x → ranks.val[b.val]? = some y →
      (x.val < y.val ↔ nm (some a.val) < nm (some b.val))

structure SymbolsAt (nm : Option Nat → Sym) (symbols : canonical_map.Symbols) : Prop where
  nil : nm (some symbols.nil.val) = "nil"
  cons : nm (some symbols.cons.val) = "cons"
  pair : nm (some symbols.pair.val) = "pair"

private theorem u32_fits_usize (symbol : U32) : symbol.val ≤ UScalar.max .Usize := by
  have hs := usize_max_ge
  scalar_tac

theorem rank_spec (ranks : Slice U32) (symbol : U32) :
    canonical_map.rank ranks symbol ⦃ out => out =
      match ranks.val[symbol.val]? with
      | none => .Err .UnmappedSymbol
      | some found => .Ok found ⦄ := by
  unfold canonical_map.rank
  step with UScalar.cast_inBounds_spec .Usize symbol (u32_fits_usize symbol) as ⟨index, he⟩
  split
  · rename_i hlt
    have hbound : index.val < ranks.val.length := by scalar_tac
    step with Slice.index_usize_spec ranks index hbound as ⟨found, hf⟩
    have hs : index.val = symbol.val := by scalar_tac
    simp only [← hs, List.getElem?_eq_getElem hbound, hf]
  · rename_i hge
    have hnone : ranks.val.length ≤ symbol.val := by scalar_tac
    simp only [WP.spec_ok, List.getElem?_eq_none hnone]

private theorem store_inspect (s : store.Store) (term : store.TermId) (hi : Inv s) (hr : Room s 1) :
    store.Store.inspect s term ⦃ node next =>
      node = s.nodes.val[term.val]? ∧ next.nodes.val = s.nodes.val ∧ Inv next ∧
        next.ticks.val ≤ s.ticks.val + 1 ⦄ := by
  rw [store.Store.inspect]
  split
  · rename_i hbound
    have hb : term.val < s.nodes.val.length := by scalar_tac
    step with read_spec s term hi hb hr as ⟨node, next, he, hk⟩
    exact ⟨he.symm, hk.nodes, hk.inv, hk.ticks.le⟩
  · rename_i hbound
    have hb : s.nodes.val.length ≤ term.val := by scalar_tac
    rw [WP.spec_ok, List.getElem?_eq_none hb]
    exact ⟨rfl, rfl, hi, Nat.le_succ _⟩

theorem residual_same (T : Type) {E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      T (core.convert.FromSame E) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem inspect_spec (s : store.Store) (term : store.TermId) (fuel : Usize)
    (hi : Inv s) (hr : Room s fuel.val) :
    canonical_map.inspect s term fuel ⦃ out t f =>
      Budget s t fuel f ∧ out =
        if fuel.val = 0 then .Err .CapacityLimit else
        match s.nodes.val[term.val]? with
        | none => .Err .Malformed
        | some node => .Ok node ⦄ := by
  unfold canonical_map.inspect
  split
  · rename_i hf
    have hz : fuel.val = 0 := by scalar_tac
    simp only [hz, ↓reduceIte, WP.spec_ok]
    exact ⟨Budget.refl s fuel hi, rfl⟩
  · rename_i hf
    have hpos : 0 < fuel.val := by scalar_tac
    step with Usize.sub_spec (x := fuel) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
    step with store_inspect s term hi (hr.mono (by omega)) as ⟨node, t, hnode, hnodes, hout, hcost⟩
    have hleft : next.val + 1 = fuel.val := by scalar_tac
    have hk : Budget s t fuel next := ⟨hout, hnodes, by omega, by omega⟩
    simp only [hnode, Nat.ne_of_gt hpos, ↓reduceIte]
    cases s.nodes.val[term.val]? <;> simp [WP.spec_ok, hk]

def order (o : canonical_map.Order) : Ordering :=
  match o with
  | .Less => .lt
  | .Equal => .eq
  | .Greater => .gt

private theorem rank_lt_iff {nm : Option Nat → Sym} {ranks : Slice U32}
    (h : RankedSymbols nm ranks) {a b x y : U32}
    (ha : ranks.val[a.val]? = some x) (hb : ranks.val[b.val]? = some y) :
    compareGround (.sym (nm (some a.val))) (.sym (nm (some b.val))) = .lt ↔ x.val < y.val := by
  rw [compareGround_lt]
  simp only [RwLog.Optimized.CanonicalMaps.structuralLT, decide_eq_true_eq]
  exact (h.ordered a b x y ha hb).symm

private theorem rank_gt_iff {nm : Option Nat → Sym} {ranks : Slice U32}
    (h : RankedSymbols nm ranks) {a b x y : U32}
    (ha : ranks.val[a.val]? = some x) (hb : ranks.val[b.val]? = some y) :
    compareGround (.sym (nm (some a.val))) (.sym (nm (some b.val))) = .gt ↔ y.val < x.val := by
  rw [compareGround_gt]
  simp only [RwLog.Optimized.CanonicalMaps.structuralLT, decide_eq_true_eq]
  exact (h.ordered b a y x hb ha).symm

theorem compare_rank_spec {nm : Option Nat → Sym} {ranks : Slice U32}
    (h : RankedSymbols nm ranks) {a b x y : U32}
    (ha : ranks.val[a.val]? = some x) (hb : ranks.val[b.val]? = some y) :
    canonical_map.compare_rank x y ⦃ out =>
      order out = compareGround (.sym (nm (some a.val))) (.sym (nm (some b.val))) ⦄ := by
  have hl := rank_lt_iff h ha hb
  have hg := rank_gt_iff h ha hb
  unfold canonical_map.compare_rank
  split
  · rename_i hx
    rw [WP.spec_ok]
    exact (hl.2 (by scalar_tac)).symm
  · rename_i hx
    split
    · rename_i he
      rw [WP.spec_ok]
      have heq : x.val = y.val := by scalar_tac
      have hnotlt : ¬ x.val < y.val := by omega
      have hnotgt : ¬ y.val < x.val := by omega
      cases hc : compareGround (.sym (nm (some a.val))) (.sym (nm (some b.val))) with
      | lt => exact False.elim (hnotlt (hl.1 hc))
      | eq => rfl
      | gt => exact False.elim (hnotgt (hg.1 hc))
    · rename_i hne
      rw [WP.spec_ok]
      exact (hg.2 (by scalar_tac)).symm

inductive RankedAt (nm : Option Nat → Sym) (ranks : Slice U32) (nodes : List store.Node) :
    Nat → GTerm → Prop where
  | sym {id : Nat} {symbol : U32} :
      nodes[id]? = some (.Sym symbol) → symbol.val < ranks.val.length →
      RankedAt nm ranks nodes id (.sym (nm (some symbol.val)))
  | app {id : Nat} {a b : store.TermId} {x y : GTerm} :
      nodes[id]? = some (.App a b) → RankedAt nm ranks nodes a.val x →
      RankedAt nm ranks nodes b.val y → RankedAt nm ranks nodes id (.app x y)

theorem RankedAt.repr {nm : Option Nat → Sym} {ranks : Slice U32} {nodes : List store.Node}
    {id : Nat} {g : GTerm} (h : RankedAt nm ranks nodes id g) : Repr nm nodes id (groundPattern g) := by
  induction h with
  | sym hn _ => exact .sym hn
  | app hn _ _ ih₁ ih₂ => exact .app hn ih₁ ih₂

theorem RankedAt.node {nm : Option Nat → Sym} {ranks : Slice U32} {nodes : List store.Node}
    {id : Nat} {g : GTerm} (h : RankedAt nm ranks nodes id g) :
    ∃ node, nodes[id]? = some node := by
  cases h with
  | sym hn _ => exact ⟨_, hn⟩
  | app hn _ _ => exact ⟨_, hn⟩


theorem inspect_known_spec (s : store.Store) (term : store.TermId) (fuel : Usize)
    (hi : Inv s) (hr : Room s fuel.val) {node : store.Node}
    (hnode : s.nodes.val[term.val]? = some node) :
    canonical_map.inspect s term fuel ⦃ out t f =>
      Budget s t fuel f ∧ (out = .Ok node ∨ out = .Err .CapacityLimit) ⦄ := by
  step with inspect_spec s term fuel hi hr as ⟨out, t, f, h, he⟩
  refine ⟨h, ?_⟩
  rw [he, hnode]
  split <;> simp

theorem rank_known_spec (ranks : Slice U32) (symbol : U32) {value : U32}
    (h : ranks.val[symbol.val]? = some value) :
    canonical_map.rank ranks symbol ⦃ out => out = .Ok value ⦄ := by
  step with rank_spec ranks symbol as ⟨out, he⟩
  simpa only [h] using he

theorem RankedAt.rebase {s t : store.Store} {fuel f : Usize} {nm : Option Nat → Sym} {ranks : Slice U32}
    {id : Nat} {g : GTerm} (h : RankedAt nm ranks s.nodes.val id g) (hb : Budget s t fuel f) :
    RankedAt nm ranks t.nodes.val id g :=
  hb.nodes ▸ h


def Comparison (expected : Ordering) : core.result.Result canonical_map.Order canonical_map.Error → Prop
  | .Ok found => order found = expected
  | .Err e => e = .CapacityLimit

private theorem compare_loop_spec (n : Nat) {nm : Option Nat → Sym} (ranks : Slice U32)
    (hsym : RankedSymbols nm ranks) :
    ∀ (arena : store.Store) (left right : store.TermId) (depth fuel : Usize) (a b : GTerm),
      depth.val = n → Inv arena → Room arena fuel.val →
      RankedAt nm ranks arena.nodes.val left.val a → RankedAt nm ranks arena.nodes.val right.val b →
      canonical_map.compare arena left right ranks depth fuel ⦃ out s f =>
        Budget arena s fuel f ∧ Comparison (compareGround a b) out ⦄ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro arena left right depth fuel a b hn hinv hroom hleft hright
    rw [canonical_map.compare.eq_def]
    split
    · rw [WP.spec_ok]
      exact ⟨Budget.refl arena fuel hinv, rfl⟩
    · rename_i hpositive
      obtain ⟨lnode, hl⟩ := hleft.node
      step with inspect_known_spec arena left fuel hinv hroom hl as ⟨res, s₁, f₁, hb₁, hres⟩
      rcases hres with h | h
      · rw [h]
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        obtain ⟨rnode, hr⟩ := hright.node
        have hr' : s₁.nodes.val[right.val]? = some rnode := hb₁.nodes ▸ hr
        step with inspect_known_spec s₁ right f₁ hb₁.inv (hb₁.room hroom) hr'
          as ⟨res', s₂, f₂, hb₂, hres'⟩
        have hbudget := hb₁.trans hb₂
        rcases hres' with h' | h'
        · rw [h']
          simp only [bind_ok]
          cases hleft with
          | sym hnode ha =>
            have he : lnode = .Sym _ := Option.some.inj (hl.symm.trans hnode)
            subst lnode
            cases hright with
            | sym hnode' hb =>
              have he' : rnode = .Sym _ := Option.some.inj (hr.symm.trans hnode')
              subst rnode
              try dsimp only
              step with rank_known_spec ranks _ (List.getElem?_eq_getElem ha) as ⟨x, hx⟩
              rw [hx]
              simp only [bind_ok]
              step with rank_known_spec ranks _ (List.getElem?_eq_getElem hb) as ⟨y, hy⟩
              rw [hy]
              simp only [bind_ok]
              step with compare_rank_spec hsym (List.getElem?_eq_getElem ha) (List.getElem?_eq_getElem hb)
                as ⟨found, hfound⟩
              exact ⟨hbudget, hfound⟩
            | app hnode' _ _ =>
              have he' : rnode = .App _ _ := Option.some.inj (hr.symm.trans hnode')
              subst rnode
              rw [WP.spec_ok]
              exact ⟨hbudget, rfl⟩
          | app hnode ha hb =>
            have he : lnode = .App _ _ := Option.some.inj (hl.symm.trans hnode)
            subst lnode
            cases hright with
            | sym hnode' _ =>
              have he' : rnode = .Sym _ := Option.some.inj (hr.symm.trans hnode')
              subst rnode
              rw [WP.spec_ok]
              exact ⟨hbudget, rfl⟩
            | app hnode' hc hd =>
              have he' : rnode = .App _ _ := Option.some.inj (hr.symm.trans hnode')
              subst rnode
              try dsimp only
              step with Usize.sub_spec (x := depth) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
              have hdec : next.val < n := by scalar_tac
              step with ih next.val hdec s₂ _ _ next f₂ _ _ rfl hbudget.inv (hbudget.room hroom)
                (ha.rebase hbudget) (hc.rebase hbudget) as ⟨first, s₃, f₃, hb₃, hfirst⟩
              have hbtotal := hbudget.trans hb₃
              cases first with
              | Err e =>
                have he : e = .CapacityLimit := hfirst
                subst e
                simp only [residual_same,
                  bind_ok, WP.spec_ok]
                exact ⟨hbtotal, rfl⟩
              | Ok found =>
                simp only [bind_ok]
                cases found with
                | Less | Greater =>
                  rw [WP.spec_ok]
                  refine ⟨hbtotal, ?_⟩
                  change order _ = compareGround (.app _ _) (.app _ _)
                  unfold compareGround
                  rw [← hfirst]
                  rfl
                | Equal =>
                  step with ih next.val hdec s₃ _ _ next f₃ _ _ rfl hbtotal.inv (hbtotal.room hroom)
                    (hb.rebase hbtotal) (hd.rebase hbtotal) as ⟨out, s₄, f₄, hb₄, hcmp⟩
                  refine ⟨hbtotal.trans hb₄, ?_⟩
                  unfold compareGround
                  rw [← hfirst]
                  exact hcmp
        · simp only [h', residual_same,
            bind_ok, WP.spec_ok]
          exact ⟨hbudget, rfl⟩
      · simp only [h, core.result.Result.Insts.CoreOpsTry.branch, residual_same,
          bind_ok, WP.spec_ok]
        exact ⟨hb₁, rfl⟩

/-- Compare previously checked arena keys in the exact source structural order.
A bounded traversal may report capacity exhaustion. -/
theorem compare_spec {nm : Option Nat → Sym} (ranks : Slice U32) (hsym : RankedSymbols nm ranks)
    (arena : store.Store) (left right : store.TermId) (depth fuel : Usize) {a b : GTerm}
    (hinv : Inv arena) (hroom : Room arena fuel.val)
    (hl : RankedAt nm ranks arena.nodes.val left.val a) (hr : RankedAt nm ranks arena.nodes.val right.val b) :
    canonical_map.compare arena left right ranks depth fuel ⦃ out s f =>
      Budget arena s fuel f ∧ Comparison (compareGround a b) out ⦄ :=
  compare_loop_spec depth.val ranks hsym arena left right depth fuel a b rfl hinv hroom hl hr

end RwLogVerified.CanonicalMap
