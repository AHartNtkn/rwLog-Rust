import RwLog.Optimized.Closure
import RwLogVerified.Eval

/-!
# Ground terms and indexed vertices of the finite planner

Ground vertices contain symbols and applications only. The internal list
terminator `Nil` is reserved for constraint stores.
-/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core RwLog

namespace RwLogVerified.FinitePlan

open Optimized.Closure (groundPattern)

variable {nm : Option Nat → Sym} {nodes : List store.Node}

inductive GroundAt (nm : Option Nat → Sym) (nodes : List store.Node) : Nat → GTerm → Prop
  | sym {i : Nat} {f : U32} : nodes[i]? = some (.Sym f) →
      GroundAt nm nodes i (.sym (nm (some f.val)))
  | app {i : Nat} {a b : store.TermId} {x y : GTerm} : nodes[i]? = some (.App a b) →
      GroundAt nm nodes a.val x → GroundAt nm nodes b.val y → GroundAt nm nodes i (.app x y)

theorem GroundAt.repr {i : Nat} {g : GTerm} (h : GroundAt nm nodes i g) :
    Repr nm nodes i (groundPattern g) := by
  induction h with
  | sym h => exact .sym h
  | app h _ _ ih₁ ih₂ => exact .app h ih₁ ih₂

theorem GroundAt.append {i : Nat} {g : GTerm} (h : GroundAt nm nodes i g)
    (more : List store.Node) : GroundAt nm (nodes ++ more) i g := by
  induction h with
  | sym h => exact .sym (getElem?_append_of_some h more)
  | app h _ _ ih₁ ih₂ => exact .app (getElem?_append_of_some h more) ih₁ ih₂

theorem groundPattern_injective : Function.Injective groundPattern := by
  intro a b h
  have he := congrArg (Term.bind (fun _ : Nat => (Term.sym "" : GTerm))) h
  simpa using he

theorem GroundAt.unique {i : Nat} {g t : GTerm} (h : GroundAt nm nodes i g)
    (ht : GroundAt nm nodes i t) : g = t :=
  groundPattern_injective (h.repr.unique ht.repr)

private def IsGround (nm : Option Nat → Sym) (nodes : List store.Node) (i : Nat) : Prop :=
  ∃ g, GroundAt nm nodes i g

private theorem isGround_app {i : Nat} {a b : store.TermId} (h : nodes[i]? = some (.App a b)) :
    IsGround nm nodes i ↔ IsGround nm nodes a.val ∧ IsGround nm nodes b.val := by
  constructor
  · rintro ⟨g, hg⟩
    cases hg with
    | sym hs => simp [h] at hs
    | app ha hx hy => rw [h] at ha; cases ha; exact ⟨⟨_, hx⟩, ⟨_, hy⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    exact ⟨.app x y, .app h hx hy⟩

private theorem not_isGround_leaf {i : Nat} {n : store.Node} (h : nodes[i]? = some n)
    (hn : n = .Nil ∨ IsVarNode n) : ¬ IsGround nm nodes i := by
  rintro ⟨g, hg⟩
  cases hg with
  | sym hs => rw [hs] at h; cases h; simp [IsVarNode] at hn
  | app ha _ _ => rw [ha] at h; cases h; simp [IsVarNode] at hn

/-- Table A is sound for the finite planner after it is cleared. -/
def GroundMemo (nm : Option Nat → Sym) (s : store.Store) : Prop :=
  ∀ i value, tbl s .A i = some value → (value ≠ 0 ↔ ∃ g, GroundAt nm s.nodes.val i g)

theorem groundMemo_empty {s : store.Store} (h : ∀ i, tbl s .A i = none) : GroundMemo nm s := by
  intro i v hi
  rw [h i] at hi
  cases hi

theorem GroundMemo.kept {s s' : store.Store} {n : Nat} (h : GroundMemo nm s) (hk : Kept s s' n) :
    GroundMemo nm s' := by
  intro i v hv
  rw [hk.tbl] at hv
  rw [hk.nodes]
  exact h _ _ hv

/-- Number of eligible table cells still missing from the memo. -/
noncomputable def groundPending (s : store.Store) : Finset Nat :=
  (Finset.range s.nodes.val.length).filter fun i => tbl s .A i = none

theorem groundPending_card_le (s : store.Store) : (groundPending s).card ≤ s.nodes.val.length := by
  classical
  change ((Finset.range s.nodes.val.length).filter _).card ≤ _
  simpa using Finset.card_filter_le (s := Finset.range s.nodes.val.length) (p := fun i => tbl s .A i = none)

@[simp] private theorem mem_groundPending {s : store.Store} {i : Nat} :
    i ∈ groundPending s ↔ i < s.nodes.val.length ∧ tbl s .A i = none := by
  simp [groundPending]

theorem groundPending_eq {s s' : store.Store} (hn : s'.nodes.val = s.nodes.val)
    (ht : tbl s' .A = tbl s .A) : groundPending s' = groundPending s := by
  ext i
  simp [hn, ht]

/-- Reserve the parent cells while a recursive test visits its children. -/
noncomputable def groundPotential (s : store.Store) (reserved : Finset Nat) : Nat :=
  (groundPending s \ reserved).card

@[simp] theorem groundPotential_empty (s : store.Store) :
    groundPotential s ∅ = (groundPending s).card := by simp [groundPotential]

private theorem groundPotential_reserve {s : store.Store} {reserved : Finset Nat} {i : Nat}
    (hi : i < s.nodes.val.length) (hmiss : tbl s .A i = none) (hfresh : i ∉ reserved) :
    groundPotential s (insert i reserved) + 1 = groundPotential s reserved := by
  simp only [groundPotential, Finset.sdiff_insert]
  exact Finset.card_erase_add_one (by simp [hi, hmiss, hfresh])

private theorem groundPotential_write {s s' : store.Store} {reserved : Finset Nat} {i v : Nat}
    (hn : s'.nodes.val = s.nodes.val) (ht : tbl s' .A = Function.update (tbl s .A) i (some v))
    (hi : i < s.nodes.val.length) (hmiss : tbl s .A i = none) (hfresh : i ∉ reserved) :
    groundPotential s' reserved + 1 = groundPotential s reserved := by
  have h : groundPending s' = (groundPending s).erase i := by
    ext j
    by_cases he : j = i
    · subst j; simp [ht]
    · simp [hn, ht, he, Function.update_of_ne]
  simp only [groundPotential, h, Finset.erase_sdiff_comm]
  exact Finset.card_erase_add_one (by simp [hi, hmiss, hfresh])

/-- In addition to testing groundness, the scan only fills missing cells at
or below the root, leaving room bounds expressed in distinct visited nodes. -/
structure GroundPost (nm : Option Nat → Sym) (s s' : store.Store) (term : store.TermId)
    (b : Bool) (reserved : Finset Nat := ∅) : Prop where
  inv : Inv s'
  nodes : s'.nodes.val = s.nodes.val
  answer : b = true ↔ ∃ g, GroundAt nm s.nodes.val term.val g
  memo : GroundMemo nm s'
  cached : (tbl s' .A term.val).map (fun v => decide (v ≠ 0)) = some b
  tblB : tbl s' .B = tbl s .B
  keep : ∀ i v, tbl s .A i = some v → tbl s' .A i = some v
  above : ∀ i, term.val < i → tbl s' .A i = tbl s .A i
  cost : s'.ticks.val + 4 * groundPotential s' reserved ≤ s.ticks.val + 1 + 4 * groundPotential s reserved

theorem GroundPost.accounted {s s' : store.Store} {term : store.TermId} {b : Bool}
    (h : GroundPost nm s s' term b) :
    s'.ticks.val + 4 * (groundPending s').card ≤ s.ticks.val + 1 + 4 * (groundPending s).card := by
  simpa using h.cost

private structure GroundBeforeWrite (nm : Option Nat → Sym) (s s' : store.Store) (term : store.TermId)
    (b : Bool) (reserved : Finset Nat) : Prop where
  inv : Inv s'
  nodes : s'.nodes.val = s.nodes.val
  answer : b = true ↔ IsGround nm s.nodes.val term.val
  memo : GroundMemo nm s'
  tblB : tbl s' .B = tbl s .B
  keep : ∀ i v, tbl s .A i = some v → tbl s' .A i = some v
  outside : ∀ i, term.val ≤ i → tbl s' .A i = tbl s .A i
  cost : s'.ticks.val + 4 * groundPotential s' reserved ≤ s.ticks.val + 4 + 4 * groundPotential s reserved

private theorem ground_write_spec {s s' : store.Store} {term : store.TermId} {b : Bool}
    {reserved : Finset Nat} (hi : term.val < s.nodes.val.length) (hmiss : tbl s .A term.val = none)
    (hfresh : term.val ∉ reserved) (hr : Room s (1 + 4 * groundPotential s reserved))
    (hw : GroundBeforeWrite nm s s' term b reserved) :
    (do
      let out ← store.Store.set_flag s' .A term b
      ok (b, out)) ⦃ bit out => GroundPost nm s out term bit reserved ⦄ := by
  have hi' : term.val < s'.nodes.val.length := hw.nodes.symm ▸ hi
  have hmiss' : tbl s' .A term.val = none := by rw [hw.outside _ le_rfl, hmiss]
  have hs := groundPotential_reserve hi' hmiss' hfresh
  have hc := hw.cost
  have hr' : Room s' 1 := by unfold Room at hr ⊢; omega
  step with set_flag_spec s' .A term b hw.inv hi' hr' as ⟨out, hn, ht, hinv, hA, hB⟩
  refine ⟨hinv, hn.trans hw.nodes, hw.answer, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i value hvalue
    by_cases he : i = term.val
    · subst i
      rw [hA, Function.update_self, Option.some.injEq] at hvalue
      rw [hn, hw.nodes, ← hvalue]
      simpa [IsGround] using hw.answer
    · rw [hA, Function.update_of_ne he] at hvalue
      rw [hn]
      exact hw.memo _ _ hvalue
  · cases b <;> simp [hA]
  · rw [hB .B (by simp), hw.tblB]
  · intro i value hvalue
    by_cases he : i = term.val
    · subst i; rw [hmiss] at hvalue; cases hvalue
    · rw [hA, Function.update_of_ne he]
      exact hw.keep _ _ hvalue
  · intro i hlt
    rw [hA, Function.update_of_ne (by omega), hw.outside _ (by omega)]
  · have hdec := groundPotential_write hn hA hi' hmiss' hfresh
    omega

private theorem ground_spec_rec (n : Nat) :
    ∀ (s : store.Store) (term : store.TermId) (reserved : Finset Nat),
      term.val = n → Inv s → term.val < s.nodes.val.length → GroundMemo nm s →
      (∀ i ∈ reserved, term.val < i) → Room s (1 + 4 * groundPotential s reserved) →
      finite_plan.ground s term ⦃ b out => GroundPost nm s out term b reserved ⦄ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s term reserve ht hI hi hM hreserved hr
    subst n
    by_cases hmiss : tbl s .A term.val = none
    · unfold finite_plan.ground
      step with get_flag_spec s .A term hI hi (hr.mono (by omega)) as ⟨o, s₁, ho, hk₁⟩
      simp only [hmiss, Option.map_none] at ho
      subst o
      have hfresh : term.val ∉ reserve := fun h => Nat.lt_irrefl _ (hreserved _ h)
      have hs := groundPotential_reserve hi hmiss hfresh
      have ht₁ := hk₁.ticks
      have hr₁ : Room s₁ 1 := by unfold Room at hr ⊢; omega
      have hi₁ : term.val < s₁.nodes.val.length := by rw [hk₁.nodes]; exact hi
      step with read_spec s₁ term hk₁.inv hi₁ hr₁ as ⟨node, s₂, hnode, hk₂⟩
      rw [hk₁.nodes] at hnode
      have hn₂ := hk₂.nodes.trans hk₁.nodes
      have hT₂ := hk₂.tbl.trans hk₁.tbl
      have ht₂ : s₂.ticks.val = s.ticks.val + 2 := by have := hk₂.ticks; omega
      have hP₂ : groundPending s₂ = groundPending s := groundPending_eq hn₂ (congrFun hT₂ .A)
      have hpot₂ : ∀ r, groundPotential s₂ r = groundPotential s r := by
        intro r; simp only [groundPotential, hP₂]
      have hm₂ : GroundMemo nm s₂ := by
        intro i v h; rw [hn₂]; rw [hT₂] at h; exact hM i v h
      have save_leaf (b : Bool) (hb : b = true ↔ IsGround nm s.nodes.val term.val) :
          (do
            let out ← store.Store.set_flag s₂ .A term b
            ok (b, out)) ⦃ bit out => GroundPost nm s out term bit reserve ⦄ :=
        ground_write_spec hi hmiss hfresh hr
          ⟨hk₂.inv, hn₂, hb, hm₂, congrFun hT₂ .B, fun _ _ h => by rwa [hT₂],
            fun _ _ => by rw [hT₂], by rw [ht₂, hpot₂]; omega⟩
      cases node with
      | V0 => simp only [bind_ok, uncurry_apply_pair]; exact save_leaf false (by simp [not_isGround_leaf hnode (Or.inr trivial)])
      | VL _ => simp only [bind_ok, uncurry_apply_pair]; exact save_leaf false (by simp [not_isGround_leaf hnode (Or.inr trivial)])
      | VR _ => simp only [bind_ok, uncurry_apply_pair]; exact save_leaf false (by simp [not_isGround_leaf hnode (Or.inr trivial)])
      | Nil => simp only [bind_ok, uncurry_apply_pair]; exact save_leaf false (by simp [not_isGround_leaf hnode (Or.inl rfl)])
      | Sym _ => simp only [bind_ok, uncurry_apply_pair]; exact save_leaf true ⟨fun _ => ⟨_, .sym hnode⟩, fun _ => rfl⟩
      | App a b =>
        have hfit := hI.shape.fits _ _ hnode
        change a.val < term.val ∧ b.val < term.val at hfit
        have hchildren (i : Nat) (hi : i < term.val) : ∀ k ∈ insert term.val reserve, i < k := by
          intro k hk
          rcases Finset.mem_insert.mp hk with rfl | hk
          · exact hi
          · exact hi.trans (hreserved _ hk)
        have hroomA : Room s₂ (1 + 4 * groundPotential s₂ (insert term.val reserve)) := by
          rw [hpot₂]
          unfold Room at hr ⊢
          omega
        simp only
        step with ih a.val hfit.1 s₂ a (insert term.val reserve) rfl hk₂.inv
          (by rw [hn₂]; omega) hm₂ (hchildren _ hfit.1) hroomA
          as ⟨y, hA⟩
        obtain ⟨aGround, sA⟩ := y
        simp only at hA ⊢
        have hnodesA := hA.nodes.trans hn₂
        have hcostA := hA.cost
        rw [ht₂, hpot₂] at hcostA
        have houtA (i : Nat) (h : term.val ≤ i) : tbl sA .A i = tbl s .A i := by
          rw [hA.above i (by omega), hT₂]
        have htermA : term.val < sA.nodes.val.length := by rw [hnodesA]; exact hi
        have hreserveA := groundPotential_reserve htermA (by rw [houtA _ le_rfl, hmiss]) hfresh
        have ha : aGround = true ↔ IsGround nm s.nodes.val a.val := by
          rw [hA.answer, hn₂]; rfl
        cases aGround with
        | false =>
          simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, bind_ok]
          refine ground_write_spec hi hmiss hfresh hr ⟨hA.inv, hnodesA, ?_, hA.memo,
            hA.tblB.trans (congrFun hT₂ .B), fun i v h => hA.keep i v (by rwa [hT₂]), houtA, by omega⟩
          rw [isGround_app hnode, ← ha]; simp
        | true =>
          simp only [uncurry_apply_pair, ↓reduceIte]
          have hroomB : Room sA (1 + 4 * groundPotential sA (insert term.val reserve)) := by
            unfold Room at hr ⊢
            omega
          step with ih b.val hfit.2 sA b (insert term.val reserve) rfl hA.inv (by rw [hnodesA]; omega) hA.memo
            (hchildren _ hfit.2) hroomB as ⟨ys, hB⟩
          obtain ⟨bGround, sB⟩ := ys
          simp only at hB ⊢
          have hnodesB := hB.nodes.trans hnodesA
          have hcostB := hB.cost
          have houtB (i : Nat) (h : term.val ≤ i) : tbl sB .A i = tbl s .A i := by
            rw [hB.above i (by omega), houtA i h]
          have htermB : term.val < sB.nodes.val.length := by rw [hnodesB]; exact hi
          have hreserveB := groundPotential_reserve htermB (by rw [houtB _ le_rfl, hmiss]) hfresh
          simp only [bind_ok, uncurry_apply_pair]
          refine ground_write_spec hi hmiss hfresh hr ⟨hB.inv, hnodesB, ?_, hB.memo,
            hB.tblB.trans (hA.tblB.trans (congrFun hT₂ .B)),
            fun i v h => hB.keep i v (hA.keep i v (by rwa [hT₂])), houtB, by omega⟩
          rw [isGround_app hnode, ← ha]
          simpa [IsGround, hnodesA] using hB.answer
    · unfold finite_plan.ground
      step with get_flag_spec s .A term hI hi (hr.mono (by omega)) as ⟨o, out, ho, hk⟩
      cases ht : tbl s .A term.val with
      | none => exact (hmiss ht).elim
      | some value =>
        simp only [ht, Option.map_some] at ho
        subst o
        rw [WP.spec_ok]
        refine ⟨hk.inv, hk.nodes, by simpa using hM _ _ ht, ?_, by simp [hk.tbl, ht], congrFun hk.tbl .B,
          fun _ _ h => by rwa [hk.tbl], fun _ _ => by rw [hk.tbl], ?_⟩
        · intro j v hj; rw [hk.nodes]; rw [hk.tbl] at hj; exact hM j v hj
        · simp [groundPotential, groundPending_eq hk.nodes (congrFun hk.tbl .A), hk.ticks]

/-- The checked scan recognizes ground terms and charges at most four additional
ticks per newly memoized node plus the initial lookup. -/
theorem ground_spec (s : store.Store) (term : store.TermId) (hI : Inv s)
    (hi : term.val < s.nodes.val.length) (hM : GroundMemo nm s)
    (hr : Room s (1 + 4 * (groundPending s).card)) :
    finite_plan.ground s term ⦃ b out => GroundPost nm s out term b ⦄ :=
  ground_spec_rec term.val s term ∅ rfl hI hi hM (by simp) (by simpa using hr)

/-- A common ordered index of unique semantic vertices and their arena handles. -/
structure VerticesAt (nm : Option Nat → Sym) (nodes : List store.Node)
    (handles : List store.TermId) (terms : List GTerm) : Prop where
  length : handles.length = terms.length
  nodup : terms.Nodup
  at_index : ∀ (i : Nat) (id : store.TermId) (g : GTerm),
    handles[i]? = some id → terms[i]? = some g → GroundAt nm nodes id.val g

theorem VerticesAt.empty : VerticesAt nm nodes [] [] := ⟨rfl, .nil, by simp⟩

theorem VerticesAt.lookup {handles : List store.TermId} {terms : List GTerm}
    (h : VerticesAt nm nodes handles terms) {i : Nat} {id : store.TermId}
    (hi : handles[i]? = some id) : ∃ g, terms[i]? = some g ∧ GroundAt nm nodes id.val g := by
  have hb' := (List.getElem?_eq_some_iff.1 hi).1
  have hb : i < terms.length := by rwa [h.length] at hb'
  exact ⟨terms[i], List.getElem?_eq_getElem hb, h.at_index _ _ _ hi (List.getElem?_eq_getElem hb)⟩

theorem VerticesAt.term_index_unique {handles : List store.TermId} {terms : List GTerm}
    (h : VerticesAt nm nodes handles terms) {i j : Nat} {g : GTerm}
    (hi : terms[i]? = some g) (hj : terms[j]? = some g) : i = j := by
  obtain ⟨_, ei⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨_, ej⟩ := List.getElem?_eq_some_iff.1 hj
  exact (List.Nodup.getElem_inj_iff h.nodup).1 (ei.trans ej.symm)

theorem VerticesAt.append_nodes {handles : List store.TermId} {terms : List GTerm}
    (h : VerticesAt nm nodes handles terms) (more : List store.Node) :
    VerticesAt nm (nodes ++ more) handles terms :=
  ⟨h.length, h.nodup, fun i id g hi hg => (h.at_index i id g hi hg).append more⟩

theorem VerticesAt.push {handles : List store.TermId} {terms : List GTerm}
    (h : VerticesAt nm nodes handles terms) {id : store.TermId} {g : GTerm}
    (hg : GroundAt nm nodes id.val g) (hfresh : g ∉ terms) :
    VerticesAt nm nodes (handles ++ [id]) (terms ++ [g]) := by
  refine ⟨by simp [h.length], ?_, ?_⟩
  · simp only [List.nodup_append, h.nodup, List.nodup_singleton, true_and]
    intro x hx y hy he
    have := List.mem_singleton.mp hy
    subst y; subst x; exact hfresh hx
  · intro i j x hj hx
    by_cases hi : i < handles.length
    · have ht : i < terms.length := by rwa [h.length] at hi
      rw [List.getElem?_append_left hi] at hj
      rw [List.getElem?_append_left ht] at hx
      exact h.at_index i j x hj hx
    · have hle : handles.length ≤ i := Nat.le_of_not_gt hi
      have htl : terms.length ≤ i := by rwa [h.length] at hle
      rw [List.getElem?_append_right hle, h.length] at hj
      rw [List.getElem?_append_right htl] at hx
      cases hi' : i - terms.length with
      | zero =>
        simp only [hi', List.getElem?_cons_zero, Option.some.injEq] at hj hx
        subst j; subst x; exact hg
      | succ n => simp [hi'] at hj

theorem VerticesAt.length_le_nodes {handles : List store.TermId} {terms : List GTerm}
    (h : VerticesAt nm nodes handles terms) : handles.length ≤ nodes.length := by
  let index (i : Nat) := ((handles[i]?).map (·.val)).getD 0
  have hindex : ∀ i (hi : i < handles.length), index i = handles[i].val := by
    intro i hi
    simp [index, List.getElem?_eq_getElem hi]
  have hcard := Finset.card_le_card_of_injOn
    (s := Finset.range handles.length) (t := Finset.range nodes.length) index
    (by
      intro i hi
      have hi' : i < handles.length := Finset.mem_range.mp hi
      obtain ⟨_, _, hg⟩ := h.lookup (List.getElem?_eq_getElem hi')
      exact Finset.mem_range.mpr (hindex i hi' ▸ hg.repr.lt))
    (by
      intro i hi j hj he
      have hi' : i < handles.length := Finset.mem_range.mp hi
      have hj' : j < handles.length := Finset.mem_range.mp hj
      obtain ⟨a, ha, hra⟩ := h.lookup (List.getElem?_eq_getElem hi')
      obtain ⟨b, hb, hrb⟩ := h.lookup (List.getElem?_eq_getElem hj')
      rw [hindex i hi', hindex j hj'] at he
      rw [he] at hra
      have e := hra.unique hrb
      have hti : i < terms.length := h.length ▸ hi'
      have htj : j < terms.length := h.length ▸ hj'
      rw [List.getElem?_eq_getElem hti, Option.some.injEq] at ha
      rw [List.getElem?_eq_getElem htj, Option.some.injEq] at hb
      exact (List.Nodup.getElem_inj_iff h.nodup).1 (ha.trans (e.trans hb.symm)))
  simpa using hcard

/-- Preserve the existing index, and append a term exactly when it is absent. -/
structure VertexPost (nm : Option Nat → Sym) (s s' : store.Store) (term : store.TermId)
    (g : GTerm) (handles handles' : List store.TermId) (terms terms' : List GTerm) (index : Usize) : Prop where
  cost : s'.ticks.val ≤ s.ticks.val + handles.length
  kept : Kept s s' (s'.ticks.val - s.ticks.val)
  represented : VerticesAt nm s'.nodes.val handles' terms'
  handle_at : handles'[index.val]? = some term
  term_at : terms'[index.val]? = some g
  extension : (handles' = handles ∧ terms' = terms) ∨
    (handles' = handles ++ [term] ∧ terms' = terms ++ [g] ∧ g ∉ terms)

theorem VertexPost.previous {s s' : store.Store} {term : store.TermId} {g : GTerm}
    {handles handles' : List store.TermId} {terms terms' : List GTerm} {index : Usize}
    (h : VertexPost nm s s' term g handles handles' terms terms' index) {i : Nat} {t : GTerm}
    (ht : terms[i]? = some t) : terms'[i]? = some t := by
  rcases h.extension with ⟨_, rfl⟩ | ⟨_, rfl, _⟩
  · exact ht
  · exact getElem?_append_of_some ht _

private theorem vertex_loop_spec (s : store.Store) (vertices : Vec store.TermId)
    (term : store.TermId) (g : GTerm) {terms : List GTerm} (index : Usize) (hI : Inv s)
    (hv : VerticesAt nm s.nodes.val vertices.val terms) (hg : GroundAt nm s.nodes.val term.val g)
    (hnm : Function.Injective nm) (hi : index.val ≤ vertices.val.length)
    (hseen : ∀ i < index.val, terms[i]? ≠ some g)
    (hroom : Room s (vertices.val.length - index.val))
    (hcapacity : vertices.val.length < Usize.max) :
    finite_plan.vertex_loop s vertices term index ⦃ ix s' out =>
      ∃ gs, VertexPost nm s s' term g vertices.val out.val terms gs ix ⦄ := by
  unfold finite_plan.vertex_loop
  let I (state : store.Store × Usize) : Prop :=
    Inv state.1 ∧ state.1.nodes.val = s.nodes.val ∧ tbl state.1 = tbl s ∧
    state.1.ticks.val = s.ticks.val + (state.2.val - index.val) ∧
    index.val ≤ state.2.val ∧ state.2.val ≤ vertices.val.length ∧
    ∀ i < state.2.val, terms[i]? ≠ some g
  apply loop.spec_decr_nat (fun state : store.Store × Usize => vertices.val.length - state.2.val) I
  · rintro ⟨arena, cursor⟩ ⟨hI', hn, hT, hTicks, hlo, hhi, hseen'⟩
    dsimp only at hI' hn hT hTicks hlo hhi hseen'
    have has (n : Nat) (hn : n ≤ vertices.val.length - cursor.val) : Room arena n := by
      unfold Room at hroom ⊢
      omega
    unfold finite_plan.vertex_loop.body
    dsimp only
    split
    · rename_i hlt
      have hc : cursor.val < vertices.val.length := by scalar_tac
      step with Vec.index_usize_spec vertices cursor hc as ⟨id, hid⟩
      have hlook : vertices.val[cursor.val]? = some id := by
        rw [List.getElem?_eq_getElem hc, hid]
      obtain ⟨other, hat, hother⟩ := hv.lookup hlook
      step with same_spec arena id term hI' (has 1 (by omega)) as ⟨b, arena', hb, hk⟩
      have hstate : Kept s arena' (cursor.val + 1 - index.val) :=
        ⟨hk.nodes.trans hn, hk.tbl.trans hT, by have := hk.ticks; omega, hk.inv⟩
      split
      · rename_i he
        have he' : id.val = term.val := by simpa [hb] using he
        have hid' : id = term := by scalar_tac
        have hout : other = g := by rw [he'] at hother; exact hother.unique hg
        rw [WP.spec_ok]
        exact ⟨terms, ⟨by dsimp only; have := hstate.ticks; omega,
          by rwa [hstate.ticks, Nat.add_sub_cancel_left], by rw [hstate.nodes]; exact hv,
          by simpa [hid'] using hlook, by simpa [hout] using hat, Or.inl ⟨rfl, rfl⟩⟩⟩
      · rename_i he
        have hd : id.val ≠ term.val := by simpa [hb] using he
        have hother' : other ≠ g := by
          intro e; subst other
          exact hd (hother.repr.inj hnm (hn ▸ hI'.nodesOK) hg.repr)
        step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
        have hval : next.val = cursor.val + 1 := by scalar_tac
        refine ⟨⟨hk.inv, hstate.nodes, hstate.tbl, by rw [hval]; exact hstate.ticks,
          by change index.val ≤ next.val; omega, by change next.val ≤ vertices.val.length; omega, ?_⟩, by omega⟩
        intro i hi' hem
        change i < next.val at hi'
        by_cases e : i = cursor.val
        · subst i; rw [hat, Option.some.injEq] at hem
          exact hother' hem
        · exact hseen' i (by omega) hem
    · rename_i hge
      have hc : cursor.val = vertices.val.length := by scalar_tac
      have hfresh : g ∉ terms := by
        intro hmem
        obtain ⟨i, hi', hpoint⟩ := List.mem_iff_getElem.mp hmem
        exact hseen' i (by rwa [hc, hv.length]) (List.getElem?_eq_some_iff.2 ⟨hi', hpoint⟩)
      step with Vec.push_spec vertices term hcapacity as ⟨out, hout⟩
      refine ⟨terms ++ [g], ⟨by omega, ⟨hn, hT, by omega, hI'⟩, ?_, ?_, ?_,
        Or.inr ⟨hout, rfl, hfresh⟩⟩⟩
      · rw [hn, hout]
        exact hv.push hg hfresh
      · simp [hout, hc]
      · simp [hc, hv.length]
  · exact ⟨hI, rfl, rfl, by simp, le_rfl, hi, hseen⟩

theorem vertex_spec (s : store.Store) (vertices : Vec store.TermId) (term : store.TermId)
    (g : GTerm) {terms : List GTerm} (hI : Inv s) (hv : VerticesAt nm s.nodes.val vertices.val terms)
    (hg : GroundAt nm s.nodes.val term.val g) (hnm : Function.Injective nm)
    (hroom : Room s vertices.val.length) :
    finite_plan.vertex s vertices term ⦃ ix s' out =>
      ∃ gs, VertexPost nm s s' term g vertices.val out.val terms gs ix ⦄ := by
  unfold finite_plan.vertex
  have hcapacity : vertices.val.length < Usize.max := by
    have := hv.length_le_nodes
    have := hI.nodes_le
    unfold Room at hroom
    omega
  exact vertex_loop_spec s vertices term g 0#usize hI hv hg hnm (by simp) (by simp)
    (by simpa using hroom) hcapacity

/-- An indexed pair names exactly the two terms stored in its coordinates. -/
def FactAt (terms : List GTerm) (index : Usize × Usize) (pair : GTerm × GTerm) : Prop :=
  terms[index.1.val]? = some pair.1 ∧ terms[index.2.val]? = some pair.2

theorem FactAt.append {terms : List GTerm} {index : Usize × Usize} {pair : GTerm × GTerm}
    (h : FactAt terms index pair) (more : List GTerm) : FactAt (terms ++ more) index pair :=
  ⟨getElem?_append_of_some h.1 more, getElem?_append_of_some h.2 more⟩

theorem FactAt.functional {terms : List GTerm} {index : Usize × Usize} {a b : GTerm × GTerm}
    (ha : FactAt terms index a) (hb : FactAt terms index b) : a = b :=
  Prod.ext (Option.some.inj (ha.1.symm.trans hb.1)) (Option.some.inj (ha.2.symm.trans hb.2))

theorem FactAt.injective {handles : List store.TermId} {terms : List GTerm}
    (h : VerticesAt nm nodes handles terms) {a b : Usize × Usize} {p : GTerm × GTerm}
    (ha : FactAt terms a p) (hb : FactAt terms b p) : a = b := by
  apply Prod.ext
  · have := h.term_index_unique ha.1 hb.1; scalar_tac
  · have := h.term_index_unique ha.2 hb.2; scalar_tac

/-- Publish an unconstrained source span for each ground pair. -/
def answerSpan (pair : GTerm × GTerm) : Span :=
  ⟨groundPattern pair.1, groundPattern pair.2, []⟩

private theorem make_answers_loop_spec (s : store.Store) (facts : Slice (Usize × Usize))
    (vertices : Slice store.TermId) (nil : store.TermId) (index : Usize) (answers : eval.Answers)
    {terms : List GTerm} {pairs : List (GTerm × GTerm)} (hnil : s.nodes.val[nil.val]? = some .Nil)
    (hv : VerticesAt nm s.nodes.val vertices.val terms) (hlen : facts.val.length = pairs.length)
    (hf : ∀ (i : Nat) (f : Usize × Usize) (p : GTerm × GTerm),
      facts.val[i]? = some f → pairs[i]? = some p → FactAt terms f p)
    (hbound : index.val ≤ facts.val.length)
    (hanswers : AnswersAt nm s answers ((pairs.drop index.val).map answerSpan)) :
    finite_plan.make_answers_loop facts vertices nil index answers ⦃ out =>
      AnswersAt nm s out (pairs.map answerSpan) ⦄ := by
  unfold finite_plan.make_answers_loop
  apply loop.spec_decr_nat (fun state : Usize × eval.Answers => state.1.val)
    (fun state => state.1.val ≤ facts.val.length ∧
      AnswersAt nm s state.2 ((pairs.drop state.1.val).map answerSpan))
  · rintro ⟨cursor, acc⟩ ⟨hbound, hacc⟩
    unfold finite_plan.make_answers_loop.body
    dsimp only at hbound hacc ⊢
    split
    · rename_i hne
      have hpos : 0 < cursor.val := by scalar_tac
      step with Usize.sub_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
      have hin : next.val + 1 = cursor.val := by scalar_tac
      have hnf : next.val < facts.val.length := by omega
      have hnp : next.val < pairs.length := by omega
      step with Slice.index_usize_spec facts next hnf as ⟨fact, hfact⟩
      obtain ⟨left, right⟩ := fact
      have hpair := hf next.val (left, right) pairs[next.val]
        (by rw [List.getElem?_eq_getElem hnf, hfact]) (List.getElem?_eq_getElem hnp)
      change terms[left.val]? = some pairs[next.val].1 ∧ terms[right.val]? = some pairs[next.val].2 at hpair
      have hl : left.val < vertices.val.length := by
        rw [hv.length]; exact (List.getElem?_eq_some_iff.1 hpair.1).1
      have hr : right.val < vertices.val.length := by
        rw [hv.length]; exact (List.getElem?_eq_some_iff.1 hpair.2).1
      step with Slice.index_usize_spec vertices left hl as ⟨l, hl'⟩
      step with Slice.index_usize_spec vertices right hr as ⟨r, hr'⟩
      have hleft := hv.at_index left.val l pairs[next.val].1
        (by rw [List.getElem?_eq_getElem hl, hl']) hpair.1
      have hright := hv.at_index right.val r pairs[next.val].2
        (by rw [List.getElem?_eq_getElem hr, hr']) hpair.2
      refine ⟨by omega, ?_, by omega⟩
      rw [List.drop_eq_getElem_cons hnp, hin, List.map_cons]
      exact .cons ⟨hleft.repr, hright.repr, .nil hnil⟩ hacc
    · rename_i hz
      have hc : cursor.val = 0 := by scalar_tac
      rw [WP.spec_ok]
      simpa [hc] using hacc
  · exact ⟨hbound, hanswers⟩

theorem make_answers_spec (s : store.Store) (facts : Slice (Usize × Usize))
    (vertices : Slice store.TermId) (nil : store.TermId) {terms : List GTerm}
    {pairs : List (GTerm × GTerm)} (hnil : s.nodes.val[nil.val]? = some .Nil)
    (hv : VerticesAt nm s.nodes.val vertices.val terms) (hlen : facts.val.length = pairs.length)
    (hf : ∀ (i : Nat) (f : Usize × Usize) (p : GTerm × GTerm),
      facts.val[i]? = some f → pairs[i]? = some p → FactAt terms f p) :
    finite_plan.make_answers facts vertices nil ⦃ out =>
      AnswersAt nm s out (pairs.map answerSpan) ⦄ := by
  unfold finite_plan.make_answers
  exact make_answers_loop_spec s facts vertices nil facts.len .Nil hnil hv hlen hf (by simp)
    (by simpa [hlen] using (AnswersAt.nil (nm := nm) (s := s)))

end RwLogVerified.FinitePlan
