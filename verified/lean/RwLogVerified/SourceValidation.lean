import RwLog.Optimized.Validation
import RwLogVerified.Eval

/-!
# Native structural validation

The two native memo tables record the ordinary first-order predicate and
the predicate that also requires a symbol at the head. Encoded lists are
checked separately. The definition table follows source declaration order.
-/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core RwLog RwLog.Optimized

namespace RwLogVerified.SourceValidation

variable {nm : Option Nat → Sym} {names : Nat → Name}

private def tableFor (needsHead : Bool) : store.Tbl := if needsHead then .A else .B

private theorem tableFor_inj : Function.Injective tableFor := by
  intro a b h
  cases a <;> cases b <;> simp_all [tableFor]

private def termCheck (needsHead : Bool) (p : Pat) : Bool :=
  if needsHead then p.isAtom else p.firstOrder

private theorem termCheck_app (needsHead : Bool) (f x : Pat) :
    termCheck needsHead (.app f x) = (termCheck true f && termCheck false x) := by
  cases f <;> cases needsHead <;> rfl

private theorem bit_eq {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

private def CheckMemo (nm : Option Nat → Sym) (s : store.Store) : Prop :=
  ∀ (head : Bool) (id value : Nat) (p : Pat), Repr nm s.nodes.val id p →
    tbl s (tableFor head) id = some value → decide (value ≠ 0) = termCheck head p

private theorem CheckMemo.kept {s s' : store.Store} {n : Nat}
    (h : CheckMemo nm s) (hk : Kept s s' n) : CheckMemo nm s' := by
  intro head id value p hp hv
  rw [hk.nodes] at hp
  rw [hk.tbl] at hv
  exact h head id value p hp hv

private structure ScanPost (nm : Option Nat → Sym) (arena out : store.Store)
    (budget : Nat) (holds : Prop) (answer : Bool) : Prop where
  inv : Inv out
  nodes : out.nodes.val = arena.nodes.val
  memo : CheckMemo nm out
  cost : out.ticks.val ≤ arena.ticks.val + budget
  correct : answer = true ↔ holds

private theorem inspect_live (s : store.Store) (term : store.TermId)
    (hi : Inv s) (ht : term.val < s.nodes.val.length) (hr : Room s 1) :
    store.Store.inspect s term ⦃ result out =>
      result = s.nodes.val[term.val]? ∧ Kept s out 1 ⦄ := by
  unfold store.Store.inspect
  dsimp only
  split
  · step with read_spec s term hi ht hr as ⟨node, out, hnode, hk⟩
    exact ⟨hnode.symm, hk⟩
  · scalar_tac

private def termBudget (p : Pat) : Nat := 3 * p.size

private theorem finish_flag (arena current : store.Store) (term : store.TermId)
    (head : Bool) (p : Pat) (b : Bool)
    (hI : Inv current) (hn : current.nodes.val = arena.nodes.val)
    (hm : CheckMemo nm current) (hp : Repr nm arena.nodes.val term.val p) (hb : b = termCheck head p)
    (ht : current.ticks.val + 1 ≤ arena.ticks.val + termBudget p)
    (hr : Room arena (termBudget p)) :
    (do
      let out ← store.Store.set_flag current (tableFor head) term b
      ok (b, out)) ⦃ bit out =>
        ScanPost nm arena out (termBudget p) (termCheck head p = true) bit ⦄ := by
  have ht' : term.val < current.nodes.val.length := hn.symm ▸ hp.lt
  have hr' : Room current 1 := by unfold Room at hr ⊢; omega
  step with set_flag_spec current (tableFor head) term b hI ht' hr'
    as ⟨out, hn', ht', hI', htable, hother⟩
  refine ⟨hI', hn'.trans hn, ?_, by omega, by rw [hb]⟩
  intro mode id value pat hpat hv
  rw [hn'] at hpat
  by_cases hmode : mode = head
  · subst mode
    rw [htable] at hv
    by_cases he : id = term.val
    · subst id
      rw [Function.update_self, Option.some.injEq] at hv
      have heq := hp.unique (hn ▸ hpat)
      subst pat
      cases b <;> simp [← hv, ← hb]
    · rw [Function.update_of_ne he] at hv
      exact hm head id value pat hpat hv
  · rw [hother _ (fun e => hmode (tableFor_inj e))] at hv
    exact hm mode id value pat hpat hv

private theorem first_order_spec (arena : store.Store) (term : store.TermId) (head : Bool)
    (p : Pat) (hi : Inv arena) (hm : CheckMemo nm arena)
    (hp : Repr nm arena.nodes.val term.val p) (hr : Room arena (termBudget p)) :
    source_validation.first_order arena term head ⦃ b out =>
      ScanPost nm arena out (termBudget p) (termCheck head p = true) b ⦄ := by
  have hsize : 1 ≤ p.size := by cases p <;> simp [Term.size]
  have hbudget : 3 ≤ termBudget p := by unfold termBudget; omega
  unfold source_validation.first_order
  step with inspect_live arena term hi hp.lt (hr.mono (by omega)) as ⟨node, a1, hnode, hk1⟩
  rw [List.getElem?_eq_getElem hp.lt] at hnode
  subst node
  have htable : (if head = true then ok store.Tbl.A else ok store.Tbl.B) = ok (tableFor head) := by
    cases head <;> rfl
  rw [htable]
  simp only
  have hindex : term.val < a1.nodes.val.length := hk1.nodes.symm ▸ hp.lt
  have ht1 := hk1.ticks
  have hroom1 : Room a1 1 := by unfold Room at hr ⊢; omega
  step with get_flag_spec a1 (tableFor head) term hk1.inv hindex hroom1
    as ⟨flag, a2, hflag, hk2⟩
  have hn2 := hk2.nodes.trans hk1.nodes
  have hm2 := (hm.kept hk1).kept hk2
  have ht2 := hk2.ticks
  rw [hk1.tbl] at hflag
  cases ht : tbl arena (tableFor head) term.val with
  | some bit =>
    rw [ht, Option.map_some] at hflag
    subst flag
    rw [WP.spec_ok]
    exact ⟨hk2.inv, hn2, hm2, by omega, by rw [hm head term.val bit p hp ht]⟩
  | none =>
    rw [ht, Option.map_none] at hflag
    subst flag
    have finish (b : Bool) (hb : b = termCheck head p) :
        (do
          let out ← store.Store.set_flag a2 (tableFor head) term b
          ok (b, out)) ⦃ bit out =>
            ScanPost nm arena out (termBudget p) (termCheck head p = true) bit ⦄ :=
      finish_flag arena a2 term head p b hk2.inv hn2 hm2 hp hb (by omega) hr
    cases hp with
    | var hv =>
      obtain ⟨node, hnode, hvar⟩ := hv.node
      rw [List.getElem?_eq_getElem hv.lt, Option.some.injEq] at hnode
      rw [hnode]
      cases node <;> simp [IsVarNode] at hvar <;> cases head <;>
        first
        | simpa only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair] using finish true rfl
        | simpa only [↓reduceIte, bind_ok, uncurry_apply_pair] using finish false rfl
    | sym hsym =>
      rw [List.getElem?_eq_getElem (Repr.sym (nm := nm) hsym).lt, Option.some.injEq] at hsym
      rw [hsym]
      simpa only [bind_ok, uncurry_apply_pair] using finish true (by cases head <;> rfl)
    | nil hnil =>
      rw [List.getElem?_eq_getElem (Repr.nil (nm := nm) hnil).lt, Option.some.injEq] at hnil
      rw [hnil]
      simpa only [bind_ok, uncurry_apply_pair] using finish true (by cases head <;> rfl)
    | @app _ function argument f x happ hf hx =>
      have hp := Repr.app happ hf hx
      have hsmaller : function.val < term.val ∧ argument.val < term.val :=
        hi.shape.fits term.val (.App function argument) happ
      have hnode := happ
      rw [List.getElem?_eq_getElem hp.lt, Option.some.injEq] at hnode
      rw [hnode]
      have hb : termBudget (.app f x) = termBudget f + termBudget x + 3 := by
        simp only [termBudget, Term.size]
        omega
      have hrF : Room a2 (termBudget f) := by unfold Room at hr ⊢; omega
      step with first_order_spec a2 function true f hk2.inv hm2 (hn2.symm ▸ hf) hrF
        as ⟨returned, hF⟩
      obtain ⟨first, a3⟩ := returned
      simp only at hF ⊢
      have htF := hF.cost
      cases first with
      | false =>
        simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, bind_ok]
        have hfalse : termCheck true f = false := bit_eq hF.correct.symm
        refine finish_flag arena a3 term head (.app f x) false hF.inv (hF.nodes.trans hn2)
          hF.memo hp ?_ (by omega) hr
        rw [termCheck_app, hfalse]
        rfl
      | true =>
        simp only [uncurry_apply_pair, ↓reduceIte]
        have hrX : Room a3 (termBudget x) := by unfold Room at hr ⊢; omega
        step with first_order_spec a3 argument false x hF.inv hF.memo
          ((hF.nodes.trans hn2).symm ▸ hx) hrX as ⟨returned, hX⟩
        obtain ⟨answer, a4⟩ := returned
        simp only at hX ⊢
        simp only [bind_ok, uncurry_apply_pair]
        have htX := hX.cost
        refine finish_flag arena a4 term head (.app f x) answer hX.inv
          (hX.nodes.trans (hF.nodes.trans hn2)) hX.memo hp ?_ (by omega) hr
        rw [termCheck_app, hF.correct.mp rfl]
        exact bit_eq hX.correct
termination_by term.val
decreasing_by all_goals first | exact hsmaller.1 | exact hsmaller.2

private theorem nil_repr (hnm : Function.Injective nm) {nodes : List store.Node} {i : Nat}
    (h : Repr nm nodes i (.sym (nm none))) : nodes[i]? = some .Nil := by
  generalize he : (Term.sym (nm none) : Pat) = p at h
  cases h with
  | nil h => exact h
  | sym _ => exact False.elim (by cases hnm (Term.sym.inj he))
  | app _ _ _ => cases he
  | var _ => cases he

private def constraintsBudget : List Pat → Nat
  | [] => 1
  | p :: ps => 1 + termBudget p + constraintsBudget ps

private structure ConstraintsScan (nm : Option Nat → Sym) (arena : store.Store) (wanted : List Pat)
    (state : store.TermId × store.Store) : Prop where
  inv : Inv state.2
  nodes : state.2.nodes.val = arena.nodes.val
  memo : CheckMemo nm state.2
  suffix : ∃ remaining : List Pat,
    Repr nm arena.nodes.val state.1.val (encList (nm none) remaining) ∧
    remaining.all Term.isAtom = wanted.all Term.isAtom ∧
    state.2.ticks.val + constraintsBudget remaining ≤ arena.ticks.val + constraintsBudget wanted

private theorem constraints_spec (hnm : Function.Injective nm) (arena : store.Store)
    (term : store.TermId) (ps : List Pat) (hi : Inv arena) (hm : CheckMemo nm arena)
    (hp : Repr nm arena.nodes.val term.val (encList (nm none) ps))
    (hr : Room arena (constraintsBudget ps)) :
    source_validation.constraints arena term ⦃ b out =>
      ScanPost nm arena out (constraintsBudget ps) (ps.all Term.isAtom = true) b ⦄ := by
  unfold source_validation.constraints source_validation.constraints_loop
  apply loop.spec_decr_nat (fun state : store.TermId × store.Store => state.1.val)
    (ConstraintsScan nm arena ps)
  · rintro ⟨cursor, current⟩ ⟨hI, hn, hM, next, hnext, he, ht⟩
    dsimp only at hI hn hM hnext ht
    unfold source_validation.constraints_loop.body
    dsimp only
    have hpos : cursor.val < current.nodes.val.length := hn.symm ▸ hnext.lt
    have hCost : 1 ≤ constraintsBudget next := by cases next <;> simp only [constraintsBudget] <;> omega
    have hRoom : Room current 1 := by unfold Room at hr ⊢; omega
    step with inspect_live current cursor hI hpos hRoom as ⟨node, a1, hnode, hk⟩
    have hN := hk.nodes.trans hn
    have hT := hk.ticks
    rw [hn] at hnode
    cases next with
    | nil =>
      rw [hnode, nil_repr hnm hnext, WP.spec_ok]
      simp only [constraintsBudget] at ht
      refine ⟨hk.inv, hN, hM.kept hk, ?_, ?_⟩
      · change a1.ticks.val ≤ arena.ticks.val + constraintsBudget ps
        omega
      · exact ⟨fun _ => he.symm, fun _ => rfl⟩
    | cons p tail =>
      obtain ⟨a, rest, hApp, ha, hRest⟩ := Repr.app_inv (ta := p)
        (tb := encList (nm none) tail) hnext
      rw [hnode, hApp]
      simp only [constraintsBudget] at ht
      have hrA : Room a1 (termBudget p) := by unfold Room at hr ⊢; omega
      step with first_order_spec a1 a true p hk.inv (hM.kept hk) (hN.symm ▸ ha) hrA
        as ⟨b, a2, hA⟩
      have htA := hA.cost
      have htail : rest.val < cursor.val := by
        have hApp' := hn.symm ▸ hApp
        exact (hI.shape.fits cursor.val (.App a rest) hApp').2
      have hAtom : b = p.isAtom := bit_eq hA.correct
      cases b with
      | false =>
        rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
        refine ⟨hA.inv, hA.nodes.trans hN, hA.memo, ?_, ?_⟩
        · change a2.ticks.val ≤ arena.ticks.val + constraintsBudget ps
          omega
        · rw [← he, List.all_cons, ← hAtom]
          rfl
      | true =>
        rw [ite_eq_left (rfl : (true : Bool) = true), WP.spec_ok]
        refine ⟨⟨hA.inv, hA.nodes.trans hN, hA.memo, tail, hRest, ?_, ?_⟩, htail⟩
        · simpa only [List.all_cons, ← hAtom, Bool.true_and] using he
        · change a2.ticks.val + constraintsBudget tail ≤ arena.ticks.val + constraintsBudget ps
          omega
  · exact ⟨hi, rfl, hm, ps, hp, rfl, Nat.le_refl _⟩

private def spanBudget (s : Span) : Nat :=
  termBudget s.l + termBudget s.r + constraintsBudget s.c

private theorem check_span_spec (hnm : Function.Injective nm) (arena : store.Store)
    (raw : span.Span) (s : Span) (hi : Inv arena) (hm : CheckMemo nm arena)
    (hs : SpanAt nm arena.nodes.val raw s) (hr : Room arena (spanBudget s)) :
    source_validation.check_span arena raw ⦃ b out =>
      ScanPost nm arena out (spanBudget s) (s.firstOrder = true) b ⦄ := by
  unfold source_validation.check_span
  unfold spanBudget at hr ⊢
  step with first_order_spec arena raw.l false s.l hi hm hs.l (hr.mono (by omega))
    as ⟨bl, a1, hL⟩
  have htL := hL.cost
  have hl : bl = s.l.firstOrder := bit_eq hL.correct
  cases bl with
  | false =>
    rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
    exact ⟨hL.inv, hL.nodes, hL.memo, by omega, by simp [Span.firstOrder, ← hl]⟩
  | true =>
    rw [ite_eq_left (rfl : (true : Bool) = true)]
    have hroomR : Room a1 (termBudget s.r) := by unfold Room at hr ⊢; omega
    step with first_order_spec a1 raw.r false s.r hL.inv hL.memo (hL.nodes.symm ▸ hs.r) hroomR
      as ⟨br, a2, hR⟩
    have hN := hR.nodes.trans hL.nodes
    have htR := hR.cost
    have hr' : br = s.r.firstOrder := bit_eq hR.correct
    cases br with
    | false =>
      rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
      exact ⟨hR.inv, hN, hR.memo, by omega, by simp [Span.firstOrder, ← hl, ← hr']⟩
    | true =>
      rw [ite_eq_left (rfl : (true : Bool) = true)]
      have hroomC : Room a2 (constraintsBudget s.c) := by unfold Room at hr ⊢; omega
      refine WP.spec_mono
        (constraints_spec hnm a2 raw.c s.c hR.inv hR.memo (hN.symm ▸ hs.c) hroomC) ?_
      rintro ⟨b, out⟩ h
      have ht := h.cost
      exact ⟨h.inv, h.nodes.trans hN, h.memo, by omega,
        by simpa [Span.firstOrder, ← hl, ← hr'] using h.correct⟩

private def ExprStructural (declared : List Name) : Rel → Prop
  | .zero => True
  | .span s => s.firstOrder = true
  | .call n => n ∈ declared
  | .conv a => ExprStructural declared a
  | .or a b | .seq a b | .and a b => ExprStructural declared a ∧ ExprStructural declared b

private theorem exprStructural_iff (declared : List Name) (q : Rel) :
    ExprStructural declared q ↔
      (∀ n ∈ q.calls, n ∈ declared) ∧ (∀ s ∈ q.spans, s.firstOrder = true) := by
  induction q with
  | zero | span _ | call _ => simp [ExprStructural, RelOf.calls, RelOf.spans]
  | conv _ ih => exact ih
  | or _ _ hl hr | and _ _ hl hr | seq _ _ hl hr =>
    simp only [ExprStructural, RelOf.calls, RelOf.spans, hl, hr, List.mem_append,
      or_imp, forall_and]
    tauto

private def exprBudget : Rel → Nat
  | .zero | .call _ => 0
  | .span s => spanBudget s
  | .conv a => exprBudget a
  | .or a b | .seq a b | .and a b => exprBudget a + exprBudget b

private theorem check_expr_spec (hnm : Function.Injective nm) (arena : store.Store)
    (count : Usize) (declared : List Name) (raw : eval.Expr) (q : Rel)
    (hdomain : ∀ i, names i ∈ declared ↔ i < count.val)
    (hi : Inv arena) (hm : CheckMemo nm arena) (he : ExprAt nm names arena raw q)
    (hr : Room arena (exprBudget q)) :
    source_validation.check_expr arena count raw ⦃ b out =>
      ScanPost nm arena out (exprBudget q) (ExprStructural declared q) b ⦄ := by
  induction raw generalizing arena q with
  | Zero =>
    cases he
    rw [source_validation.check_expr, WP.spec_ok]
    exact ⟨hi, rfl, hm, Nat.le_add_right _ _, by simp [ExprStructural]⟩
  | Call index =>
    cases he
    rw [source_validation.check_expr, WP.spec_ok]
    exact ⟨hi, rfl, hm, Nat.le_add_right _ _, by
      rw [ExprStructural, hdomain]
      simp only [decide_eq_true_eq]
      exact Iff.rfl⟩
  | Span raw =>
    cases he with
    | span hs =>
      rw [source_validation.check_expr]
      exact check_span_spec hnm arena raw _ hi hm hs hr
  | Conv inner ih =>
    cases he with
    | @conv _ source hInner =>
      rw [source_validation.check_expr]
      exact ih arena source hi hm hInner hr
  | Or left right ihL ihR | Seq left right ihL ihR | And left right ihL ihR =>
    cases he
    all_goals
      rename_i lhs rhs hL hR
      rw [source_validation.check_expr]
      unfold exprBudget at hr
      unfold exprBudget ExprStructural
      step with ihL arena lhs hi hm hL (hr.mono (by omega)) as ⟨b, a1, hFirst⟩
      have ht := hFirst.cost
      cases b with
      | false =>
        rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
        exact ⟨hFirst.inv, hFirst.nodes, hFirst.memo, by omega,
          ⟨by simp, fun h => by simpa using hFirst.correct.mpr h.1⟩⟩
      | true =>
        rw [ite_eq_left (rfl : (true : Bool) = true)]
        have hr' : Room a1 (exprBudget rhs) := by unfold Room at hr ⊢; omega
        refine WP.spec_mono (ihR a1 rhs hFirst.inv hFirst.memo
          (hR.extends (Extends.of_eq hFirst.nodes)) hr') ?_
        rintro ⟨b, out⟩ hOther
        have htR := hOther.cost
        exact ⟨hOther.inv, hOther.nodes.trans hFirst.nodes, hOther.memo, by omega,
          hOther.correct.trans ⟨fun h => ⟨hFirst.correct.mp rfl, h⟩, And.right⟩⟩

/-- An ordered native table represents every source declaration exactly
once. The first (n) names are declared, where (n) is the table length. -/
structure DenseProgramAt (nm : Option Nat → Sym) (names : Nat → Name) (arena : store.Store)
    (definitions : Slice eval.Expr) (P : Program) : Prop where
  injective : Function.Injective names
  names_eq : P.defs.map Prod.fst = (List.range definitions.val.length).map names
  entries : List.Forall₂ (fun d raw => ExprAt nm names arena raw d.2) P.defs definitions.val

theorem DenseProgramAt.extends {arena out : store.Store} {defs : Slice eval.Expr} {P : Program}
    (h : DenseProgramAt nm names arena defs P) (he : Extends arena out) :
    DenseProgramAt nm names out defs P :=
  ⟨h.injective, h.names_eq, h.entries.imp fun _ _ h => h.extends he⟩

theorem DenseProgramAt.mem_names {arena : store.Store} {defs : Slice eval.Expr} {P : Program}
    (h : DenseProgramAt nm names arena defs P) (i : Nat) :
    names i ∈ P.defs.map Prod.fst ↔ i < defs.val.length := by
  rw [h.names_eq, List.mem_map]
  constructor
  · rintro ⟨j, hj, he⟩
    have eq := h.injective he
    subst j
    exact List.mem_range.mp hj
  · intro hi
    exact ⟨i, List.mem_range.mpr hi, rfl⟩

theorem DenseProgramAt.nodup_names {arena : store.Store} {defs : Slice eval.Expr} {P : Program}
    (h : DenseProgramAt nm names arena defs P) : (P.defs.map Prod.fst).Nodup := by
  rw [h.names_eq]
  exact (List.nodup_range (n := defs.val.length)).map h.injective

private theorem named_entry {arena : store.Store} {defs : Slice eval.Expr} {P : Program}
    (h : DenseProgramAt nm names arena defs P) {i : Nat} (hi : i < P.defs.length) :
    P.defs[i].1 = names i := by
  have hl := h.entries.length_eq
  have hj : i < defs.val.length := hl ▸ hi
  have atIndex := congrArg (fun xs : List Name => xs[i]?) h.names_eq
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_range hj] at atIndex
  simpa using atIndex

private theorem lookup_member {entries : List (Name × Rel)} {n : Name} {p : Rel}
    (h : (entries.map Prod.fst).Nodup) (hmem : (n, p) ∈ entries) :
    entries.lookup n = some p := by
  induction entries with
  | nil => simp at hmem
  | cons d rest ih =>
    rcases d with ⟨key, body⟩
    simp only [List.map_cons, List.nodup_cons] at h
    rw [List.mem_cons] at hmem
    rcases hmem with hhead | htail
    · cases hhead
      exact List.lookup_cons_self
    · have hne : n ≠ key := by
        intro he
        exact h.1 (he ▸ List.mem_map_of_mem (f := Prod.fst) htail)
      have he : (n == key) = false :=
        Bool.eq_false_iff.mpr (fun hb => hne (beq_iff_eq.mp hb))
      simp [List.lookup, he, ih h.2 htail]

/-- The dense representation agrees with source body lookup, including its
zero default at indices outside the declared range. -/
theorem DenseProgramAt.programAt {arena : store.Store} {defs : Slice eval.Expr} {P : Program}
    (h : DenseProgramAt nm names arena defs P) : ProgramAt nm names arena defs P := by
  intro i
  by_cases hi : i < defs.val.length
  · have hj : i < P.defs.length := h.entries.length_eq.symm ▸ hi
    rw [List.getElem?_eq_getElem hi]
    have hkey := named_entry h hj
    have hmem : (names i, P.defs[i].2) ∈ P.defs := by
      rw [← hkey]
      exact List.getElem_mem hj
    rw [ProgramOf.body, lookup_member h.nodup_names hmem, Option.getD_some]
    simpa only [List.get_eq_getElem] using h.entries.get hj hi
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt hi)]
    have hnone : P.defs.lookup (names i) = none := by
      apply List.lookup_eq_none_iff.mpr
      intro d hd
      have he : d.1 ∈ P.defs.map Prod.fst := List.mem_map_of_mem hd
      have hne : names i ≠ d.1 := fun eq => hi ((h.mem_names i).mp (eq.symm ▸ he))
      simpa only [bne_iff_ne] using hne
    simp [ProgramOf.body, hnone]

private def definitionsBudget (ds : List (Name × Rel)) : Nat :=
  (ds.map fun d => exprBudget d.2).sum

private theorem definitionsBudget_cons (d : Name × Rel) (ds : List (Name × Rel)) :
    definitionsBudget (d :: ds) = exprBudget d.2 + definitionsBudget ds := rfl

private def DefinitionsStructural (declared : List Name) (ds : List (Name × Rel)) : Prop :=
  ∀ d ∈ ds, ExprStructural declared d.2

private theorem definitionsStructural_cons (declared : List Name) (d : Name × Rel)
    (ds : List (Name × Rel)) :
    DefinitionsStructural declared (d :: ds) ↔
      ExprStructural declared d.2 ∧ DefinitionsStructural declared ds := by
  simp [DefinitionsStructural, List.mem_cons, or_imp, forall_and]

private structure DefinitionScan (nm : Option Nat → Sym) (arena : store.Store)
    (P : Program) (state : store.Store × Usize) : Prop where
  bound : state.2.val ≤ P.defs.length
  inv : Inv state.1
  nodes : state.1.nodes.val = arena.nodes.val
  memo : CheckMemo nm state.1
  cost : state.1.ticks.val + definitionsBudget (P.defs.drop state.2.val) ≤
    arena.ticks.val + definitionsBudget P.defs
  checked : DefinitionsStructural (P.defs.map Prod.fst) (P.defs.drop state.2.val) ↔
    DefinitionsStructural (P.defs.map Prod.fst) P.defs

private theorem check_definitions_spec (hnm : Function.Injective nm) (arena : store.Store)
    (defs : Slice eval.Expr) (P : Program) (hi : Inv arena) (hm : CheckMemo nm arena)
    (hp : DenseProgramAt nm names arena defs P) (hr : Room arena (definitionsBudget P.defs)) :
    source_validation.check_loop arena defs defs.len 0#usize ⦃ b out =>
      ScanPost nm arena out (definitionsBudget P.defs)
        (DefinitionsStructural (P.defs.map Prod.fst) P.defs) b ⦄ := by
  unfold source_validation.check_loop
  apply loop.spec_decr_nat (fun state : store.Store × Usize => P.defs.length - state.2.val)
    (DefinitionScan nm arena P)
  · rintro ⟨current, cursor⟩ ⟨hbound, hI, hn, hM, ht, hscope⟩
    unfold source_validation.check_loop.body
    dsimp only at hbound hI hn hM ht hscope ⊢
    have hlen := hp.entries.length_eq
    split
    · rename_i hlt
      have hb : cursor.val < defs.val.length := by scalar_tac
      have hbp : cursor.val < P.defs.length := hlen.symm ▸ hb
      step with Slice.index_usize_spec defs cursor hb as ⟨body, hbody⟩
      let declaration := P.defs[cursor.val]
      have hExpr : ExprAt nm names current body declaration.2 := by
        rw [hbody]
        simpa only [List.get_eq_getElem] using (hp.extends (Extends.of_eq hn)).entries.get hbp hb
      have hroom : Room current (exprBudget declaration.2) := by
        rw [List.drop_eq_getElem_cons hbp, definitionsBudget_cons] at ht
        dsimp only [declaration]
        unfold Room at hr ⊢
        omega
      have hindex (i : Nat) : names i ∈ P.defs.map Prod.fst ↔ i < defs.len.val := by
        simpa only [Slice.len_val] using hp.mem_names i
      step with check_expr_spec hnm current defs.len (P.defs.map Prod.fst) body declaration.2
        hindex hI hM hExpr hroom as ⟨b, out, hOut⟩
      have ht' : out.ticks.val ≤ current.ticks.val + exprBudget P.defs[cursor.val].2 := hOut.cost
      rw [List.drop_eq_getElem_cons hbp] at ht hscope
      rw [definitionsStructural_cons] at hscope
      rw [definitionsBudget_cons] at ht
      cases b with
      | false =>
        rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
        refine ⟨hOut.inv, hOut.nodes.trans hn, hOut.memo, ?_,
          ⟨by simp, fun hall => by simpa using hOut.correct.mpr (hscope.mpr hall).1⟩⟩
        change out.ticks.val ≤ arena.ticks.val + definitionsBudget P.defs
        omega
      | true =>
        rw [ite_eq_left (rfl : (true : Bool) = true)]
        step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac)
          as ⟨next, hnext⟩
        have he : next.val = cursor.val + 1 := by scalar_tac
        refine ⟨⟨by change next.val ≤ P.defs.length; omega, hOut.inv, hOut.nodes.trans hn,
          hOut.memo, ?_, ?_⟩, by omega⟩
        · change out.ticks.val + definitionsBudget (P.defs.drop next.val) ≤ _
          rw [he]
          omega
        · change DefinitionsStructural _ (P.defs.drop next.val) ↔ _
          rw [he]
          exact ⟨fun h => hscope.mp ⟨hOut.correct.mp rfl, h⟩, fun h => (hscope.mpr h).2⟩
    · rename_i hge
      have he : cursor.val = P.defs.length := by scalar_tac
      rw [WP.spec_ok]
      refine ⟨hI, hn, hM, by omega, ?_⟩
      rw [he, List.drop_length] at hscope
      exact ⟨fun _ => hscope.mp (by simp [DefinitionsStructural]), fun _ => rfl⟩
  · exact ⟨by simp, hi, rfl, hm, by simp, by simp⟩

private theorem structural_iff_inputs {arena : store.Store} {defs : Slice eval.Expr} {P : Program}
    (hp : DenseProgramAt nm names arena defs P) (q : Rel) :
    Validation.structural P q = true ↔
      ExprStructural (P.defs.map Prod.fst) q ∧ DefinitionsStructural (P.defs.map Prod.fst) P.defs := by
  rw [Validation.structural_iff]
  simp only [DefinitionsStructural, exprStructural_iff, List.mem_append, List.mem_flatMap]
  constructor
  · rintro ⟨_, hc, hs⟩
    refine ⟨⟨fun n hn => hc n (Or.inl hn), fun s h => hs s (Or.inl h)⟩, ?_⟩
    intro d hd
    exact ⟨fun n hn => hc n (Or.inr ⟨d, hd, hn⟩), fun s h => hs s (Or.inr ⟨d, hd, h⟩)⟩
  · rintro ⟨⟨hqc, hqs⟩, hdef⟩
    refine ⟨hp.nodup_names, ?_, ?_⟩
    · rintro n (hn | ⟨d, hd, hn⟩)
      · exact hqc n hn
      · exact (hdef d hd).1 n hn
    · rintro s (hs | ⟨d, hd, hs⟩)
      · exact hqs s hs
      · exact (hdef d hd).2 s hs

/-- Arena ticks sufficient to clear both caches and visit the source terms
and constraint list cells. Cached reads may use fewer ticks. -/
def checkBudget (P : Program) (q : Rel) : Nat :=
  2 + exprBudget q + definitionsBudget P.defs

/-- The native validator accepts exactly the structural source domain of an
ordered, fully represented program and query. -/
theorem check_spec (hnm : Function.Injective nm) (arena : store.Store)
    (defs : Slice eval.Expr) (P : Program) (raw : eval.Expr) (q : Rel) (hi : Inv arena)
    (hp : DenseProgramAt nm names arena defs P) (hq : ExprAt nm names arena raw q)
    (hr : Room arena (checkBudget P q)) :
    source_validation.check arena defs raw ⦃ answer out =>
      Inv out ∧ out.nodes.val = arena.nodes.val ∧ out.ticks.val ≤ arena.ticks.val + checkBudget P q ∧
        (answer = true ↔ Validation.structural P q = true) ⦄ := by
  unfold source_validation.check
  unfold checkBudget at hr ⊢
  step with clear_spec arena .A hi (hr.mono (by omega)) as ⟨a1, hn1, ht1, hI1, hA, _⟩
  have hroom1 : Room a1 1 := by unfold Room at hr ⊢; omega
  step with clear_spec a1 .B hI1 hroom1 as ⟨a2, hn2, ht2, hI2, hB, hkeep⟩
  have hN := hn2.trans hn1
  have ht : a2.ticks.val = arena.ticks.val + 2 := by omega
  have hM : CheckMemo nm a2 := by
    intro head id value p _ hv
    cases head with
    | true =>
      change tbl a2 .A id = some value at hv
      rw [hkeep .A (by intro h; cases h), hA] at hv
      contradiction
    | false =>
      change tbl a2 .B id = some value at hv
      rw [hB] at hv
      contradiction
  have hnames (i : Nat) : names i ∈ P.defs.map Prod.fst ↔ i < defs.len.val := by
    simpa only [Slice.len_val] using hp.mem_names i
  have hroomQ : Room a2 (exprBudget q) := by unfold Room at hr ⊢; omega
  step with check_expr_spec hnm a2 defs.len (P.defs.map Prod.fst) raw q hnames hI2 hM
    (hq.extends (Extends.of_eq hN)) hroomQ as ⟨valid, a3, hQ⟩
  have htQ := hQ.cost
  have hn3 := hQ.nodes.trans hN
  have hstructure := structural_iff_inputs hp q
  cases valid with
  | false =>
    rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
    exact ⟨hQ.inv, hn3, by omega, ⟨by simp, fun h => by simpa using hQ.correct.mpr (hstructure.mp h).1⟩⟩
  | true =>
    rw [ite_eq_left (rfl : (true : Bool) = true)]
    have hrD : Room a3 (definitionsBudget P.defs) := by unfold Room at hr ⊢; omega
    refine WP.spec_mono
      (check_definitions_spec hnm a3 defs P hQ.inv hQ.memo (hp.extends (Extends.of_eq hn3)) hrD) ?_
    rintro ⟨b, out⟩ hD
    have htD := hD.cost
    exact ⟨hD.inv, hD.nodes.trans hn3, by omega,
      hD.correct.trans ⟨fun h => hstructure.mpr ⟨hQ.correct.mp rfl, h⟩, fun h => (hstructure.mp h).2⟩⟩

/-- With separately checked sort evidence, native structural acceptance
decides the full source well-formedness condition. -/
theorem check_wellFormed_spec (hnm : Function.Injective nm) (arena : store.Store)
    (defs : Slice eval.Expr) (P : Program) (raw : eval.Expr) (q : Rel) (hi : Inv arena)
    (hp : DenseProgramAt nm names arena defs P) (hq : ExprAt nm names arena raw q)
    (hs : P.sorts.WellFormed) (hr : Room arena (checkBudget P q)) :
    source_validation.check arena defs raw ⦃ answer out =>
      Inv out ∧ out.nodes.val = arena.nodes.val ∧ out.ticks.val ≤ arena.ticks.val + checkBudget P q ∧
        (answer = true ↔ P.WellFormed q) ⦄ := by
  refine WP.spec_mono (check_spec hnm arena defs P raw q hi hp hq hr) ?_
  rintro ⟨b, out⟩ ⟨hi, hn, ht, hb⟩
  exact ⟨hi, hn, ht, hb.trans ⟨fun h => (Validation.wellFormed_iff P q).mpr ⟨h, hs⟩,
    fun h => ((Validation.wellFormed_iff P q).mp h).1⟩⟩

end RwLogVerified.SourceValidation
