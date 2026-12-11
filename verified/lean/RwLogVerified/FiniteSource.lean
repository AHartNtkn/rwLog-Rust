import RwLog.Optimized.FiniteSource
import RwLogVerified.FiniteSolver
import RwLogVerified.SortDecision

/-!
# Native guarded Boolean source decision

The recognizer reads the same tuple interface and constraint list as the
pure compiler. Emitted gate rows have backward references, and the
validated solver checks the resulting finite problem.
-/

open Aeneas Aeneas.Std Result
open alloc.vec rwlog_core RwLog

namespace RwLogVerified.FiniteSource

open RwLogVerified.FiniteSolver (GateAt RowsAt)
open RwLog.Optimized.FiniteSolver (Circuit)
open RwLog.Optimized.FiniteSource (Operand tuplePattern resultPattern guards bitDeclaration
  compile compileRel compileSpan compileTest compileTests readOperand disjoin encoding decode)

variable {nm : Option Nat → Sym}

/-- The native symbol codes are read through the common injective source
naming. -/
structure SymbolsAt (nm : Option Nat → Sym) (s : finite_source.Symbols) : Prop where
  tuple : nm (some s.tuple.val) = "bool_tuple"
  unit : nm (some s.unit.val) = "unit"
  bit : nm (some s.bit.val) = "bit"
  bit0 : nm (some s.bit0.val) = "bit0"
  bit1 : nm (some s.bit1.val) = "bit1"
  ne : nm (some s.ne.val) = neSym

structure ReadPost (before after : store.Store) (budget : Nat) : Prop where
  inv : Inv after
  nodes : after.nodes.val = before.nodes.val
  cost : after.ticks.val ≤ before.ticks.val + budget

theorem ReadPost.refl (s : store.Store) (h : Inv s) (budget : Nat) : ReadPost s s budget :=
  ⟨h, rfl, Nat.le_add_right _ _⟩

theorem ReadPost.weaken {s t : store.Store} {k m : Nat} (h : ReadPost s t k) (hm : k ≤ m) :
    ReadPost s t m := ⟨h.inv, h.nodes, by have := h.cost; omega⟩

theorem ReadPost.trans {s t u : store.Store} {k m : Nat} (h : ReadPost s t k)
    (h' : ReadPost t u m) : ReadPost s u (k + m) :=
  ⟨h'.inv, h'.nodes.trans h.nodes, by have := h.cost; have := h'.cost; omega⟩

theorem ReadPost.room {s t : store.Store} {k m : Nat} (h : ReadPost s t k)
    (hr : Room s (k + m)) : Room t m := by
  simpa using hr.next h.cost (Nat.le_add_right k m)

theorem ReadPost.repr {s t : store.Store} {k : Nat} {id : Nat} {p : Pat}
    (h : ReadPost s t k) (hp : Repr nm s.nodes.val id p) : Repr nm t.nodes.val id p :=
  h.nodes ▸ hp

theorem inspect_spec (s : store.Store) (term : store.TermId) (hi : Inv s) (hr : Room s 1) :
    store.Store.inspect s term ⦃ node t => node = s.nodes.val[term.val]? ∧ ReadPost s t 1 ⦄ := by
  refine WP.spec_mono (inspect_store_spec s term hi hr) ?_
  rintro ⟨node, t⟩ ⟨hn, hnodes, hinv, hc⟩
  exact ⟨hn, hinv, hnodes, hc⟩

theorem symbol_spec (s : store.Store) (term : store.TermId) (expected : U32)
    (hi : Inv s) (hr : Room s 1) :
    finite_source.symbol s term expected ⦃ b t =>
      ReadPost s t 1 ∧ (b = true → Repr nm s.nodes.val term.val (.sym (nm (some expected.val)))) ⦄ := by
  unfold finite_source.symbol
  step with inspect_spec s term hi hr as ⟨node, t, hn, hp⟩
  cases node with
  | none => simp [WP.spec_ok, hp]
  | some node =>
    cases node <;> try simp [WP.spec_ok, hp]
    rename_i found
    intro he
    subst found
    exact .sym hn.symm

private theorem double_add_fits (v : Nat) (hv : v ≤ Usize.max / 2) : 2 * v + 1 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h
  · rw [h.trans U32.max_eq] at hv ⊢
    omega
  · rw [h.trans U64.max_eq] at hv ⊢
    omega

theorem variable_spec (s : store.Store) (term : store.TermId) (fuel : Usize)
    (hi : Inv s) (hr : Room s fuel.val) : finite_source.variable s term fuel ⦃ out t =>
      ReadPost s t fuel.val ∧ (∀ i, out = some i → VarAt s.nodes.val term.val i.val) ⦄ := by
  rw [finite_source.variable.eq_def]
  split
  · rw [WP.spec_ok]
    exact ⟨ReadPost.refl s hi _, by simp⟩
  · have hf : 0 < fuel.val := by scalar_tac
    step with inspect_spec s term hi (hr.mono (by omega)) as ⟨node, t, hn, hp⟩
    have hr' : Room t (fuel.val - 1) := hr.next hp.cost (by omega)
    cases node with
    | none => simp [WP.spec_ok, hp.weaken (by omega : 1 ≤ fuel.val)]
    | some node =>
      cases node with
      | Sym _ | App _ _ | Nil => simp [WP.spec_ok, hp.weaken (by omega : 1 ≤ fuel.val)]
      | V0 =>
        rw [WP.spec_ok]
        refine ⟨hp.weaken (by omega), fun i he => ?_⟩
        cases he
        exact .zero hn.symm
      | VL parent =>
        step with Usize.sub_spec (x := fuel) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
        have hnr : next.val = fuel.val - 1 := by scalar_tac
        step with variable_spec t parent next hp.inv (hnr ▸ hr') as ⟨prev, u, hu, hv⟩
        have hsu : ReadPost s u fuel.val := (hp.trans hu).weaken (by omega)
        cases prev with
        | none => simp [WP.spec_ok, hsu]
        | some v =>
          step with Usize.div_spec core.num.Usize.MAX (y := 2#usize) (by decide) as ⟨half, hhalf⟩
          have hhalf' : half.val = Usize.max / 2 := by scalar_tac
          split
          · have hsmall : v.val ≤ Usize.max / 2 := by scalar_tac
            have hfit := double_add_fits v.val hsmall
            step with Usize.mul_spec (x := 2#usize) (y := v) (by scalar_tac)
              as ⟨i, hei⟩
            refine ⟨hsu, fun index he => ?_⟩
            cases he
            have heq : i.val = 2 * v.val := by scalar_tac
            rw [heq]
            exact .left hn.symm (hp.nodes ▸ hv v rfl)
          · simp [WP.spec_ok, hsu]
      | VR parent =>
        step with Usize.sub_spec (x := fuel) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
        have hnr : next.val = fuel.val - 1 := by scalar_tac
        step with variable_spec t parent next hp.inv (hnr ▸ hr') as ⟨prev, u, hu, hv⟩
        have hsu : ReadPost s u fuel.val := (hp.trans hu).weaken (by omega)
        cases prev with
        | none => simp [WP.spec_ok, hsu]
        | some v =>
          step with Usize.div_spec core.num.Usize.MAX (y := 2#usize) (by decide) as ⟨half, hhalf⟩
          have hhalf' : half.val = Usize.max / 2 := by scalar_tac
          split
          · have hsmall : v.val ≤ Usize.max / 2 := by scalar_tac
            have hfit := double_add_fits v.val hsmall
            step with Usize.mul_spec (x := 2#usize) (y := v) (by scalar_tac)
              as ⟨doubled, hd⟩
            step with Usize.add_spec (x := doubled) (y := 1#usize) (by scalar_tac)
              as ⟨i, hei⟩
            refine ⟨hsu, fun index he => ?_⟩
            cases he
            have heq : i.val = 2 * v.val + 1 := by scalar_tac
            rw [heq]
            exact .right hn.symm (hp.nodes ▸ hv v rfl)
          · simp [WP.spec_ok, hsu]
termination_by fuel.val

private theorem tuplePattern_succ (n : Nat) :
    tuplePattern (n + 1) = .app (tuplePattern n) (.var n) := by
  simp [tuplePattern, Term.mk, List.range_succ, List.foldl_append]

private theorem scan_room (stride total remaining : Nat) (hr : 0 < remaining) (hb : remaining ≤ total) :
    stride * (total - remaining) + stride ≤ stride * total := by
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left stride (by omega)

theorem tuple_spec (s : store.Store) (term : store.TermId) (root : U32) (inputs fuel : Usize)
    (hroot : nm (some root.val) = "bool_tuple") (hi : Inv s)
    (hr : Room s ((1 + fuel.val) * inputs.val + 1)) :
    finite_source.tuple s term root inputs fuel ⦃ b t => ReadPost s t ((1 + fuel.val) * inputs.val + 1) ∧
      (b = true → Repr nm s.nodes.val term.val (tuplePattern inputs.val)) ⦄ := by
  let stride := 1 + fuel.val
  change Room s (stride * inputs.val + 1) at hr
  change finite_source.tuple s term root inputs fuel ⦃ b t => ReadPost s t (stride * inputs.val + 1) ∧
    (b = true → Repr nm s.nodes.val term.val (tuplePattern inputs.val)) ⦄
  unfold finite_source.tuple finite_source.tuple_loop
  apply loop.spec_decr_nat (fun st : store.Store × store.TermId × Usize => st.2.2.val)
    (fun st => st.2.2.val ≤ inputs.val ∧ ReadPost s st.1 (stride * (inputs.val - st.2.2.val)) ∧
      (Repr nm s.nodes.val st.2.1.val (tuplePattern st.2.2.val) →
        Repr nm s.nodes.val term.val (tuplePattern inputs.val)))
  · rintro ⟨current, cursor, remaining⟩ ⟨hb, hbefore, hprefix⟩
    unfold finite_source.tuple_loop.body
    dsimp only at hb hbefore hprefix ⊢
    split
    · have hn : 0 < remaining.val := by scalar_tac
      have hlimit := scan_room stride inputs.val remaining.val hn hb
      have hlocal : Room current stride := hbefore.room (hr.mono (hlimit.trans (by omega)))
      have hbound : stride * (inputs.val - remaining.val) + stride ≤ stride * inputs.val + 1 := by omega
      step with inspect_spec current cursor hbefore.inv (hlocal.mono (by unfold stride; omega))
        as ⟨node, t, hn, hp⟩
      have hfail := (hbefore.trans (hp.weaken (by unfold stride; omega : 1 ≤ stride))).weaken hbound
      cases node with
      | none => simp [WP.spec_ok, hfail]
      | some node =>
        cases node with
        | V0 | VL _ | VR _ | Sym _ | Nil => simp [WP.spec_ok, hfail]
        | App before last =>
          step with Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac) as ⟨n, hval⟩
          have hnval : n.val + 1 = remaining.val := by scalar_tac
          step with variable_spec t last fuel hp.inv (hp.room hlocal) as ⟨out, u, hu, hv⟩
          have hstep : ReadPost current u stride := hp.trans hu
          have hfail := (hbefore.trans hstep).weaken hbound
          cases out with
          | none => simp [WP.spec_ok, hfail]
          | some index =>
            dsimp only
            split
            · rename_i he
              subst index
              have hcost : stride * (inputs.val - n.val) =
                  stride * (inputs.val - remaining.val) + stride := by
                rw [show inputs.val - n.val = inputs.val - remaining.val + 1 by omega, Nat.mul_succ]
              rw [WP.spec_ok]
              dsimp only
              refine ⟨by omega, ?_, ?_, by omega⟩
              · rw [hcost]
                exact hbefore.trans hstep
              · intro hleft
                apply hprefix
                rw [← hnval, tuplePattern_succ]
                exact .app (hbefore.nodes ▸ hn.symm) hleft (.var ((hbefore.nodes ▸ hp.nodes) ▸ hv n rfl))
            · simp [WP.spec_ok, hfail]
    · have he : remaining.val = 0 := by scalar_tac
      have hbudget : stride * (inputs.val - remaining.val) + 1 = stride * inputs.val + 1 := by simp [he]
      step with symbol_spec (nm := nm) current cursor root hbefore.inv (hbefore.room (hr.mono hbudget.le))
        as ⟨b, t, hp, hsymbol⟩
      refine ⟨(hbefore.trans hp).weaken hbudget.le, fun ht => hprefix ?_⟩
      rw [he]
      have hrepr := hsymbol ht
      rw [hroot] at hrepr
      simpa [tuplePattern, Term.mk] using (hbefore.nodes ▸ hrepr)
  · exact ⟨Nat.le_refl _, ReadPost.refl s hi _, id⟩

private def guardPrefix (start count : Nat) : List Pat :=
  (List.range' start count).map fun i => .app (.sym "bit") (.var i)

private theorem guardPrefix_succ (start count : Nat) :
    guardPrefix start (count + 1) = .app (.sym "bit") (.var start) :: guardPrefix (start + 1) count := by
  simp [guardPrefix, List.range'_succ]

private theorem guardPrefix_zero (n : Nat) : guardPrefix 0 n = guards n := by
  simp [guardPrefix, guards, List.range_eq_range']

private theorem guards_spec (s : store.Store) (list : store.TermId) (sort : U32) (start inputs fuel : Usize)
    {source : List Pat} (hlist : Repr nm s.nodes.val list.val (encList (nm none) source))
    (hbit : nm (some sort.val) = "bit") (hi : Inv s) (hstart : start.val ≤ inputs.val)
    (hr : Room s ((3 + fuel.val) * (inputs.val - start.val))) :
    finite_source.guards s list sort start inputs fuel ⦃ out t =>
      ReadPost s t ((3 + fuel.val) * (inputs.val - start.val)) ∧ ∀ tail, out = some tail → ∃ rest,
        source = guardPrefix start.val (inputs.val - start.val) ++ rest ∧
          Repr nm s.nodes.val tail.val (encList (nm none) rest) ⦄ := by
  let stride := 3 + fuel.val
  let total := inputs.val - start.val
  change Room s (stride * total) at hr
  change finite_source.guards s list sort start inputs fuel ⦃ out t =>
    ReadPost s t (stride * total) ∧ ∀ tail, out = some tail → ∃ rest,
      source = guardPrefix start.val total ++ rest ∧
        Repr nm s.nodes.val tail.val (encList (nm none) rest) ⦄
  unfold finite_source.guards finite_source.guards_loop
  apply loop.spec_decr_nat (fun st : store.Store × store.TermId × Usize => inputs.val - st.2.2.val)
    (fun st => start.val ≤ st.2.2.val ∧ st.2.2.val ≤ inputs.val ∧
      ReadPost s st.1 (stride * (st.2.2.val - start.val)) ∧ ∃ residual,
      Repr nm s.nodes.val st.2.1.val (encList (nm none) residual) ∧
      ∀ tail, residual = guardPrefix st.2.2.val (inputs.val - st.2.2.val) ++ tail →
        source = guardPrefix start.val total ++ tail)
  · rintro ⟨current, cursor, next⟩ ⟨hlo, hhi, hp, residual, hre, hpre⟩
    unfold finite_source.guards_loop.body
    dsimp only at hlo hhi hp hre hpre ⊢
    split
    · have hlt : next.val < inputs.val := by scalar_tac
      have hlimit : stride * (next.val - start.val) + stride ≤ stride * total := by
        have he : total - (inputs.val - next.val) = next.val - start.val := by unfold total; omega
        rw [← he]
        exact scan_room _ _ _ (by omega) (by unfold total; omega)
      have hlocal : Room current stride := hp.room (hr.mono hlimit)
      have done {out : store.Store} {cost : Nat} (h : ReadPost current out cost) (hb : cost ≤ stride) :
          ReadPost s out (stride * total) := (hp.trans (h.weaken hb)).weaken hlimit
      step with inspect_spec current cursor hp.inv (hlocal.mono (by unfold stride; omega))
        as ⟨node, s1, hnode, h1⟩
      have hfail := done h1 (by unfold stride; omega)
      cases node with
      | none => simp [WP.spec_ok, hfail]
      | some node =>
        cases node with
        | V0 | VL _ | VR _ | Sym _ | Nil => simp [WP.spec_ok, hfail]
        | App atom rest =>
          obtain ⟨guard, suffix, hshape, hguard, hrest⟩ := encList_of_app hre (hp.nodes ▸ hnode.symm)
          step with inspect_spec s1 atom h1.inv
            ((hlocal.next h1.cost (by unfold stride; omega : 1 ≤ stride)).mono (by unfold stride; omega))
            as ⟨node, s2, hnode2, h2⟩
          have h12 := h1.trans h2
          have hfail := done h12 (by unfold stride; omega)
          cases node with
          | none => simp [WP.spec_ok, hfail]
          | some node =>
            cases node with
            | V0 | VL _ | VR _ | Sym _ | Nil => simp [WP.spec_ok, hfail]
            | App head term =>
              step with symbol_spec (nm := nm) s2 head sort h2.inv
                ((hlocal.next h12.cost (by unfold stride; omega : 1 + 1 ≤ stride)).mono (by unfold stride; omega))
                as ⟨b, s3, h3, hhead⟩
              have h13 := h12.trans h3
              have hfail := done h13 (by unfold stride; omega)
              split
              · rename_i htrue
                step with variable_spec s3 term fuel h3.inv (h13.room hlocal) as ⟨v, s4, h4, hterm⟩
                have h14 : ReadPost current s4 stride := h13.trans h4
                have hfail := done h14 (Nat.le_refl _)
                cases v with
                | none => simp [WP.spec_ok, hfail]
                | some index =>
                  dsimp only
                  split
                  · rename_i he
                    subst index
                    step with Usize.add_spec (x := next) (y := 1#usize) (by scalar_tac) as ⟨after, ha⟩
                    have ha' : after.val = next.val + 1 := by scalar_tac
                    have hcost : stride * (after.val - start.val) =
                        stride * (next.val - start.val) + stride := by
                      rw [show after.val - start.val = next.val - start.val + 1 by omega, Nat.mul_succ]
                    have hsymbol := hp.nodes ▸ h12.nodes ▸ hhead htrue
                    rw [hbit] at hsymbol
                    have hvar : Repr nm s.nodes.val term.val (.var next.val) :=
                      .var (hp.nodes ▸ h13.nodes ▸ hterm _ rfl)
                    have hpat : guard = .app (.sym "bit") (.var next.val) :=
                      hguard.unique (.app (hp.nodes ▸ h1.nodes ▸ hnode2.symm) hsymbol hvar)
                    refine ⟨by omega, by omega, ?_, ⟨suffix, hrest, fun tail ht => ?_⟩, by omega⟩
                    · rw [hcost]
                      exact hp.trans h14
                    · apply hpre
                      rw [hshape, hpat, ht,
                        show inputs.val - next.val = inputs.val - after.val + 1 by omega,
                        guardPrefix_succ, ha']
                      rfl
                  · simp [WP.spec_ok, hfail]
              · simp [WP.spec_ok, hfail]
    · have he : next.val = inputs.val := by scalar_tac
      rw [WP.spec_ok]
      refine ⟨hp.weaken (by rw [he]), fun tail he' => ?_⟩
      cases he'
      exact ⟨residual, hpre _ (by simp [he, guardPrefix]), hre⟩
  · exact ⟨Nat.le_refl _, hstart, ReadPost.refl s hi _, source, hlist, fun _ h => h⟩

/-- The checked common tuple reader's arena allowance. -/
def spanReadBudget (inputs fuel : Nat) : Nat :=
  (1 + fuel) * inputs + 1 + 1 + (3 + fuel) * inputs

/-- The shared encoded reader checks both endpoints and removes the exact
prefix of coordinate guards. -/
theorem span_tests_spec (s : store.Store) (span : span.Span) (symbols : finite_source.Symbols)
    (inputs fuel : Usize) {source : Span} (hsy : SymbolsAt nm symbols)
    (hspan : SpanAt nm s.nodes.val span source) (hi : Inv s) (hr : Room s (spanReadBudget inputs.val fuel.val)) :
    finite_source.span_tests s span symbols inputs fuel ⦃ out t =>
      ReadPost s t (spanReadBudget inputs.val fuel.val) ∧ ∀ tail, out = some tail → ∃ rest,
        source.l = tuplePattern inputs.val ∧ source.r = resultPattern ∧
        source.c = guards inputs.val ++ rest ∧ Repr nm t.nodes.val tail.val (encList (nm none) rest) ⦄ := by
  unfold finite_source.span_tests
  have hb : (1 + fuel.val) * inputs.val + 1 ≤ spanReadBudget inputs.val fuel.val := by
    unfold spanReadBudget; omega
  step with tuple_spec s span.l symbols.tuple inputs fuel hsy.tuple hi (hr.mono hb)
    as ⟨b, s1, h1, hleft⟩
  have hp := h1.weaken hb
  split
  · rename_i htrue
    have hb : (1 + fuel.val) * inputs.val + 1 + 1 ≤ spanReadBudget inputs.val fuel.val := by
      unfold spanReadBudget; omega
    step with symbol_spec (nm := nm) s1 span.r symbols.unit h1.inv (h1.room (hr.mono hb))
      as ⟨b, s2, h2, hright⟩
    have h12 := h1.trans h2
    have hp := h12.weaken hb
    split
    · rename_i hunit
      have hguard : Room s2 ((3 + fuel.val) * (inputs.val - (0#usize).val)) := by
        apply h12.room
        exact hr.mono (by simp [spanReadBudget])
      refine WP.spec_mono (guards_spec s2 span.c symbols.bit 0#usize inputs fuel (h12.repr hspan.c)
        hsy.bit h2.inv (by scalar_tac) hguard) ?_
      rintro ⟨out, t⟩ ⟨h3, hsuffix⟩
      refine ⟨(h12.trans h3).weaken (by simp [spanReadBudget]), fun tail he => ?_⟩
      obtain ⟨rest, hc, ht⟩ := hsuffix tail he
      have hunitAt : Repr nm s1.nodes.val span.r.val resultPattern := by
        simpa [resultPattern, hsy.unit] using hright hunit
      exact ⟨rest, hspan.l.unique (hleft htrue), hspan.r.unique (h1.nodes ▸ hunitAt),
        by simpa [guardPrefix_zero] using hc, h3.repr ht⟩
    · simp [WP.spec_ok, hp]
  · simp [WP.spec_ok, hp]

private theorem operand_spec (s : store.Store) (term : store.TermId) (symbols : finite_source.Symbols)
    (inputs : Usize) (hsy : SymbolsAt nm symbols) (hi : Inv s) (hr : Room s 8) :
    finite_source.operand s term symbols inputs ⦃ out t => ReadPost s t 8 ∧
      ∀ gate, out = some gate → ∃ p op, Repr nm s.nodes.val term.val p ∧
        readOperand inputs.val p = some op ∧ ∀ before, GateAt before gate op.circuit ⦄ := by
  unfold finite_source.operand
  step with inspect_spec s term hi (hr.mono (by omega)) as ⟨node, t, hn, hp⟩
  have hcase : (do
      let (o, u) ← finite_source.variable t term 7#usize
      match o with
      | none => ok (none, u)
      | some index => if index < inputs then ok (some (finite_solver.Gate.Input index), u)
                      else ok (none, u)) ⦃ out u => ReadPost s u 8 ∧
          ∀ gate, out = some gate → ∃ p op, Repr nm s.nodes.val term.val p ∧
            readOperand inputs.val p = some op ∧ ∀ before, GateAt before gate op.circuit ⦄ := by
    step with variable_spec t term 7#usize hp.inv (hr.next hp.cost (by omega : 1 ≤ 8)) as ⟨out, u, hu, hvar⟩
    have hsu : ReadPost s u 8 := hp.trans hu
    cases out with
    | none => simp [WP.spec_ok, hsu]
    | some index =>
      dsimp only
      split
      · have hb : index.val < inputs.val := by scalar_tac
        rw [WP.spec_ok]
        refine ⟨hsu, fun gate he => ?_⟩
        cases he
        exact ⟨_, .input ⟨index.val, hb⟩, .var (hp.nodes ▸ hvar index rfl),
          by simp [readOperand, hb], fun _ => .input index hb⟩
      · simp [WP.spec_ok, hsu]
  have hs := hp.weaken (by omega : 1 ≤ 8)
  cases node with
  | none => exact hcase
  | some node =>
    cases node with
    | V0 | VL _ | VR _ | App _ _ | Nil => exact hcase
    | Sym found =>
      dsimp only
      split
      · rename_i he
        subst found
        rw [WP.spec_ok]
        refine ⟨hs, fun gate hg => ?_⟩
        cases hg
        refine ⟨.sym "bit0", .constant false, ?_, rfl, fun _ => .const false⟩
        rw [← hsy.bit0]
        exact .sym hn.symm
      · split
        · rename_i he
          subst found
          rw [WP.spec_ok]
          refine ⟨hs, fun gate hg => ?_⟩
          cases hg
          refine ⟨.sym "bit1", .constant true, ?_, rfl, fun _ => .const true⟩
          rw [← hsy.bit1]
          exact .sym hn.symm
        · simp [WP.spec_ok, hs]

theorem binary_sort_spec (hnm : Function.Injective nm) (sorts : Slice sort_decision.Declaration)
    (S : Sorts) (hS : RwLogVerified.SortDecision.SortsAt nm sorts S) (symbols : finite_source.Symbols)
    (hsy : SymbolsAt nm symbols) : finite_source.binary_sort sorts symbols ⦃ b =>
      b = true → S.lookup "bit" = some bitDeclaration ⦄ := by
  rw [finite_source.binary_sort]
  step with RwLogVerified.SortDecision.declaration_spec hnm sorts S hS symbols.bit as ⟨d, hd⟩
  cases d with
  | none => simp [WP.spec_ok]
  | some decl =>
    dsimp only
    split
    · simp [WP.spec_ok]
    · rename_i hdefault
      split
      · simp [WP.spec_ok]
      · rename_i hlen
        have hlen' : decl.cases.val.length = 2 := by scalar_tac
        step with Vec.index_usize_spec decl.cases 0#usize (by scalar_tac) as ⟨zero, hz⟩
        step with Vec.index_usize_spec decl.cases 1#usize (by scalar_tac) as ⟨one, ho⟩
        split
        · rename_i hzctor
          split
          · rename_i hzlen
            split
            · rename_i hoctor
              rw [WP.spec_ok]
              intro holen
              have hzempty : zero.children.val = [] := List.length_eq_zero_iff.mp (by scalar_tac)
              have hoempty : one.children.val = [] := List.length_eq_zero_iff.mp (by scalar_tac)
              have hcases : decl.cases.val = [zero, one] := by
                rw [hz, ho]
                exact List.eq_getElem_of_length_eq_two _ hlen'
              have hdnone : decl.default = none := by
                cases h : decl.default with
                | none => rfl
                | some _ => exact (hdefault (by simp [h])).elim
              change some (RwLogVerified.SortDecision.decodeDeclaration nm decl).2 =
                S.lookup (nm (some symbols.bit.val)) at hd
              rw [hsy.bit] at hd
              rw [← hd]
              simp [RwLogVerified.SortDecision.decodeDeclaration, RwLogVerified.SortDecision.decodeCase,
                RwLogVerified.SortDecision.symbol, bitDeclaration, hcases, hdnone, hzctor,
                hoctor, hzempty, hoempty, hsy.bit0, hsy.bit1]
            · simp [WP.spec_ok]
          · simp [WP.spec_ok]
        · simp [WP.spec_ok]

structure Emitted {n : Nat} (previous : List (Circuit n))
    (gates : Vec finite_solver.Gate) (output : Usize) (meaning : Circuit n) where
  meanings : List (Circuit n)
  rows : RowsAt n gates.val meanings
  added : ∃ tail, meanings = previous ++ tail
  at_output : meanings[output.val]? = some meaning

theorem Emitted.earlier {n : Nat} {before : List (Circuit n)}
    {gates : Vec finite_solver.Gate} {cursor : Usize} {meaning : Circuit n}
    (out : Emitted before gates cursor meaning) {index : Usize} {earlier : Circuit n}
    (h : before[index.val]? = some earlier) : out.meanings[index.val]? = some earlier := by
  obtain ⟨tail, ht⟩ := out.added
  rw [ht]
  exact getElem?_append_of_some h tail

def Emitted.from_earlier {n : Nat} {before middle : List (Circuit n)}
    {gates : Vec finite_solver.Gate} {cursor : Usize} {meaning : Circuit n}
    (out : Emitted middle gates cursor meaning) (h : ∃ tail, middle = before ++ tail) :
    Emitted before gates cursor meaning := by
  refine ⟨out.meanings, out.rows, ?_, out.at_output⟩
  obtain ⟨t₁, h₁⟩ := h
  obtain ⟨t₂, h₂⟩ := out.added
  exact ⟨t₁ ++ t₂, by rw [h₂, h₁, List.append_assoc]⟩

theorem push_bounded_spec {n : Nat} (gates : Vec finite_solver.Gate) (capacity : Usize)
    (gate : finite_solver.Gate) {before : List (Circuit n)} {meaning : Circuit n}
    (hr : RowsAt n gates.val before) (hg : GateAt before gate meaning) :
    finite_source.push gates capacity gate ⦃ result out =>
      out.val.length ≤ max gates.val.length capacity.val ∧ match result with
      | .Err _ => True
      | .Ok index => Nonempty (Emitted before out index meaning) ⦄ := by
  unfold finite_source.push
  dsimp only
  split
  · simp [WP.spec_ok]
  · have hspace : gates.val.length < Usize.max := by scalar_tac
    step with Vec.push_spec gates gate hspace as ⟨out, hout⟩
    have hindex : (Vec.len gates).val = before.length := hr.length_eq.symm
    refine ⟨?_, ⟨⟨before ++ [meaning], hout ▸ .snoc hr hg, ⟨[meaning], rfl⟩, ?_⟩⟩⟩
    · simp only [hout, List.length_append, List.length_singleton]
      exact Nat.le_trans (by scalar_tac) (Nat.le_max_right _ _)
    · simp [hindex]

theorem push_spec {n : Nat} (gates : Vec finite_solver.Gate) (capacity : Usize)
    (gate : finite_solver.Gate) {before : List (Circuit n)} {meaning : Circuit n}
    (hr : RowsAt n gates.val before) (hg : GateAt before gate meaning) :
    finite_source.push gates capacity gate ⦃ result out =>
      match result with
      | .Err _ => True
      | .Ok index => Nonempty (Emitted before out index meaning) ⦄ := by
  refine WP.spec_mono (push_bounded_spec gates capacity gate hr hg) ?_
  rintro ⟨result, out⟩ h
  exact h.2

theorem residual_same (T : Type) {E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      T (core.convert.FromSame E) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

private theorem disequality_spec (s : store.Store) (term : store.TermId) (symbols : finite_source.Symbols)
    (inputs : Usize) (gates : Vec finite_solver.Gate) (capacity : Usize) {before : List (Circuit inputs.val)}
    (hsy : SymbolsAt nm symbols) (hrows : RowsAt inputs.val gates.val before) (hi : Inv s) (hr : Room s 19) :
    finite_source.disequality s term symbols inputs gates capacity ⦃ result t out =>
      ReadPost s t 19 ∧ out.val.length ≤ max gates.val.length capacity.val ∧ ∀ index, result = .Ok index → ∃ p meaning,
        Repr nm s.nodes.val term.val p ∧ compileTest inputs.val p = some meaning ∧
          Nonempty (Emitted before out index meaning) ⦄ := by
  unfold finite_source.disequality
  step with inspect_spec s term hi (hr.mono (by omega)) as ⟨node, s1, hnode, h1⟩
  have hp := h1.weaken (by omega : 1 ≤ 19)
  cases node with
  | none => simp [WP.spec_ok, hp]
  | some node =>
    cases node with
    | V0 | VL _ | VR _ | Sym _ | Nil => simp [WP.spec_ok, hp]
    | App head right =>
      step with inspect_spec s1 head h1.inv ((hr.next h1.cost (by omega : 1 ≤ 19)).mono (by omega))
        as ⟨node, s2, hnode2, h2⟩
      have h12 := h1.trans h2
      have hp := h12.weaken (by omega : 1 + 1 ≤ 19)
      cases node with
      | none => simp [WP.spec_ok, hp]
      | some node =>
        cases node with
        | V0 | VL _ | VR _ | Sym _ | Nil => simp [WP.spec_ok, hp]
        | App op left =>
          step with symbol_spec (nm := nm) s2 op symbols.ne h2.inv
            ((hr.next h12.cost (by omega : 1 + 1 ≤ 19)).mono (by omega)) as ⟨b, s3, h3, hop⟩
          have h13 := h12.trans h3
          have hp := h13.weaken (by omega : 1 + 1 + 1 ≤ 19)
          split
          · rename_i htrue
            step with operand_spec s3 left symbols inputs hsy h3.inv (h13.room (hr.mono (by omega)))
              as ⟨leftGate, s4, h4, hleft⟩
            have h14 := h13.trans h4
            have hp := h14.weaken (by omega : 1 + 1 + 1 + 8 ≤ 19)
            cases leftGate with
            | none => simp [WP.spec_ok, hp]
            | some lgate =>
              obtain ⟨p, l, hl, hlcomp, hlgate⟩ := hleft lgate rfl
              step with operand_spec s4 right symbols inputs hsy h4.inv (h14.room hr)
                as ⟨rightGate, s5, h5, hright⟩
              have h15 : ReadPost s s5 19 := h14.trans h5
              cases rightGate with
              | none => simp [WP.spec_ok, h15]
              | some rgate =>
                obtain ⟨q, r, hq, hqcomp, hrgate⟩ := hright rgate rfl
                step with push_bounded_spec gates capacity lgate hrows (hlgate _) as ⟨lr, g1, hcap, hlrow⟩
                have hb1 := hcap
                cases lr with
                | Err e =>
                  simp [core.result.Result.Insts.CoreOpsTry.branch, residual_same, h15]
                  omega
                | Ok il =>
                  simp only [core.result.Result.Insts.CoreOpsTry.branch]
                  obtain ⟨lrow⟩ := hlrow
                  step with push_bounded_spec g1 capacity rgate lrow.rows (hrgate _) as ⟨rr, g2, hcap, hrrow⟩
                  have hb2 := hcap.trans (max_le hb1 (Nat.le_max_right _ _))
                  cases rr with
                  | Err e =>
                    simp [residual_same, h15]
                    omega
                  | Ok ir =>
                    obtain ⟨rrow⟩ := hrrow
                    step with push_bounded_spec g2 capacity (.Xor il ir) rrow.rows
                      (.xor (rrow.earlier lrow.at_output) rrow.at_output) as ⟨result, gout, hcap, hresult⟩
                    refine ⟨h15, hcap.trans (max_le hb2 (Nat.le_max_right _ _)), fun index hindex => ?_⟩
                    obtain rfl := hindex
                    obtain ⟨row⟩ := hresult
                    have hoff : Repr nm s.nodes.val op.val (.sym neSym) :=
                      h12.nodes ▸ (hsy.ne ▸ hop htrue)
                    have hpat : Repr nm s.nodes.val term.val (.app (.app (.sym neSym) p) q) :=
                      .app hnode.symm (.app (h1.nodes ▸ hnode2.symm) hoff (h13.nodes ▸ hl)) (h14.nodes ▸ hq)
                    exact ⟨_, _, hpat, by simp [compileTest, hlcomp, hqcomp],
                      ⟨(row.from_earlier rrow.added).from_earlier lrow.added⟩⟩
          · simp [WP.spec_ok, hp]

def testsBudget (source : List Pat) : Nat := 1 + 20 * source.length

theorem tests_bounded_spec (s : store.Store) (list : store.TermId) (symbols : finite_source.Symbols)
    (inputs : Usize) (gates : Vec finite_solver.Gate) (capacity : Usize)
    {source : List Pat} {before : List (Circuit inputs.val)} (hsy : SymbolsAt nm symbols)
    (hlist : Repr nm s.nodes.val list.val (encList (nm none) source))
    (hrows : RowsAt inputs.val gates.val before) (hi : Inv s) (hr : Room s (testsBudget source)) :
    finite_source.tests s list symbols inputs gates capacity ⦃ result t out =>
      ReadPost s t (testsBudget source) ∧ out.val.length ≤ max gates.val.length capacity.val ∧ ∀ index, result = .Ok index → ∃ meaning,
        compileTests inputs.val source = some meaning ∧ Nonempty (Emitted before out index meaning) ⦄ := by
  rw [finite_source.tests.eq_def]
  have hb : 1 ≤ testsBudget source := by unfold testsBudget; omega
  step with inspect_spec s list hi (hr.mono hb) as ⟨node, s1, hn, h1⟩
  have hp := h1.weaken hb
  cases node with
  | none => simp [WP.spec_ok, hp]
  | some node =>
    cases node with
    | V0 | VL _ | VR _ | Sym _ => simp [WP.spec_ok, hp]
    | Nil =>
      have hnils : source = [] := encList_of_not_app hlist hn.symm (by intro a b h; cases h)
      step with push_bounded_spec gates capacity (.Const true) hrows (.const true) as ⟨result, out, hlen, he⟩
      refine ⟨hp, hlen, fun index h => ?_⟩
      obtain rfl := h
      exact ⟨_, by simp [hnils, compileTests], he⟩
    | App term rest =>
      obtain ⟨p, residual, hs, helem, hrest⟩ := encList_of_app hlist hn.symm
      have hroom : Room s1 19 := h1.room (hr.mono (by simp [testsBudget, hs]; omega))
      step with disequality_spec s1 term symbols inputs gates capacity hsy hrows h1.inv hroom
        as ⟨head, s2, g1, h2, hcap1, hh⟩
      have h12 : ReadPost s s2 20 := h1.trans h2
      have hb' : 20 + testsBudget residual ≤ testsBudget source := by rw [hs]; simp [testsBudget]; omega
      cases head with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch, residual_same,
          h12.weaken (by omega : 20 ≤ testsBudget source)]
        omega
      | Ok left =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch]
        obtain ⟨parsed, a, hparsed, ha, ⟨row⟩⟩ := hh left rfl
        have heq := helem.unique (h1.nodes ▸ hparsed)
        subst parsed
        step with tests_bounded_spec s2 rest symbols inputs g1 capacity hsy (h12.repr hrest) row.rows h2.inv
          (h12.room (hr.mono hb')) as ⟨tail, s3, g2, h3, hcap2, ht⟩
        have h13 := (h12.trans h3).weaken hb'
        cases tail with
        | Err e =>
          simp [residual_same, h13]
          omega
        | Ok right =>
          obtain ⟨b, hmeaning, ⟨rtail⟩⟩ := ht right rfl
          step with push_bounded_spec g2 capacity (.Conj left right) rtail.rows
            (.conj (rtail.earlier row.at_output) rtail.at_output) as ⟨result, out, hcap3, hresult⟩
          refine ⟨h13, hcap3.trans (max_le (hcap2.trans (max_le hcap1 (Nat.le_max_right _ _))) (Nat.le_max_right _ _)), fun index h => ?_⟩
          obtain rfl := h
          obtain ⟨rout⟩ := hresult
          exact ⟨_, by simp [hs, compileTests, ha, hmeaning],
            ⟨(rout.from_earlier rtail.added).from_earlier row.added⟩⟩
termination_by source.length

theorem tests_spec (s : store.Store) (list : store.TermId) (symbols : finite_source.Symbols)
    (inputs : Usize) (gates : Vec finite_solver.Gate) (capacity : Usize)
    {source : List Pat} {before : List (Circuit inputs.val)} (hsy : SymbolsAt nm symbols)
    (hlist : Repr nm s.nodes.val list.val (encList (nm none) source))
    (hrows : RowsAt inputs.val gates.val before) (hi : Inv s) (hr : Room s (testsBudget source)) :
    finite_source.tests s list symbols inputs gates capacity ⦃ result t out =>
      ReadPost s t (testsBudget source) ∧ ∀ index, result = .Ok index → ∃ meaning,
        compileTests inputs.val source = some meaning ∧ Nonempty (Emitted before out index meaning) ⦄ := by
  refine WP.spec_mono (tests_bounded_spec s list symbols inputs gates capacity hsy hlist hrows hi hr) ?_
  rintro ⟨result, t, out⟩ ⟨post, _, h⟩
  exact ⟨post, h⟩

private def spanBudget (n : Nat) (source : Span) : Nat := 18 * n + 2 + testsBudget source.c

private theorem compile_span_spec (s : store.Store) (span : span.Span) (symbols : finite_source.Symbols)
    (inputs : Usize) (gates : Vec finite_solver.Gate) (capacity : Usize)
    {source : Span} {before : List (Circuit inputs.val)} (hsy : SymbolsAt nm symbols)
    (hspan : SpanAt nm s.nodes.val span source) (hrows : RowsAt inputs.val gates.val before)
    (hi : Inv s) (hr : Room s (spanBudget inputs.val source)) :
    finite_source.compile_span s span symbols inputs gates capacity ⦃ result t out =>
      ReadPost s t (spanBudget inputs.val source) ∧ ∀ index, result = .Ok index → ∃ meaning,
        compileSpan inputs.val source = some meaning ∧ Nonempty (Emitted before out index meaning) ⦄ := by
  unfold finite_source.compile_span
  have hguard : spanReadBudget inputs.val (7#usize).val ≤ spanBudget inputs.val source := by
    unfold spanReadBudget spanBudget
    scalar_tac
  step with span_tests_spec s span symbols inputs 7#usize hsy hspan hi (hr.mono hguard)
    as ⟨tail, s1, h1, htail⟩
  have hp := h1.weaken hguard
  cases tail with
  | none => simp [WP.spec_ok, hp]
  | some tail =>
    dsimp only
    obtain ⟨rest, hl, hr', hc, hat⟩ := htail tail rfl
    have htest : spanReadBudget inputs.val (7#usize).val + testsBudget rest ≤ spanBudget inputs.val source := by
      rw [spanReadBudget, spanBudget, testsBudget, testsBudget, hc, List.length_append]
      scalar_tac
    refine WP.spec_mono (tests_spec s1 tail symbols inputs gates capacity hsy hat
      hrows h1.inv (h1.room (hr.mono htest))) ?_
    rintro ⟨r, out, rows⟩ ⟨h2, ht⟩
    refine ⟨(h1.trans h2).weaken htest, fun index he => ?_⟩
    obtain ⟨meaning, hm, hrows'⟩ := ht index he
    have hlen : (guards inputs.val).length = inputs.val := by simp [guards]
    have hpre : source.c.take inputs.val = guards inputs.val := hc ▸ List.take_left' hlen
    have hsuf : source.c.drop inputs.val = rest := hc ▸ List.drop_left' hlen
    exact ⟨meaning, by simp [compileSpan, hl, hr', hpre, hsuf, hm], hrows'⟩

/-- Bound on arena reads: tuple and guard coordinates, plus the source
constraint lengths of the compiled spans. -/
def compileBudget (n : Nat) : Rel → Nat
  | .zero => 0
  | .span s => spanBudget n s
  | .or a b | .and a b => compileBudget n a + compileBudget n b
  | .seq .. | .conv .. | .call .. => 0

private theorem compile_expr_spec (s : store.Store) (query : eval.Expr) (symbols : finite_source.Symbols)
    (inputs : Usize) (gates : Vec finite_solver.Gate) (capacity : Usize)
    {names : Nat → Name} {source : Rel} {before : List (Circuit inputs.val)}
    (hsy : SymbolsAt nm symbols) (hq : ExprAt nm names s query source)
    (hrows : RowsAt inputs.val gates.val before) (hi : Inv s) (hr : Room s (compileBudget inputs.val source)) :
    finite_source.compile_expr s query symbols inputs gates capacity ⦃ result t out =>
      ReadPost s t (compileBudget inputs.val source) ∧ ∀ index, result = .Ok index → ∃ meaning,
        compileRel inputs.val source = some meaning ∧ Nonempty (Emitted before out index meaning) ⦄ := by
  induction query generalizing s source gates before with
  | Zero =>
    cases hq
    rw [finite_source.compile_expr.eq_def]
    step with push_spec gates capacity (.Const false) hrows (.const false) as ⟨result, out, hresult⟩
    refine ⟨ReadPost.refl s hi _, fun index he => ?_⟩
    obtain rfl := he
    exact ⟨_, rfl, hresult⟩
  | Span span =>
    cases hq with
    | span hspan =>
      rw [finite_source.compile_expr.eq_def]
      exact compile_span_spec s span symbols inputs gates capacity hsy hspan hrows hi hr
  | Seq _ _ _ _ | Conv _ _ | Call _ =>
    cases hq
    rw [finite_source.compile_expr.eq_def, WP.spec_ok]
    exact ⟨ReadPost.refl s hi _, by simp⟩
  | And left right ihL ihR =>
    cases hq with
    | @and _ _ a b hqL hqR =>
      simp only [compileBudget] at hr ⊢
      rw [finite_source.compile_expr.eq_def]
      step with ihL s gates hqL hrows hi (hr.mono (by omega)) as ⟨r, s1, g1, h1, hl⟩
      cases r with
      | Err e =>
        have hp := h1.weaken (Nat.le_add_right (compileBudget inputs.val a) (compileBudget inputs.val b))
        simp [core.result.Result.Insts.CoreOpsTry.branch, residual_same, hp]
      | Ok leftIndex =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch]
        obtain ⟨ca, ha, ⟨lrow⟩⟩ := hl leftIndex rfl
        step with ihR s1 g1 (hqR.extends (Extends.of_eq h1.nodes)) lrow.rows h1.inv (h1.room hr)
          as ⟨r, s2, g2, h2, hright⟩
        have h12 := h1.trans h2
        cases r with
        | Err e => simp [residual_same, h12]
        | Ok rightIndex =>
          obtain ⟨cb, hb, ⟨rrow⟩⟩ := hright rightIndex rfl
          step with push_spec g2 capacity (.Conj leftIndex rightIndex) rrow.rows
            (.conj (rrow.earlier lrow.at_output) rrow.at_output) as ⟨result, out, hresult⟩
          refine ⟨h12, fun index hi => ?_⟩
          obtain rfl := hi
          obtain ⟨new⟩ := hresult
          exact ⟨_, by simp [compileRel, ha, hb], ⟨(new.from_earlier rrow.added).from_earlier lrow.added⟩⟩
  | Or left right ihL ihR =>
    cases hq with
    | @or _ _ a b hqL hqR =>
      simp only [compileBudget] at hr ⊢
      rw [finite_source.compile_expr.eq_def]
      step with ihL s gates hqL hrows hi (hr.mono (by omega)) as ⟨r, s1, g1, h1, hl⟩
      cases r with
      | Err e =>
        have hp := h1.weaken (Nat.le_add_right (compileBudget inputs.val a) (compileBudget inputs.val b))
        simp [core.result.Result.Insts.CoreOpsTry.branch, residual_same, hp]
      | Ok leftIndex =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch]
        obtain ⟨ca, ha, ⟨lrow⟩⟩ := hl leftIndex rfl
        step with ihR s1 g1 (hqR.extends (Extends.of_eq h1.nodes)) lrow.rows h1.inv (h1.room hr)
          as ⟨r, s2, g2, h2, hright⟩
        have h12 := h1.trans h2
        cases r with
        | Err e => simp [residual_same, h12]
        | Ok rightIndex =>
          obtain ⟨cb, hb, ⟨rrow⟩⟩ := hright rightIndex rfl
          step with push_spec g2 capacity (.Neg leftIndex) rrow.rows
            (.neg (rrow.earlier lrow.at_output)) as ⟨r, g3, hnegL⟩
          cases r with
          | Err e => simp [residual_same, h12]
          | Ok negLeft =>
            obtain ⟨nL⟩ := hnegL
            step with push_spec g3 capacity (.Neg rightIndex) nL.rows
              (.neg (nL.earlier rrow.at_output)) as ⟨r, g4, hnegR⟩
            cases r with
            | Err e => simp [residual_same, h12]
            | Ok negRight =>
              obtain ⟨nR⟩ := hnegR
              step with push_spec g4 capacity (.Conj negLeft negRight) nR.rows
                (.conj (nR.earlier nL.at_output) nR.at_output) as ⟨r, g5, hconj⟩
              cases r with
              | Err e => simp [residual_same, h12]
              | Ok conjunction =>
                obtain ⟨c⟩ := hconj
                step with push_spec g5 capacity (.Neg conjunction) c.rows (.neg c.at_output)
                  as ⟨result, out, hresult⟩
                refine ⟨h12, fun index hi => ?_⟩
                obtain rfl := hi
                obtain ⟨new⟩ := hresult
                have row := (((new.from_earlier c.added).from_earlier nR.added).from_earlier nL.added)
                exact ⟨disjoin ca cb, by simp [compileRel, ha, hb],
                  ⟨(row.from_earlier rrow.added).from_earlier lrow.added⟩⟩

/-- A native circuit compiled for the query transfers a witness or a global
refutation through the exact source encoding. -/
theorem solve_source_spec (rust : finite_solver.Circuit) {P : Program} {q : Rel}
    {model : Circuit rust.inputs.val} (hr : RwLogVerified.FiniteSolver.Valid rust)
    (hm : RwLogVerified.FiniteSolver.Interprets rust model)
    (hc : compile P rust.inputs.val q = some model) :
    finite_solver.solve rust ⦃ witness _ =>
      match witness with
      | none => P.pairs q = ∅
      | some bits => bits.val.length = rust.inputs.val ∧ decode rust.inputs.val bits.val ∈ P.pairs q ⦄ := by
  refine WP.spec_mono (RwLogVerified.FiniteSolver.solve_decision_spec rust hr hm) ?_
  rintro ⟨witness, visits⟩ ⟨_, hs⟩
  cases witness with
  | none =>
    have hnone : RwLog.Optimized.FiniteSolver.solve model = none := by
      cases he : RwLog.Optimized.FiniteSolver.solve model with
      | none => rfl
      | some bits =>
        exact (hs ⟨_, (RwLog.Optimized.FiniteSolver.solve_some he).2⟩).elim
    apply (RwLog.Optimized.FiniteSource.solve_none_iff hc).mp
    simp only [RwLog.Optimized.FiniteSolver.solveEncoded, hnone, Option.map_none]
  | some bits => exact ⟨hs.1, (RwLog.Optimized.FiniteSource.compile_correct hc).2 _ |>.mp hs.2⟩

/-- The shipped recognizer and finite solver only return model-backed
witnesses and refute the entire source relation. Shape and resource
failures are separate outcomes available to the caller for fallback. -/
theorem try_decide_spec (s : store.Store) (sorts : Slice sort_decision.Declaration)
    (query : eval.Expr) (symbols : finite_source.Symbols) (inputs capacity : Usize)
    {names : Nat → Name} {P : Program} {source : Rel} (hnm : Function.Injective nm)
    (hsy : SymbolsAt nm symbols) (hS : RwLogVerified.SortDecision.SortsAt nm sorts P.sorts)
    (hq : ExprAt nm names s query source) (hi : Inv s) (hr : Room s (compileBudget inputs.val source)) :
    finite_source.try_decide s sorts query symbols inputs capacity ⦃ result out =>
      Inv out ∧ out.nodes.val = s.nodes.val ∧ out.ticks.val ≤ s.ticks.val + compileBudget inputs.val source ∧
      match result with
      | .Unsupported | .CapacityLimit => True
      | .Refuted => P.pairs source = ∅
      | .Witness bits => bits.val.length = inputs.val ∧ decode inputs.val bits.val ∈ P.pairs source ⦄ := by
  rw [finite_source.try_decide]
  split
  · exact (WP.spec_ok _).mpr ⟨hi, rfl, Nat.le_add_right _ _, trivial⟩
  · step with binary_sort_spec hnm sorts P.sorts hS symbols hsy as ⟨b, hsort⟩
    split
    · rename_i htrue
      have hbits := hsort htrue
      step with compile_expr_spec s query symbols inputs (Vec.new _) capacity hsy hq .nil hi hr
        as ⟨compiled, arena, gates, hpost, hcompile⟩
      cases compiled with
      | Err declined =>
        cases declined <;> exact (WP.spec_ok _).mpr ⟨hpost.inv, hpost.nodes, hpost.cost, trivial⟩
      | Ok output =>
        obtain ⟨model, hmodel, ⟨emitted⟩⟩ := hcompile output rfl
        step with RwLogVerified.FiniteSolver.validate_spec inputs (Vec.deref gates) output
          as ⟨check, hcheck⟩
        cases check with
        | Err err => cases err <;> exact (WP.spec_ok _).mpr ⟨hpost.inv, hpost.nodes, hpost.cost, trivial⟩
        | Ok machine =>
          obtain ⟨rfl, hvalid⟩ := hcheck
          have hmeaning : RwLogVerified.FiniteSolver.Interprets ⟨inputs, Vec.deref gates, output⟩ model :=
            ⟨emitted.meanings, by simpa only [Vec.deref, Slice.from_val] using emitted.rows, emitted.at_output⟩
          have hc : compile P inputs.val source = some model := by
            simp [compile, hbits, hmodel]
          step with solve_source_spec ⟨inputs, Vec.deref gates, output⟩ hvalid hmeaning hc
            as ⟨witness, visits, hwitness⟩
          cases witness with
          | none => exact (WP.spec_ok _).mpr ⟨hpost.inv, hpost.nodes, hpost.cost, hwitness⟩
          | some bits => exact (WP.spec_ok _).mpr ⟨hpost.inv, hpost.nodes, hpost.cost, hwitness⟩
    · exact (WP.spec_ok _).mpr ⟨hi, rfl, Nat.le_add_right _ _, trivial⟩

end RwLogVerified.FiniteSource
