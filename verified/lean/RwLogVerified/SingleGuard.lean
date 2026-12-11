import RwLog.Optimized.SingleGuard
import RwLogVerified.FiniteSource
import RwLogVerified.SortExcept
import RwlogCore.Funs

/-! Checked recognition and exact reports for literal single-variable guards. -/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core RwLog

namespace RwLogVerified.SingleGuard

open FiniteSource (ReadPost inspect_spec)
open SortDecision (symbol)
open Optimized.SingleGuard (sortGuard literalDisequality canonicalSpan)

variable {nm : Option Nat → Sym} {names : Nat → Name}

private theorem is_root_spec (arena : store.Store) (term : store.TermId)
    (hi : Inv arena) (hr : Room arena 1) :
    single_guard.is_root arena term ⦃ b out =>
      ReadPost arena out 1 ∧ (b = true → Repr nm arena.nodes.val term.val (.var 0)) ⦄ := by
  unfold single_guard.is_root
  step with inspect_spec arena term hi hr as ⟨node, out, hnode, hp⟩
  cases node with
  | none => simp [WP.spec_ok, hp]
  | some value =>
    cases value with
    | V0 =>
      rw [WP.spec_ok]
      exact ⟨hp, fun _ => .var (.zero hnode.symm)⟩
    | VL _ | VR _ | Sym _ | App _ _ | Nil => simp [WP.spec_ok, hp]

private theorem atom_spec (arena : store.Store) (term : store.TermId)
    (hi : Inv arena) (hr : Room arena 1) :
    single_guard.atom arena term ⦃ out after =>
      ReadPost arena after 1 ∧
      ∀ f, out = some f → Repr nm arena.nodes.val term.val (.sym (symbol nm f)) ⦄ := by
  unfold single_guard.atom
  step with inspect_spec arena term hi hr as ⟨node, out, hnode, hp⟩
  cases node with
  | none => simp [WP.spec_ok, hp]
  | some value =>
    cases value with
    | Sym f =>
      rw [WP.spec_ok]
      refine ⟨hp, ?_⟩
      rintro word he
      cases he
      exact .sym hnode.symm
    | V0 | VL _ | VR _ | App _ _ | Nil => simp [WP.spec_ok, hp]

private theorem application_spec (arena : store.Store) (term : store.TermId)
    (hi : Inv arena) (hr : Room arena 1) :
    single_guard.application arena term ⦃ out after =>
      ReadPost arena after 1 ∧
      ∀ a b, out = some (a, b) → arena.nodes.val[term.val]? = some (.App a b) ⦄ := by
  unfold single_guard.application
  step with inspect_spec arena term hi hr as ⟨node, out, hnode, hp⟩
  cases node with
  | none => simp [WP.spec_ok, hp]
  | some value =>
    cases value with
    | App _ _ =>
      rw [WP.spec_ok]
      refine ⟨hp, ?_⟩
      rintro a b he
      cases he
      exact hnode.symm
    | V0 | VL _ | VR _ | Sym _ | Nil => simp [WP.spec_ok, hp]

private theorem read_sort_spec (arena : store.Store) (term : store.TermId)
    (hi : Inv arena) (hr : Room arena 3) :
    single_guard.read_sort arena term ⦃ out after =>
      ReadPost arena after 3 ∧
      ∀ f, out = some f → Repr nm arena.nodes.val term.val (sortGuard (symbol nm f)) ⦄ := by
  unfold single_guard.read_sort
  step with application_spec arena term hi (hr.mono (by decide)) as ⟨app, s1, h1, hApp⟩
  cases app with
  | none =>
    simp [WP.spec_ok, h1.weaken (by decide : 1 ≤ 3)]
  | some args =>
    obtain ⟨head, arg⟩ := args
    dsimp only
    step with is_root_spec (nm := nm) s1 arg h1.inv (h1.room (hr.mono (by decide)))
      as ⟨root, s2, h2, hRoot⟩
    have h12 := h1.trans h2
    split
    · rename_i hy
      step with atom_spec (nm := nm) s2 head h2.inv (h12.room hr)
        as ⟨out, s3, h3, hAtom⟩
      refine ⟨h12.trans h3, ?_⟩
      intro f he
      exact .app (hApp _ _ rfl) (h12.nodes ▸ hAtom _ he) (h1.nodes ▸ hRoot hy)
    · simp [WP.spec_ok, h12.weaken (by decide : 1 + 1 ≤ 3)]

private theorem read_disequality_spec (arena : store.Store) (term : store.TermId) (ne : U32)
    (hne : symbol nm ne = neSym) (hi : Inv arena) (hr : Room arena 5) :
    single_guard.read_disequality arena term ne ⦃ out after =>
      ReadPost arena after 5 ∧
      ∀ f, out = some f → Repr nm arena.nodes.val term.val (literalDisequality (symbol nm f)) ⦄ := by
  unfold single_guard.read_disequality
  step with application_spec arena term hi (hr.mono (by decide)) as ⟨app, s1, h1, hApp⟩
  cases app with
  | none => simp [WP.spec_ok, h1.weaken (by decide : 1 ≤ 5)]
  | some args =>
    obtain ⟨head, lit⟩ := args
    dsimp only
    step with application_spec s1 head h1.inv (h1.room (hr.mono (by decide)))
      as ⟨app, s2, h2, hHead⟩
    have h12 := h1.trans h2
    cases app with
    | none => simp [WP.spec_ok, h12.weaken (by decide : 1 + 1 ≤ 5)]
    | some args =>
      obtain ⟨op, arg⟩ := args
      dsimp only
      step with FiniteSource.symbol_spec (nm := nm) s2 op ne h2.inv (h12.room (hr.mono (by decide)))
        as ⟨isNe, s3, h3, hOp⟩
      have h123 := h12.trans h3
      split
      · rename_i hy
        step with is_root_spec (nm := nm) s3 arg h3.inv (h123.room (hr.mono (by decide)))
          as ⟨root, s4, h4, hRoot⟩
        have h1234 := h123.trans h4
        split
        · rename_i hroot
          step with atom_spec (nm := nm) s4 lit h4.inv (h1234.room hr)
            as ⟨out, s5, h5, hAtom⟩
          refine ⟨h1234.trans h5, ?_⟩
          intro f hf
          have hop : Repr nm arena.nodes.val op.val (.sym neSym) := by
            simpa only [← hne, symbol] using (h12.nodes ▸ hOp hy)
          exact .app (hApp _ _ rfl)
            (.app (h1.nodes ▸ hHead _ _ rfl) hop (h123.nodes ▸ hRoot hroot))
            (h1234.nodes ▸ hAtom _ hf)
        · simp [WP.spec_ok, h1234.weaken (by decide : 1 + 1 + 1 + 1 ≤ 5)]
      · simp [WP.spec_ok, h123.weaken (by decide : 1 + 1 + 1 ≤ 5)]

private theorem read_header_spec (arena : store.Store) (span : span.Span) (source : Span)
    (hs : SpanAt nm arena.nodes.val span source) (hi : Inv arena) (hr : Room arena 6) :
    single_guard.read_header arena span ⦃ out after =>
      ReadPost arena after 6 ∧ ∀ f rest, out = some (f, rest) →
        ∃ suffix, source.l = .var 0 ∧ source.r = .var 0 ∧
          source.c = sortGuard (symbol nm f) :: suffix ∧
          Repr nm arena.nodes.val rest.val (encList (nm none) suffix) ⦄ := by
  unfold single_guard.read_header
  step with is_root_spec (nm := nm) arena span.l hi (hr.mono (by decide)) as ⟨left, s1, h1, hl⟩
  split
  · rename_i hleft
    have hL := hs.l.unique (hl hleft)
    step with is_root_spec (nm := nm) s1 span.r h1.inv (h1.room (hr.mono (by decide)))
      as ⟨right, s2, h2, hr'⟩
    have h12 := h1.trans h2
    split
    · rename_i hright
      have hR := hs.r.unique (h1.nodes ▸ hr' hright)
      step with application_spec s2 span.c h2.inv (h12.room (hr.mono (by decide)))
        as ⟨app, s3, h3, ha⟩
      have h123 := h12.trans h3
      cases app with
      | none => simp [WP.spec_ok, h123.weaken (by decide : 1 + 1 + 1 ≤ 6)]
      | some args =>
        obtain ⟨guard, rest⟩ := args
        obtain ⟨term, suffix, hlist, hterm, hrest⟩ :=
          encList_of_app hs.c (h12.nodes ▸ ha guard rest rfl)
        dsimp only
        step with read_sort_spec (nm := nm) s3 guard h3.inv (h123.room hr)
          as ⟨out, s4, h4, he⟩
        cases out with
        | none => simp [WP.spec_ok, h123.trans h4]
        | some word =>
          rw [WP.spec_ok]
          refine ⟨h123.trans h4, ?_⟩
          intro f tail hh
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hh)
          have hguard := hterm.unique (h123.nodes ▸ he word rfl)
          exact ⟨suffix, hL, hR, by rw [hlist, hguard], hrest⟩
    · simp [WP.spec_ok, h12.weaken (by decide : 1 + 1 ≤ 6)]
  · simp [WP.spec_ok, h1.weaken (by decide : 1 ≤ 6)]

private def MaskAt (nm : Option Nat → Sym) (terms : List Pat) (limit : Nat) :
    core.result.Result (Vec U32) sort_shapes.Failure → Prop
  | .Ok mask => terms = (mask.val.map (symbol nm)).map literalDisequality ∧ mask.val.length ≤ limit
  | .Err _ => True

private structure MaskLoop (nm : Option Nat → Sym) (start : store.Store) (terms : List Pat)
    (limit : Nat) (state : store.TermId × store.Store × Usize × Vec U32) : Prop where
  limitAt : state.2.2.1.val ≤ limit
  length : state.2.2.2.val.length = limit - state.2.2.1.val
  reads : ReadPost start state.2.1 (6 * (limit - state.2.2.1.val))
  encoding : ∃ suffix, terms = (state.2.2.2.val.map (symbol nm)).map literalDisequality ++ suffix ∧
    Repr nm start.nodes.val state.1.val (encList (nm none) suffix)

private theorem read_mask_spec (arena : store.Store) (guards : store.TermId) (ne : U32)
    (limit : Usize) (terms : List Pat) (hg : Repr nm arena.nodes.val guards.val (encList (nm none) terms))
    (hne : symbol nm ne = neSym) (hi : Inv arena) (hr : Room arena (6 * limit.val + 1)) :
    single_guard.read_mask arena guards ne limit ⦃ out after =>
      ReadPost arena after (6 * limit.val + 1) ∧ MaskAt nm terms limit.val out ⦄ := by
  unfold single_guard.read_mask single_guard.read_mask_loop
  refine loop.spec_decr_nat (fun st : store.TermId × store.Store × Usize × Vec U32 => st.2.2.1.val)
    (MaskLoop nm arena terms limit.val) _ _ _ ?_ ?_
  · rintro ⟨cursor, current, remaining, mask⟩ ⟨hleft, hlen, hp, suffix, hterms, hcursor⟩
    unfold single_guard.read_mask_loop.body
    dsimp only at hleft hlen hp hterms hcursor ⊢
    have hroom : Room current (6 * remaining.val + 1) := hp.room (by
      rwa [show 6 * (limit.val - remaining.val) + (6 * remaining.val + 1) = 6 * limit.val + 1 by omega])
    step with inspect_spec current cursor hp.inv (hroom.mono (by omega))
      as ⟨node, s1, hn, h1⟩
    have hread := hp.trans h1
    have hsingle : ReadPost arena s1 (6 * limit.val + 1) := hread.weaken (by omega)
    cases node with
    | none => simp [WP.spec_ok, hsingle, MaskAt]
    | some n =>
      cases n with
      | V0 | VL _ | VR _ | Sym _ => simp [WP.spec_ok, hsingle, MaskAt]
      | Nil =>
        rw [WP.spec_ok]
        have hnil := encList_of_not_app hcursor (hp.nodes ▸ hn.symm) (by simp)
        refine ⟨hsingle, ?_, ?_⟩
        · simpa [hnil] using hterms
        · omega
      | App head rest =>
        dsimp only
        split
        · simp [WP.spec_ok, hsingle, MaskAt]
        · rename_i hnonzero
          have hpositive : 0 < remaining.val := by scalar_tac
          obtain ⟨constraint, tail, hshape, hConstraint, hTail⟩ :=
            encList_of_app hcursor (hp.nodes ▸ hn.symm)
          step with read_disequality_spec (nm := nm) s1 head ne hne h1.inv (h1.room (hroom.mono (by omega)))
            as ⟨decoded, s2, h2, hd⟩
          have hp' : ReadPost s1 s2 5 := h2
          have hticks : ReadPost arena s2 (6 * (limit.val - remaining.val) + 1 + 5) :=
            hread.trans hp'
          cases decoded with
          | none =>
            simp [WP.spec_ok, hticks.weaken (by omega : 6 * (limit.val - remaining.val) + 1 + 5 ≤ 6 * limit.val + 1),
              MaskAt]
          | some word =>
            have hrepr := hd word rfl
            have heq : constraint = literalDisequality (symbol nm word) :=
              hConstraint.unique (hread.nodes ▸ hrepr)
            have hfits : mask.val.length < Usize.max := by scalar_tac
            step with Vec.push_spec mask word hfits as ⟨more, hmore⟩
            step with Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac)
              as ⟨next, hnext, _⟩
            have he : next.val = remaining.val - 1 := by scalar_tac
            have hlast : next.val ≤ limit.val := by omega
            have hcost : 6 * (limit.val - next.val) = 6 * (limit.val - remaining.val) + 1 + 5 := by omega
            have hlength : more.val.length = limit.val - next.val := by
              rw [hmore, List.length_append, List.length_singleton]
              omega
            have hreads : ReadPost arena s2 (6 * (limit.val - next.val)) := by
              rw [hcost]
              exact hticks
            have hdecr : next.val < remaining.val := by omega
            refine ⟨⟨hlast, hlength, hreads, tail, ?_, hTail⟩, hdecr⟩
            rw [hmore, List.map_append, List.map_append, List.map_singleton, List.map_singleton,
              List.append_assoc, List.singleton_append, ← heq, ← hshape]
            exact hterms
  · refine ⟨Nat.le_refl _, by simp [Vec.new], ReadPost.refl arena hi _, terms, ?_, hg⟩
    simp [Vec.new]

def decodeReport (nm : Option Nat → Sym) : single_guard.Report → Optimized.SingleGuard.Report
  | .Empty => .empty
  | .Singleton atom => .singleton (symbol nm atom)

def DecisionAt (nm : Option Nat → Sym) (P : Program) (query : Rel) : single_guard.Decision → Prop
  | .Report report => P.pairs query = (decodeReport nm report).den
  | .Unsupported | .CapacityLimit => True

/-- Six inspection ticks for the header, six for each allowed literal
    disequality, and one to read the end of the list or detect a cap. -/
def readBudget (limit : Nat) : Nat := 6 + (6 * limit + 1)

/-- A successful report is exact for the original source expression. Every
    outcome preserves the source arena's nodes so the original expression
    remains available to the general evaluator. -/
theorem try_decide_spec (hn : Function.Injective nm) (arena : store.Store)
    (sorts : Slice sort_decision.Declaration) (P : Program) (hs : SortDecision.SortsAt nm sorts P.sorts)
    (query : eval.Expr) (source : Rel) (hq : ExprAt nm names arena query source)
    (ne : U32) (hne : symbol nm ne = neSym) (keyLimit disequalityLimit : Usize)
    (hi : Inv arena) (hr : Room arena (readBudget disequalityLimit.val)) :
    single_guard.try_decide arena sorts query ne keyLimit disequalityLimit ⦃ out after =>
      ReadPost arena after (readBudget disequalityLimit.val) ∧ DecisionAt nm P source out ⦄ := by
  cases hq with
  | zero | or _ _ | seq _ _ | and _ _ | conv _ | call _ =>
    rw [single_guard.try_decide, WP.spec_ok]
    exact ⟨ReadPost.refl arena hi _, trivial⟩
  | @span span src hsrc =>
    unfold single_guard.try_decide
    dsimp only
    step with read_header_spec arena span src hsrc hi (hr.mono (by simp [readBudget]))
      as ⟨header, s1, h1, hh⟩
    cases header with
    | none =>
      rw [WP.spec_ok]
      exact ⟨h1.weaken (by simp [readBudget]), trivial⟩
    | some limits =>
      obtain ⟨sort, tail⟩ := limits
      dsimp only
      obtain ⟨suffix, hl, hr', hcs, htail⟩ := hh sort tail rfl
      step with read_mask_spec s1 tail ne disequalityLimit suffix (h1.repr htail) hne h1.inv (h1.room hr)
        as ⟨bound, after, h2, hm⟩
      have hpost : ReadPost arena after (readBudget disequalityLimit.val) := h1.trans h2
      cases bound with
      | Err fail =>
        cases fail <;> rw [WP.spec_ok] <;> exact ⟨hpost, trivial⟩
      | Ok mask =>
        have hbarred : src = canonicalSpan (symbol nm sort) (mask.val.map (symbol nm)) := by
          have hguards := hm.1
          cases src with
          | mk left right conditions =>
            dsimp only at hl hr' hcs
            simp only [canonicalSpan, hl, hr', hcs, hguards]
        step with SortShapes.classify_name_spec hn sorts P.sorts hs sort keyLimit as ⟨shape, hshape⟩
        cases shape with
        | Err fail =>
          cases fail <;> rw [WP.spec_ok] <;> exact ⟨hpost, trivial⟩
        | Ok found =>
          step with SortExcept.includes_masked_spec hn found .Empty mask.deref as ⟨empty, he⟩
          simp only [Vec.deref, Slice.from_val, SortShapes.decodeShape] at he
          split
          · rename_i hEmpty
            rw [WP.spec_ok]
            refine ⟨hpost, ?_⟩
            rw [hbarred]
            exact Optimized.SingleGuard.empty_exact P (symbol nm sort) (mask.val.map (symbol nm))
              (SortShapes.decodeShape nm found) hshape.1 (he.symm.trans hEmpty)
          · rename_i hNonempty
            cases found with
            | Empty | Outside _ => rw [WP.spec_ok]; exact ⟨hpost, trivial⟩
            | Singleton atom =>
              rw [WP.spec_ok]
              refine ⟨hpost, ?_⟩
              rw [hbarred]
              exact Optimized.SingleGuard.singleton_exact P (symbol nm sort) (symbol nm atom)
                (mask.val.map (symbol nm)) hshape.1 (he.symm.trans (Bool.eq_false_iff.mpr hNonempty))

end RwLogVerified.SingleGuard
