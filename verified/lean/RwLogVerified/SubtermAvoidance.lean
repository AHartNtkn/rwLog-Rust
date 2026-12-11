import RwLog.Optimized.SubtermAvoidance
import RwLogVerified.FinitePlanHelpers
import RwLogVerified.RootBoundary

/-!
# Native forbidden-subterm checks

Canonical Store handles decide whether a ground root belongs to the
forbidden catalogue. A bottom-up walk combines this test with both child
results. The extracted checks preserve the arena and spend a shared
allowance on inspections and comparisons.
-/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_core RwLog

namespace RwLogVerified.SubtermAvoidance

open RwLog.Optimized.SubtermAvoidance (Avoids Machine compile subterms)
open FinitePlan (GroundAt)
open WordPlan (Reads)
open RootBoundary (UnchangedWithin inspect_spec)

variable {nm : Option Nat → Sym}

abbrev Failure := subterm_avoidance.Failure
abbrev Answer := core.result.Result Bool Failure

def IsGround (nm : Option Nat → Sym) (arena : store.Store) (term : store.TermId) : Prop :=
  ∃ g, GroundAt nm arena.nodes.val term.val g

def AllGround (nm : Option Nat → Sym) (arena : store.Store) (roots : List store.TermId) : Prop :=
  ∀ root ∈ roots, IsGround nm arena root

/-- The finite source set contains exactly the ground values represented by
the supplied handles. Duplicates in the native list have set semantics. -/
def SetAt (nm : Option Nat → Sym) (arena : store.Store)
    (roots : List store.TermId) (forbidden : Finset GTerm) : Prop :=
  ∀ g, g ∈ forbidden ↔ ∃ root ∈ roots, GroundAt nm arena.nodes.val root.val g

theorem AllGround.exists_setAt {arena : store.Store} {roots : List store.TermId}
    (valid : AllGround nm arena roots) : ∃ forbidden, SetAt nm arena roots forbidden := by
  induction roots with
  | nil => exact ⟨∅, fun _ => by simp⟩
  | cons root tail ih =>
    obtain ⟨g, hg⟩ := valid root (by simp)
    obtain ⟨forbidden, hforbidden⟩ := ih (fun id h => valid id (List.mem_cons_of_mem _ h))
    refine ⟨insert g forbidden, fun term => ?_⟩
    rw [Finset.mem_insert]
    constructor
    · rintro (rfl | hm)
      · exact ⟨root, by simp, hg⟩
      · obtain ⟨id, hi, ht⟩ := (hforbidden _).mp hm
        exact ⟨id, List.mem_cons_of_mem _ hi, ht⟩
    · rintro ⟨id, hid, ht⟩
      rcases List.mem_cons.mp hid with rfl | hm
      · exact Or.inl (ht.unique hg)
      · exact Or.inr ((hforbidden _).mpr ⟨id, hm, ht⟩)

private theorem ground_eq (hnm : Function.Injective nm) {arena : store.Store}
    (hi : Inv arena) {left right : store.TermId} {l r : GTerm}
    (hl : GroundAt nm arena.nodes.val left.val l) (hr : GroundAt nm arena.nodes.val right.val r) :
    left.val = right.val ↔ l = r := by
  constructor
  · intro he
    exact hl.unique (he.symm ▸ hr)
  · rintro rfl
    exact Repr.inj hnm hi.nodesOK hl.repr hr.repr

private theorem ground_app_left {arena : store.Store} {term left right : store.TermId}
    (hnode : arena.nodes.val[term.val]? = some (.App left right))
    (h : IsGround nm arena term) : IsGround nm arena left := by
  obtain ⟨g, hg⟩ := h
  cases hg with
  | sym hn => rw [hnode] at hn; cases hn
  | app hn hl _ => rw [hnode] at hn; cases hn; exact ⟨_, hl⟩

private theorem ground_app_right {arena : store.Store} {term left right : store.TermId}
    (hnode : arena.nodes.val[term.val]? = some (.App left right))
    (h : IsGround nm arena term) : IsGround nm arena right := by
  obtain ⟨g, hg⟩ := h
  cases hg with
  | sym hn => rw [hnode] at hn; cases hn
  | app hn _ hr => rw [hnode] at hn; cases hn; exact ⟨_, hr⟩

private theorem avoids_app (forbidden : Finset GTerm) (left right : GTerm) :
    Avoids forbidden (.app left right) ↔
      (.app left right : GTerm) ∉ forbidden ∧ Avoids forbidden left ∧ Avoids forbidden right := by
  simp only [Avoids, subterms, Finset.mem_insert, Finset.mem_union]
  constructor
  · intro h
    exact ⟨h _ (Or.inl rfl), fun t ht => h t (Or.inr (Or.inl ht)),
      fun t ht => h t (Or.inr (Or.inr ht))⟩
  · rintro ⟨hroot, hl, hr⟩ t (rfl | ht | ht)
    · exact hroot
    · exact hl t ht
    · exact hr t ht

private theorem unchanged_step {before after : store.Store} {work remaining : Usize}
    (hwork : remaining.val + 1 = work.val) (hread : Reads before after 1) :
    UnchangedWithin before after work remaining := by
  exact ⟨by omega, hread.mono (by omega)⟩

def RootAbsent (roots : List store.TermId) (term : store.TermId) : Prop :=
  ∀ id ∈ roots, term.val ≠ id.val

def RootAt (roots : List store.TermId) (term : store.TermId) : Answer → Prop
  | .Ok clear => clear = true ↔ RootAbsent roots term
  | .Err .WorkLimit => True
  | .Err .DepthLimit | .Err .Malformed => False

private theorem root_clear_loop_spec (arena current : store.Store) (roots : Slice store.TermId)
    (term : store.TermId) (work remaining index : Usize) (hr : Room arena work.val)
    (hlook : UnchangedWithin arena current work remaining)
    (hindex : index.val ≤ roots.val.length)
    (hprefix : RootAbsent (roots.val.take index.val) term) :
    subterm_avoidance.root_clear_loop current roots term remaining index ⦃ result =>
      UnchangedWithin arena result.2.2 work result.2.1 ∧ RootAt roots.val term result.1 ⦄ := by
  unfold subterm_avoidance.root_clear_loop
  apply loop.spec_decr_nat (fun state : store.Store × Usize × Usize => roots.val.length - state.2.2.val)
    (fun state => state.2.2.val ≤ roots.val.length ∧
      UnchangedWithin arena state.1 work state.2.1 ∧
      RootAbsent (roots.val.take state.2.2.val) term)
  · rintro ⟨current, remaining, index⟩ ⟨hindex, hlook, hprefix⟩
    dsimp only at hindex hlook hprefix ⊢
    unfold subterm_avoidance.root_clear_loop.body
    dsimp only
    split
    · have hidx : index.val < roots.val.length := by scalar_tac
      split
      · exact (WP.spec_ok _).mpr ⟨hlook, trivial⟩
      · have hroom1 : Room current 1 := (hlook.room hr).mono (by scalar_tac)
        step with Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac)
          as ⟨left, hleft⟩
        step with Slice.index_usize_spec roots index hidx as ⟨id, hid⟩
        step with same_spec current term id hlook.2.inv hroom1 as ⟨same, after, heq, hk⟩
        have hcharged : UnchangedWithin current after remaining left :=
          unchanged_step (by scalar_tac) ⟨hk.inv, hk.nodes, hk.tbl, hk.ticks.le⟩
        have hlook' := hlook.trans hcharged
        split
        · rename_i hsame
          refine (WP.spec_ok _).mpr ⟨hlook', ?_⟩
          change (false = true ↔ RootAbsent roots.val term)
          rw [heq, decide_eq_true_eq] at hsame
          exact ⟨by simp, fun h => False.elim (h id (hid.symm ▸ List.getElem_mem hidx) hsame)⟩
        · rename_i hne
          have hdiff : term.val ≠ id.val := fun h => hne (by simp [heq, h])
          step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
          have hn : next.val = index.val + 1 := by scalar_tac
          refine ⟨by omega, hlook', ?_, by omega⟩
          rw [hn, List.take_succ_eq_append_getElem hidx, ← hid]
          intro checked hm
          rcases List.mem_append.mp hm with hm | hm
          · exact hprefix checked hm
          · obtain rfl := List.mem_singleton.mp hm
            exact hdiff
    · have he : index.val = roots.val.length := by scalar_tac
      rw [he, List.take_length] at hprefix
      exact (WP.spec_ok _).mpr ⟨hlook, by change (true = true ↔ _); simp [hprefix]⟩
  · exact ⟨hindex, hlook, hprefix⟩

theorem root_clear_spec (arena : store.Store) (roots : Slice store.TermId)
    (term : store.TermId) (work : Usize) (hi : Inv arena) (hr : Room arena work.val) :
    subterm_avoidance.root_clear arena roots term work ⦃ result after =>
      UnchangedWithin arena after work result.2 ∧ RootAt roots.val term result.1 ⦄ := by
  unfold subterm_avoidance.root_clear
  step with root_clear_loop_spec arena arena roots term work work 0#usize hr
    (.refl _ hi _) (by simp) (by simp [RootAbsent]) as ⟨answer, remaining, after, hread, hanswer⟩
  exact ⟨hread, hanswer⟩

theorem root_absent_iff (hnm : Function.Injective nm) {arena : store.Store}
    {roots : List store.TermId} {term : store.TermId} {g : GTerm} {forbidden : Finset GTerm}
    (hi : Inv arena) (hground : GroundAt nm arena.nodes.val term.val g)
    (hset : SetAt nm arena roots forbidden) :
    RootAbsent roots term ↔ g ∉ forbidden := by
  constructor
  · intro ha hm
    obtain ⟨id, hid, h⟩ := (hset _).mp hm
    exact ha id hid ((ground_eq hnm hi hground h).mpr rfl)
  · intro ha id hid he
    exact ha ((hset _).mpr ⟨id, hid, he ▸ hground⟩)

def Evaluates (nm : Option Nat → Sym) (arena : store.Store) (forbidden : Finset GTerm)
    (term : store.TermId) : Answer → Prop
  | .Ok clear => ∃ g, GroundAt nm arena.nodes.val term.val g ∧ (clear = true ↔ Avoids forbidden g)
  | .Err .Malformed => ¬ IsGround nm arena term
  | .Err .WorkLimit | .Err .DepthLimit => True

private theorem evaluate_root_clear_spec (hnm : Function.Injective nm) (arena : store.Store)
    (roots : Slice store.TermId) (term : store.TermId) (work : Usize)
    (g : GTerm) (forbidden : Finset GTerm) (hi : Inv arena) (hr : Room arena work.val)
    (hground : GroundAt nm arena.nodes.val term.val g) (hset : SetAt nm arena roots.val forbidden)
    (hiff : g ∉ forbidden ↔ Avoids forbidden g) :
    subterm_avoidance.root_clear arena roots term work ⦃ result after =>
      UnchangedWithin arena after work result.2 ∧ Evaluates nm arena forbidden term result.1 ⦄ := by
  refine WP.spec_mono (root_clear_spec arena roots term work hi hr) ?_
  rintro ⟨⟨result, _⟩, _⟩ ⟨hread, he⟩
  refine ⟨hread, ?_⟩
  cases result with
  | Ok clear =>
    exact ⟨g, hground, he.trans ((root_absent_iff hnm hi hground hset).trans hiff)⟩
  | Err failure =>
    cases failure <;> simp_all [RootAt, Evaluates]

private theorem rooted_after_spec (hnm : Function.Injective nm) {arena current : store.Store}
    (roots : Slice store.TermId) (term : store.TermId) {work remaining : Usize}
    (g : GTerm) (forbidden : Finset GTerm) (hr : Room arena work.val)
    (hread : UnchangedWithin arena current work remaining)
    (hground : GroundAt nm arena.nodes.val term.val g) (hset : SetAt nm arena roots.val forbidden)
    (hiff : g ∉ forbidden ↔ Avoids forbidden g) :
    subterm_avoidance.root_clear current roots term remaining ⦃ result after =>
      UnchangedWithin arena after work result.2 ∧ Evaluates nm arena forbidden term result.1 ⦄ := by
  have hg : GroundAt nm current.nodes.val term.val g := by
    rw [hread.2.nodes]
    exact hground
  have hs : SetAt nm current roots.val forbidden := by
    simpa only [SetAt, hread.2.nodes] using hset
  refine WP.spec_mono (evaluate_root_clear_spec hnm current roots term remaining g forbidden
    hread.2.inv (hread.room hr) hg hs hiff) ?_
  rintro ⟨⟨result, _⟩, _⟩ ⟨hscan, he⟩
  refine ⟨hread.trans hscan, ?_⟩
  cases result with
  | Ok clear => simpa only [Evaluates, hread.2.nodes] using he
  | Err failure =>
    cases failure with
    | WorkLimit | DepthLimit => trivial
    | Malformed => simpa only [Evaluates, IsGround, hread.2.nodes] using he

private theorem evaluate_spec_aux (hnm : Function.Injective nm) (n : Nat) :
    ∀ (arena : store.Store) (roots : Slice store.TermId) (term : store.TermId)
      (depth work : Usize) (forbidden : Finset GTerm),
      depth.val = n → Inv arena → Room arena work.val → SetAt nm arena roots.val forbidden →
      subterm_avoidance.evaluate arena roots term depth work ⦃ result after =>
        UnchangedWithin arena after work result.2 ∧ Evaluates nm arena forbidden term result.1 ⦄ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro arena roots term depth work forbidden hdepth hi hr hset
    rw [subterm_avoidance.evaluate]
    split
    · exact (WP.spec_ok _).mpr ⟨.refl _ hi _, trivial⟩
    · split
      · exact (WP.spec_ok _).mpr ⟨.refl _ hi _, trivial⟩
      · have hroom : Room arena 1 := hr.mono (by scalar_tac)
        step with Usize.sub_spec (x := work) (y := 1#usize) (by scalar_tac) as ⟨remaining, hremaining⟩
        step with inspect_spec arena term hi hroom as ⟨node, current, hnode, hread⟩
        have hcharged : UnchangedWithin arena current work remaining := unchanged_step (by scalar_tac) hread
        have malformed (hn : ∀ g, ¬ GroundAt nm arena.nodes.val term.val g) :
            UnchangedWithin arena current work remaining ∧
              Evaluates nm arena forbidden term (.Err .Malformed) :=
          ⟨hcharged, fun ⟨g, hg⟩ => hn g hg⟩
        cases node with
        | none =>
          refine (WP.spec_ok _).mpr (malformed ?_)
          intro g hg
          cases hg <;> simp_all
        | some node =>
          cases node with
          | V0 | VL | VR | Nil =>
            refine (WP.spec_ok _).mpr (malformed ?_)
            intro g hg
            cases hg <;> simp_all
          | Sym symbol =>
            exact rooted_after_spec hnm roots term (.sym (nm (some symbol.val))) forbidden hr hcharged
              (.sym hnode.symm) hset (by simp [Avoids, subterms])
          | App left right =>
            have hnode := hnode.symm
            step with Usize.sub_spec (x := depth) (y := 1#usize) (by scalar_tac) as ⟨less, hless⟩
            have hlt : less.val < n := by scalar_tac
            have hset1 : SetAt nm current roots.val forbidden := by
              simpa only [SetAt, hread.nodes] using hset
            step with ih less.val hlt current roots left less remaining forbidden rfl hread.inv
              (hcharged.room hr) hset1 as ⟨leftAnswer, leftRemaining, afterLeft, hleftRead, hleft⟩
            have hreadLeft := hcharged.trans hleftRead
            cases leftAnswer with
            | Err failure =>
              cases failure with
              | WorkLimit | DepthLimit => exact (WP.spec_ok _).mpr ⟨hreadLeft, trivial⟩
              | Malformed =>
                refine (WP.spec_ok _).mpr ⟨hreadLeft, ?_⟩
                have hbad : ¬ IsGround nm arena left := by
                  simpa only [Evaluates, IsGround, hread.nodes] using hleft
                exact fun whole => hbad (ground_app_left hnode whole)
            | Ok leftClear =>
              have hleft' : Evaluates nm arena forbidden left (.Ok leftClear) := by
                simpa only [Evaluates, hread.nodes] using hleft
              obtain ⟨l, hgl, hleftExact⟩ := hleft'
              have hset2 : SetAt nm afterLeft roots.val forbidden := by
                simpa only [SetAt, hreadLeft.2.nodes] using hset
              step with ih less.val hlt afterLeft roots right less leftRemaining forbidden
                rfl hreadLeft.2.inv (hreadLeft.room hr) hset2
                as ⟨rightAnswer, rightRemaining, afterRight, hrightRead, hright⟩
              have hreadRight := hreadLeft.trans hrightRead
              cases rightAnswer with
              | Err failure =>
                cases failure with
                | WorkLimit | DepthLimit => exact (WP.spec_ok _).mpr ⟨hreadRight, trivial⟩
                | Malformed =>
                  refine (WP.spec_ok _).mpr ⟨hreadRight, ?_⟩
                  have hbad : ¬ IsGround nm arena right := by
                    simpa only [Evaluates, IsGround, hreadLeft.2.nodes] using hright
                  exact fun whole => hbad (ground_app_right hnode whole)
              | Ok rightClear =>
                have hright' : Evaluates nm arena forbidden right (.Ok rightClear) := by
                  simpa only [Evaluates, hreadLeft.2.nodes] using hright
                obtain ⟨r, hgr, hrightExact⟩ := hright'
                have happ : GroundAt nm arena.nodes.val term.val (.app l r) := .app hnode hgl hgr
                have hfailed (clear : Bool) (hclear : clear ≠ true)
                    (hb : leftClear ≠ true ∨ rightClear ≠ true) :
                    UnchangedWithin arena afterRight work rightRemaining ∧
                      Evaluates nm arena forbidden term (.Ok clear) := by
                  refine ⟨hreadRight, .app l r, happ, ⟨fun h => (hclear h).elim, fun ha => ?_⟩⟩
                  obtain ⟨_, hl, hright⟩ := (avoids_app forbidden l r).mp ha
                  exact hb.elim (fun hn => (hn (hleftExact.mpr hl)).elim)
                    (fun hn => (hn (hrightExact.mpr hright)).elim)
                dsimp only
                split
                · rename_i hleftClear
                  split
                  · rename_i hrightClear
                    refine rooted_after_spec hnm roots term (.app l r) forbidden hr hreadRight happ hset ?_
                    rw [avoids_app]
                    exact ⟨fun h => ⟨h, hleftExact.mp hleftClear, hrightExact.mp hrightClear⟩, And.left⟩
                  · rename_i hrightClear
                    exact (WP.spec_ok _).mpr (hfailed rightClear hrightClear (Or.inr hrightClear))
                · rename_i hleftClear
                  exact (WP.spec_ok _).mpr (hfailed leftClear hleftClear (Or.inl hleftClear))

theorem evaluate_spec (hnm : Function.Injective nm) (arena : store.Store)
    (roots : Slice store.TermId) (term : store.TermId) (depth work : Usize)
    (forbidden : Finset GTerm) (hi : Inv arena) (hr : Room arena work.val)
    (hset : SetAt nm arena roots.val forbidden) :
    subterm_avoidance.evaluate arena roots term depth work ⦃ result after =>
      UnchangedWithin arena after work result.2 ∧ Evaluates nm arena forbidden term result.1 ⦄ :=
  evaluate_spec_aux hnm depth.val arena roots term depth work forbidden rfl hi hr hset

def ValidatedAt (nm : Option Nat → Sym) (arena : store.Store) (roots : List store.TermId) :
    core.result.Result Unit Failure → Prop
  | .Ok _ => AllGround nm arena roots
  | .Err .Malformed => ¬ AllGround nm arena roots
  | .Err .WorkLimit | .Err .DepthLimit => True

private theorem validate_loop_spec (hnm : Function.Injective nm) (arena current : store.Store)
    (roots : Slice store.TermId) (work remaining index : Usize) (hr : Room arena work.val)
    (hread : UnchangedWithin arena current work remaining)
    (hindex : index.val ≤ roots.val.length)
    (hprefix : AllGround nm arena (roots.val.take index.val)) :
    subterm_avoidance.validate_loop current roots remaining index ⦃ result =>
      UnchangedWithin arena result.2.2 work result.2.1 ∧
        ValidatedAt nm arena roots.val result.1 ⦄ := by
  unfold subterm_avoidance.validate_loop
  apply loop.spec_decr_nat (fun state : store.Store × Usize × Usize => roots.val.length - state.2.2.val)
    (fun state => state.2.2.val ≤ roots.val.length ∧
      UnchangedWithin arena state.1 work state.2.1 ∧
      AllGround nm arena (roots.val.take state.2.2.val))
  · rintro ⟨current, remaining, index⟩ ⟨hindex, hread, hprefix⟩
    unfold subterm_avoidance.validate_loop.body
    dsimp only at hindex hread hprefix ⊢
    split
    · have hidx : index.val < roots.val.length := by scalar_tac
      simp only [lift, bind_ok]
      step with Slice.index_usize_spec roots index hidx as ⟨id, hid⟩
      let empty : Slice store.TermId := (Std.Array.empty store.TermId).to_slice
      have hEmpty : SetAt nm current empty.val ∅ := by
        simp [SetAt, empty, Array.to_slice, Std.Array.empty]
      step with evaluate_spec hnm current empty id subterm_avoidance.DEPTH_LIMIT remaining ∅
        hread.2.inv (hread.room hr) hEmpty as ⟨answer, afterWork, after, hscan, he⟩
      have hread' := hread.trans hscan
      cases answer with
      | Err failure =>
        cases failure with
        | WorkLimit | DepthLimit => exact (WP.spec_ok _).mpr ⟨hread', trivial⟩
        | Malformed =>
          refine (WP.spec_ok _).mpr ⟨hread', ?_⟩
          intro all
          have hi : id ∈ roots.val := by rw [hid]; exact List.getElem_mem _
          have hbad : ¬ IsGround nm arena id := by
            simpa only [Evaluates, IsGround, hread.2.nodes] using he
          exact hbad (all id hi)
      | Ok clear =>
        have hg : IsGround nm arena id := by
          obtain ⟨g, hg, _⟩ := he
          exact ⟨g, hread.2.nodes ▸ hg⟩
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        have hnext : next.val = index.val + 1 := by scalar_tac
        refine ⟨by omega, hread', ?_, by omega⟩
        rw [hnext, List.take_succ_eq_append_getElem hidx, ← hid]
        intro root hm
        rcases List.mem_append.mp hm with hm | hm
        · exact hprefix root hm
        · obtain rfl := List.mem_singleton.mp hm
          exact hg
    · have he : index.val = roots.val.length := by scalar_tac
      rw [he, List.take_length] at hprefix
      exact (WP.spec_ok _).mpr ⟨hread, hprefix⟩
  · exact ⟨hindex, hread, hprefix⟩

theorem validate_spec (hnm : Function.Injective nm) (arena : store.Store)
    (roots : Slice store.TermId) (work : Usize) (hi : Inv arena) (hr : Room arena work.val) :
    subterm_avoidance.validate arena roots work ⦃ result after =>
      UnchangedWithin arena after work result.2 ∧ ValidatedAt nm arena roots.val result.1 ⦄ := by
  unfold subterm_avoidance.validate
  step with validate_loop_spec hnm arena arena roots work work 0#usize hr
    (.refl _ hi _) (by simp) (by simp [AllGround]) as ⟨result, remaining, after, hread, hvalid⟩
  exact ⟨hread, hvalid⟩

def DecisionAt (nm : Option Nat → Sym) (arena : store.Store)
    (roots : List store.TermId) (term : store.TermId) : Answer → Prop
  | .Ok clear => ∃ forbidden ground, AllGround nm arena roots ∧
      SetAt nm arena roots forbidden ∧ GroundAt nm arena.nodes.val term.val ground ∧
        clear = (compile forbidden).accepts ground
  | .Err .Malformed => ¬ AllGround nm arena roots ∨ ¬ IsGround nm arena term
  | .Err .WorkLimit | .Err .DepthLimit => True

theorem DecisionAt.exact {arena : store.Store} {roots : List store.TermId}
    {term : store.TermId} {clear : Bool} {forbidden : Finset GTerm} {ground : GTerm}
    (decision : DecisionAt nm arena roots term (.Ok clear))
    (hset : SetAt nm arena roots forbidden) (hground : GroundAt nm arena.nodes.val term.val ground) :
    clear = true ↔ Avoids forbidden ground := by
  obtain ⟨actual, value, _, hactual, hvalue, hclear⟩ := decision
  have hf : actual = forbidden := Finset.ext fun t => (hactual t).trans (hset t).symm
  have hg : value = ground := hvalue.unique hground
  rw [hclear, hf, hg]
  exact (compile forbidden).accepts_exact ground

/-- An exact native ground decision implements the verified regular
catalogue model and preserves the Store. Malformed outcomes identify a
nonground or absent handle, and refusals make no source claim. -/
theorem accepts_spec (hnm : Function.Injective nm) (arena : store.Store)
    (roots : Slice store.TermId) (term : store.TermId) (work : Usize)
    (hi : Inv arena) (hr : Room arena work.val) :
    subterm_avoidance.accepts arena roots term work ⦃ result after =>
      UnchangedWithin arena after work result.2 ∧ DecisionAt nm arena roots.val term result.1 ⦄ := by
  unfold subterm_avoidance.accepts
  step with validate_spec hnm arena roots work hi hr as ⟨valid, remaining, current, hread, hv⟩
  cases valid with
  | Err failure =>
    cases failure with
    | WorkLimit | DepthLimit => exact (WP.spec_ok _).mpr ⟨hread, trivial⟩
    | Malformed => exact (WP.spec_ok _).mpr ⟨hread, Or.inl hv⟩
  | Ok done =>
    have hground : AllGround nm arena roots.val := hv
    obtain ⟨forbidden, hset⟩ := hground.exists_setAt
    have hset' : SetAt nm current roots.val forbidden := by
      simpa only [SetAt, hread.2.nodes] using hset
    refine WP.spec_mono (evaluate_spec hnm current roots term subterm_avoidance.DEPTH_LIMIT
      remaining forbidden hread.2.inv (hread.room hr) hset') ?_
    rintro ⟨⟨answer, _⟩, after⟩ ⟨hscan, he⟩
    refine ⟨hread.trans hscan, ?_⟩
    cases answer with
    | Err failure =>
      cases failure with
      | WorkLimit | DepthLimit => trivial
      | Malformed =>
        exact Or.inr (by simpa only [Evaluates, IsGround, hread.2.nodes] using he)
    | Ok clear =>
      obtain ⟨ground, hg, hc⟩ := he
      exact ⟨forbidden, ground, hground, hset, hread.2.nodes ▸ hg,
        Bool.eq_iff_iff.mpr (hc.trans ((compile forbidden).accepts_exact ground).symm)⟩

end RwLogVerified.SubtermAvoidance
