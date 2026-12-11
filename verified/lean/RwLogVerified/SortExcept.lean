import RwLog.Optimized.SortShapeOutside
import RwLogVerified.SortShapes
import RwLogVerified.SortDecision
import RwlogCore.Funs

/-! The native exception mask and finite-exception inclusion decision. -/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core RwLog

namespace RwLogVerified.SortExcept

open Optimized
open ExceptionInclusion (conjunctionLanguage)
open SortShapes (Key decodeShape)
open SortDecision (symbol decodeExcluded validationBudget)
open FinitePlan (GroundAt)

variable {nm : Option Nat → Sym}

private theorem contains_atom_spec (hn : Function.Injective nm) (mask : Slice U32) (word : U32) :
    sort_except.contains_atom mask word ⦃ b => b = true ↔ symbol nm word ∈ mask.val.map (symbol nm) ⦄ := by
  unfold sort_except.contains_atom sort_except.contains_atom_loop
  refine loop.spec_decr_nat (fun i : Usize => mask.val.length - i.val)
    (fun i => (symbol nm word ∈ (mask.val.drop i.val).map (symbol nm)) ↔
      symbol nm word ∈ mask.val.map (symbol nm)) _ _ _ ?_ (by simp)
  intro i hprevious
  unfold sort_except.contains_atom_loop.body
  dsimp only
  split
  · rename_i hlt
    have hindex : i.val < mask.val.length := by scalar_tac
    step with Slice.index_usize_spec mask i hindex as ⟨next, hnxt⟩
    rw [List.drop_eq_getElem_cons hindex, ← hnxt, List.map_cons, List.mem_cons] at hprevious
    split
    · rename_i he
      rw [WP.spec_ok]
      have hm := hprevious.mp (Or.inl (by rw [he]))
      simp [hm]
    · rename_i he
      have hne : symbol nm word ≠ symbol nm next := by
        intro h
        exact he ((SortDecision.symbol_inj hn h).symm)
      step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨more, hmore⟩
      refine ⟨?_, by scalar_tac⟩
      simpa only [hmore, hne, false_or] using hprevious
  · rename_i hge
    have hp : mask.val.length ≤ i.val := by scalar_tac
    rw [WP.spec_ok]
    simpa [List.drop_eq_nil_of_le hp] using hprevious

private def Covered (nm : Option Nat → Sym) (source : Slice Key) (mask : Slice U32)
    (key : Key) : Prop :=
  decodeExcluded nm key ∈ source.val.map (decodeExcluded nm) ∨
    key.2.val = 0 ∧ symbol nm key.1 ∈ mask.val.map (symbol nm)

private theorem covered_key_spec (hn : Function.Injective nm) (source : Slice Key)
    (mask : Slice U32) (key : Key) :
    sort_except.covered_key source mask key ⦃ b => b = true ↔ Covered nm source mask key ⦄ := by
  obtain ⟨ctor, arity⟩ := key
  unfold sort_except.covered_key
  step with SortDecision.excluded_spec hn source ctor arity as ⟨excluded, he⟩
  change excluded = true ↔ decodeExcluded nm (ctor, arity) ∈ source.val.map (decodeExcluded nm) at he
  split
  · rename_i hb
    simp [Covered, he.mp hb]
  · rename_i hb
    have hmiss := mt he.mpr hb
    split
    · rename_i hz
      have heq : arity.val = 0 := by scalar_tac
      step with contains_atom_spec hn mask ctor as ⟨found, hf⟩
      simpa [Covered, hmiss, heq] using hf
    · rename_i hz
      have heq : arity.val ≠ 0 := by scalar_tac
      simp [Covered, hmiss, heq]

private theorem covers_exclusions_spec (hn : Function.Injective nm) (source target : Slice Key)
    (mask : Slice U32) :
    sort_except.covers_exclusions source target mask ⦃ b =>
      b = true ↔ ∀ key ∈ target.val, Covered nm source mask key ⦄ := by
  unfold sort_except.covers_exclusions sort_except.covers_exclusions_loop
  refine loop.spec_decr_nat (fun i : Usize => target.val.length - i.val)
    (fun i => (∀ key ∈ target.val.drop i.val, Covered nm source mask key) ↔
      ∀ key ∈ target.val, Covered nm source mask key) _ _ _ ?_ (by simp)
  intro i hprev
  unfold sort_except.covers_exclusions_loop.body
  dsimp only
  split
  · rename_i hlt
    have hi : i.val < target.val.length := by scalar_tac
    step with Slice.index_usize_spec target i hi as ⟨key, hkey⟩
    step with covered_key_spec hn source mask key as ⟨covered, hc⟩
    rw [List.drop_eq_getElem_cons hi, ← hkey, List.forall_mem_cons] at hprev
    split
    · rename_i ht
      have hp := hc.mp ht
      step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
      refine ⟨?_, by scalar_tac⟩
      simpa only [hnext, hp, true_and] using hprev
    · rename_i hf
      have hp := mt hc.mpr hf
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      exact fun h => hp (hprev.mpr h).1
  · rename_i hge
    have hi : target.val.length ≤ i.val := by scalar_tac
    rw [WP.spec_ok]
    simpa [List.drop_eq_nil_of_le hi] using hprev

theorem includes_masked_spec (hn : Function.Injective nm) (left right : sort_shapes.Shape)
    (mask : Slice U32) :
    sort_except.includes_masked left right mask ⦃ b =>
      b = SortShapeOutside.includesOutside (decodeShape nm left) (decodeShape nm right)
        (mask.val.map (symbol nm)) ⦄ := by
  unfold sort_except.includes_masked
  cases left with
  | Empty => simp [decodeShape, SortShapeOutside.includesOutside]
  | Singleton f =>
    dsimp only
    step with contains_atom_spec hn mask f as ⟨marked, hm⟩
    split
    · rename_i ht
      simp [decodeShape, SortShapeOutside.includesOutside, hm.mp ht]
    · rename_i hf
      step with SortShapes.includes_spec hn (.Singleton f) right as ⟨out, ho⟩
      rw [Bool.eq_iff_iff]
      simpa [decodeShape, SortShapeOutside.includesOutside, mt hm.mpr hf,
        Optimized.SortShapeInclusion.includes_exact] using ho
  | Outside source =>
    cases right with
    | Empty => simp [decodeShape, SortShapeOutside.includesOutside]
    | Singleton f => simp [decodeShape, SortShapeOutside.includesOutside]
    | Outside keys =>
      dsimp only
      step with covers_exclusions_spec hn source.deref keys.deref mask as ⟨out, ho⟩
      rw [Bool.eq_iff_iff]
      have hcompare :
          SortShapeOutside.includesOutside (decodeShape nm (.Outside source))
            (decodeShape nm (.Outside keys)) (mask.val.map (symbol nm)) = true ↔
            ∀ key ∈ keys.val, Covered nm source.deref mask key := by
        change ((keys.val.map (decodeExcluded nm)).all fun key =>
          decide (key ∈ source.val.map (decodeExcluded nm) ∨
            key.2 = 0 ∧ key.1 ∈ mask.val.map (symbol nm))) = true ↔ _
        rw [List.all_eq_true, List.forall_mem_map]
        have hkey (key : Key) : Covered nm source.deref mask key ↔
            decodeExcluded nm key ∈ source.val.map (decodeExcluded nm) ∨
              (decodeExcluded nm key).2 = 0 ∧ (decodeExcluded nm key).1 ∈ mask.val.map (symbol nm) := by
          simp only [Covered, Vec.deref, Slice.from_val, decodeExcluded]
        constructor
        · intro h key hk
          exact (hkey key).mpr (of_decide_eq_true (h key hk))
        · intro h key hk
          exact decide_eq_true ((hkey key).mp (h key hk))
      have hchecked : out = true ↔ ∀ key ∈ keys.val, Covered nm source.deref mask key := by
        simpa only [Vec.deref, Slice.from_val] using ho
      exact hchecked.trans hcompare.symm

def TermsAt (nm : Option Nat → Sym) (arena : store.Store) (handles : List store.TermId)
    (terms : List GTerm) : Prop :=
  List.Forall₂ (fun handle term => GroundAt nm arena.nodes.val handle.val term) handles terms

/-- One grounding check and one root read per supplied exception. Refusing a
    list above the separate exception limit takes no arena ticks. -/
def exceptionBudget (arena : store.Store) (count limit : Nat) : Nat :=
  if count ≤ limit then count * (validationBudget arena.nodes.val.length + 1) else 0

def MaskAt (nm : Option Nat → Sym) (arena : store.Store) (exceptions : Slice store.TermId)
    (limit : Nat) : core.result.Result (Vec U32) sort_except.Failure → Prop
  | .Ok mask => ∃ terms, TermsAt nm arena exceptions.val terms ∧
    mask.val.map (symbol nm) = SortShapeOutside.atomMask terms ∧ mask.val.length ≤ exceptions.val.length
  | .Err .InvalidException => ∃ handle ∈ exceptions.val,
      ¬ ∃ t, GroundAt nm arena.nodes.val handle.val t
  | .Err .ExceptionLimit => limit < exceptions.val.length
  | .Err (.Shape _) => False

private structure MaskLoop (nm : Option Nat → Sym) (arena : store.Store)
    (handles : List store.TermId) (unit : Nat) (state : store.Store × Vec U32 × Usize) : Prop where
  inv : Inv state.1
  nodes : state.1.nodes.val = arena.nodes.val
  ticks : state.1.ticks.val ≤ arena.ticks.val + state.2.2.val * unit
  length : state.2.1.val.length ≤ state.2.2.val
  bound : state.2.2.val ≤ handles.length
  checked : ∃ terms, TermsAt nm arena (handles.take state.2.2.val) terms ∧
    state.2.1.val.map (symbol nm) = SortShapeOutside.atomMask terms

private theorem mask_loop_spec (arena : store.Store) (exceptions : Slice store.TermId)
    (limit : Usize) (hlimit : exceptions.val.length ≤ limit.val)
    (hi : Inv arena) (hr : Room arena (exceptionBudget arena exceptions.val.length limit.val)) :
    sort_except.mask_exceptions_loop arena exceptions (Vec.new U32) 0#usize ⦃ out after =>
      Inv after ∧ after.nodes.val = arena.nodes.val ∧
      after.ticks.val ≤ arena.ticks.val + exceptionBudget arena exceptions.val.length limit.val ∧
      MaskAt nm arena exceptions limit.val out ⦄ := by
  let unit := validationBudget arena.nodes.val.length + 1
  have hbudget : exceptionBudget arena exceptions.val.length limit.val = exceptions.val.length * unit := by
    simp [exceptionBudget, hlimit, unit]
  unfold sort_except.mask_exceptions_loop
  refine loop.spec_decr_nat (fun st : store.Store × Vec U32 × Usize =>
    exceptions.val.length - st.2.2.val) (MaskLoop nm arena exceptions.val unit) _ _ _ ?_ ?_
  · rintro ⟨current, mask, index⟩ ⟨hI, hnodes, hticks, hlen, hbound, terms, hterms, hmask⟩
    unfold sort_except.mask_exceptions_loop.body
    dsimp only at hnodes hticks hlen hbound hterms hmask ⊢
    split
    · rename_i hlt
      have hindex : index.val < exceptions.val.length := by scalar_tac
      have hneeded : (index.val + 1) * unit ≤ exceptionBudget arena exceptions.val.length limit.val := by
        rw [hbudget]
        exact Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hneeded
      have hunit : validationBudget current.nodes.val.length + 1 = unit := by simp [hnodes, unit]
      have hground : Room current (validationBudget current.nodes.val.length) := by
        unfold Room at hr ⊢
        omega
      step with Slice.index_usize_spec exceptions index hindex as ⟨handle, hhandle⟩
      step with SortDecision.valid_ground_spec (nm := nm) current handle hI hground
        as ⟨okGround, checked, hcInv, hcNodes, hcTicks, hc⟩
      split
      · rename_i hvalid
        obtain ⟨g, hg⟩ := hc.mp hvalid
        rw [hnodes] at hg
        have hinspect : Room checked 1 := by unfold Room at hr ⊢; omega
        step with inspect_store_spec checked handle hcInv hinspect
          as ⟨node, after, hnode, hn', hfI, ht'⟩
        rw [hcNodes, hnodes] at hnode
        have hafter : after.nodes.val = arena.nodes.val := hn'.trans (hcNodes.trans hnodes)
        have hcost : after.ticks.val ≤ arena.ticks.val + (index.val + 1) * unit := by
          rw [Nat.add_mul, Nat.one_mul]
          omega
        have hnextTerms : TermsAt nm arena (exceptions.val.take (index.val + 1)) (terms ++ [g]) := by
          rw [List.take_succ_eq_append_getElem hindex, ← hhandle]
          exact List.rel_append hterms (.cons hg .nil)
        cases hg with
        | @sym _ f hsym =>
          rw [hsym] at hnode
          subst node
          dsimp only
          step with Vec.push_spec mask f (by scalar_tac) as ⟨grown, hgrowth⟩
          step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac)
            as ⟨next, hnext⟩
          have hind : next.val = index.val + 1 := by scalar_tac
          have hb : next.val ≤ exceptions.val.length := by omega
          refine ⟨⟨hfI, hafter, by rwa [hind], ?_, hb, ?_⟩,
            by scalar_tac⟩
          · simpa only [hgrowth, List.length_append, List.length_singleton, hind] using
              Nat.succ_le_succ hlen
          · exact ⟨_, by rwa [hind], by simp [hgrowth, hmask, SortShapeOutside.atomMask, symbol]⟩
        | @app _ a b x y happ hx hy =>
          rw [happ] at hnode
          subst node
          dsimp only
          step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac)
            as ⟨next, hnext⟩
          have hind : next.val = index.val + 1 := by scalar_tac
          have hm : mask.val.length ≤ next.val := by omega
          have hb : next.val ≤ exceptions.val.length := by omega
          refine ⟨⟨hfI, hafter, by rwa [hind], hm, hb, ?_⟩, by scalar_tac⟩
          exact ⟨_, by rwa [hind], by simp [hmask, SortShapeOutside.atomMask]⟩
      · rename_i hinvalid
        have hc' := mt hc.mpr hinvalid
        rw [hnodes] at hc'
        rw [WP.spec_ok]
        have hcost : checked.ticks.val ≤ arena.ticks.val +
            exceptionBudget arena exceptions.val.length limit.val := by omega
        exact ⟨hcInv, hcNodes.trans hnodes, hcost,
          ⟨handle, by rw [hhandle]; exact List.getElem_mem hindex, hc'⟩⟩
    · rename_i hge
      have hend : exceptions.val.length ≤ index.val := by scalar_tac
      have hindex : index.val = exceptions.val.length := by omega
      rw [WP.spec_ok]
      exact ⟨hI, hnodes, by simpa [hbudget, hindex] using hticks,
        ⟨terms, by simpa [List.take_of_length_le hend] using hterms, hmask, by omega⟩⟩
  · refine ⟨hi, rfl, by simp, by simp [Vec.new], by simp, ?_⟩
    exact ⟨[], by simp [TermsAt], by simp [Vec.new, SortShapeOutside.atomMask]⟩

theorem mask_exceptions_spec (arena : store.Store) (exceptions : Slice store.TermId)
    (limit : Usize) (hi : Inv arena)
    (hr : Room arena (exceptionBudget arena exceptions.val.length limit.val)) :
    sort_except.mask_exceptions arena exceptions limit ⦃ out after =>
      Inv after ∧ after.nodes.val = arena.nodes.val ∧
      after.ticks.val ≤ arena.ticks.val + exceptionBudget arena exceptions.val.length limit.val ∧
      MaskAt nm arena exceptions limit.val out ⦄ := by
  unfold sort_except.mask_exceptions
  dsimp only
  split
  · rw [WP.spec_ok]
    refine ⟨hi, rfl, by omega, ?_⟩
    change limit.val < exceptions.val.length
    scalar_tac
  · exact mask_loop_spec arena exceptions limit (by scalar_tac) hi hr

def DecisionAt (nm : Option Nat → Sym) (arena : store.Store) (S : Sorts)
    (source target : ExceptionInclusion.Conjunction) (exceptions : Slice store.TermId)
    (limit : Nat) : core.result.Result Bool sort_except.Failure → Prop
  | .Ok b => ∃ terms, TermsAt nm arena exceptions.val terms ∧
    (b = true ↔ ExceptionInclusion.Outside (conjunctionLanguage S source)
      (conjunctionLanguage S target) terms) ∧
    (SortEvidence.recognizes S = true → SortShapeInclusion.tryExcept S source target terms = some b)
  | .Err .InvalidException => ∃ handle ∈ exceptions.val,
      ¬ ∃ t, GroundAt nm arena.nodes.val handle.val t
  | .Err .ExceptionLimit => limit < exceptions.val.length
  | .Err (.Shape .Unsupported) => ∃ key ∈ source ++ target, SortEvidence.classifyName S key = none
  | .Err (.Shape .CapacityLimit) => True

private theorem residual_spec (error : sort_except.Failure) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Bool (core.convert.FromSame sort_except.Failure) (.Err error) ⦃ out => out = .Err error ⦄ :=
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
    Bool (core.convert.FromSame sort_except.Failure) error error rfl

/-- The answer is exact outside the supplied checked ground list, and agrees
    with the general source exception algorithm on recognized tables. -/
theorem try_except_spec (hn : Function.Injective nm) (arena : store.Store)
    (sorts : Slice sort_decision.Declaration) (S : Sorts) (hS : SortDecision.SortsAt nm sorts S)
    (source target : Slice U32) (exceptions : Slice store.TermId)
    (keyLimit exceptionLimit : Usize) (hi : Inv arena)
    (hr : Room arena (exceptionBudget arena exceptions.val.length exceptionLimit.val)) :
    sort_except.try_except arena sorts source target exceptions keyLimit exceptionLimit ⦃ out after =>
      Inv after ∧ after.nodes.val = arena.nodes.val ∧
      after.ticks.val ≤ arena.ticks.val + exceptionBudget arena exceptions.val.length exceptionLimit.val ∧
      DecisionAt nm arena S (source.val.map (symbol nm)) (target.val.map (symbol nm))
        exceptions exceptionLimit.val out ⦄ := by
  unfold sort_except.try_except
  step with SortShapes.intersection_spec hn sorts S hS source keyLimit as ⟨left, hl⟩
  cases left with
  | Err reason =>
    rw [WP.spec_ok]
    refine ⟨hi, rfl, by omega, ?_⟩
    cases reason with
    | CapacityLimit => trivial
    | Unsupported =>
      obtain ⟨key, hk, he⟩ := hl
      exact ⟨key, List.mem_append_left _ hk, he⟩
  | Ok l =>
    step with SortShapes.intersection_spec hn sorts S hS target keyLimit as ⟨right, hr'⟩
    cases right with
    | Err reason =>
      rw [WP.spec_ok]
      refine ⟨hi, rfl, by omega, ?_⟩
      cases reason with
      | CapacityLimit => trivial
      | Unsupported =>
        obtain ⟨key, hk, he⟩ := hr'
        exact ⟨key, List.mem_append_right _ hk, he⟩
    | Ok r =>
      step with mask_exceptions_spec (nm := nm) arena exceptions exceptionLimit hi hr
        as ⟨masked, after, hmInv, hmNodes, hmTicks, hm⟩
      cases masked with
      | Err reason =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        step with residual_spec reason as ⟨out, ho⟩
        subst out
        refine ⟨hmInv, hmNodes, hmTicks, ?_⟩
        cases reason with
        | InvalidException | ExceptionLimit => exact hm
        | Shape error => exact False.elim hm
      | Ok mask =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        step with includes_masked_spec hn l r mask.deref as ⟨answer, ha⟩
        obtain ⟨terms, hterms, hmask, _⟩ := hm
        simp only [Vec.deref, Slice.from_val, hmask] at ha
        refine ⟨hmInv, hmNodes, hmTicks, terms, hterms, ?_, ?_⟩
        · rw [ha, SortShapeOutside.includesOutside_exact, hl.1, hr'.1]
        · intro hrecognized
          rw [ha]
          exact SortShapeOutside.agrees_tryExcept hrecognized hl.1 hr'.1 terms

end RwLogVerified.SortExcept
