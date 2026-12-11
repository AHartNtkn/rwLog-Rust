import RwLog.Optimized.SortShapeInclusion
import RwLogVerified.SortDecision
import RwlogCore.Funs

/-! Native root-sort classification, conjunctions, and ordinary inclusion. -/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_core RwLog
open alloc.vec (Vec)

namespace RwLogVerified.SortShapes

open RwLog.Optimized
open SortDecision (decodeCase decodeExcluded decodeDeclaration symbol)

variable {nm : Option Nat → Sym}

abbrev Key := U32 × Usize

def decodeShape (nm : Option Nat → Sym) : sort_shapes.Shape → SortEvidence.Shape
  | .Empty => .empty
  | .Singleton constructor => .singleton (symbol nm constructor)
  | .Outside excluded => .outside (excluded.val.map (decodeExcluded nm))

def decodeCardinality (nm : Option Nat → Sym) : sort_shapes.Cardinality → ExceptionInclusion.Cardinality
  | .Empty => .empty
  | .Singleton constructor => .singleton (.sym (symbol nm constructor))
  | .Infinite => .infinite

private theorem excludes_all_spec (hn : Function.Injective nm) (source target : Slice Key) :
    sort_shapes.excludes_all source target ⦃ b =>
      b = true ↔ ∀ key ∈ target.val, decodeExcluded nm key ∈ source.val.map (decodeExcluded nm) ⦄ := by
  let admitted := fun key : Key => decodeExcluded nm key ∈ source.val.map (decodeExcluded nm)
  unfold sort_shapes.excludes_all sort_shapes.excludes_all_loop
  refine loop.spec_decr_nat (fun i : Usize => target.val.length - i.val)
    (fun i => (∀ key ∈ target.val.drop i.val, admitted key) ↔ ∀ key ∈ target.val, admitted key)
    _ _ _ ?_ (by simp)
  intro index hprev
  unfold sort_shapes.excludes_all_loop.body
  dsimp only
  split
  · rename_i hlt
    have hi : index.val < target.val.length := by scalar_tac
    step with Slice.index_usize_spec target index hi as ⟨f, a, hkey⟩
    step with SortDecision.excluded_spec hn source f a as ⟨b, hb⟩
    have hk : b = true ↔ admitted (f, a) := hb
    rw [List.drop_eq_getElem_cons hi, ← hkey, List.forall_mem_cons] at hprev
    split
    · rename_i ht
      have hs := hk.mp ht
      step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac)
        as ⟨next, hnext⟩
      refine ⟨?_, by scalar_tac⟩
      rw [show next.val = index.val + 1 by scalar_tac]
      simpa only [hs, true_and] using hprev
    · rename_i hf
      have hs := mt hk.mpr hf
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      exact fun h => hs (hprev.mpr h).1
  · rename_i hge
    have hi : target.val.length ≤ index.val := by scalar_tac
    rw [List.drop_eq_nil_of_le hi] at hprev
    rw [WP.spec_ok]
    simpa [admitted] using hprev

theorem includes_spec (hn : Function.Injective nm) (left right : sort_shapes.Shape) :
    sort_shapes.includes left right ⦃ b =>
      b = true ↔ (decodeShape nm left).den ⊆ (decodeShape nm right).den ⦄ := by
  rw [← SortShapeInclusion.includes_exact]
  cases left <;> cases right <;>
    simp [sort_shapes.includes, decodeShape, SortShapeInclusion.includes,
      (SortDecision.symbol_inj hn).eq_iff]
  · rename_i atom excluded
    step with SortDecision.excluded_spec hn excluded.deref atom 0#usize as ⟨b, hb⟩
    simpa [Vec.deref, Slice.from_val] using not_congr hb
  · rename_i source target
    step with excludes_all_spec hn source.deref target.deref as ⟨b, hb⟩
    simpa [Vec.deref, Slice.from_val, List.all_eq_true] using hb

private def CheckStep {α β : Type} (xs : List α) (pred : α → Prop)
    (pass fail : β) (i : Usize) : ControlFlow Usize β → Prop
  | .done out =>
    ((∃ h : i.val < xs.length, ¬pred xs[i.val]) ∧ out = fail) ∨
      (xs.length ≤ i.val ∧ out = pass)
  | .cont next => (∃ h : i.val < xs.length, pred xs[i.val]) ∧ next.val = i.val + 1

private theorem checkLoop_spec {α β : Type} (xs : List α) (pred : α → Prop)
    (body : Usize → Result (ControlFlow Usize β)) (pass fail : β)
    (step_at : ∀ i, body i ⦃ flow => CheckStep xs pred pass fail i flow ⦄) :
    loop body 0#usize ⦃ out =>
      (out = pass ∧ ∀ x ∈ xs, pred x) ∨ (out = fail ∧ ¬∀ x ∈ xs, pred x) ⦄ := by
  refine loop.spec_decr_nat (fun i : Usize => xs.length - i.val)
    (fun i => (∀ x ∈ xs.drop i.val, pred x) ↔ ∀ x ∈ xs, pred x)
    _ _ _ ?_ (by simp)
  intro i hi
  step with step_at i as ⟨flow, hf⟩
  cases flow with
  | done out =>
    rcases hf with ⟨⟨hb, hbad⟩, rfl⟩ | ⟨hd, rfl⟩
    · rw [List.drop_eq_getElem_cons hb, List.forall_mem_cons] at hi
      exact Or.inr ⟨rfl, fun hall => hbad (hi.mpr hall).1⟩
    · rw [List.drop_eq_nil_of_le hd] at hi
      exact Or.inl ⟨rfl, hi.mp (by simp)⟩
  | cont next =>
    obtain ⟨⟨hbound, happ⟩, hnext⟩ := hf
    rw [List.drop_eq_getElem_cons hbound, List.forall_mem_cons] at hi
    refine ⟨?_, by omega⟩
    simpa only [hnext, happ, true_and] using hi

private theorem checkBool (f : Result Bool) (p : Prop)
    (h : f ⦃ b => (b = true ∧ p) ∨ (b = false ∧ ¬p) ⦄) :
    f ⦃ b => b = true ↔ p ⦄ := by
  refine WP.spec_mono h ?_
  rintro b (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> simp [h]

private theorem unrestricted_children_spec (children : Slice (Option U32)) :
    sort_shapes.unrestricted_children children ⦃ b =>
      b = true ↔ ∀ opt ∈ children.val, opt = none ⦄ := by
  unfold sort_shapes.unrestricted_children sort_shapes.unrestricted_children_loop
  apply checkBool
  apply checkLoop_spec children.val (· = none) _ true false
  intro index
  unfold sort_shapes.unrestricted_children_loop.body
  dsimp only
  split
  · rename_i hlt
    have hb : index.val < children.val.length := by scalar_tac
    step with Slice.index_usize_spec children index hb as ⟨opt, he⟩
    change (if opt.isSome then ok (done false) else do
      let next ← index + 1#usize
      ok (cont next)) ⦃ flow => CheckStep children.val (· = none) true false index flow ⦄
    split
    · rename_i hsome
      have hn : opt ≠ none := by
        intro h
        simp [h] at hsome
      rw [WP.spec_ok]
      exact Or.inl ⟨⟨hb, he ▸ hn⟩, rfl⟩
    · rename_i hnone
      have hv : opt = none := by
        cases opt <;> simp_all
      step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac)
        as ⟨next, hnext⟩
      exact ⟨⟨hb, he ▸ hv⟩, by scalar_tac⟩
  · rename_i hge
    rw [WP.spec_ok]
    exact Or.inr ⟨by scalar_tac, rfl⟩

private theorem unrestricted_spec (cases : Slice sort_decision.Case) :
    sort_shapes.unrestricted cases ⦃ b =>
      b = true ↔ ∀ c ∈ cases.val, ∀ opt ∈ c.children.val, opt = none ⦄ := by
  unfold sort_shapes.unrestricted sort_shapes.unrestricted_loop
  apply checkBool
  apply checkLoop_spec cases.val (fun c => ∀ opt ∈ c.children.val, opt = none) _ true false
  intro index
  unfold sort_shapes.unrestricted_loop.body
  dsimp only
  split
  · rename_i hlt
    have hb : index.val < cases.val.length := by scalar_tac
    step with Slice.index_usize_spec cases index hb as ⟨item, he⟩
    step with unrestricted_children_spec item.children.deref as ⟨b, hc⟩
    simp only [Vec.deref, Slice.from_val] at hc
    split
    · rename_i ht
      step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac)
        as ⟨next, hnext⟩
      exact ⟨⟨hb, he ▸ hc.mp ht⟩, by scalar_tac⟩
    · rename_i hf
      rw [WP.spec_ok]
      exact Or.inl ⟨⟨hb, he ▸ mt hc.mpr hf⟩, rfl⟩
  · rename_i hge
    rw [WP.spec_ok]
    exact Or.inr ⟨by scalar_tac, rfl⟩

private theorem finite_loop_spec (cases : Slice sort_decision.Case) (constructor : U32) :
    sort_shapes.classify_finite_loop cases constructor 0#usize ⦃ out =>
      (out = .Ok (.Singleton constructor) ∧
        ∀ row ∈ cases.val, row.constructor = constructor ∧ row.children.val = []) ∨
      (out = .Err .Unsupported ∧
        ¬∀ row ∈ cases.val, row.constructor = constructor ∧ row.children.val = []) ⦄ := by
  unfold sort_shapes.classify_finite_loop
  apply checkLoop_spec (β := core.result.Result sort_shapes.Shape sort_shapes.Failure)
    cases.val (fun row => row.constructor = constructor ∧ row.children.val = [])
    (sort_shapes.classify_finite_loop.body cases constructor)
    (.Ok (.Singleton constructor)) (.Err .Unsupported)
  intro index
  unfold sort_shapes.classify_finite_loop.body
  dsimp only
  split
  · rename_i hlt
    have hb : index.val < cases.val.length := by scalar_tac
    step with Slice.index_usize_spec cases index hb as ⟨item, he⟩
    split
    · rename_i hne
      rw [WP.spec_ok]
      exact Or.inl ⟨⟨hb, fun h => by
        have hh : item.constructor = constructor := (he ▸ h).1
        simp [hh] at hne⟩, rfl⟩
    · rename_i hEq
      have hctor : item.constructor = constructor := by scalar_tac
      step with Vec.is_empty.spec item.children as ⟨b, hlen⟩
      split
      · rename_i ht
        have hz : item.children.val.length = 0 := by scalar_tac
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac)
          as ⟨next, hnext⟩
        exact ⟨⟨hb, he ▸ ⟨hctor, List.length_eq_zero_iff.mp hz⟩⟩, by scalar_tac⟩
      · rename_i hf
        rw [WP.spec_ok]
        exact Or.inl ⟨⟨hb, fun he' => by
          have hz := congrArg List.length (he ▸ he').2
          scalar_tac⟩, rfl⟩
  · rename_i hge
    rw [WP.spec_ok]
    exact Or.inr ⟨by scalar_tac, rfl⟩

def ClassifiedAt (nm : Option Nat → Sym) (expected : Option SortEvidence.Shape)
    (limit : Nat) : core.result.Result sort_shapes.Shape sort_shapes.Failure → Prop
  | .Ok out => expected = some (decodeShape nm out) ∧
    match out with
    | .Outside keys => keys.val.length ≤ limit
    | _ => True
  | .Err .Unsupported => expected = none
  | .Err .CapacityLimit => ∃ keys, expected = some (.outside keys) ∧ limit < keys.length

private def FilteredAt (nm : Option Nat → Sym) (expected : List SortEvidence.Key)
    (limit : Nat) : core.result.Result (Vec Key) sort_shapes.Failure → Prop
  | .Ok out => out.val.map (decodeExcluded nm) = expected ∧ out.val.length ≤ limit
  | .Err .CapacityLimit => limit < expected.length
  | .Err .Unsupported => False

set_option maxHeartbeats 800000 in
private theorem active_exclusions_spec (hn : Function.Injective nm)
    (cases : Slice sort_decision.Case) (d : SortDef) (hc : cases.val.map (decodeCase nm) = d.cases)
    (excluded : Slice Key) (limit : Usize) :
    sort_shapes.active_exclusions cases excluded limit ⦃ out =>
      FilteredAt nm (SortEvidence.activeExclusions d (excluded.val.map (decodeExcluded nm)))
        limit.val out ⦄ := by
  let keep : SortEvidence.Key → Bool := fun key => (d.caseOf key.1 key.2).isNone
  let goal := (excluded.val.map (decodeExcluded nm)).filter keep
  unfold sort_shapes.active_exclusions sort_shapes.active_exclusions_loop
  refine loop.spec_decr_nat (fun st : Vec Key × Usize => excluded.val.length - st.2.val)
    (fun st => st.1.val.length ≤ limit.val ∧
      st.1.val.map (decodeExcluded nm) ++
        ((excluded.val.drop st.2.val).map (decodeExcluded nm)).filter keep = goal)
    _ _ _ ?_ (by simp [Vec.new, goal])
  rintro ⟨active, index⟩ ⟨hspace, hprevious⟩
  unfold sort_shapes.active_exclusions_loop.body
  dsimp only at hspace hprevious ⊢
  split
  · rename_i hlt
    have hi : index.val < excluded.val.length := by scalar_tac
    step with Slice.index_usize_spec excluded index hi as ⟨f, a, he⟩
    step with SortDecision.case_of_spec hn cases f a d hc as ⟨opt, ho, _⟩
    rw [List.drop_eq_getElem_cons hi, ← he, List.map_cons, List.filter_cons] at hprevious
    have hlook : keep (decodeExcluded nm (f, a)) = opt.isNone := by
      change (d.caseOf (symbol nm f) a.val).isNone = _
      rw [← ho]
      cases opt <;> rfl
    cases opt with
    | none =>
      have hk : keep (decodeExcluded nm (f, a)) = true := hlook
      simp only [hk, ↓reduceIte] at hprevious
      dsimp only
      split
      · rename_i hfull
        simp only [WP.spec_ok, FilteredAt]
        have hlen := congrArg List.length hprevious
        simp only [List.length_append, List.length_map, List.length_cons] at hlen
        change limit.val < goal.length
        scalar_tac
      · rename_i hnotfull
        step with Vec.push_spec active (f, a) (by scalar_tac) as ⟨next, hnext⟩
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac)
          as ⟨more, hmore⟩
        refine ⟨by simp [hnext]; scalar_tac, ?_, by scalar_tac⟩
        simp only [hnext, hmore, List.map_append, List.map_singleton, List.append_assoc,
          List.singleton_append]
        exact hprevious
    | some found =>
      have hk : keep (decodeExcluded nm (f, a)) = false := hlook
      simp only [hk, Bool.false_eq_true, ite_false] at hprevious
      dsimp only
      step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac)
        as ⟨more, hmore⟩
      exact ⟨hspace, hmore.symm ▸ hprevious, by scalar_tac⟩
  · rename_i hge
    have hi : excluded.val.length ≤ index.val := by scalar_tac
    simp only [WP.spec_ok, FilteredAt]
    rw [List.drop_eq_nil_of_le hi] at hprevious
    exact ⟨by simpa [goal, keep, SortEvidence.activeExclusions] using hprevious, hspace⟩

private theorem finite_classify_spec (hn : Function.Injective nm)
    (cases : Slice sort_decision.Case) (limit : Nat) :
    sort_shapes.classify_finite cases ⦃ out =>
      ClassifiedAt nm (SortEvidence.classify ⟨cases.val.map (decodeCase nm), none⟩) limit out ⦄ := by
  classical
  unfold sort_shapes.classify_finite
  step with core.slice.Slice.is_empty_spec cases as ⟨b, hb⟩
  split
  · rename_i he
    have hz : cases.val = [] := List.length_eq_zero_iff.mp (by
      rw [he] at hb
      simpa [Slice.length] using hb)
    simp [ClassifiedAt, SortEvidence.classify, hz, decodeShape]
  · rename_i hne
    have hi : (0#usize).val < cases.val.length := by
      have hnzero : cases.val.length ≠ 0 := fun hz => hne (Eq.mp hb.symm (by simpa [Slice.length] using hz))
      simpa using Nat.pos_of_ne_zero hnzero
    step with Slice.index_usize_spec cases 0#usize hi as ⟨first, hfirst⟩
    step with finite_loop_spec cases first.constructor as ⟨out, ho⟩
    let allSame := ∀ row ∈ cases.val, row.constructor = first.constructor ∧ row.children.val = []
    have hf : SortEvidence.classify ⟨cases.val.map (decodeCase nm), none⟩ =
        if allSame then some (.singleton (symbol nm first.constructor)) else none := by
      have hs : cases.val = first :: cases.val.drop 1 := by
        simpa [← hfirst] using List.drop_eq_getElem_cons hi
      let tail := cases.val.drop 1
      change cases.val = first :: tail at hs
      have hdecode (row : sort_decision.Case) :
          decodeCase nm row = (symbol nm first.constructor, []) ↔
            row.constructor = first.constructor ∧ row.children.val = [] := by
        simp [decodeCase, (SortDecision.symbol_inj hn).eq_iff]
      cases hchildren : first.children.val with
      | nil =>
        have hfirstCase : decodeCase nm first = (symbol nm first.constructor, []) := by
          simp [decodeCase, hchildren]
        have htail : ((tail.map (decodeCase nm)).all fun row =>
            decide (row = (symbol nm first.constructor, []))) = true ↔
            ∀ row ∈ tail, row.constructor = first.constructor ∧ row.children.val = [] := by
          simp [List.all_eq_true, hdecode]
        simp only [allSame, hs, List.forall_mem_cons, hchildren, and_self, true_and,
          List.map_cons, hfirstCase, SortEvidence.classify, htail]
      | cons child children =>
        simp [allSame, hs, SortEvidence.classify, decodeCase, hchildren]
    rw [hf]
    rcases ho with ⟨rfl, hall⟩ | ⟨rfl, hbad⟩
    · simp [ClassifiedAt, decodeShape, show allSame from hall]
    · simp [ClassifiedAt, show ¬allSame from hbad]

private theorem unrestricted_decode (decl : sort_decision.Declaration) :
    SortEvidence.unrestricted (decodeDeclaration nm decl).2 = true ↔
      ∀ row ∈ decl.cases.val, ∀ opt ∈ row.children.val, opt = none := by
  simp [SortEvidence.unrestricted, decodeDeclaration, decodeCase, List.all_eq_true]

private theorem fromResidual_spec {α : Type} (e : sort_shapes.Failure) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      α (core.convert.FromSame sort_shapes.Failure) (.Err e) ⦃ out => out = .Err e ⦄ :=
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
    α (core.convert.FromSame sort_shapes.Failure) e e rfl

theorem classify_spec (hn : Function.Injective nm) (decl : sort_decision.Declaration) (limit : Usize) :
    sort_shapes.classify decl limit ⦃ out =>
      ClassifiedAt nm (SortEvidence.classify (decodeDeclaration nm decl).2) limit.val out ⦄ := by
  unfold sort_shapes.classify
  cases hdefault : decl.default with
  | none =>
    simpa [decodeDeclaration, hdefault, Vec.deref, Slice.from_val] using
      finite_classify_spec hn decl.cases.deref limit.val
  | some default =>
    dsimp only
    cases hsort : default.child_sort with
    | some child =>
      simp [hsort, ClassifiedAt, SortEvidence.classify, decodeDeclaration, hdefault,
        SortDecision.decodeDefault]
    | none =>
      have hb : core.option.Option.is_some (none : Option U32) = false := rfl
      simp only [hb, Bool.false_eq_true, ite_false]
      step with unrestricted_spec decl.cases.deref as ⟨any, ha⟩
      simp only [Vec.deref, Slice.from_val] at ha
      have hre := (unrestricted_decode (nm := nm) decl).trans ha.symm
      split
      · rename_i hall
        have hyes := hre.mpr hall
        have hexpected : SortEvidence.classify (decodeDeclaration nm decl).2 =
            some (.outside (SortEvidence.activeExclusions (decodeDeclaration nm decl).2
              (default.excluded.val.map (decodeExcluded nm)))) := by
          unfold SortEvidence.classify
          have hrest : (decodeDeclaration nm decl).2.rest =
              some (default.excluded.val.map (decodeExcluded nm), none) := by
            simp [decodeDeclaration, hdefault, SortDecision.decodeDefault, hsort]
          simp [hrest, hyes]
        step with active_exclusions_spec hn decl.cases.deref (decodeDeclaration nm decl).2
          (by simp [decodeDeclaration, Vec.deref, Slice.from_val]) default.excluded.deref limit as ⟨rows, hrows⟩
        simp only [Vec.deref, Slice.from_val] at hrows
        cases rows with
        | Ok keys =>
          simp [core.result.Result.Insts.CoreOpsTry.branch, ClassifiedAt, decodeShape,
            hexpected, hrows.1, hrows.2]
        | Err reason =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          step with fromResidual_spec (α := sort_shapes.Shape) reason as ⟨bad, hbad⟩
          subst bad
          cases reason with
          | Unsupported => exact False.elim hrows
          | CapacityLimit => exact ⟨_, hexpected, hrows⟩
      · rename_i hrestr
        have hno : SortEvidence.unrestricted (decodeDeclaration nm decl).2 = false :=
          Bool.eq_false_iff.mpr (mt hre.mp hrestr)
        rw [WP.spec_ok]
        change SortEvidence.classify (decodeDeclaration nm decl).2 = none
        unfold SortEvidence.classify
        have hrest : (decodeDeclaration nm decl).2.rest =
            some (default.excluded.val.map (decodeExcluded nm), none) := by
          simp [decodeDeclaration, hdefault, SortDecision.decodeDefault, hsort]
        simp [hrest, hno]

theorem classify_name_spec (hn : Function.Injective nm)
    (sorts : Slice sort_decision.Declaration) (S : Sorts)
    (hS : SortDecision.SortsAt nm sorts S) (key : U32) (limit : Usize) :
    sort_shapes.classify_name sorts key limit ⦃ out =>
      ClassifiedAt nm (SortEvidence.classifyName S (symbol nm key)) limit.val out ⦄ := by
  unfold sort_shapes.classify_name
  step with SortDecision.declaration_spec hn sorts S hS key as ⟨found, hf⟩
  cases found with
  | none => simp [SortEvidence.classifyName, ← hf, ClassifiedAt, decodeShape]
  | some decl =>
    simpa [SortEvidence.classifyName, ← hf] using classify_spec hn decl limit

private theorem append_loop_spec (left : Vec Key) (right : Slice Key)
    (h : left.val.length + right.val.length ≤ Usize.max) :
    sort_shapes.append_exclusions_loop left right 0#usize ⦃ out =>
      out.val = left.val ++ right.val ⦄ := by
  unfold sort_shapes.append_exclusions_loop
  refine loop.spec_decr_nat (fun st : Vec Key × Usize => right.val.length - st.2.val)
    (fun st => st.1.val ++ right.val.drop st.2.val = left.val ++ right.val)
    _ _ _ ?_ (by simp)
  rintro ⟨current, index⟩ heq
  unfold sort_shapes.append_exclusions_loop.body
  dsimp only at heq ⊢
  split
  · rename_i hlt
    have hi : index.val < right.val.length := by scalar_tac
    step with Slice.index_usize_spec right index hi as ⟨key, hk⟩
    rw [List.drop_eq_getElem_cons hi, ← hk] at heq
    have hlen := congrArg List.length heq
    simp only [List.length_append, List.length_cons] at hlen
    step with Vec.push_spec current key (by omega) as ⟨next, hnext⟩
    step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac)
      as ⟨more, hmore⟩
    refine ⟨?_, by scalar_tac⟩
    simpa only [hnext, hmore, List.append_assoc, List.singleton_append] using heq
  · rename_i hge
    have hb : right.val.length ≤ index.val := by scalar_tac
    rw [WP.spec_ok]
    simpa [List.drop_eq_nil_of_le hb] using heq

private theorem append_spec (left : Vec Key) (right : Slice Key) (limit : Usize) :
    sort_shapes.append_exclusions left right limit ⦃ out =>
      match out with
      | .Ok rows => rows.val = left.val ++ right.val ∧ rows.val.length ≤ limit.val
      | .Err .CapacityLimit => limit.val < left.val.length + right.val.length
      | .Err .Unsupported => False ⦄ := by
  unfold sort_shapes.append_exclusions
  dsimp only
  split
  · rw [WP.spec_ok]
    scalar_tac
  · rename_i hle
    have hb : left.len.val ≤ limit.val := by scalar_tac
    step with Usize.sub_spec hb as ⟨remaining, hremain, _⟩
    split
    · rw [WP.spec_ok]
      scalar_tac
    · have hsum : left.val.length + right.val.length ≤ limit.val := by scalar_tac
      step with append_loop_spec left right (by scalar_tac) as ⟨out, hout⟩
      exact ⟨hout, by simpa [hout] using hsum⟩

private theorem intersect_spec (hn : Function.Injective nm) (left right : sort_shapes.Shape)
    (limit : Usize) :
    sort_shapes.intersect left right limit ⦃ out =>
      ClassifiedAt nm (some ((decodeShape nm left).intersect (decodeShape nm right))) limit.val out ⦄ := by
  cases left <;> cases right <;>
    simp [sort_shapes.intersect, decodeShape, SortEvidence.Shape.intersect, ClassifiedAt]
  · rename_i a b
    by_cases he : a = b
    · simp [he]
    · simp [he, (SortDecision.symbol_inj hn).ne_iff]
  · rename_i atom excluded
    step with SortDecision.excluded_spec hn excluded.deref atom 0#usize as ⟨b, hb⟩
    simp only [Vec.deref, Slice.from_val] at hb
    by_cases h : b = true
    · simp [h, hb.mp h]
    · simp [h, mt hb.mpr h]
  · rename_i excluded atom
    step with SortDecision.excluded_spec hn excluded.deref atom 0#usize as ⟨b, hb⟩
    simp only [Vec.deref, Slice.from_val] at hb
    by_cases h : b = true
    · simp [h, hb.mp h]
    · simp [h, mt hb.mpr h]
  · rename_i left right
    step with append_spec left right.deref limit as ⟨rows, hrs⟩
    simp only [Vec.deref, Slice.from_val] at hrs
    cases rows with
    | Ok keys =>
      have hbound := hrs.2
      rw [hrs.1, List.length_append] at hbound
      simp [core.result.Result.Insts.CoreOpsTry.branch, hrs.1, hbound]
    | Err reason =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with fromResidual_spec (α := sort_shapes.Shape) reason as ⟨bad, hbad⟩
      subst bad
      cases reason with
      | Unsupported => exact False.elim hrs
      | CapacityLimit => exact hrs

def ConjunctionAt (nm : Option Nat → Sym) (S : Sorts) (names : List Name)
    (limit : Nat) : core.result.Result sort_shapes.Shape sort_shapes.Failure → Prop
  | .Ok out => (decodeShape nm out).den = ExceptionInclusion.conjunctionLanguage S names ∧
    match out with
    | .Outside keys => keys.val.length ≤ limit
    | _ => True
  | .Err .Unsupported => ∃ key ∈ names, SortEvidence.classifyName S key = none
  | .Err .CapacityLimit => True

private def WithinLimit (limit : Usize) : sort_shapes.Shape → Prop
  | .Outside keys => keys.val.length ≤ limit.val
  | _ => True

/-- The Rust fold preserves the exact intersection over all selected names. -/
theorem intersection_spec (hn : Function.Injective nm)
    (sorts : Slice sort_decision.Declaration) (S : Sorts)
    (hS : SortDecision.SortsAt nm sorts S) (names : Slice U32) (limit : Usize) :
    sort_shapes.intersection sorts names limit ⦃ out =>
      ConjunctionAt nm S (names.val.map (symbol nm)) limit.val out ⦄ := by
  unfold sort_shapes.intersection sort_shapes.intersection_loop
  refine loop.spec_decr_nat (fun st : sort_shapes.Shape × Usize => names.val.length - st.2.val)
    (fun st => WithinLimit limit st.1 ∧ ∀ term,
      (term ∈ (decodeShape nm st.1).den ∧
        ∀ key ∈ names.val.drop st.2.val, S.Mem (symbol nm key) term) ↔
        ∀ key ∈ names.val, S.Mem (symbol nm key) term)
    _ _ _ ?_ (by simp [WithinLimit, decodeShape, Vec.new, SortEvidence.Shape.den])
  rintro ⟨current, index⟩ ⟨hspace, hprevious⟩
  unfold sort_shapes.intersection_loop.body
  dsimp only at hspace hprevious ⊢
  split
  · rename_i hlt
    have hi : index.val < names.val.length := by scalar_tac
    step with Slice.index_usize_spec names index hi as ⟨key, hk⟩
    step with classify_name_spec hn sorts S hS key limit as ⟨classified, hc⟩
    cases classified with
    | Err reason =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with fromResidual_spec (α := sort_shapes.Shape) reason as ⟨bad, hbad⟩
      subst bad
      cases reason with
      | CapacityLimit => trivial
      | Unsupported =>
        exact ⟨symbol nm key, List.mem_map.mpr ⟨key, by rw [hk]; exact List.getElem_mem hi, rfl⟩, hc⟩
    | Ok row =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with intersect_spec hn current row limit as ⟨intersected, hd⟩
      cases intersected with
      | Err reason =>
        simp only [bind_ok]
        step with fromResidual_spec (α := sort_shapes.Shape) reason as ⟨bad, hbad⟩
        subst bad
        cases reason with
        | CapacityLimit => trivial
        | Unsupported =>
          change some _ = none at hd
          contradiction
      | Ok next =>
        simp only [bind_ok]
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac)
          as ⟨nextIndex, hnix⟩
        have he : nextIndex.val = index.val + 1 := by scalar_tac
        refine ⟨?_, ?_, by scalar_tac⟩
        · exact hd.2
        · intro term
          have hr := SortEvidence.classifyName_correct hc.1 term
          have hden := SortEvidence.Shape.den_intersect (decodeShape nm current) (decodeShape nm row)
          rw [he, ← Option.some.inj hd.1, hden, Set.mem_inter_iff, ← hr, and_assoc]
          simpa only [List.drop_eq_getElem_cons hi, ← hk, List.forall_mem_cons] using hprevious term
  · rename_i hge
    have hbound : names.val.length ≤ index.val := by scalar_tac
    rw [WP.spec_ok]
    refine ⟨?_, hspace⟩
    ext term
    have h := hprevious term
    rw [List.drop_eq_nil_of_le hbound] at h
    simpa [ExceptionInclusion.conjunctionLanguage] using h

/-- A successful ordinary inclusion answer is equivalent to inclusion of the
    exact source languages, including the negative answer. -/
theorem inclusion_spec (hn : Function.Injective nm)
    (sorts : Slice sort_decision.Declaration) (S : Sorts)
    (hS : SortDecision.SortsAt nm sorts S) (source target : Slice U32) (limit : Usize) :
    sort_shapes.inclusion sorts source target limit ⦃ out =>
      match out with
      | .Ok b => b = true ↔ ExceptionInclusion.conjunctionLanguage S (source.val.map (symbol nm))
          ⊆ ExceptionInclusion.conjunctionLanguage S (target.val.map (symbol nm))
      | .Err _ => True ⦄ := by
  unfold sort_shapes.inclusion
  step with intersection_spec hn sorts S hS source limit as ⟨left, hl⟩
  cases left with
  | Err reason =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with fromResidual_spec (α := Bool) reason as ⟨out, ho⟩
    subst out
    trivial
  | Ok a =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with intersection_spec hn sorts S hS target limit as ⟨right, hr⟩
    cases right with
    | Err reason =>
      simp only [bind_ok]
      step with fromResidual_spec (α := Bool) reason as ⟨out, ho⟩
      subst out
      trivial
    | Ok b =>
      simp only [bind_ok]
      step with includes_spec hn a b as ⟨answer, ha⟩
      rw [hl.1, hr.1] at ha
      exact ha

theorem cardinality_spec (hn : Function.Injective nm)
    (sorts : Slice sort_decision.Declaration) (S : Sorts)
    (hS : SortDecision.SortsAt nm sorts S) (names : Slice U32) (limit : Usize) :
    sort_shapes.cardinality sorts names limit ⦃ out =>
      match out with
      | .Ok count => (decodeCardinality nm count).Valid
          (ExceptionInclusion.conjunctionLanguage S (names.val.map (symbol nm)))
      | .Err _ => True ⦄ := by
  unfold sort_shapes.cardinality
  step with intersection_spec hn sorts S hS names limit as ⟨shape, hshape⟩
  cases shape with
  | Err reason =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with fromResidual_spec (α := sort_shapes.Cardinality) reason as ⟨out, ho⟩
    subst out
    trivial
  | Ok value =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have correct := SortShapeInclusion.cardinality_exact (decodeShape nm value)
    rw [hshape.1] at correct
    cases value <;> rw [WP.spec_ok] <;> exact correct

end RwLogVerified.SortShapes
