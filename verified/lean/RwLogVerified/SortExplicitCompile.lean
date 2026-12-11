import RwLogVerified.SortSynthesis

/-!
# Native generation for mutually recursive explicit sorts

The compiler reads the two declarations and builds a finite product of
constructor head, capped application arity, and child-membership flags.
The source checker validates the generated transition rows before the
ordinary cursor receives a grade.
-/

open Aeneas Aeneas.Std Result ControlFlow RwLog rwlog_core alloc.vec

namespace RwLogVerified.SortExplicitCompile

open SortMutualAutomata (Decl Candidate decoded)
open SortSynthesis (AttemptAt)
open SortDecision (SortsAt)

variable {nm : Option Nat → Sym} {names : Nat → Name}

private theorem unary_child_spec (row : sort_decision.Case) (expected : U32) :
    sort_explicit_compile.unary_child row expected ⦃ out => out = true ↔ row.children.val = [some expected] ⦄ := by
  unfold sort_explicit_compile.unary_child
  dsimp only
  split
  · rename_i hWrong
    have hne : row.children.val.length ≠ 1 := by scalar_tac
    have h : row.children.val ≠ [some expected] := by intro he; apply hne; rw [he]; rfl
    exact (WP.spec_ok _).mpr (by simp [h])
  · have hlen : row.children.val.length = 1 := by scalar_tac
    have hidx : (0#usize).val < row.children.val.length := by rw [hlen]; decide
    step with Vec.index_usize_spec row.children 0#usize hidx as ⟨child, hChild⟩
    obtain ⟨sole, hs⟩ := List.length_eq_one_iff.mp hlen
    have hlist : row.children.val = [child] := by
      have h : child = sole := by simpa [hs] using hChild
      exact h.symm ▸ hs
    cases child with
    | none => exact (WP.spec_ok _).mpr (by simp [hlist])
    | some key => exact (WP.spec_ok _).mpr (by simp [hlist])

private theorem ascending_total (left right : U32) :
    sort_explicit_compile.ascending left right ⦃ _ => True ⦄ := by
  unfold sort_explicit_compile.ascending
  split <;> exact (WP.spec_ok _).mpr trivial

private theorem roots_total (first second : sort_explicit_compile.Cases) :
    sort_explicit_compile.roots first second ⦃ _ => True ⦄ := by
  unfold sort_explicit_compile.roots
  step with ascending_total first.atom first.unary as ⟨a0, a1⟩
  step with ascending_total second.atom second.unary as ⟨b0, b1⟩
  step with ascending_total a0 b0 as ⟨lower, c⟩
  step with ascending_total a1 b1 as ⟨d, upper⟩
  step with ascending_total c d as ⟨middleA, middleB⟩
  split
  · exact (WP.spec_ok _).mpr trivial
  · split
    · exact (WP.spec_ok _).mpr trivial
    · split <;> exact (WP.spec_ok _).mpr trivial

private theorem code_total (roots : sort_explicit_compile.Roots) (root : Usize) :
    sort_explicit_compile.code roots root ⦃ _ => True ⦄ := by
  unfold sort_explicit_compile.code
  split <;> exact (WP.spec_ok _).mpr trivial

private theorem flag_total (input : sort_explicit_compile.State) (first : Bool) :
    sort_explicit_compile.flag input first ⦃ _ => True ⦄ := by
  cases first <;> exact (WP.spec_ok _).mpr trivial

def StateBounds (input : sort_explicit_compile.State) : Prop := input.root.val < 5 ∧ input.arity.val < 3

private theorem state_spec (index : Usize) (hi : index.val < 60) :
    sort_explicit_compile.state index ⦃ out => StateBounds out ⦄ := by
  unfold sort_explicit_compile.state
  step with Usize.div_spec index (y := 12#usize) (by decide) as ⟨root, hroot⟩
  step with Usize.rem_spec index (y := 12#usize) (by decide) as ⟨r, hr⟩
  step with Usize.div_spec r (y := 4#usize) (by decide) as ⟨arity, harity⟩
  step with Usize.rem_spec index (y := 4#usize) (by decide) as ⟨firstBit, hfirstBit⟩
  step with Usize.rem_spec index (y := 2#usize) (by decide) as ⟨secondBit, hsecondBit⟩
  have hRoot : root.val < 5 := by
    rw [hroot]
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < (12#usize).val)).mpr hi
  have hR : r.val < 12 := by rw [hr]; exact Nat.mod_lt _ (by decide)
  have hArity : arity.val < 3 := by
    rw [harity]
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < (4#usize).val)).mpr hR
  exact ⟨hRoot, hArity⟩

private theorem member_total (cases : sort_explicit_compile.Cases) (roots : sort_explicit_compile.Roots)
    (input : sort_explicit_compile.State) (needsFirst : Bool) :
    sort_explicit_compile.member cases roots input needsFirst ⦃ _ => True ⦄ := by
  unfold sort_explicit_compile.member
  step with code_total roots input.root as ⟨found⟩
  cases found with
  | none => exact (WP.spec_ok _).mpr trivial
  | some value =>
    repeat' first | split | exact (WP.spec_ok _).mpr trivial | exact flag_total input needsFirst

private theorem cases_total (row : Decl) (other : U32) :
    sort_explicit_compile.cases row other ⦃ _ => True ⦄ := by
  unfold sort_explicit_compile.cases
  dsimp only
  split
  · exact (WP.spec_ok _).mpr trivial
  · split
    · exact (WP.spec_ok _).mpr trivial
    · have hlen : row.cases.val.length = 2 := by scalar_tac
      have h0 : (0#usize).val < row.cases.val.length := by rw [hlen]; decide
      have h1 : (1#usize).val < row.cases.val.length := by rw [hlen]; decide
      step with Vec.index_usize_spec row.cases 0#usize h0 as ⟨first, hf⟩
      step with Vec.index_usize_spec row.cases 1#usize h1 as ⟨second, hs⟩
      repeat' first
      | split
      | exact (WP.spec_ok _).mpr trivial
      | step with Vec.is_empty.spec first.children
      | step with Vec.is_empty.spec second.children
      | step with unary_child_spec first other
      | step with unary_child_spec second other

private theorem recognize_total (sorts : Slice Decl) : sort_explicit_compile.recognize sorts ⦃ _ => True ⦄ := by
  unfold sort_explicit_compile.recognize
  dsimp only
  split
  · exact (WP.spec_ok _).mpr trivial
  · have hlen : sorts.val.length = 2 := by scalar_tac
    have h0 : (0#usize).val < sorts.val.length := by rw [hlen]; decide
    have h1 : (1#usize).val < sorts.val.length := by rw [hlen]; decide
    step with Slice.index_usize_spec sorts 0#usize h0 as ⟨first, hf⟩
    step with Slice.index_usize_spec sorts 1#usize h1 as ⟨second, hs⟩
    split
    · exact (WP.spec_ok _).mpr trivial
    · step with cases_total first second.name as ⟨a⟩
      cases a with
      | none => exact (WP.spec_ok _).mpr trivial
      | some row =>
        step with cases_total second first.name as ⟨b⟩
        cases b <;> exact (WP.spec_ok _).mpr trivial

private theorem transition_spec (fragment : sort_explicit_compile.Fragment) (roots : sort_explicit_compile.Roots)
    (left right : sort_explicit_compile.State) (hl : StateBounds left) :
    sort_explicit_compile.transition fragment roots left right ⦃ out => out.val < 60 ⦄ := by
  unfold sort_explicit_compile.transition
  have selected (cases : sort_explicit_compile.Cases) (use : Bool) (needsFirst : Bool) :
      (if use then sort_explicit_compile.member cases roots right needsFirst else ok false) ⦃ _ => True ⦄ := by
    cases use
    · exact (WP.spec_ok _).mpr trivial
    · exact member_total cases roots right needsFirst
  have firstMember : (if left.first then do
      let accepted ← sort_explicit_compile.member fragment.first roots right false
      ok (fragment, accepted)
    else ok (fragment, false)) ⦃ _ => True ⦄ := by
    split
    · step with member_total fragment.first roots right false as ⟨accepted⟩
    · exact (WP.spec_ok _).mpr trivial
  have pair :
      (if left.arity = 0#usize then do
        let (current, first) ← if left.first then do
          let accepted ← sort_explicit_compile.member fragment.first roots right false
          ok (fragment, accepted)
        else ok (fragment, false)
        let second ← if left.second then sort_explicit_compile.member current.second roots right true else ok false
        ok (first, second)
      else ok (left.first, left.second)) ⦃ _ => True ⦄ := by
    split
    · step with firstMember as ⟨current, first⟩
      step with selected current.second left.second true as ⟨second⟩
    · exact (WP.spec_ok _).mpr trivial
  step with pair as ⟨first, second⟩
  have arityStep : (if left.arity < 2#usize then left.arity + 1#usize else ok 2#usize)
      ⦃ arity => arity.val ≤ 2 ⦄ := by
    split
    · have h : left.arity.val < 2 := by scalar_tac
      step with Usize.add_spec (x := left.arity) (y := 1#usize) (by scalar_tac) as ⟨arity, ha⟩
      scalar_tac
    · exact (WP.spec_ok _).mpr (by decide)
  step with arityStep as ⟨arity, hArity⟩
  have firstStep : (if first then ok 2#usize else ok 0#usize) ⦃ bit => bit.val ≤ 2 ⦄ := by
    split <;> exact (WP.spec_ok _).mpr (by decide)
  have secondStep : (if second then ok 1#usize else ok 0#usize) ⦃ bit => bit.val ≤ 1 ⦄ := by
    split <;> exact (WP.spec_ok _).mpr (by decide)
  step with firstStep as ⟨firstBit, hFirst⟩
  step with secondStep as ⟨secondBit, hSecond⟩
  have hRoot : left.root.val < 5 := hl.1
  step with Usize.mul_spec (x := left.root) (y := 12#usize) (by scalar_tac) as ⟨root, hroot⟩
  step with Usize.mul_spec (x := arity) (y := 4#usize) (by scalar_tac) as ⟨base, hbase⟩
  step with Usize.add_spec (x := root) (y := base) (by scalar_tac) as ⟨index, hindex⟩
  step with Usize.add_spec (x := index) (y := firstBit) (by scalar_tac) as ⟨index', hindex'⟩
  step with Usize.add_spec (x := index') (y := secondBit) (by scalar_tac) as ⟨out, hout⟩
  scalar_tac

private theorem width_value : sort_explicit_compile.WIDTH.val = 60 := by
  unfold sort_explicit_compile.WIDTH
  rfl

private theorem cells_spec : sort_explicit_compile.CELLS ⦃ cells => cells.val = 3600 ⦄ := by
  unfold sort_explicit_compile.CELLS
  have hwidth := width_value
  step with Usize.mul_spec (x := sort_explicit_compile.WIDTH) (y := sort_explicit_compile.WIDTH) (by scalar_tac)
    as ⟨cells, hc⟩
  simpa [hwidth] using hc

private theorem shapes_loop_spec (rows : Vec sort_automata.Shape) (index : Usize)
    (hi : index.val ≤ 60) (hr : rows.val.length = index.val) :
    sort_explicit_compile.shapes_loop rows index ⦃ out => out.val.length = 60 ⦄ := by
  unfold sort_explicit_compile.shapes_loop
  apply loop.spec_decr_nat (fun x : Vec sort_automata.Shape × Usize => 60 - x.2.val)
    (fun x => x.2.val ≤ 60 ∧ x.1.val.length = x.2.val)
  · rintro ⟨rows, index⟩ ⟨hi, hr⟩
    unfold sort_explicit_compile.shapes_loop.body
    dsimp only at hi hr ⊢
    have hwidth := width_value
    split
    · have hidx : index.val < 60 := by scalar_tac
      step with state_spec index hidx as ⟨input, hinput⟩
      step with Vec.push_spec rows _ (by scalar_tac) as ⟨out, hout⟩
      step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
      rw [hout, List.length_append, List.length_singleton]
      exact ⟨by omega, by omega, by omega⟩
    · exact (WP.spec_ok _).mpr (by scalar_tac)
  · exact ⟨hi, hr⟩

private theorem shapes_spec : sort_explicit_compile.shapes ⦃ out => out.val.length = 60 ⦄ := by
  unfold sort_explicit_compile.shapes
  exact shapes_loop_spec (Vec.new sort_automata.Shape) 0#usize (by decide) (by simp [Vec.new])

private theorem applications_loop_spec (fragment : sort_explicit_compile.Fragment) (roots : sort_explicit_compile.Roots)
    (rows : Vec Usize) (index : Usize) (hi : index.val ≤ 3600) (hr : rows.val.length = index.val) :
    sort_explicit_compile.applications_loop fragment roots rows index ⦃ out => out.val.length = 3600 ⦄ := by
  unfold sort_explicit_compile.applications_loop
  apply loop.spec_decr_nat (fun x : Vec Usize × Usize => 3600 - x.2.val)
    (fun x => x.2.val ≤ 3600 ∧ x.1.val.length = x.2.val)
  · rintro ⟨rows, index⟩ ⟨hi, hr⟩
    unfold sort_explicit_compile.applications_loop.body
    dsimp only at hi hr ⊢
    have hwidth := width_value
    step with cells_spec as ⟨cells, hcells⟩
    have hpos : 0 < sort_explicit_compile.WIDTH.val := by rw [hwidth]; decide
    split
    · have hidx : index.val < 3600 := by scalar_tac
      step with Usize.div_spec index (y := sort_explicit_compile.WIDTH) (Nat.ne_of_gt hpos) as ⟨leftIndex, hLeft⟩
      have hl : leftIndex.val < 60 := by
        rw [hLeft]
        apply (Nat.div_lt_iff_lt_mul hpos).mpr
        simpa [hwidth] using hidx
      step with state_spec leftIndex hl as ⟨left, hLeftState⟩
      step with Usize.rem_spec index (y := sort_explicit_compile.WIDTH) (Nat.ne_of_gt hpos) as ⟨rightIndex, hRight⟩
      have hr' : rightIndex.val < 60 := by rw [hRight, ← hwidth]; exact Nat.mod_lt _ hpos
      step with state_spec rightIndex hr' as ⟨right, hRightState⟩
      step with transition_spec fragment roots left right hLeftState as ⟨target, hTarget⟩
      step with Vec.push_spec rows target (by scalar_tac) as ⟨out, hout⟩
      step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
      rw [hout, List.length_append, List.length_singleton]
      exact ⟨by omega, by omega, by omega⟩
    · exact (WP.spec_ok _).mpr (by scalar_tac)
  · exact ⟨hi, hr⟩

private theorem applications_spec (fragment : sort_explicit_compile.Fragment) (roots : sort_explicit_compile.Roots) :
    sort_explicit_compile.applications fragment roots ⦃ out => out.val.length = 3600 ⦄ := by
  unfold sort_explicit_compile.applications
  exact applications_loop_spec fragment roots (Vec.new Usize) 0#usize (by decide) (by simp [Vec.new])

private theorem column_loop_spec (cases : sort_explicit_compile.Cases) (roots : sort_explicit_compile.Roots)
    (needsFirst : Bool) (passed members : Vec Bool) (index : Usize) (hi : index.val ≤ 60)
    (hp : passed.val.length = 2 * index.val) (hm : members.val.length = index.val) :
    sort_explicit_compile.column_loop cases roots needsFirst passed members index ⦃ out =>
      out.1.val.length = 120 ∧ out.2.val.length = 60 ⦄ := by
  unfold sort_explicit_compile.column_loop
  apply loop.spec_decr_nat (fun x : Vec Bool × Vec Bool × Usize => 60 - x.2.2.val)
    (fun x => x.2.2.val ≤ 60 ∧ x.1.val.length = 2 * x.2.2.val ∧ x.2.1.val.length = x.2.2.val)
  · rintro ⟨passed, members, index⟩ ⟨hi, hp, hm⟩
    unfold sort_explicit_compile.column_loop.body
    dsimp only at hi hp hm ⊢
    have hwidth := width_value
    split
    · have hidx : index.val < 60 := by scalar_tac
      step with state_spec index hidx as ⟨input, hinput⟩
      step with flag_total input needsFirst as ⟨prefixBit⟩
      have ordered : (if cases.atom_first then ok (true, prefixBit) else ok (prefixBit, true)) ⦃ _ => True ⦄ := by
        split <;> exact (WP.spec_ok _).mpr trivial
      step with ordered as ⟨first, second⟩
      step with Vec.push_spec passed first (by scalar_tac) as ⟨p, hp'⟩
      have hLen : p.val.length = passed.val.length + 1 := by simp [hp']
      step with Vec.push_spec p second (by scalar_tac) as ⟨p', hp''⟩
      step with member_total cases roots input needsFirst as ⟨accepted⟩
      step with Vec.push_spec members accepted (by scalar_tac) as ⟨out, hout⟩
      step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
      have hPassed : p'.val.length = 2 * next.val := by
        rw [hp'', List.length_append, List.length_singleton, hLen, hp, hn]
        omega
      have hMembers : out.val.length = next.val := by
        rw [hout, List.length_append, List.length_singleton, hm, hn]
      exact ⟨by omega, hPassed, hMembers, by omega⟩
    · have he : index.val = 60 := by scalar_tac
      have hp' : passed.val.length = 120 := by rw [hp, he]
      exact (WP.spec_ok _).mpr ⟨hp', hm.trans he⟩
  · exact ⟨hi, hp, hm⟩

private theorem column_spec (cases : sort_explicit_compile.Cases) (roots : sort_explicit_compile.Roots)
    (needsFirst : Bool) : sort_explicit_compile.column cases roots needsFirst ⦃ out =>
      out.passed.val.length = 120 ∧ out.member.val.length = 60 ⦄ := by
  unfold sort_explicit_compile.column
  step with column_loop_spec cases roots needsFirst (Vec.new Bool) (Vec.new Bool) 0#usize (by decide)
    (by simp [Vec.new]) (by simp [Vec.new]) as ⟨passed, members, hp, hm⟩
  exact ⟨hp, hm⟩

private theorem mask_loop_spec (fragment : sort_explicit_compile.Fragment) (roots : sort_explicit_compile.Roots)
    (query : U32) (rows : Vec Bool) (index : Usize) (hi : index.val ≤ 60) (hr : rows.val.length = index.val) :
    sort_explicit_compile.mask_loop fragment roots query rows index ⦃ out => out.val.length = 60 ⦄ := by
  unfold sort_explicit_compile.mask_loop
  apply loop.spec_decr_nat (fun x : Vec Bool × Usize => 60 - x.2.val)
    (fun x => x.2.val ≤ 60 ∧ x.1.val.length = x.2.val)
  · rintro ⟨rows, index⟩ ⟨hi, hr⟩
    unfold sort_explicit_compile.mask_loop.body
    dsimp only at hi hr ⊢
    have hwidth := width_value
    split
    · have hidx : index.val < 60 := by scalar_tac
      step with state_spec index hidx as ⟨input, hInput⟩
      have mask : (if query = fragment.first_name then sort_explicit_compile.member fragment.first roots input false
        else if query = fragment.second_name then sort_explicit_compile.member fragment.second roots input true
        else ok false) ⦃ _ => True ⦄ := by
        split
        · exact member_total fragment.first roots input false
        · split
          · exact member_total fragment.second roots input true
          · exact (WP.spec_ok _).mpr trivial
      step with mask as ⟨allowed⟩
      step with Vec.push_spec rows allowed (by scalar_tac) as ⟨out, hout⟩
      step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
      rw [hout, List.length_append, List.length_singleton]
      exact ⟨by omega, by omega, by omega⟩
    · exact (WP.spec_ok _).mpr (by scalar_tac)
  · exact ⟨hi, hr⟩

private theorem mask_spec (fragment : sort_explicit_compile.Fragment) (roots : sort_explicit_compile.Roots)
    (query : U32) : sort_explicit_compile.mask fragment roots query ⦃ out => out.val.length = 60 ⦄ := by
  unfold sort_explicit_compile.mask
  exact mask_loop_spec fragment roots query (Vec.new Bool) 0#usize (by decide) (by simp [Vec.new])

private theorem defaults_loop_spec (rows : Vec Bool) (index : Usize) (hi : index.val ≤ 60)
    (hr : rows.val.length = index.val) :
    sort_explicit_compile.neutral_defaults_loop rows index ⦃ out => out.val.length = 60 ⦄ := by
  unfold sort_explicit_compile.neutral_defaults_loop
  apply loop.spec_decr_nat (fun x : Vec Bool × Usize => 60 - x.2.val)
    (fun x => x.2.val ≤ 60 ∧ x.1.val.length = x.2.val)
  · rintro ⟨rows, index⟩ ⟨hi, hr⟩
    unfold sort_explicit_compile.neutral_defaults_loop.body
    dsimp only at hi hr ⊢
    have hwidth := width_value
    split
    · have hidx : index.val < 60 := by scalar_tac
      step with Vec.push_spec rows true (by scalar_tac) as ⟨out, hout⟩
      step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
      rw [hout, List.length_append, List.length_singleton]
      exact ⟨by omega, by omega, by omega⟩
    · exact (WP.spec_ok _).mpr (by scalar_tac)
  · exact ⟨hi, hr⟩

private theorem defaults_spec : sort_explicit_compile.neutral_defaults ⦃ out => out.uniform.val.length = 60 ⦄ := by
  unfold sort_explicit_compile.neutral_defaults
  step with defaults_loop_spec (Vec.new Bool) 0#usize (by decide) (by simp [Vec.new]) as ⟨out, hout⟩
  exact hout

/-- Generated tables use the actual declarations in the unchanged native
source checker. Every result retains the original search cursor. -/
theorem classify_mutual_spec (hnm : Function.Injective nm) (cursor : search.Search) (sorts : Slice Decl)
    (query : U32) (budget : sort_synthesis.Budget) :
    sort_explicit_compile.classify_mutual cursor sorts query budget ⦃ result =>
      AttemptAt nm (decoded nm sorts.val) query cursor result ⦄ := by
  unfold sort_explicit_compile.classify_mutual
  step with recognize_total sorts as ⟨matched⟩
  cases matched with
  | none => exact (WP.spec_ok _).mpr ⟨rfl, trivial⟩
  | some fragment =>
    step with roots_total fragment.first fragment.second as ⟨found⟩
    cases found with
    | none => exact (WP.spec_ok _).mpr ⟨rfl, trivial⟩
    | some roots =>
      change (if budget.table.states < sort_explicit_compile.WIDTH then _ else _) ⦃ _ ⦄
      split
      · exact (WP.spec_ok _).mpr ⟨rfl, trivial⟩
      · step with cells_spec as ⟨cells, hcells⟩
        split
        · exact (WP.spec_ok _).mpr ⟨rfl, trivial⟩
        · split
          · exact (WP.spec_ok _).mpr ⟨rfl, trivial⟩
          · split
            · exact (WP.spec_ok _).mpr ⟨rfl, trivial⟩
            · split
              · exact (WP.spec_ok _).mpr ⟨rfl, trivial⟩
              · split
                · exact (WP.spec_ok _).mpr ⟨rfl, trivial⟩
                · step with shapes_spec as ⟨shapes, hShapes⟩
                  step with applications_spec fragment roots as ⟨apps, hApps⟩
                  step with mask_spec fragment roots query as ⟨mask, hMask⟩
                  step with column_spec fragment.first roots false as ⟨first, hFirst⟩
                  step with column_spec fragment.second roots true as ⟨second, hSecond⟩
                  step with defaults_spec as ⟨defaultsA, hDefaultA⟩
                  simp only [lift, bind_ok]
                  exact SortSynthesis.classify_spec hnm cursor sorts query _ _ budget

/-- Classifying the actual program's explicit declaration table preserves its
original represented cursor even when compilation or a resource cap declines. -/
theorem classify_mutual_program_spec (hnm : Function.Injective nm) (cursor : search.Search) (sorts : Slice Decl)
    (query : U32) (budget : sort_synthesis.Budget) (P : Program) (q : Rel)
    (hs : SortsAt nm sorts P.sorts) (hc : SearchAt nm names P q cursor) :
    sort_explicit_compile.classify_mutual cursor sorts query budget ⦃ result =>
      AttemptAt nm P.sorts query cursor result ∧ SearchAt nm names P q (SortSynthesis.retained result) ⦄ := by
  refine WP.spec_mono (classify_mutual_spec hnm cursor sorts query budget) ?_
  intro result hresult
  change decoded nm sorts.val = P.sorts at hs
  exact ⟨hs ▸ hresult, hresult.1.symm ▸ hc⟩

end RwLogVerified.SortExplicitCompile
