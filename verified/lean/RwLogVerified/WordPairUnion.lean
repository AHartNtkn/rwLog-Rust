import RwLogVerified.WordPairRestriction

/-! # Bounded disjunctions of exact word-pair reports -/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_core alloc.vec RwLog

namespace RwLogVerified.WordPairUnion

open FiniteSource (ReadPost)
open WordAutomataSource (GroundAt)
open WordPairRestriction (ReportAt)
open WordPairSource (borrowed view_spec)

abbrev Native := word_pair_union.Report
abbrev Clause := word_pair_source.Report

/-- Each clause contributes its own relation, including its equality link. -/
def den (clauses : List PRel) : PRel := {pair | ∃ relation ∈ clauses, pair ∈ relation}

@[simp] theorem den_nil : den [] = ∅ := by
  ext pair
  simp [den]

@[simp] theorem den_singleton (relation : PRel) : den [relation] = relation := by
  ext pair
  simp [den]

theorem den_append (left right : List PRel) : den (left ++ right) = den left ∪ den right := by
  ext pair
  constructor
  · rintro ⟨relation, hm, hp⟩
    exact (List.mem_append.mp hm).elim (fun h => Or.inl ⟨relation, h, hp⟩) (fun h => Or.inr ⟨relation, h, hp⟩)
  · rintro (⟨relation, hm, hp⟩ | ⟨relation, hm, hp⟩)
    · exact ⟨relation, List.mem_append_left right hm, hp⟩
    · exact ⟨relation, List.mem_append_right left hm, hp⟩

def disjunction : List Rel → Rel
  | [] => .zero
  | clause :: rest => .or clause (disjunction rest)

theorem den_disjunction (P : Program) (clauses : List Rel) :
    P.pairs (disjunction clauses) = den (clauses.map P.pairs) := by
  induction clauses with
  | nil => exact den_nil.symm
  | cons clause rest ih =>
    change P.pairs clause ∪ P.pairs (disjunction rest) = den ([P.pairs clause] ++ rest.map P.pairs)
    rw [ih, den_append, den_singleton]

abbrev ClausesAt (nm : Option Nat → Sym) (clauses : List Clause) (relations : List PRel) : Prop :=
  List.Forall₂ (fun clause relation => ReportAt nm relation clause) clauses relations

structure UnionAt (nm : Option Nat → Sym) (relations : List PRel) (report : Native) : Prop where
  clauses : ClausesAt nm report.clauses.val relations
  capacity : report.clauses.val.length ≤ report.clause_capacity.val

/-- Formation either takes exactly the supplied clauses or returns all of them. -/
theorem from_reports_spec {nm : Option Nat → Sym} {relations : List PRel} (clauses : Vec Clause)
    (hclauses : ClausesAt nm clauses.val relations) (capacity : Usize) :
    word_pair_union.from_reports clauses capacity ⦃ result =>
      match result with
      | .Exact out => UnionAt nm relations out ∧ out.clauses = clauses ∧ out.clause_capacity = capacity
      | .ClauseLimit original => original = clauses ∧ capacity.val < clauses.val.length ⦄ := by
  unfold word_pair_union.from_reports
  dsimp only
  split
  · exact (WP.spec_ok _).mpr ⟨rfl, by scalar_tac⟩
  · exact (WP.spec_ok _).mpr ⟨⟨hclauses, by scalar_tac⟩, rfl, rfl⟩

/-- Appending one clause denotes the source union with that clause. -/
theorem append_spec {nm : Option Nat → Sym} {relations : List PRel} {relation : PRel}
    (report : Native) (clause : Clause) (hreport : UnionAt nm relations report)
    (hclause : ReportAt nm relation clause) :
    word_pair_union.Report.append report clause ⦃ result =>
      match result with
      | .Exact out => UnionAt nm (relations ++ [relation]) out ∧ out.clause_capacity = report.clause_capacity
      | .ClauseLimit original extra => original = report ∧ extra = clause ∧
          report.clauses.val.length = report.clause_capacity.val ⦄ := by
  unfold word_pair_union.Report.append
  have hcapacity := hreport.capacity
  dsimp only
  split
  · exact (WP.spec_ok _).mpr ⟨rfl, rfl, by scalar_tac⟩
  · have hpush : report.clauses.val.length < Usize.max := by scalar_tac
    step with Vec.push_spec report.clauses clause hpush as ⟨out, hout⟩
    refine ⟨?_, ?_⟩
    · change ClausesAt nm out.val (relations ++ [relation])
      rw [hout]
      exact List.rel_append hreport.clauses (.cons hclause .nil)
    · change out.val.length ≤ report.clause_capacity.val
      rw [hout]
      scalar_tac

private theorem clause_index_spec {nm : Option Nat → Sym} (clauses : Vec Clause) (relations : List PRel)
    (h : ClausesAt nm clauses.val relations) (index : Usize) (hi : index.val < clauses.val.length) :
    Vec.index_usize clauses index ⦃ out => ∃ hidx : index.val < relations.length,
      ReportAt nm relations[index.val] out ⦄ := by
  have hidx : index.val < relations.length := h.length_eq ▸ hi
  step with Vec.index_usize_spec clauses index hi as ⟨clause, hclause⟩
  refine ⟨hidx, ?_⟩
  simpa only [List.get_eq_getElem, ← hclause] using h.get hi hidx

private theorem clause_contains_spec {nm : Option Nat → Sym} {relation : PRel} (clause : Clause)
    (h : ReportAt nm relation clause) (arena : store.Store) (left right : store.TermId) (l r : GTerm)
    (hnm : Function.Injective nm) (hi : Inv arena) (hl : GroundAt nm arena left l) (hr : GroundAt nm arena right r)
    (hroom : Room arena (WordPair.containsBudget l r)) :
    word_pair_source.Report.contains clause arena left right ⦃ accepts out =>
      ReadPost arena out (WordPair.containsBudget l r) ∧ (accepts = true ↔ (l, r) ∈ relation) ⦄ := by
  unfold word_pair_source.Report.contains
  step with view_spec clause as ⟨view, hview⟩
  subst view
  refine WP.spec_mono (WordPair.contains_source_spec _ h.checked arena left right l r hnm h.alphabet hi hl hr hroom) ?_
  rintro ⟨accepts, out⟩ ⟨hread, hcontains⟩
  exact ⟨hread, h.exact.symm ▸ hcontains⟩

private theorem clause_check_spec {nm : Option Nat → Sym} {relation : PRel} (clause : Clause)
    (h : ReportAt nm relation clause) (pairCapacity : Usize) :
    word_pair_source.Report.check clause pairCapacity ⦃ result =>
      match result with
      | .Ok check => check.empty = true ↔ relation = ∅
      | .Err _ => True ⦄ := by
  unfold word_pair_source.Report.check
  step with view_spec clause as ⟨view, hview⟩
  subst view
  refine WP.spec_mono (WordPair.check_spec _ h.checked pairCapacity) ?_
  intro result hcheck
  cases result with
  | Err _ => trivial
  | Ok check => exact h.exact.symm ▸ WordPair.CheckAt.empty_iff hcheck

/-- The stored clause count times the per-clause ground-term read budget. -/
def containsBudget (report : Native) (l r : GTerm) : Nat :=
  report.clauses.val.length * WordPair.containsBudget l r

private theorem contains_loop_spec {nm : Option Nat → Sym} {relations : List PRel}
    (report : Native) (hreport : UnionAt nm relations report) (arena : store.Store)
    (left right : store.TermId) (l r : GTerm) (hnm : Function.Injective nm)
    (hl : GroundAt nm arena left l) (hr : GroundAt nm arena right r)
    (hroom : Room arena (containsBudget report l r)) (hi : Inv arena) :
    word_pair_union.Report.contains_loop report arena left right 0#usize ⦃ accepts out =>
      ReadPost arena out (containsBudget report l r) ∧ (accepts = true ↔ (l, r) ∈ den relations) ⦄ := by
  let budget := WordPair.containsBudget l r
  have hlength := hreport.clauses.length_eq
  unfold word_pair_union.Report.contains_loop
  apply loop.spec_decr_nat (fun state : store.Store × Usize => relations.length - state.2.val)
    (fun state => state.2.val ≤ relations.length ∧ ReadPost arena state.1 (state.2.val * budget) ∧
      (l, r) ∉ den (relations.take state.2.val))
  · rintro ⟨current, index⟩ ⟨hle, hread, hprefix⟩
    unfold word_pair_union.Report.contains_loop.body
    dsimp only at hle hread hprefix ⊢
    split
    · have hi' : index.val < report.clauses.val.length := by scalar_tac
      have hidx : index.val < relations.length := hlength ▸ hi'
      have hbudget : index.val * budget + budget ≤ containsBudget report l r := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right budget hi'
      have hnext : Room current budget := hread.room (hroom.mono hbudget)
      have hleft : GroundAt nm current left l := by simpa only [GroundAt, hread.nodes] using hl
      have hright : GroundAt nm current right r := by simpa only [GroundAt, hread.nodes] using hr
      simp only [Vec.index_slice_index]
      step with clause_index_spec report.clauses relations hreport.clauses index hi' as ⟨clause, _, hclause⟩
      step with clause_contains_spec clause hclause current left right l r hnm hread.inv hleft hright hnext
        as ⟨accepts, out, hstep, haccepts⟩
      have htotal := hread.trans hstep
      split
      · rename_i he
        rw [WP.spec_ok]
        exact ⟨htotal.weaken hbudget,
          fun _ => ⟨relations[index.val], List.getElem_mem hidx, haccepts.mp he⟩, fun _ => rfl⟩
      · rename_i he
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hinc⟩
        refine ⟨by omega, ?_, ?_, by omega⟩
        · rw [hinc, Nat.succ_mul]
          exact htotal
        · rw [hinc, List.take_succ_eq_append_getElem hidx, den_append, den_singleton]
          exact fun h => h.elim hprefix (fun hm => he (haccepts.mpr hm))
    · have hend : report.clauses.val.length ≤ index.val := by scalar_tac
      have he : index.val = relations.length := by omega
      have hbudget : index.val * budget ≤ containsBudget report l r := by
        exact Nat.mul_le_mul_right budget (by omega)
      rw [he, List.take_length] at hprefix
      rw [WP.spec_ok]
      exact ⟨hread.weaken hbudget, by simp [hprefix]⟩
  · exact ⟨Nat.zero_le _, ReadPost.refl arena hi _, by simp⟩

/-- The native loop tests exact source membership with bounded ground-term reads. -/
theorem contains_spec {nm : Option Nat → Sym} {relations : List PRel}
    (report : Native) (hreport : UnionAt nm relations report) (arena : store.Store)
    (left right : store.TermId) (l r : GTerm) (hnm : Function.Injective nm)
    (hi : Inv arena) (hl : GroundAt nm arena left l) (hr : GroundAt nm arena right r)
    (hroom : Room arena (containsBudget report l r)) :
    word_pair_union.Report.contains report arena left right ⦃ accepts out =>
      ReadPost arena out (containsBudget report l r) ∧ (accepts = true ↔ (l, r) ∈ den relations) ⦄ :=
  contains_loop_spec report hreport arena left right l r hnm hl hr hroom hi

private theorem check_empty_loop_spec {nm : Option Nat → Sym} {relations : List PRel}
    (report : Native) (hreport : UnionAt nm relations report) (pairCapacity : Usize) :
    word_pair_union.Report.check_empty_loop report pairCapacity none 0#usize ⦃ result =>
      match result with
      | .Ok empty => empty = true ↔ den relations = ∅
      | .Err _ => True ⦄ := by
  have hlength := hreport.clauses.length_eq
  unfold word_pair_union.Report.check_empty_loop
  apply loop.spec_decr_nat
    (fun state : Option word_automata.CapacityError × Usize => relations.length - state.2.val)
    (fun state => state.2.val ≤ relations.length ∧ (state.1 = none → den (relations.take state.2.val) = ∅))
  · rintro ⟨limited, index⟩ ⟨hle, hprefix⟩
    unfold word_pair_union.Report.check_empty_loop.body
    dsimp only at hle hprefix ⊢
    split
    · have hi' : index.val < report.clauses.val.length := by scalar_tac
      have hidx : index.val < relations.length := hlength ▸ hi'
      simp only [Vec.index_slice_index]
      step with clause_index_spec report.clauses relations hreport.clauses index hi' as ⟨clause, _, hclause⟩
      step with clause_check_spec clause hclause pairCapacity as ⟨result, hcheck⟩
      cases result with
      | Ok check =>
        dsimp only at hcheck ⊢
        split
        · rename_i he
          step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hinc⟩
          refine ⟨by omega, ?_, by omega⟩
          intro hnone
          rw [hinc, List.take_succ_eq_append_getElem hidx, den_append, den_singleton, hprefix hnone,
            hcheck.mp he, Set.empty_union]
        · rename_i he
          rw [WP.spec_ok]
          refine ⟨by simp, ?_⟩
          intro h
          exfalso
          apply he
          apply hcheck.mpr
          apply Set.eq_empty_of_subset_empty
          intro pair hp
          have hm : pair ∈ den relations := ⟨relations[index.val], List.getElem_mem hidx, hp⟩
          rwa [h] at hm
      | Err error =>
        dsimp only
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hinc⟩
        exact ⟨by omega, by simp, by omega⟩
    · have hend : report.clauses.val.length ≤ index.val := by scalar_tac
      have he : index.val = relations.length := by omega
      cases limited with
      | none =>
        rw [WP.spec_ok]
        constructor
        · intro _
          simpa only [he, List.take_length] using hprefix rfl
        · intro _
          rfl
      | some _ => exact (WP.spec_ok _).mpr trivial
  · exact ⟨Nat.zero_le _, by simp⟩

/-- A decisive sparse check agrees with semantic union emptiness. -/
theorem check_empty_spec {nm : Option Nat → Sym} {relations : List PRel}
    (report : Native) (hreport : UnionAt nm relations report) (pairCapacity : Usize) :
    word_pair_union.Report.check_empty report pairCapacity ⦃ result =>
      match result with
      | .Ok empty => empty = true ↔ den relations = ∅
      | .Err _ => True ⦄ :=
  check_empty_loop_spec report hreport pairCapacity

theorem contains_disjunction_spec {nm : Option Nat → Sym}
    (P : Program) (clauses : List Rel) (report : Native) (hreport : UnionAt nm (clauses.map P.pairs) report)
    (arena : store.Store) (left right : store.TermId) (l r : GTerm) (hnm : Function.Injective nm)
    (hi : Inv arena) (hl : GroundAt nm arena left l) (hr : GroundAt nm arena right r)
    (hroom : Room arena (containsBudget report l r)) :
    word_pair_union.Report.contains report arena left right ⦃ accepts out =>
      ReadPost arena out (containsBudget report l r) ∧ (accepts = true ↔ (l, r) ∈ P.pairs (disjunction clauses)) ⦄ := by
  rw [den_disjunction]
  exact contains_spec report hreport arena left right l r hnm hi hl hr hroom

theorem check_empty_disjunction_spec {nm : Option Nat → Sym}
    (P : Program) (clauses : List Rel) (report : Native) (hreport : UnionAt nm (clauses.map P.pairs) report)
    (pairCapacity : Usize) :
    word_pair_union.Report.check_empty report pairCapacity ⦃ result =>
      match result with
      | .Ok empty => empty = true ↔ P.pairs (disjunction clauses) = ∅
      | .Err _ => True ⦄ := by
  rw [den_disjunction]
  exact check_empty_spec report hreport pairCapacity

end RwLogVerified.WordPairUnion
