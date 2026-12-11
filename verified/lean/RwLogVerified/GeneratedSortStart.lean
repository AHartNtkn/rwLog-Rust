import RwLog.SpanLayer.Sorts
import RwLogVerified.SortSynthesis
import RwLogVerified.SortWellFormedNative

/-!
# Search startup with generated source sort evidence

One structural check creates the ordinary cursor. A generated grade for the
only declared sort decides the remaining well-formedness condition.
-/

open Aeneas Aeneas.Std Result RwLog rwlog_core

namespace RwLogVerified.GeneratedSortStart

open RwLog.Optimized
open RwLog.Optimized.SortAutomata (ValidSet declared wellFormed_iff_declared_subsets)
open RwLog.Optimized.TreeAutomata.CardinalityCertificate (grade_admissible)
open SourceValidation (DenseProgramAt checkBudget)
open SortMutualAutomata (Decl decoded)
open SortDecision (SortsAt symbol decodeDeclaration)
open TreeCardinalityNative (decodeGrade)

variable {nm : Option Nat → Sym} {names : Nat → Name}

/-- A one-name declaration table has only the unrestricted and one-name
intersections to check. -/
theorem single_name_wellFormed (sorts : Sorts) (key : Name) (hNames : declared sorts = {key}) :
    sorts.WellFormed ↔ ValidSet {term | sorts.Mem key term} := by
  rw [wellFormed_iff_declared_subsets, hNames]
  constructor
  · intro h
    simpa using h {key} (by simp)
  · intro hGrade keys hKeys
    rcases Finset.subset_singleton_iff.mp (Finset.mem_powerset.mp hKeys) with hk | hk
    · subst keys
      have he : {term | ∀ memberName ∈ (∅ : Finset Name), sorts.Mem memberName term} = Set.univ := by ext; simp
      rw [he]
      exact .inr (.inr GTerm.univ_infinite)
    · subst keys
      simpa using hGrade

private theorem grade_wellFormed (sorts : Sorts) (key : U32) (grade : tree_cardinality.Grade)
    (hNames : declared sorts = {symbol nm key}) (hGrade : SortSynthesis.NameGrade nm sorts key grade) :
    sorts.WellFormed ↔ grade ≠ .FiniteMany := by
  rw [single_name_wellFormed sorts (symbol nm key) hNames, grade_admissible hGrade]
  cases grade <;> simp [decodeGrade]

def ClassifiedCursor (sorts : Sorts) (cursor : search.Search) : sort_generated_start.Startup → Prop
  | .Ready kept => kept = cursor ∧ sorts.WellFormed
  | .IllFormed kept => kept = cursor ∧ ¬ sorts.WellFormed
  | .Declined kept _ => kept = cursor
  | .Invalid _ => False

private theorem classify_start_spec (hnm : Function.Injective nm) (cursor : search.Search)
    (sorts : Slice Decl) (budget : sort_synthesis.Budget) :
    sort_generated_start.classify_start cursor sorts budget ⦃ out =>
      ClassifiedCursor (decoded nm sorts.val) cursor out ⦄ := by
  unfold sort_generated_start.classify_start
  dsimp only
  split
  · exact (WP.spec_ok _).mpr rfl
  · have hlen : sorts.val.length = 1 := by scalar_tac
    have hidx : (0#usize).val < sorts.val.length := by scalar_tac
    step with Slice.index_usize_spec sorts 0#usize hidx as ⟨decl, hdecl⟩
    obtain ⟨sole, hOnly⟩ := List.length_eq_one_iff.mp hlen
    have he : decl = sole := by simpa [hOnly] using hdecl
    have hList : sorts.val = [decl] := he.symm ▸ hOnly
    have hNames : declared (decoded nm sorts.val) = {symbol nm decl.name} := by
      simp [hList, declared, decoded, decodeDeclaration]
    step with SortSynthesis.classify_single_exclusion_spec hnm cursor sorts decl.name budget
      as ⟨out, hout⟩
    cases out with
    | Refused kept reason => exact (WP.spec_ok _).mpr hout.1
    | Exact kept grade =>
      have hGrade := grade_wellFormed (decoded nm sorts.val) decl.name grade hNames hout.2
      cases grade with
      | Empty => exact (WP.spec_ok _).mpr ⟨hout.1, hGrade.mpr (by simp)⟩
      | One => exact (WP.spec_ok _).mpr ⟨hout.1, hGrade.mpr (by simp)⟩
      | FiniteMany => exact (WP.spec_ok _).mpr ⟨hout.1, fun h => hGrade.mp h rfl⟩
      | Infinite => exact (WP.spec_ok _).mpr ⟨hout.1, hGrade.mpr (by simp)⟩

structure OrdinaryCursor (nm : Option Nat → Sym) (names : Nat → Name)
    (P : Program) (q : Rel) (query : eval.Expr) (session : eval.Unfolding) (cursor : search.Search) : Prop where
  snapshot : ValidationSnapshot nm names P q query session cursor.unfolding
  stateAt : SearchAt nm names P q cursor
  query_eq : cursor.query = query
  depth_zero : cursor.depth.val = 0
  structural : Validation.structural P q = true

def StartedAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel)
    (query : eval.Expr) (session : eval.Unfolding) : sort_generated_start.Startup → Prop
  | .Ready cursor => OrdinaryCursor nm names P q query session cursor ∧ P.WellFormed q
  | .IllFormed cursor => OrdinaryCursor nm names P q query session cursor ∧ ¬ P.sorts.WellFormed
  | .Declined cursor _ => OrdinaryCursor nm names P q query session cursor
  | .Invalid next => ValidationSnapshot nm names P q query session next ∧ Validation.structural P q ≠ true

/-- Structural validation runs once. A generated certificate refusal
preserves its ordinary cursor and the source query at depth zero. -/
theorem start_single_exclusion_spec (hnm : Function.Injective nm) (session : eval.Unfolding)
    (P : Program) (q : Rel) (query : eval.Expr) (sorts : Slice Decl) (budget : sort_synthesis.Budget)
    (hs : SortsAt nm sorts P.sorts) (hSession : UnfoldingAt nm names P session)
    (hd : DenseProgramAt nm names session.arena session.definitions.deref P)
    (hq : ExprAt nm names session.arena query q) (hr : Room session.arena (checkBudget P q)) :
    sort_generated_start.start_single_exclusion session query sorts budget ⦃ out =>
      StartedAt nm names P q query session out ⦄ := by
  unfold sort_generated_start.start_single_exclusion
  step with search_new_checked_spec hnm session P q query hSession hd hq hr as ⟨initialized, hInit⟩
  cases initialized with
  | Invalid next =>
    exact (WP.spec_ok _).mpr ⟨hInit.snapshot, fun h => hInit.ready.mpr h⟩
  | Ready cursor =>
    have hStructural : Validation.structural P q = true := hInit.ready.mp trivial
    obtain ⟨hCursor, hQuery, hDepth⟩ := hInit.start
    have hOrdinary : OrdinaryCursor nm names P q query session cursor :=
      ⟨hInit.snapshot, hCursor, hQuery, hDepth, hStructural⟩
    refine WP.spec_mono (classify_start_spec hnm cursor sorts budget) ?_
    intro out hOut
    change decoded nm sorts.val = P.sorts at hs
    have h : ClassifiedCursor P.sorts cursor out := hs ▸ hOut
    cases out with
    | Ready kept =>
      obtain ⟨rfl, hSorts⟩ := h
      exact ⟨hOrdinary, (Validation.wellFormed_iff P q).mpr ⟨hStructural, hSorts⟩⟩
    | IllFormed kept =>
      obtain ⟨rfl, hSorts⟩ := h
      exact ⟨hOrdinary, hSorts⟩
    | Declined kept reason => exact h.symm ▸ hOrdinary
    | Invalid next => exact False.elim h

def Ready : sort_generated_start.Startup → Prop
  | .Ready _ => True
  | _ => False

def Decided : sort_generated_start.Startup → Prop
  | .Declined _ _ => False
  | _ => True

theorem ready_iff_wellFormed {P : Program} {q : Rel} {query : eval.Expr} {session : eval.Unfolding}
    {out : sort_generated_start.Startup} (h : StartedAt nm names P q query session out) (decided : Decided out) :
    Ready out ↔ P.WellFormed q := by
  cases out with
  | Ready cursor => exact ⟨fun _ => h.2, fun _ => trivial⟩
  | IllFormed cursor => exact ⟨False.elim, fun hw => h.2 ((Validation.wellFormed_iff P q).mp hw).2⟩
  | Invalid snapshot => exact ⟨False.elim, fun hw => h.2 ((Validation.wellFormed_iff P q).mp hw).1⟩
  | Declined cursor reason => exact False.elim decided

def SuppliedAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel)
    (query : eval.Expr) (session : eval.Unfolding) : sort_wellformed.Startup → Prop
  | .Checked out => CheckedSearchInit nm names P q query session (P.WellFormed q) out
  | .IllFormed kept keptQuery => kept = session ∧ keptQuery = query ∧ ¬ P.sorts.WellFormed
  | .Declined kept keptQuery _ => kept = session ∧ keptQuery = query

def SuppliedReady : sort_wellformed.Startup → Prop
  | .Checked out => out.isReady
  | _ => False

def SuppliedDecided : sort_wellformed.Startup → Prop
  | .Declined _ _ _ => False
  | _ => True

theorem supplied_operation_spec (hnm : Function.Injective nm) (session : eval.Unfolding)
    (P : Program) (q : Rel) (query : eval.Expr) (sorts : Slice Decl)
    (certificate : sort_wellformed.Certificate) (limits : sort_wellformed.Limits)
    (hs : SortsAt nm sorts P.sorts) (hSession : UnfoldingAt nm names P session)
    (hd : DenseProgramAt nm names session.arena session.definitions.deref P)
    (hq : ExprAt nm names session.arena query q) (hr : Room session.arena (checkBudget P q)) :
    sort_wellformed.start session query sorts certificate limits ⦃ out =>
      SuppliedAt nm names P q query session out ⦄ :=
  SortWellFormedNative.start_spec hnm session query sorts certificate limits P q hs hSession hd hq hr

/-- The generated and supplied-certificate startup paths agree on readiness
when both provide a decision. -/
theorem ready_parity {P : Program} {q : Rel} {query : eval.Expr} {session : eval.Unfolding}
    {generated : sort_generated_start.Startup} {supplied : sort_wellformed.Startup}
    (hg : StartedAt nm names P q query session generated) (hs : SuppliedAt nm names P q query session supplied)
    (generatedDecided : Decided generated) (suppliedDecided : SuppliedDecided supplied) :
    Ready generated ↔ SuppliedReady supplied := by
  refine (ready_iff_wellFormed hg generatedDecided).trans ?_
  cases supplied with
  | Checked out => exact hs.ready.symm
  | IllFormed kept keptQuery => exact ⟨fun hw => hs.2.2 ((Validation.wellFormed_iff P q).mp hw).2, False.elim⟩
  | Declined kept keptQuery reason => exact False.elim suppliedDecided

end RwLogVerified.GeneratedSortStart
