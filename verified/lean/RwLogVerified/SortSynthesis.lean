import RwLogVerified.SortReachable
import RwLogVerified.ProductiveOrigins
import RwLogVerified.CardinalityGenerate
import RwLogVerified.Search

/-!
# Source sort synthesis with retained search

Regular transition validation, live-state discovery, origin construction,
and cardinality synthesis all use the same checked source table.
-/

open Aeneas Aeneas.Std Result ControlFlow RwLog rwlog_core alloc.vec

namespace RwLogVerified.SortSynthesis

open SortMutualAutomata (Decl Candidate TableOf decoded)
open SortRegularAutomata (CommonColumn)
open SortDecision (symbol SortsAt)
open TreeCardinalityNative (NativeGrade decodeGrade)
open RwLog.Optimized.TreeAutomata.CardinalityCertificate (GradeAt)

variable {nm : Option Nat → Sym} {names : Nat → Name}

def NameGrade (nm : Option Nat → Sym) (sorts : Sorts) (query : U32) (grade : NativeGrade) : Prop :=
  GradeAt {term | sorts.Mem (symbol nm query) term} (decodeGrade grade)

def ClassificationAt (nm : Option Nat → Sym) (sorts : Sorts) (query : U32) :
    core.result.Result NativeGrade sort_synthesis.Failure → Prop
  | .Ok grade => NameGrade nm sorts query grade
  | .Err _ => True

private theorem classify_source_spec (hnm : Function.Injective nm) (sorts : Slice Decl)
    (query : U32) (candidate : Candidate) (common : Slice CommonColumn) (budget : sort_synthesis.Budget) :
    sort_synthesis.classify_source sorts query candidate common budget ⦃ result =>
      ClassificationAt nm (decoded nm sorts.val) query result ⦄ := by
  unfold sort_synthesis.classify_source
  step with SortReachable.discover_spec hnm sorts query candidate common budget.table budget.reach_seeds
    budget.reach_pairs as ⟨tested, htested⟩
  cases tested with
  | Err reason => exact (WP.spec_ok _).mpr trivial
  | Ok observed =>
    rcases observed with ⟨machine, frontier⟩
    obtain ⟨largest, rfl, source, reached⟩ := htested
    cases frontier with
    | SeedLimit => exact (WP.spec_ok _).mpr trivial
    | PairLimit => exact (WP.spec_ok _).mpr trivial
    | Exact states pairs =>
      have hcontents : TreeAutomataNative.ReachableContents nm (TableOf candidate) source.valid states.val := reached.1
      have hknown : TreeAutomataNative.Known (nm := nm) (TableOf candidate) source.valid states.deref.val := by
        simpa [Vec.deref] using hcontents.known
      step with ProductiveOrigins.productive_origins_spec (TableOf candidate) source.valid states.deref
        budget.origin_symbols budget.origin_pairs hknown as ⟨built, hbuilt⟩
      cases built with
      | Err reason => exact (WP.spec_ok _).mpr trivial
      | Ok origins =>
        step with CardinalityGenerate.synthesize_classifies_source hnm sorts candidate common.val source
          states.deref origins.deref budget.cardinality as ⟨classified, hclassified⟩
        cases classified with
        | Err reason => exact (WP.spec_ok _).mpr trivial
        | Ok grade => exact (WP.spec_ok _).mpr hclassified

def retained : sort_synthesis.Attempt → search.Search
  | .Exact cursor _ | .Refused cursor _ => cursor

def AttemptAt (nm : Option Nat → Sym) (sorts : Sorts) (query : U32) (cursor : search.Search)
    (attempt : sort_synthesis.Attempt) : Prop :=
  retained attempt = cursor ∧ match attempt with
  | .Exact _ grade => NameGrade nm sorts query grade
  | .Refused _ _ => True

/-- A refusal preserves the original search, including its depth, query,
program snapshot, and memo. The exact result has the same retained cursor. -/
theorem classify_spec (hnm : Function.Injective nm) (cursor : search.Search) (sorts : Slice Decl)
    (query : U32) (candidate : Candidate) (common : Slice CommonColumn) (budget : sort_synthesis.Budget) :
    sort_synthesis.classify cursor sorts query candidate common budget ⦃ result =>
      AttemptAt nm (decoded nm sorts.val) query cursor result ⦄ := by
  unfold sort_synthesis.classify
  step with classify_source_spec hnm sorts query candidate common budget as ⟨out, hOut⟩
  cases out with
  | Ok grade => exact (WP.spec_ok _).mpr ⟨rfl, hOut⟩
  | Err reason => exact (WP.spec_ok _).mpr ⟨rfl, trivial⟩

/-- Preservation also applies to the exact production search representation
at the actual program's source declaration table. -/
theorem classify_program_spec (hnm : Function.Injective nm) (cursor : search.Search) (sorts : Slice Decl)
    (query : U32) (candidate : Candidate) (common : Slice CommonColumn) (budget : sort_synthesis.Budget)
    (P : Program) (q : Rel) (hs : SortsAt nm sorts P.sorts) (hc : SearchAt nm names P q cursor) :
    sort_synthesis.classify cursor sorts query candidate common budget ⦃ result =>
      AttemptAt nm P.sorts query cursor result ∧ SearchAt nm names P q (retained result) ⦄ := by
  refine WP.spec_mono (classify_spec hnm cursor sorts query candidate common budget) ?_
  intro result hout
  change decoded nm sorts.val = P.sorts at hs
  exact ⟨hs ▸ hout, hout.1.symm ▸ hc⟩

private theorem copy_bits_loop_spec (bits : Slice Bool) (result : Vec Bool) (index : Usize)
    (hi : index.val ≤ bits.val.length) (hp : result.val = bits.val.take index.val) :
    sort_synthesis.copy_bits_loop bits result index ⦃ out => out.val = bits.val ⦄ := by
  unfold sort_synthesis.copy_bits_loop
  apply loop.spec_decr_nat (fun x : Vec Bool × Usize => bits.val.length - x.2.val)
    (fun x => x.2.val ≤ bits.val.length ∧ x.1.val = bits.val.take x.2.val)
  · rintro ⟨result, index⟩ ⟨hi, hp⟩
    unfold sort_synthesis.copy_bits_loop.body
    dsimp only at hi hp ⊢
    split
    · have hidx : index.val < bits.val.length := by scalar_tac
      step with Slice.index_usize_spec bits index hidx as ⟨bit, hbit⟩
      have hwidth : result.val.length = index.val := by rw [hp, List.length_take, min_eq_left hi]
      step with Vec.push_spec result bit (by scalar_tac) as ⟨out, hout⟩
      step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hn, List.take_succ_eq_append_getElem hidx, hout, hp, hbit]
    · have he : index.val = bits.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (by simpa [he] using hp)
  · exact ⟨hi, hp⟩

private theorem copy_bits_spec (bits : Slice Bool) : sort_synthesis.copy_bits bits ⦃ out => out.val = bits.val ⦄ := by
  unfold sort_synthesis.copy_bits
  exact copy_bits_loop_spec bits (Vec.new Bool) 0#usize (by simp) (by simp [Vec.new])

def SingleExclusionShape (sorts : List Decl) (sortName excluded : U32) : Prop :=
  ∃ row defaults, sorts = [row] ∧ row.name = sortName ∧ row.cases.val = [] ∧
    row.default = some defaults ∧ defaults.child_sort = some sortName ∧
    defaults.excluded.val = [(excluded, 0#usize)]

def Recognized (sorts : List Decl) : Option (U32 × U32) → Prop
  | .some (sortName, excluded) => SingleExclusionShape sorts sortName excluded
  | .none => True

/-- A recognized template has one declaration that defaults recursively to
itself, excludes a single atom, and has no explicit cases. -/
theorem single_exclusion_spec (sorts : Slice Decl) :
    sort_synthesis.single_exclusion sorts ⦃ out => Recognized sorts.val out ⦄ := by
  unfold sort_synthesis.single_exclusion
  dsimp only
  split
  · exact (WP.spec_ok _).mpr trivial
  · have hlen : sorts.val.length = 1 := by scalar_tac
    have hi : (0#usize).val < sorts.val.length := by scalar_tac
    step with Slice.index_usize_spec sorts 0#usize hi as ⟨decl, hdecl⟩
    obtain ⟨sole, hOnly⟩ := List.length_eq_one_iff.mp hlen
    have he : decl = sole := by simpa [hOnly] using hdecl
    have hList : sorts.val = [decl] := he.symm ▸ hOnly
    step with Vec.is_empty.spec decl.cases as ⟨empty, hempty⟩
    split
    · rename_i hEmpty
      have hc : decl.cases.val = [] := by simpa [hEmpty, Vec.length] using hempty
      cases hDefault : decl.default with
      | none => exact (WP.spec_ok _).mpr trivial
      | some defaults =>
        change (match defaults.child_sort with | none => ok none | some child => _) ⦃ _ ⦄
        cases hChild : defaults.child_sort with
        | none => exact (WP.spec_ok _).mpr trivial
        | some child =>
          change (if child = decl.name then _ else _) ⦃ _ ⦄
          split
          · rename_i hn
            split
            · rename_i hLength
              have hsize : defaults.excluded.val.length = 1 := congrArg UScalar.val hLength
              have hidx : (0#usize).val < defaults.excluded.val.length := by rw [hsize]; decide
              step with Vec.index_usize_spec defaults.excluded 0#usize hidx as ⟨constructor, arity, hentry⟩
              split
              · rename_i hz
                obtain ⟨sole, hOnlyEntry⟩ := List.length_eq_one_iff.mp hsize
                have hOnlyEq : (constructor, arity) = sole := by simpa [hOnlyEntry] using hentry
                have hExcluded : defaults.excluded.val = [(constructor, 0#usize)] := by
                  rw [hOnlyEntry, ← hOnlyEq, hz]
                exact (WP.spec_ok _).mpr ⟨decl, defaults, hList, rfl, hc, hDefault, hn ▸ hChild, hExcluded⟩
              · exact (WP.spec_ok _).mpr trivial
            · exact (WP.spec_ok _).mpr trivial
          · exact (WP.spec_ok _).mpr trivial
    · exact (WP.spec_ok _).mpr trivial

private theorem accepting_total (sortName query : U32) :
    (if sortName = query then ok (Array.make 6#usize [false, true, false, true, true, false] : Array Bool 6#usize)
      else ok (Array.repeat 6#usize false)) ⦃ _ => True ⦄ := by
  split <;> exact (WP.spec_ok _).mpr trivial

/-- The native template creates a table for the actual source declarations
and sends it through the checked classification pipeline. Unsupported
shape and every certificate refusal retain the supplied cursor. -/
theorem classify_single_exclusion_spec (hnm : Function.Injective nm) (cursor : search.Search)
    (sorts : Slice Decl) (query : U32) (budget : sort_synthesis.Budget) :
    sort_synthesis.classify_single_exclusion cursor sorts query budget ⦃ result =>
      AttemptAt nm (decoded nm sorts.val) query cursor result ⦄ := by
  unfold sort_synthesis.classify_single_exclusion
  step with single_exclusion_spec sorts as ⟨out, hout⟩
  cases out with
  | none => exact (WP.spec_ok _).mpr ⟨rfl, trivial⟩
  | some pair =>
    rcases pair with ⟨sortName, excluded⟩
    dsimp only
    step with accepting_total sortName query as ⟨accepting⟩
    simp only [lift, bind_ok]
    step with copy_bits_spec _ as ⟨member, hm⟩
    step with copy_bits_spec _ as ⟨uniform, hu⟩
    exact classify_spec hnm cursor sorts query _ _ budget

end RwLogVerified.SortSynthesis
