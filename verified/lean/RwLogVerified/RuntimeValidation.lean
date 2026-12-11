import RwLog.Optimized.Validation
import RwLogVerified.Runtime.Sorts.SortWellFormedNative

/-!
# Source and constraint boundaries for the Rust runtime

The native certificate check decides the source sort condition for a supplied
table with a faithful string encoding. The same checked table can read every
declared sort column. The constraint laws justify the local removal and
refutation decisions after symbolic normalization.
-/

open Aeneas Aeneas.Std Result
open rwlog_sorts RwLog RwLogVerified.Runtime.Sorts

namespace RwLogVerified.RuntimeValidation

open SortMutualAutomata (Admits Candidate Decl TableOf decoded)
open SortRegularAutomata (CommonColumn)
open SortDecision (symbol)

variable {nm : Option Nat → Sym}

/-- Once structural validation has succeeded, an exact sort verdict decides
the entire trusted program/query well-formedness condition. -/
theorem check_wellFormed_spec (hnm : Function.Injective nm) (sorts : Slice Decl)
    (certificate : sort_wellformed.Certificate) (limits : sort_wellformed.Limits)
    (program : Program) (query : Rel) (source : SortDecision.SortsAt nm sorts program.sorts)
    (structural : Optimized.Validation.structural program query = true) :
    sort_wellformed.check_prepared sorts certificate limits ⦃ result =>
      match result with
      | .Ok accepted => accepted = true ↔ program.WellFormed query
      | .Err _ => True ⦄ := by
  refine WP.spec_mono
    (SortWellFormedNative.check_prepared_spec hnm sorts certificate limits program.sorts source) ?_
  intro result correct
  cases result with
  | Err _ => trivial
  | Ok accepted =>
    exact correct.1.trans ((Optimized.Validation.wellFormed_iff program query).trans
      ⟨And.right, fun wellFormed => ⟨structural, wellFormed⟩⟩).symm

/-- One successful table check certifies every named column against the
actual source constraint semantics. No new check is needed when the selected
column changes. -/
theorem check_all_sort_guards_spec (hnm : Function.Injective nm) (sorts : Slice Decl)
    (anchor : U32) (candidate : Candidate) (common : Slice CommonColumn)
    (limits : sort_regular_automata.Limits) (source : Sorts)
    (faithful : SortDecision.SortsAt nm sorts source) :
    sort_regular_automata.check sorts anchor candidate common limits ⦃ result =>
      match result with
      | .Ok machine => ∃ valid : TreeAutomataNative.Valid machine,
          ∀ (key : U32) (term : GTerm),
            Admits sorts.val candidate.columns.val key
              ((TreeAutomataNative.model nm machine valid).run term).val ↔
              source.Holds (.app (.sym (symbol nm key)) term)
      | .Err _ => True ⦄ := by
  refine WP.spec_mono (SortRegularAutomata.check_spec sorts anchor candidate common limits) ?_
  intro result correct
  cases result with
  | Err _ => trivial
  | Ok machine =>
    obtain ⟨_, heq, _, _, _, _, checked⟩ := correct
    subst machine
    refine ⟨checked.valid, fun key term => ?_⟩
    let state := (TreeAutomataNative.model nm (TableOf candidate) checked.valid).run term
    have bound : state.val < candidate.shapes.val.length := checked.width.symm ▸ state.isLt
    have member := SortRegularAutomata.admits_exact hnm sorts candidate common.val checked.columnsWidth
      checked.columns key term bound (SortRegularAutomata.encoded_run hnm sorts candidate common.val checked term)
    change decoded nm sorts.val = source at faithful
    rw [faithful] at member
    exact member

theorem impossible_rigid_atom (sorts : Sorts) (symbol : Sym) (subst : Nat → GTerm) :
    ¬ sorts.Holds ((Term.sym symbol : Pat).bind subst) := by
  simp [Sorts.Holds]

theorem impossible_wrong_binary_head (sorts : Sorts) {symbol : Sym} (wrong : symbol ≠ neSym)
    (left right : Pat) (subst : Nat → GTerm) :
    ¬ sorts.Holds ((Term.app (.app (.sym symbol) left) right).bind subst) := by
  simp [Sorts.Holds, wrong]

theorem impossible_extra_argument (sorts : Sorts) (head left right last : Pat)
    (subst : Nat → GTerm) :
    ¬ sorts.Holds ((Term.app (.app (.app head left) right) last).bind subst) := by
  simp [Sorts.Holds]

theorem impossible_undeclared (sorts : Sorts) {key : Name} (missing : sorts.lookup key = none)
    (argument : Pat) (subst : Nat → GTerm) :
    ¬ sorts.Holds ((Term.app (.sym key) argument).bind subst) := by
  intro holds
  change sorts.Mem key (argument.bind subst) at holds
  cases holds with
  | case found _ _ _ => simp [missing] at found
  | rest found _ _ _ _ _ => simp [missing] at found

theorem impossible_equal_disequality (sorts : Sorts) (term : Pat) (subst : Nat → GTerm) :
    ¬ sorts.Holds ((Term.app (.app (.sym neSym) term) term).bind subst) := by
  simp [Sorts.Holds]

theorem ground_disequality_exact (sorts : Sorts) (left right : GTerm) :
    sorts.Holds (.app (.app (.sym neSym) left) right) ↔ left ≠ right := by
  simp [Sorts.Holds]

/-- A ground observation is independent of the assignment of row variables. -/
theorem ground_observation (sorts : Sorts) (term : GTerm) (subst : Nat → GTerm) :
    sorts.Holds ((term.rename (Empty.elim : Empty → Nat)).bind subst) ↔ sorts.Holds term := by
  have unchanged : (term.rename (Empty.elim : Empty → Nat)).bind subst = term := by
    induction term with
    | var impossible => nomatch impossible
    | sym _ => rfl
    | app left right ihLeft ihRight =>
      change Term.app ((left.rename (Empty.elim : Empty → Nat)).bind subst)
        ((right.rename (Empty.elim : Empty → Nat)).bind subst) = .app left right
      rw [ihLeft, ihRight]
  rw [unchanged]

/-- A universally refuted constraint makes the whole symbolic row empty. -/
theorem drop_refuted (sorts : Sorts) (span : Span) {constraint : Pat} (member : constraint ∈ span.c)
    (falseUnder : ∀ subst : Nat → GTerm, ¬ sorts.Holds (constraint.bind subst)) :
    span.denAt sorts.interp = ∅ := by
  ext pair
  constructor
  · rintro ⟨subst, _, _, guards⟩
    exact (falseUnder subst (guards constraint member)).elim
  · intro impossible
    exact impossible.elim

/-- Removing universally satisfied constraints preserves the entire
symbolic answer, including its remaining variable correlations. -/
theorem remove_checked_true (sorts : Sorts) (span : Span) (keep : Pat → Bool)
    (trueUnder : ∀ c ∈ span.c, keep c = false → ∀ subst : Nat → GTerm, sorts.Holds (c.bind subst)) :
    ({ span with c := span.c.filter keep } : Span).denAt sorts.interp = span.denAt sorts.interp := by
  ext pair
  constructor
  · rintro ⟨subst, left, right, guards⟩
    refine ⟨subst, left, right, fun constraint member => ?_⟩
    cases decision : keep constraint with
    | false => exact trueUnder constraint member decision subst
    | true => exact guards constraint (List.mem_filter.mpr ⟨member, decision⟩)
  · rintro ⟨subst, left, right, guards⟩
    exact ⟨subst, left, right, fun constraint member => guards constraint (List.mem_filter.mp member).1⟩

end RwLogVerified.RuntimeValidation
