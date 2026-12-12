import RwLogVerified.Runtime.Sorts.Projection
import RwLogVerified.Runtime.Sorts.SortWellFormedNative

/-! Prepared sort columns and hidden witnesses reuse one startup certificate. -/

namespace RwLogVerified.Runtime.Sorts.PreparedProjection

open Aeneas Aeneas.Std Result rwlog_sorts RwLog
open Aeneas.Std.alloc.vec (Vec)
open SortMutualAutomata (Decl TableOf ColumnFlag Admits decoded)
open TreeCardinalityNative (Witness gradeAt decodeGrade GradesAt stateGrades)
open SortWellFormedNative (CertificateAt InhabitedRows)
open RwLog.Optimized.TreeAutomata.CardinalityCertificate (GradeAt fiber)

private theorem grade_inhabited {language : Set GTerm} (grade : tree_cardinality.Grade)
    (nonempty : grade ≠ .Empty) (checked : GradeAt language (decodeGrade grade)) :
    ∃ term, term ∈ language := by
  cases grade with
  | Empty => exact (nonempty rfl).elim
  | One =>
    obtain ⟨term, singleton⟩ := checked
    exact ⟨term, by simp [singleton]⟩
  | FiniteMany =>
    obtain ⟨_, left, present, _, _, _⟩ := checked
    exact ⟨left, present⟩
  | Infinite => exact checked.nonempty

theorem checked_states_reachable (nm : Option Nat → Sym)
    (machine : TreeAutomataNative.Machine) (valid : TreeAutomataNative.Valid machine)
    (rows : List Witness) (checked : GradesAt nm machine valid rows) (inhabited : InhabitedRows rows)
    (state : Nat) (inside : state < machine.accepting.val.length) :
    ∃ term, ((TreeAutomataNative.model nm machine valid).run term).val = state := by
  have rowBound : state < rows.length := by rw [checked.1]; exact inside
  let row := rows[state]
  have stored : rows[state]? = some row := List.getElem?_eq_some_iff.mpr ⟨rowBound, rfl⟩
  have nonempty := inhabited row (List.getElem_mem rowBound)
  have grade := checked.2 ⟨state, inside⟩
  have exactGrade : stateGrades machine rows ⟨state, inside⟩ = decodeGrade row.grade := by
    simp [stateGrades, gradeAt, stored]
  rw [exactGrade] at grade
  obtain ⟨term, member⟩ := grade_inhabited row.grade nonempty grade
  exact ⟨term, congrArg Fin.val member⟩

def Selected (nm : Option Nat → Sym) (sorts : Slice Decl) (sortName : Usize → Name)
    (column : Usize) : Prop :=
  ∃ key : U32, SortAutomataNative.FirstAt sorts.val (fun declaration => declaration.name = key) column ∧
    column.val < sorts.val.length ∧ sortName column = SortDecision.symbol nm key

/-- Projected membership bits come from the same validated table used
by the startup check. A code selects its first declaration, and every
retained state has a ground witness. -/
theorem membership_of_certificate {nm : Option Nat → Sym} (injective : Function.Injective nm)
    (sorts : Slice Decl) (certificate : sort_wellformed.Certificate) (limits : sort_wellformed.Limits)
    (S : Sorts) (faithful : SortDecision.SortsAt nm sorts S)
    (checked : CertificateAt nm sorts certificate limits) (inhabited : InhabitedRows certificate.cardinalities.val)
    (sortName : Usize → Name) (members : Slice (Vec Bool)) (states : Nat)
    (physical : members.val = certificate.states.columns.val.map sort_mutual_automata.DeclarationColumn.member)
    (stateCount : states = certificate.states.accepting.val.length) :
    ∃ model : Projection.MembershipAt S sortName members states,
      model.selected = Selected nm sorts sortName := by
  obtain ⟨largest, table, grades⟩ := checked
  let machine := TreeAutomataNative.model nm (TableOf certificate.states) table.valid
  refine ⟨⟨fun term => (machine.run term).val, ?_, ?_, Selected nm sorts sortName, ?_⟩, rfl⟩
  · intro value
    rw [stateCount]
    exact (machine.run value).isLt
  · intro state inside
    rw [stateCount] at inside
    exact checked_states_reachable nm _ table.valid certificate.cardinalities.val grades inhabited state inside
  · rintro column ⟨key, first, inside, spelling⟩ term
    let state := machine.run term
    have stateBound : state.val < certificate.states.shapes.val.length := table.width.symm ▸ state.isLt
    have semantics := SortRegularAutomata.admits_exact injective sorts certificate.states certificate.defaults.val
      table.columnsWidth table.columns key term stateBound
      (SortRegularAutomata.encoded_run injective sorts certificate.states certificate.defaults.val table term)
    change decoded nm sorts.val = S at faithful
    rw [faithful, SortMutualAutomata.admittance_at first] at semantics
    rw [spelling, ← semantics, physical, List.getElem?_map]
    cases stored : certificate.states.columns.val[column.val]? with
    | none => simp [ColumnFlag, stored]
    | some row => simp [ColumnFlag, stored, state]

/-- The exact membership model used by projection follows from the
successful native prepared-sort check and the live retained columns. -/
theorem check_membership_spec {nm : Option Nat → Sym} (injective : Function.Injective nm)
    (sorts : Slice Decl) (certificate : sort_wellformed.Certificate) (limits : sort_wellformed.Limits)
    (S : Sorts) (faithful : SortDecision.SortsAt nm sorts S) (nonempty : sorts.val ≠ [])
    (sortName : Usize → Name) (members : Slice (Vec Bool)) (states : Nat)
    (physical : members.val = certificate.states.columns.val.map sort_mutual_automata.DeclarationColumn.member)
    (stateCount : states = certificate.states.accepting.val.length) :
    sort_wellformed.check_prepared sorts certificate limits ⦃ result =>
      result = .Ok true → S.WellFormed ∧
      ∃ model : Projection.MembershipAt S sortName members states,
        model.selected = Selected nm sorts sortName ⦄ := by
  apply WP.spec_mono (SortWellFormedNative.check_prepared_spec injective sorts certificate limits S faithful)
  intro result checked accepted
  subst result
  obtain ⟨wellFormed, retained⟩ := checked
  obtain ⟨automaton, inhabited⟩ := retained rfl nonempty
  exact ⟨wellFormed.mp rfl, membership_of_certificate injective sorts certificate limits S faithful
    automaton inhabited sortName members states physical stateCount⟩

end RwLogVerified.Runtime.Sorts.PreparedProjection
