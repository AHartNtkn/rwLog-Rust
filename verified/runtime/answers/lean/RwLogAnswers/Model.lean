import RwLog.Kernel.Span
import RwLog.Trusted.Semantics

/-! Contracts for symbolic rows, scoped matching, and projected observations. -/

namespace RwLogAnswers

open RwLog

abbrev Assignment := Nat → GTerm
abbrev Column := Nat × Pat

structure Row where
  columns : List Column
  constraints : Store

structure Draft extends Row where
  equations : Eqns Nat

def ColumnsAt (columns : List Column) (witness : Assignment) (external : Assignment) : Prop :=
  ∀ c ∈ columns, c.2.bind witness = external c.1

def ConstraintsAt (sorts : Sorts) (constraints : Store) (witness : Assignment) : Prop :=
  ∀ c ∈ constraints, sorts.Holds (c.bind witness)

def Row.ValidAt (sorts : Sorts) (row : Row) (witness external : Assignment) : Prop :=
  ColumnsAt row.columns witness external ∧ ConstraintsAt sorts row.constraints witness

def Row.Valid (sorts : Sorts) (row : Row) (external : Assignment) : Prop :=
  ∃ witness, row.ValidAt sorts witness external

def Draft.Valid (sorts : Sorts) (draft : Draft) (external : Assignment) : Prop :=
  ∃ witness, draft.equations.Unifies witness ∧ draft.toRow.ValidAt sorts witness external

def ConstraintsAtInterp (M : Interp) (constraints : Store) (witness : Assignment) : Prop :=
  ∀ c ∈ constraints, c.bind witness ∈ M

def Row.ValidAtInterp (M : Interp) (row : Row) (witness external : Assignment) : Prop :=
  ColumnsAt row.columns witness external ∧ ConstraintsAtInterp M row.constraints witness

def Row.ValidInterp (M : Interp) (row : Row) (external : Assignment) : Prop :=
  ∃ witness, row.ValidAtInterp M witness external

def Draft.ValidInterp (M : Interp) (draft : Draft) (external : Assignment) : Prop :=
  ∃ witness, draft.equations.Unifies witness ∧ draft.toRow.ValidAtInterp M witness external

private theorem columns_cons (column : Column) (rest : List Column) (witness external : Assignment) :
    ColumnsAt (column :: rest) witness external ↔
      column.2.bind witness = external column.1 ∧ ColumnsAt rest witness external := by
  simp [ColumnsAt]

private theorem constraints_append (M : Interp) (left right : Store) (witness : Assignment) :
    ConstraintsAtInterp M (left ++ right) witness ↔
      ConstraintsAtInterp M left witness ∧ ConstraintsAtInterp M right witness := by
  simp only [ConstraintsAtInterp, List.mem_append]
  exact ⟨fun h => ⟨fun c hc => h c (.inl hc), fun c hc => h c (.inr hc)⟩,
    fun ⟨h₁, h₂⟩ c hc => hc.elim (h₁ c) (h₂ c)⟩

def unit : Row := ⟨[], []⟩

@[simp] theorem unit_exact_interp (M : Interp) (external : Assignment) : unit.ValidInterp M external := by
  exact ⟨fun _ => .sym "", by simp [unit, Row.ValidAtInterp, ColumnsAt, ConstraintsAtInterp]⟩

private def expose (indices : List Nat) : List Column :=
  indices.map fun v => (v, .var v)

private theorem expose_exact (indices : List Nat) (witness external : Assignment) :
    ColumnsAt (expose indices) witness external ↔ ∀ v ∈ indices, witness v = external v := by
  simp [ColumnsAt, expose]

def equation (left right : Pat) : Draft :=
  ⟨⟨expose (left.vars ++ right.vars), []⟩, [(left, right)]⟩

theorem equation_exact_interp (M : Interp) (left right : Pat) (external : Assignment) :
    (equation left right).ValidInterp M external ↔ left.bind external = right.bind external := by
  simp only [Draft.ValidInterp, equation, Eqns.Unifies, List.not_mem_nil,
    false_implies, implies_true, and_true, Row.ValidAtInterp, ConstraintsAtInterp, expose_exact]
  constructor
  · rintro ⟨witness, eq, agrees⟩
    have hLeft := Term.bind_congr (t := left) (fun v hv => agrees v (List.mem_append_left _ hv))
    have hRight := Term.bind_congr (t := right) (fun v hv => agrees v (List.mem_append_right _ hv))
    exact hLeft.symm.trans ((eq (left, right) (List.mem_singleton_self _)).trans hRight)
  · intro eq
    refine ⟨external, ?_, fun _ _ => rfl⟩
    intro pair member
    have same := List.mem_singleton.mp member
    rw [same]
    exact eq

def domain (constraint : Pat) : Row :=
  ⟨expose constraint.vars, [constraint]⟩

theorem domain_exact_interp (M : Interp) (constraint : Pat) (external : Assignment) :
    (domain constraint).ValidInterp M external ↔ constraint.bind external ∈ M := by
  simp only [Row.ValidInterp, domain, Row.ValidAtInterp, expose_exact, ConstraintsAtInterp, List.mem_singleton, forall_eq]
  constructor
  · rintro ⟨witness, agrees, valid⟩
    rwa [Term.bind_congr agrees] at valid
  · exact fun valid => ⟨external, fun _ _ => rfl, valid⟩

/-- The zipper keeps either nonoverlapping head, and one representative
plus an equation at a shared external coordinate. -/
inductive Merged : List Column → List Column → List Column → Eqns Nat → Prop where
  | empty : Merged [] [] [] []
  | left {l : Column} {ls rs cols : List Column} {eqs : Eqns Nat} :
      Merged ls rs cols eqs → Merged (l :: ls) rs (l :: cols) eqs
  | right {r : Column} {ls rs cols : List Column} {eqs : Eqns Nat} :
      Merged ls rs cols eqs → Merged ls (r :: rs) (r :: cols) eqs
  | shared {l r : Column} {ls rs cols : List Column} {eqs : Eqns Nat} :
      l.1 = r.1 → Merged ls rs cols eqs →
      Merged (l :: ls) (r :: rs) (l :: cols) ((l.2, r.2) :: eqs)

theorem Merged.exact {left right cols : List Column} {eqs : Eqns Nat}
    (merge : Merged left right cols eqs) (witness external : Assignment) :
    eqs.Unifies witness ∧ ColumnsAt cols witness external ↔
      ColumnsAt left witness external ∧ ColumnsAt right witness external := by
  induction merge with
  | empty => simp [Eqns.Unifies, ColumnsAt]
  | left step ih =>
    simp only [columns_cons]
    constructor
    · rintro ⟨valid, first, tail⟩
      obtain ⟨left, right⟩ := ih.mp ⟨valid, tail⟩
      exact ⟨⟨first, left⟩, right⟩
    · rintro ⟨⟨first, left⟩, right⟩
      obtain ⟨valid, tail⟩ := ih.mpr ⟨left, right⟩
      exact ⟨valid, first, tail⟩
  | right step ih =>
    simp only [columns_cons]
    constructor
    · rintro ⟨valid, first, tail⟩
      obtain ⟨left, right⟩ := ih.mp ⟨valid, tail⟩
      exact ⟨left, first, right⟩
    · rintro ⟨left, first, right⟩
      obtain ⟨valid, tail⟩ := ih.mpr ⟨left, right⟩
      exact ⟨valid, first, tail⟩
  | @shared l r ls rs cols eqs same step ih =>
    simp only [Eqns.unifies_cons, columns_cons, ← same]
    constructor
    · rintro ⟨⟨matched, eqsValid⟩, leftAt, colsAt⟩
      obtain ⟨left, right⟩ := ih.mp ⟨eqsValid, colsAt⟩
      exact ⟨⟨leftAt, left⟩, matched.symm.trans leftAt, right⟩
    · rintro ⟨⟨leftAt, left⟩, rightAt, right⟩
      obtain ⟨eqsValid, colsAt⟩ := ih.mpr ⟨left, right⟩
      exact ⟨⟨leftAt.trans rightAt.symm, eqsValid⟩, leftAt, colsAt⟩

def Row.transform (row : Row) (f : Pat → Pat) : Row :=
  ⟨row.columns.map fun c => (c.1, f c.2), row.constraints.map f⟩

private theorem transform_exact (M : Interp) (row : Row) (f : Pat → Pat)
    (before after external : Assignment) (terms : ∀ term, (f term).bind before = term.bind after) :
    (row.transform f).ValidAtInterp M before external ↔ row.ValidAtInterp M after external := by
  constructor
  · rintro ⟨columns, conditions⟩
    constructor
    · intro c present
      rw [← terms c.2]
      exact columns _ (List.mem_map.mpr ⟨c, present, rfl⟩)
    · intro c present
      rw [← terms c]
      exact conditions _ (List.mem_map.mpr ⟨c, present, rfl⟩)
  · rintro ⟨columns, conditions⟩
    constructor
    · intro c present
      obtain ⟨original, member, rfl⟩ := List.mem_map.mp present
      rw [show (f original.2).bind before = original.2.bind after from terms original.2]
      exact columns _ member
    · intro c present
      obtain ⟨original, member, rfl⟩ := List.mem_map.mp present
      rw [terms original]
      exact conditions _ member

def Row.rename (row : Row) (rename : Nat → Nat) : Row :=
  row.transform (Term.rename rename)

theorem rename_exact_interp (M : Interp) (row : Row) (rename : Nat → Nat) (witness external : Assignment) :
    (row.rename rename).ValidAtInterp M witness external ↔ row.ValidAtInterp M (witness ∘ rename) external :=
  transform_exact M row (Term.rename rename) witness (witness ∘ rename) external
    (rename_bind rename witness)

def Row.Supported (row : Row) (property : Nat → Prop) : Prop :=
  (∀ c ∈ row.columns, ∀ v ∈ c.2.vars, property v) ∧
  (∀ c ∈ row.constraints, ∀ v ∈ c.vars, property v)

theorem validAt_congr_interp {M : Interp} {row : Row} {external witness next : Assignment}
    (same : row.Supported (fun v => witness v = next v)) :
    row.ValidAtInterp M witness external ↔ row.ValidAtInterp M next external := by
  have col : ∀ c ∈ row.columns, c.2.bind witness = c.2.bind next :=
    fun c hc => Term.bind_congr (same.1 c hc)
  have res : ∀ c ∈ row.constraints, c.bind witness = c.bind next :=
    fun c hc => Term.bind_congr (same.2 c hc)
  constructor <;> rintro ⟨columns, constraints⟩
  · constructor
    · intro c hc
      exact (col c hc).symm.trans (columns c hc)
    · intro c hc
      rw [← res c hc]
      exact constraints c hc
  · constructor
    · intro c hc
      exact (col c hc).trans (columns c hc)
    · intro c hc
      rw [res c hc]
      exact constraints c hc

/-- The shifted right scope is disjoint from every occurring left index.
A matching draft for the public columns is exact conjunction. -/
theorem join_exact_interp (M : Interp) (left right : Row) (width : Nat) (external : Assignment)
    (fits : left.Supported (· < width)) (columns : List Column) (eqs : Eqns Nat)
    (merged : Merged left.columns (right.rename (width + ·)).columns columns eqs) :
    (Draft.mk ⟨columns, left.constraints ++ (right.rename (width + ·)).constraints⟩ eqs).ValidInterp M external ↔
      left.ValidInterp M external ∧ right.ValidInterp M external := by
  let shifted := right.rename (width + ·)
  have one (witness : Assignment) : eqs.Unifies witness ∧ ColumnsAt columns witness external ∧
      ConstraintsAtInterp M (left.constraints ++ shifted.constraints) witness ↔
      left.ValidAtInterp M witness external ∧ shifted.ValidAtInterp M witness external := by
    rw [constraints_append, ← and_assoc, merged.exact]
    simp only [Row.ValidAtInterp]
    tauto
  constructor
  · rintro ⟨witness, matched, col, con⟩
    obtain ⟨hl, hr⟩ := (one witness).mp ⟨matched, col, con⟩
    exact ⟨⟨witness, hl⟩, ⟨witness ∘ (width + ·), (rename_exact_interp _ _ _ _ _).mp hr⟩⟩
  · rintro ⟨⟨lhs, leftAt⟩, ⟨rhs, rightAt⟩⟩
    let witness : Assignment := fun x => if x < width then lhs x else rhs (x - width)
    have bindLeft : left.Supported (fun v => lhs v = witness v) :=
      ⟨fun c hc v hv => by simp [witness, fits.1 c hc v hv],
        fun c hc v hv => by simp [witness, fits.2 c hc v hv]⟩
    have bindRight : witness ∘ (width + ·) = rhs := by
      funext x
      have below : ¬ width + x < width := by omega
      simp [witness, below]
    refine ⟨witness, (one witness).mpr ⟨(validAt_congr_interp bindLeft).mp leftAt, ?_⟩⟩
    exact (rename_exact_interp _ _ _ _ _).mpr (bindRight.symm ▸ rightAt)

def Row.redirect (row : Row) (send : Nat → Option Nat) : Row :=
  ⟨row.columns.filterMap fun column => (send column.1).map fun target => (target, column.2), row.constraints⟩

def ColumnFunctional (columns : List Column) : Prop :=
  ∀ first ∈ columns, ∀ second ∈ columns, first.1 = second.1 → first.2 = second.2

/-- A dropped external column can be filled by its witness value. Coincident
destination columns retain both equations against the same external value. -/
theorem redirect_exact_interp (M : Interp) (row : Row) (send : Nat → Option Nat)
    (functional : ColumnFunctional row.columns) (external : Assignment) :
    (row.redirect send).ValidInterp M external ↔
      ∃ original, row.ValidInterp M original ∧
        ∀ slot target, send slot = some target → original slot = external target := by
  constructor
  · rintro ⟨witness, columns, conditions⟩
    classical
    let original : Assignment := fun slot =>
      match send slot with
      | some target => external target
      | none => if found : ∃ column ∈ row.columns, column.1 = slot
        then (Classical.choose found).2.bind witness else .sym ""
    refine ⟨original, ⟨witness, ?_, conditions⟩, ?_⟩
    · intro column present
      cases route : send column.1 with
      | some target =>
        have stored : (target, column.2) ∈ (row.redirect send).columns :=
          List.mem_filterMap.mpr ⟨column, present, by simp [route]⟩
        simpa only [original, route] using columns (target, column.2) stored
      | none =>
        have found : ∃ c ∈ row.columns, c.1 = column.1 := ⟨column, present, rfl⟩
        obtain ⟨other, same⟩ := Classical.choose_spec found
        simp only [original, route, dite_eq_left found]
        rw [functional _ present _ other same.symm]
    · intro slot target present
      simp [original, present]
  · rintro ⟨original, ⟨witness, columns, conditions⟩, agrees⟩
    refine ⟨witness, ?_, conditions⟩
    intro selected present
    obtain ⟨column, hColumn, hSelected⟩ := List.mem_filterMap.mp present
    cases route : send column.1 with
    | none => simp [route] at hSelected
    | some target =>
      have eq : (target, column.2) = selected := Option.some.inj (by simpa only [route, Option.map_some] using hSelected)
      subst selected
      exact (columns column hColumn).trans (agrees _ _ route)

def hidePrefix (row : Row) (count : Nat) : Row :=
  row.redirect fun slot => if count ≤ slot then some (slot - count) else none

theorem hide_exact_interp (M : Interp) (row : Row) (count : Nat)
    (functional : ColumnFunctional row.columns) (external : Assignment) :
    (hidePrefix row count).ValidInterp M external ↔
      ∃ original, row.ValidInterp M original ∧ ∀ i, original (i + count) = external i := by
  rw [hidePrefix, redirect_exact_interp _ _ _ functional]
  constructor
  · rintro ⟨original, valid, kept⟩
    refine ⟨original, valid, fun i => kept _ _ ?_⟩
    have hi : count ≤ i + count := by omega
    simp [hi]
  · rintro ⟨original, valid, kept⟩
    refine ⟨original, valid, fun slot dest hr => ?_⟩
    split at hr
    · rename_i inside
      have same := Option.some.inj hr
      subst dest
      simpa only [Nat.sub_add_cancel inside] using kept (slot - count)
    · contradiction

def call (row : Row) (left right : Nat) : Row :=
  row.redirect fun slot => if slot = 0 then some left else if slot = 1 then some right else none

theorem call_exact_interp (M : Interp) (row : Row) (left right : Nat)
    (functional : ColumnFunctional row.columns) (external : Assignment) :
    (call row left right).ValidInterp M external ↔
      ∃ original, row.ValidInterp M original ∧ original 0 = external left ∧ original 1 = external right := by
  rw [call, redirect_exact_interp _ _ _ functional]
  constructor
  · rintro ⟨original, valid, kept⟩
    exact ⟨original, valid, kept 0 left (by simp), kept 1 right (by simp)⟩
  · rintro ⟨original, valid, h0, h1⟩
    refine ⟨original, valid, fun slot dest hr => ?_⟩
    by_cases zero : slot = 0
    · subst slot
      simpa [Option.some.inj (by simpa using hr)] using h0
    · by_cases one : slot = 1
      · subst slot
        simpa [Option.some.inj (by simpa using hr)] using h1
      · simp [zero, one] at hr

def Row.substitute (row : Row) (subst : Nat → Pat) : Row :=
  row.transform (Term.bind subst)

theorem substitute_exact_interp (M : Interp) (row : Row) (subst : Nat → Pat) (witness external : Assignment) :
    (row.substitute subst).ValidAtInterp M witness external ↔
      row.ValidAtInterp M (fun v => (subst v).bind witness) external :=
  transform_exact M row (Term.bind subst) witness (fun v => (subst v).bind witness) external
    (Term.bind_bind subst witness)

/-- Applying a sound and most-general binding solution then dropping solved
equations preserves every projected row. -/
theorem readback_exact_interp (M : Interp) (draft : Draft) (subst : Nat → Pat) (external : Assignment)
    (sound : draft.equations.Unifies subst)
    (mostGeneral : ∀ witness : Assignment, draft.equations.Unifies witness →
      ∀ v, (subst v).bind witness = witness v) :
    (draft.toRow.substitute subst).ValidInterp M external ↔ draft.ValidInterp M external := by
  constructor
  · rintro ⟨witness, observed⟩
    refine ⟨fun v => (subst v).bind witness, ?_, (substitute_exact_interp _ _ _ _ _).mp observed⟩
    intro eq he
    simpa only [Term.bind_bind] using congrArg (Term.bind witness) (sound eq he)
  · rintro ⟨witness, solved, observed⟩
    refine ⟨witness, (substitute_exact_interp _ _ _ _ _).mpr ?_⟩
    have same : (fun v => (subst v).bind witness) = witness := funext (mostGeneral witness solved)
    rwa [same]

theorem no_solution_exact_interp (M : Interp) (draft : Draft) (external : Assignment)
    (refuted : ∀ witness : Assignment, ¬ draft.equations.Unifies witness) :
    ¬ draft.ValidInterp M external :=
  fun ⟨witness, matched, _⟩ => refuted witness matched

/-- Dense variable readback may assign new numeric names in first-occurrence
order whenever the old names can be recovered on the row's support. -/
theorem alpha_exact_interp (M : Interp) (row : Row) (rename recover : Nat → Nat)
    (inverse : row.Supported (fun v => recover (rename v) = v)) (external : Assignment) :
    (row.rename rename).ValidInterp M external ↔ row.ValidInterp M external := by
  constructor
  · rintro ⟨witness, observed⟩
    exact ⟨witness ∘ rename, (rename_exact_interp _ _ _ _ _).mp observed⟩
  · rintro ⟨witness, observed⟩
    refine ⟨witness ∘ recover, (rename_exact_interp _ _ _ _ _).mpr ?_⟩
    apply (validAt_congr_interp (row := row) (witness := witness) ?_).mp observed
    exact ⟨fun c hc v hv => (congrArg witness (inverse.1 c hc v hv)).symm,
      fun c hc v hv => (congrArg witness (inverse.2 c hc v hv)).symm⟩

theorem dedup_exact_interp (M : Interp) (row : Row) (external : Assignment) :
    (Row.mk row.columns row.constraints.dedup).ValidInterp M external ↔ row.ValidInterp M external := by
  simp only [Row.ValidInterp, Row.ValidAtInterp, ConstraintsAtInterp, List.mem_dedup]

/-! The standard sort interpretation specializes the same algebra. -/

@[simp] theorem unit_exact (sorts : Sorts) (external : Assignment) : unit.Valid sorts external :=
  unit_exact_interp sorts.interp external

theorem equation_exact (sorts : Sorts) (left right : Pat) (external : Assignment) :
    (equation left right).Valid sorts external ↔ left.bind external = right.bind external :=
  equation_exact_interp sorts.interp left right external

theorem domain_exact (sorts : Sorts) (constraint : Pat) (external : Assignment) :
    (domain constraint).Valid sorts external ↔ sorts.Holds (constraint.bind external) :=
  domain_exact_interp sorts.interp constraint external

theorem rename_exact (sorts : Sorts) (row : Row) (rename : Nat → Nat) (witness external : Assignment) :
    (row.rename rename).ValidAt sorts witness external ↔ row.ValidAt sorts (witness ∘ rename) external :=
  rename_exact_interp sorts.interp row rename witness external

theorem validAt_congr {sorts : Sorts} {row : Row} {external witness next : Assignment}
    (same : row.Supported (fun v => witness v = next v)) :
    row.ValidAt sorts witness external ↔ row.ValidAt sorts next external :=
  validAt_congr_interp (M := sorts.interp) same

theorem join_exact (sorts : Sorts) (left right : Row) (width : Nat) (external : Assignment)
    (fits : left.Supported (· < width)) (columns : List Column) (eqs : Eqns Nat)
    (merged : Merged left.columns (right.rename (width + ·)).columns columns eqs) :
    (Draft.mk ⟨columns, left.constraints ++ (right.rename (width + ·)).constraints⟩ eqs).Valid sorts external ↔
      left.Valid sorts external ∧ right.Valid sorts external :=
  join_exact_interp sorts.interp left right width external fits columns eqs merged

theorem redirect_exact (sorts : Sorts) (row : Row) (send : Nat → Option Nat)
    (functional : ColumnFunctional row.columns) (external : Assignment) :
    (row.redirect send).Valid sorts external ↔
      ∃ original, row.Valid sorts original ∧
        ∀ slot target, send slot = some target → original slot = external target :=
  redirect_exact_interp sorts.interp row send functional external

theorem hide_exact (sorts : Sorts) (row : Row) (count : Nat)
    (functional : ColumnFunctional row.columns) (external : Assignment) :
    (hidePrefix row count).Valid sorts external ↔
      ∃ original, row.Valid sorts original ∧ ∀ i, original (i + count) = external i :=
  hide_exact_interp sorts.interp row count functional external

theorem call_exact (sorts : Sorts) (row : Row) (left right : Nat)
    (functional : ColumnFunctional row.columns) (external : Assignment) :
    (call row left right).Valid sorts external ↔
      ∃ original, row.Valid sorts original ∧ original 0 = external left ∧ original 1 = external right :=
  call_exact_interp sorts.interp row left right functional external

theorem substitute_exact (sorts : Sorts) (row : Row) (subst : Nat → Pat) (witness external : Assignment) :
    (row.substitute subst).ValidAt sorts witness external ↔
      row.ValidAt sorts (fun v => (subst v).bind witness) external :=
  substitute_exact_interp sorts.interp row subst witness external

theorem readback_exact (sorts : Sorts) (draft : Draft) (subst : Nat → Pat) (external : Assignment)
    (sound : draft.equations.Unifies subst)
    (mostGeneral : ∀ witness : Assignment, draft.equations.Unifies witness →
      ∀ v, (subst v).bind witness = witness v) :
    (draft.toRow.substitute subst).Valid sorts external ↔ draft.Valid sorts external :=
  readback_exact_interp sorts.interp draft subst external sound mostGeneral

theorem no_solution_exact (sorts : Sorts) (draft : Draft) (external : Assignment)
    (refuted : ∀ witness : Assignment, ¬ draft.equations.Unifies witness) :
    ¬ draft.Valid sorts external :=
  no_solution_exact_interp sorts.interp draft external refuted

theorem alpha_exact (sorts : Sorts) (row : Row) (rename recover : Nat → Nat)
    (inverse : row.Supported (fun v => recover (rename v) = v)) (external : Assignment) :
    (row.rename rename).Valid sorts external ↔ row.Valid sorts external :=
  alpha_exact_interp sorts.interp row rename recover inverse external

theorem dedup_exact (sorts : Sorts) (row : Row) (external : Assignment) :
    (Row.mk row.columns row.constraints.dedup).Valid sorts external ↔ row.Valid sorts external :=
  dedup_exact_interp sorts.interp row external

end RwLogAnswers
