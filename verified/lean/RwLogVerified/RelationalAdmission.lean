import RwLogVerified.RelationalDiscrimination

/-! Admission tests every pinned argument of the same concrete alternative. -/
namespace RwLogVerified.RelationalAdmission

open Aeneas Aeneas.Std Result ControlFlow RwLog rwlog_relational
open SourceCertificate (RawTerm TermRecord TermAt rawPattern)
open alloc.vec (Vec)

private theorem returned {α : Type} {run : Result α} {post : α → Prop}
    (checked : WP.spec run post) : ∃ value, run = .ok value ∧ post value := by
  cases run using Result.cases with
  | ret value => exact ⟨value, rfl, (WP.spec_ok value).mp checked⟩
  | vis _ _ => simp at checked
  | div => simp at checked

private theorem read_slice {α : Type} {slice : Slice α} {i : Usize} {value : α}
    (found : slice.val[i.val]? = some value) : slice.index_usize i = .ok value := by
  simp [Slice.index_usize, found]

private theorem read_vec {α : Type} {vector : Vec α} {i : Usize} {value : α}
    (found : vector.val[i.val]? = some value) :
    Vec.index (core.slice.index.SliceIndexUsizeSlice α) vector i = .ok value := by
  rw [Vec.index_slice_index]
  simp [Vec.index_usize, found]

/-- The terms and ordered columns accessible through one alternative. -/
inductive AlternativeAt (source : Slice TermRecord) (tables : Slice demand.Table) :
    product.Alternative → Slice TermRecord → List Usize → Prop
  | source (left right first last : Usize) :
      AlternativeAt source tables (.Source left right first last) source [left, right]
  | finite {table row : Usize} {entry : demand.Table} {columns : Vec Usize}
      (tableAt : tables.val[table.val]? = some entry)
      (rowAt : entry.family.delta.val[row.val]? = some columns) :
      AlternativeAt source tables (.Finite table row) source columns.val
  | localSpan {table row : Usize} {entry : demand.Table} {terms : Vec TermRecord}
      {columns guards : Vec Usize} (tableAt : tables.val[table.val]? = some entry)
      (rowAt : entry.family.spans.val[row.val]? = some (terms, columns, guards)) :
      AlternativeAt source tables (.Scoped table row) terms.deref columns.val

theorem AlternativeAt.terms {source : Slice TermRecord} {tables : Slice demand.Table}
    {item : product.Alternative} {terms : Slice TermRecord} {columns : List Usize}
    (known : AlternativeAt source tables item terms columns) :
    restriction.Alternative.terms item source tables = .ok terms := by
  cases known with
  | source => rfl
  | finite => rfl
  | localSpan tableAt rowAt =>
    simp only [restriction.Alternative.terms, read_slice tableAt, read_vec rowAt, bind_ok]
    rfl

theorem AlternativeAt.column {source : Slice TermRecord} {tables : Slice demand.Table}
    {item : product.Alternative} {terms : Slice TermRecord} {columns : List Usize}
    (known : AlternativeAt source tables item terms columns) {i handle : Usize}
    (stored : columns[i.val]? = some handle) : restriction.Alternative.column item tables i = .ok handle := by
  cases known with
  | source left right first last =>
    by_cases zero : i = 0#usize
    · subst i
      have same : left = handle := by simpa using stored
      simp [restriction.Alternative.column, same]
    · have inside := (List.getElem?_eq_some_iff.mp stored).1
      have positive : i.val ≠ 0 := fun atZero => zero (UScalar.eq_of_val_eq atZero)
      have atRight : i.val = 1 := by simp at inside; omega
      have same : right = handle := by simpa [atRight] using stored
      simp [restriction.Alternative.column, zero, same]
  | finite tableAt rowAt =>
    simp only [restriction.Alternative.column, read_slice tableAt, read_vec rowAt, bind_ok]
    exact read_vec stored
  | localSpan tableAt rowAt =>
    simp only [restriction.Alternative.column, read_slice tableAt, read_vec rowAt, bind_ok]
    exact read_vec stored

/-- The comparison at a pinned argument, keeping the argument and alternative
column aligned by their position. Unpinned arguments make no comparison. -/
def TestAt (domains : restriction.Domains) (arguments : Slice Usize) (columns : List Usize)
    (position : Nat) (root bound : Usize) : Prop :=
  ∃ port : Usize, arguments.val[position]? = some port ∧ columns[position]? = some root ∧
    domains.roots.val[port.val]? = some (some bound)

structure Valid (symbols : Slice String) (terms source : Slice TermRecord)
    (domains : restriction.Domains) (arguments : Slice Usize) (columns : List Usize) : Prop where
  arity : columns.length = arguments.val.length
  ports : ∀ port ∈ arguments.val, port.val < domains.roots.val.length
  typed : ∀ {position root bound}, TestAt domains arguments columns position root bound →
    ∃ left right, TermAt symbols terms root left ∧ TermAt symbols source bound right

def PassesBefore (domains : restriction.Domains) (terms source : Slice TermRecord)
    (arguments : Slice Usize) (columns : List Usize) (limit : Nat) : Prop :=
  ∀ {position root bound}, position < limit → TestAt domains arguments columns position root bound →
    restriction.compatible terms root source bound = .ok true

def Rejected (domains : restriction.Domains) (terms source : Slice TermRecord)
    (arguments : Slice Usize) (columns : List Usize) : Prop :=
  ∃ position root bound, TestAt domains arguments columns position root bound ∧
    restriction.compatible terms root source bound = .ok false

def Outcome (domains : restriction.Domains) (terms source : Slice TermRecord)
    (arguments : Slice Usize) (columns : List Usize) : Bool → Prop
  | true => PassesBefore domains terms source arguments columns arguments.val.length
  | false => Rejected domains terms source arguments columns

/-- Every native admission terminates, accepting precisely when all pinned
positions pass the discriminator and identifying a failing position otherwise. -/
theorem admits_exact {symbols : Slice String} {terms source : Slice TermRecord}
    {tables : Slice demand.Table} {item : product.Alternative} {domains : restriction.Domains}
    {arguments : Slice Usize} {columns : List Usize}
    (alternative : AlternativeAt source tables item terms columns)
    (valid : Valid symbols terms source domains arguments columns) :
    domains.admits item arguments source tables ⦃ result => Outcome domains terms source arguments columns result ⦄ := by
  unfold restriction.Domains.admits restriction.Domains.admits_loop
  apply loop.spec_decr_nat (fun i : Usize => arguments.val.length - i.val)
    (fun i => i.val ≤ arguments.val.length ∧ PassesBefore domains terms source arguments columns i.val)
  · intro i ⟨bounded, before⟩
    simp only [restriction.Domains.admits_loop.body]
    split
    · have inside : i.val < arguments.val.length := by scalar_tac
      obtain ⟨next, call, moved⟩ := returned
        (Usize.add_spec (x := i) (y := 1#usize) (by have size := arguments.property; scalar_tac))
      have advance (current : ∀ root bound, TestAt domains arguments columns i.val root bound →
          restriction.compatible terms root source bound = .ok true) :
          (next.val ≤ arguments.val.length ∧ PassesBefore domains terms source arguments columns next.val) ∧
            arguments.val.length - next.val < arguments.val.length - i.val := by
        have nextAt : next.val = i.val + 1 := by simpa using moved
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro position root bound limit test
        by_cases earlier : position < i.val
        · exact before earlier test
        · have same : position = i.val := by omega
          subst position
          exact current root bound test
      let port := arguments.val[i.val]
      have portAt : arguments.val[i.val]? = some port := List.getElem?_eq_getElem inside
      have portBound : port.val < domains.roots.val.length := valid.ports port (List.getElem_mem inside)
      let known := domains.roots.val[port.val]
      have knownAt : domains.roots.val[port.val]? = some known := List.getElem?_eq_getElem portBound
      rw [read_slice portAt, bind_ok, read_vec knownAt, bind_ok]
      cases pin : known with
      | none =>
        simp only [call, bind_ok, WP.spec_ok]
        refine advance ?_
        rintro _ bound ⟨other, atOther, _, pinned⟩
        obtain rfl := Option.some.inj (atOther.symm.trans portAt)
        rw [knownAt, pin] at pinned
        cases pinned
      | some bound =>
        have colBound : i.val < columns.length := by rwa [valid.arity]
        let root := columns[i.val]
        have rootAt : columns[i.val]? = some root := List.getElem?_eq_getElem colBound
        have pinned : domains.roots.val[port.val]? = some (some bound) := knownAt.trans (congrArg some pin)
        have tested : TestAt domains arguments columns i.val root bound := ⟨port, portAt, rootAt, pinned⟩
        obtain ⟨left, right, leftAt, rightAt⟩ := valid.typed tested
        obtain ⟨flag, compared⟩ := RelationalDiscrimination.compatible_terminates leftAt rightAt
        simp only [alternative.terms, bind_ok, alternative.column rootAt, compared]
        cases flag with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          exact ⟨i.val, root, bound, tested, compared⟩
        | true =>
          simp only [↓reduceIte, call, bind_ok, WP.spec_ok]
          refine advance ?_
          rintro otherRoot otherBound ⟨other, atOther, atOtherRoot, atOtherBound⟩
          obtain rfl := Option.some.inj (atOther.symm.trans portAt)
          obtain rfl := Option.some.inj (atOtherRoot.symm.trans rootAt)
          obtain rfl := Option.some.inj (Option.some.inj (atOtherBound.symm.trans pinned))
          exact compared
    · have final : i.val = arguments.val.length := by scalar_tac
      rw [WP.spec_ok]
      rw [final] at before
      exact before
  · exact ⟨by simp, by simp [PassesBefore]⟩

private theorem no_rejected {domains : restriction.Domains} {terms source : Slice TermRecord}
    {arguments : Slice Usize} {columns : List Usize}
    (passes : PassesBefore domains terms source arguments columns arguments.val.length)
    (rejected : Rejected domains terms source arguments columns) : False := by
  obtain ⟨_, _, _, test, failed⟩ := rejected
  have found := test.choose_spec.1
  have passed := passes (List.getElem?_eq_some_iff.mp found).1 test
  cases Result.ok_injective (passed.symm.trans failed)

theorem admits_false_iff {symbols : Slice String} {terms source : Slice TermRecord}
    {tables : Slice demand.Table} {item : product.Alternative} {domains : restriction.Domains}
    {arguments : Slice Usize} {columns : List Usize}
    (alternative : AlternativeAt source tables item terms columns)
    (valid : Valid symbols terms source domains arguments columns) :
    domains.admits item arguments source tables = .ok false ↔ Rejected domains terms source arguments columns := by
  obtain ⟨flag, actual, outcome⟩ := returned (admits_exact alternative valid)
  cases flag with
  | false => exact ⟨fun _ => outcome, fun _ => actual⟩
  | true =>
    exact ⟨fun result => (by cases Result.ok_injective (result.symm.trans actual)),
      fun failed => (no_rejected outcome failed).elim⟩

theorem admits_true_iff {symbols : Slice String} {terms source : Slice TermRecord}
    {tables : Slice demand.Table} {item : product.Alternative} {domains : restriction.Domains}
    {arguments : Slice Usize} {columns : List Usize}
    (alternative : AlternativeAt source tables item terms columns)
    (valid : Valid symbols terms source domains arguments columns) :
    domains.admits item arguments source tables = .ok true ↔
      PassesBefore domains terms source arguments columns arguments.val.length := by
  obtain ⟨flag, actual, outcome⟩ := returned (admits_exact alternative valid)
  cases flag with
  | true => exact ⟨fun _ => outcome, fun _ => actual⟩
  | false =>
    exact ⟨fun result => (by cases Result.ok_injective (result.symm.trans actual)),
      fun passes => (no_rejected passes outcome).elim⟩

/-- If separate valuations realize the same values at the pinned positions,
the concrete native filter keeps the alternative, at any argument width. -/
theorem admits_of_equal {symbols : Slice String} {terms source : Slice TermRecord}
    {tables : Slice demand.Table} {item : product.Alternative} {domains : restriction.Domains}
    {arguments : Slice Usize} {columns : List Usize} {spell : Nat → Sym}
    (alternative : AlternativeAt source tables item terms columns)
    (valid : Valid symbols terms source domains arguments columns)
    (injective : Function.Injective spell)
    (spelled : ∀ (id : Usize) label, symbols.val[id.val]? = some label → spell id.val = label)
    (σ τ : Nat → GTerm)
    (realizes : ∀ {position root bound}, TestAt domains arguments columns position root bound →
      ∃ left right, TermAt symbols terms root left ∧ TermAt symbols source bound right ∧
        (rawPattern left).bind σ = (rawPattern right).bind τ) :
    domains.admits item arguments source tables = .ok true := by
  apply (admits_true_iff alternative valid).mpr
  intro position root bound _ test
  obtain ⟨_, _, leftAt, rightAt, equal⟩ := realizes test
  exact RelationalDiscrimination.compatible_of_equal injective spelled leftAt rightAt equal

end RwLogVerified.RelationalAdmission
