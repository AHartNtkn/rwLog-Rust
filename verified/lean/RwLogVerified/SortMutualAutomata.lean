import RwLogVerified.SortAutomataNative

/-!
# Native certificates for mutually recursive explicit sorts

One closed state table is shared by every declaration. Each column records
the prefix validity of its original cases and the first matching case's
membership for each state.
-/

open Aeneas Aeneas.Std Result ControlFlow RwLog rwlog_core alloc.vec

namespace RwLogVerified.SortMutualAutomata

open SortAutomataNative (FirstAt SymbolRow AtomsAt AcceptingAt MemberAt Coverage)
open SortDecision (symbol decodeCase decodeDeclaration)

abbrev Decl := sort_decision.Declaration
abbrev Case := sort_decision.Case
abbrev Column := sort_mutual_automata.DeclarationColumn
abbrev Candidate := sort_mutual_automata.Candidate

variable {nm : Option Nat → Sym}

private theorem name_position_loop_spec (sorts : Slice Decl) (key : U32) (index : Usize)
    (hi : index.val ≤ sorts.val.length)
    (hp : ∀ row ∈ sorts.val.take index.val, row.name ≠ key) :
    sort_mutual_automata.name_position_loop sorts key index ⦃ result =>
      FirstAt sorts.val (fun row => row.name = key) result ⦄ := by
  unfold sort_mutual_automata.name_position_loop
  apply loop.spec_decr_nat (fun i : Usize => sorts.val.length - i.val)
    (fun i => i.val ≤ sorts.val.length ∧ ∀ row ∈ sorts.val.take i.val, row.name ≠ key)
  · intro index ⟨hi, hp⟩
    unfold sort_mutual_automata.name_position_loop.body
    dsimp only
    split
    · have hidx : index.val < sorts.val.length := by scalar_tac
      step with Slice.index_usize_spec sorts index hidx as ⟨row, hrow⟩
      split
      · rename_i hm
        exact (WP.spec_ok _).mpr ⟨hi, hp, fun _ => hrow ▸ hm⟩
      · rename_i hne
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        have hval : next.val = index.val + 1 := hn
        refine ⟨by omega, ?_, by omega⟩
        rw [hval, List.take_succ_eq_append_getElem hidx, ← hrow]
        intro candidate hmem
        rcases List.mem_append.mp hmem with hmem | hmem
        · exact hp candidate hmem
        · obtain rfl := List.mem_singleton.mp hmem
          exact hne
    · exact (WP.spec_ok _).mpr ⟨hi, hp, fun _ => by scalar_tac⟩
  · exact ⟨hi, hp⟩

theorem name_position_spec (sorts : Slice Decl) (key : U32) :
    sort_mutual_automata.name_position sorts key ⦃ result =>
      FirstAt sorts.val (fun row => row.name = key) result ⦄ := by
  unfold sort_mutual_automata.name_position
  exact name_position_loop_spec sorts key 0#usize (by simp) (by simp)

theorem source_lookup (hnm : Function.Injective nm) {sorts : List Decl} {key : U32} {pos : Usize}
    (h : FirstAt sorts (fun row => row.name = key) pos) :
    (sorts.map (decodeDeclaration nm)).lookup (symbol nm key) =
      (sorts[pos.val]?).map (fun row => (decodeDeclaration nm row).2) := by
  have he (row : Decl) :
      ((symbol nm key == (decodeDeclaration nm row).1)) = decide (row.name = key) := by
    have hinj : Function.Injective (symbol nm) :=
      fun left right he => UScalar.eq_of_val_eq (Option.some.inj (hnm he))
    apply Bool.eq_iff_iff.mpr
    simp only [decodeDeclaration, beq_iff_eq, hinj.eq_iff, decide_eq_true_eq]
    exact eq_comm
  rw [List.lookup_eq_findSome?, List.findSome?_map]
  simp only [Function.comp_def, he]
  rw [← h.find_eq_getElem?, ← List.findSome?_guard, List.map_findSome?]
  congr 1
  funext row
  by_cases hp : row.name = key <;> simp [Option.guard, hp]

/-- The native column lookup uses the same first-hit position as source
lookup. Missing names yield no column, even when later queries use it. -/
theorem member_column_spec (sorts : Slice Decl) (columns : Slice Column) (key : U32)
    (hlen : columns.val.length = sorts.val.length) :
    sort_mutual_automata.member_column sorts columns key ⦃ out =>
      ∃ pos, FirstAt sorts.val (fun row => row.name = key) pos ∧
        out = (columns.val[pos.val]?).map (fun column => column.member.deref) ⦄ := by
  unfold sort_mutual_automata.member_column
  step with name_position_spec sorts key as ⟨pos, hpos⟩
  split
  · have hp : pos.val = sorts.val.length := by scalar_tac
    exact (WP.spec_ok _).mpr ⟨pos, hpos, by simp [List.getElem?_eq_none (by omega : columns.val.length ≤ pos.val)]⟩
  · have hb := hpos.bound
    have hi : pos.val < columns.val.length := by scalar_tac
    step with Slice.index_usize_spec columns pos hi as ⟨column, hcolumn⟩
    refine ⟨pos, hpos, ?_⟩
    rw [List.getElem?_eq_getElem hi, ← hcolumn]
    rfl

def TableOf (candidate : Candidate) : TreeAutomataNative.Machine :=
  ⟨candidate.symbols, candidate.default, candidate.applications, candidate.accepting⟩

def ColumnFlag (columns : List Column) (pos state : Nat) : Prop :=
  ∃ col, columns[pos]? = some col ∧ col.member.val[state]? = some true

def Admits (sorts : List Decl) (columns : List Column) (key : U32) (state : Nat) : Prop :=
  ∃ pos, FirstAt sorts (fun row => row.name = key) pos ∧ ColumnFlag columns pos.val state

theorem admittance_at {sorts : List Decl} {columns : List Column} {key : U32} {state : Nat}
    {pos : Usize} (h : FirstAt sorts (fun row => row.name = key) pos) :
    Admits sorts columns key state ↔ ColumnFlag columns pos.val state := by
  constructor
  · rintro ⟨other, ho, hh⟩
    obtain rfl := ho.unique h
    exact hh
  · exact fun hh => ⟨pos, h, hh⟩

def Requires (sorts : List Decl) (columns : List Column) (caseRow : Case) (argument state : Nat) : Prop :=
  match caseRow.children.val[argument]? with
  | some (some key) => Admits sorts columns key state
  | none | some none => True

def MemberLengths (columns : List Column) (states : Nat) : Prop :=
  ∀ column ∈ columns, column.member.val.length = states

theorem requires_spec (sorts : Slice Decl) (columns : Slice Column) (caseRow : Case)
    (argument state : Usize) {states : Nat} (hcols : columns.val.length = sorts.val.length)
    (hmembers : MemberLengths columns.val states) (hstate : state.val < states) :
    sort_mutual_automata.requires sorts columns caseRow argument state ⦃ result =>
      result = true ↔ Requires sorts.val columns.val caseRow argument.val state.val ⦄ := by
  unfold sort_mutual_automata.requires
  dsimp only
  split
  · have hn : caseRow.children.val[argument.val]? = none := List.getElem?_eq_none (by scalar_tac)
    exact (WP.spec_ok _).mpr (by simp [Requires, hn])
  · have hi : argument.val < caseRow.children.val.length := by scalar_tac
    step with Vec.index_usize_spec caseRow.children argument hi as ⟨requirement, he⟩
    have hreq : caseRow.children.val[argument.val]? = some requirement :=
      (List.getElem?_eq_getElem hi).trans (congrArg some he.symm)
    cases requirement with
    | none => exact (WP.spec_ok _).mpr (by simp [Requires, hreq])
    | some key =>
      step with member_column_spec sorts columns key hcols as ⟨selected, pos, hpos, hselected⟩
      have hrel := admittance_at (columns := columns.val) (state := state.val) hpos
      cases hp : columns.val[pos.val]? with
      | none =>
        have he : selected = none := by simpa only [hp, Option.map_none] using hselected
        rw [he]
        exact (WP.spec_ok _).mpr (by simp [Requires, hreq, hrel, ColumnFlag, hp])
      | some col =>
        have he : selected = some col.member.deref := by
          simpa only [hp, Option.map_some] using hselected
        rw [he]
        have hs : state.val < col.member.val.length := by
          rw [hmembers col (List.mem_of_getElem? hp)]
          exact hstate
        have hderef : col.member.deref.val = col.member.val := by simp [Vec.deref]
        have hs' : state.val < col.member.deref.val.length := hderef.symm ▸ hs
        step with Slice.index_usize_spec col.member.deref state hs' as ⟨result, hresult⟩
        have hg : col.member.val[state.val] = result := by
          have heq := congrArg (fun values : List Bool => values[state.val]?) hderef
          rw [List.getElem?_eq_getElem hs', List.getElem?_eq_getElem hs, ← hresult] at heq
          exact Option.some.inj heq.symm
        simp [Requires, hreq, hrel, ColumnFlag, hp, List.getElem?_eq_getElem hs, hg]

structure ColumnAt (candidate : Candidate) (limit largest : Nat) (decl : Decl)
    (column : Column) : Prop where
  explicit : decl.default = none
  length : column.passed.val.length = candidate.shapes.val.length * decl.cases.val.length
  memberLength : column.member.val.length = candidate.shapes.val.length
  coverage : ∀ c ∈ decl.cases.val, c.children.val.length ≤ largest ∧ c.children.val.length < limit ∧
    ∃ row ∈ candidate.symbols.val, row.symbol = c.constructor
  atoms : AtomsAt decl.cases.val candidate.symbols.val candidate.shapes.val column.passed.val candidate.default
  member : ∀ state < candidate.shapes.val.length, AcceptingAt decl.cases.val candidate.symbols.val
    candidate.shapes.val column.passed.val column.member.val true state

def ColumnsAt (sorts : List Decl) (candidate : Candidate) (limit largest checked : Nat) : Prop :=
  ∀ index (hi : index < sorts.length), index < checked →
    ∃ column, candidate.columns.val[index]? = some column ∧ ColumnAt candidate limit largest sorts[index] column

private theorem ColumnAt.mono {candidate : Candidate} {limit lower upper : Nat} {decl : Decl}
    {column : Column} (h : ColumnAt candidate limit lower decl column) (hmax : lower ≤ upper) :
    ColumnAt candidate limit upper decl column :=
  ⟨h.explicit, h.length, h.memberLength,
    fun c hc => let ⟨hl, hr⟩ := h.coverage c hc; ⟨hl.trans hmax, hr⟩,
    h.atoms, h.member⟩

private theorem member_lengths {sorts : List Decl} {candidate : Candidate} {limit largest : Nat}
    (hwidth : candidate.columns.val.length = sorts.length)
    (hcols : ColumnsAt sorts candidate limit largest sorts.length) :
    MemberLengths candidate.columns.val candidate.shapes.val.length := by
  intro col hcol
  obtain ⟨index, hi, hindex⟩ := List.getElem_of_mem hcol
  have hlt : index < sorts.length := hwidth ▸ hi
  obtain ⟨column, hcolumn, h⟩ := hcols index hlt hlt
  rw [List.getElem?_eq_getElem hi, hindex] at hcolumn
  obtain rfl := Option.some.inj hcolumn
  exact h.memberLength



def ColumnsLayout (sorts : List Decl) (candidate : Candidate) : Prop :=
  ∀ i (hi : i < sorts.length), ∃ column, candidate.columns.val[i]? = some column ∧
    column.passed.val.length = candidate.shapes.val.length * sorts[i].cases.val.length

theorem columns_layout {sorts : List Decl} {candidate : Candidate} {limit largest : Nat}
    (h : ColumnsAt sorts candidate limit largest sorts.length) : ColumnsLayout sorts candidate := by
  intro i hi
  obtain ⟨column, hc, hcol⟩ := h i hi hi
  exact ⟨column, hc, hcol.length⟩

def BitsAt (sorts : List Decl) (columns : List Column) (cases : List Case) (passed : List Bool)
    (arity left right result checked : Nat) : Prop :=
  ∀ j (hj : j < cases.length), j < checked →
    (SortAutomataNative.Flag passed cases.length result j ↔ SortAutomataNative.Flag passed cases.length left j ∧
      Requires sorts columns cases[j] arity right)

def ColumnTransitions (sorts : List Decl) (columns : List Column) (arity left right result checked : Nat) :
    Prop :=
  ∀ i (hi : i < sorts.length), i < checked →
    ∃ column, columns[i]? = some column ∧ BitsAt sorts columns sorts[i].cases.val column.passed.val
      arity left right result sorts[i].cases.val.length

def TransitionAt (sorts : List Decl) (candidate : Candidate) (overflow left right result : Nat) : Prop :=
  ∃ old updated, candidate.shapes.val[left]? = some old ∧
    candidate.shapes.val[result]? = some updated ∧ updated.root = old.root ∧
    updated.arity.val = min (old.arity.val + 1) overflow ∧
    ColumnTransitions sorts candidate.columns.val old.arity.val left right result sorts.length

def PairsAt (sorts : List Decl) (candidate : Candidate) (overflow checked : Nat) : Prop :=
  ∀ pair < checked, ∃ result, candidate.applications.val[pair]? = some result ∧
    TransitionAt sorts candidate overflow (pair / candidate.shapes.val.length)
      (pair % candidate.shapes.val.length) result.val

def ResultAt (sorts : List Decl) (candidate : Candidate) (query : U32) : Prop :=
  ∀ state < candidate.shapes.val.length,
    candidate.accepting.val[state]? = some true ↔ Admits sorts candidate.columns.val query state

structure TableChecks (sorts : List Decl) (candidate : Candidate) (query : U32) (limit largest : Nat) :
    Prop where
  valid : TreeAutomataNative.Valid (TableOf candidate)
  nonempty : 0 < sorts.length
  width : candidate.shapes.val.length = candidate.accepting.val.length
  columnsWidth : candidate.columns.val.length = sorts.length
  columns : ColumnsAt sorts candidate limit largest sorts.length
  pairs : PairsAt sorts candidate (largest + 1) candidate.applications.val.length
  accepting : ResultAt sorts candidate query


private theorem length_bound {α : Type} (slice : Slice α) : slice.val.length ≤ Usize.max := by
  scalar_tac

private theorem rectangular_lt {states width state col : Nat} (hs : state < states) (hc : col < width) :
    state * width + col < states * width := by
  calc
    _ < state * width + width := Nat.add_lt_add_left hc _
    _ = (state + 1) * width := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hs)

private theorem scalar_eq_of_not_bne {x y : Usize} (h : ¬ (x != y) = true) : x = y :=
  not_ne_iff.mp (fun hn => h (bne_iff_ne.mpr hn))

private theorem bool_eq_of_not_bne {x y : Bool} (h : ¬ (x != y) = true) : x = y :=
  not_ne_iff.mp (fun hn => h (bne_iff_ne.mpr hn))

private theorem check_bits_loop_spec (sorts : Slice Decl) (columns : Slice Column) (cases : Slice Case)
    (passed : Slice Bool) (argument right old new index : Usize) (left result states : Nat)
    (hcols : columns.val.length = sorts.val.length) (hmembers : MemberLengths columns.val states)
    (hlen : passed.val.length = states * cases.val.length)
    (hl : left < states) (hr : right.val < states) (hout : result < states)
    (hold : old.val = left * cases.val.length) (hnew : new.val = result * cases.val.length)
    (hi : index.val ≤ cases.val.length)
    (hp : BitsAt sorts.val columns.val cases.val passed.val argument.val left right.val result index.val) :
    sort_mutual_automata.check_bits_loop sorts columns cases passed argument right old new index ⦃ checked =>
      checked = true → BitsAt sorts.val columns.val cases.val passed.val argument.val left right.val result
        cases.val.length ⦄ := by
  unfold sort_mutual_automata.check_bits_loop
  apply loop.spec_decr_nat (fun i : Usize => cases.val.length - i.val)
    (fun i => i.val ≤ cases.val.length ∧
      BitsAt sorts.val columns.val cases.val passed.val argument.val left right.val result i.val)
  · intro index ⟨hi, hp⟩
    unfold sort_mutual_automata.check_bits_loop.body
    dsimp only
    split
    · have hidx : index.val < cases.val.length := by scalar_tac
      have hLeft : old.val + index.val < passed.val.length := by
        rw [hold, hlen]
        exact rectangular_lt hl hidx
      have hRight : new.val + index.val < passed.val.length := by
        rw [hnew, hlen]
        exact rectangular_lt hout hidx
      have hMax := length_bound passed
      step with Usize.add_spec (x := old) (y := index) (by omega) as ⟨oldIndex, ho⟩
      have hiOld : oldIndex.val < passed.val.length := by omega
      step with Slice.index_usize_spec passed oldIndex hiOld as ⟨prior, hprior⟩
      have hexpected :
          (if prior then do
            let row ← Slice.index_usize cases index
            sort_mutual_automata.requires sorts columns row argument right
          else ok false) ⦃ out => out = true ↔
            SortAutomataNative.Flag passed.val cases.val.length left index.val ∧
              Requires sorts.val columns.val (cases.val[index.val]'hidx) argument.val right.val ⦄ := by
        have hh : oldIndex.val = left * cases.val.length + index.val := ho.trans (by rw [hold])
        have hflag : SortAutomataNative.Flag passed.val cases.val.length left index.val ↔ prior = true := by
          unfold SortAutomataNative.Flag
          rw [← hh, List.getElem?_eq_getElem hiOld, ← hprior, Option.some.injEq]
        rw [hflag]
        split
        · rename_i htrue
          step with Slice.index_usize_spec cases index hidx as ⟨row, hrow⟩
          rw [← hrow]
          simpa only [htrue, true_and] using requires_spec sorts columns row argument right hcols hmembers hr
        · rename_i hfalse
          exact (WP.spec_ok _).mpr (by simp [hfalse])
      step with hexpected as ⟨expected, hexpect⟩
      step with Usize.add_spec (x := new) (y := index) (by omega) as ⟨newIndex, hni⟩
      have hiNew : newIndex.val < passed.val.length := by omega
      step with Slice.index_usize_spec passed newIndex hiNew as ⟨actual, hactual⟩
      split
      · exact (WP.spec_ok _).mpr (by simp)
      · rename_i heq
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
        have hv : next.val = index.val + 1 := hnext
        refine ⟨by omega, ?_, by omega⟩
        intro col hcol hcheck
        by_cases hbefore : col < index.val
        · exact hp col hcol hbefore
        · have hc : col = index.val := by omega
          subst col
          have hnew' : newIndex.val = result * cases.val.length + index.val := hni.trans (by rw [hnew])
          unfold SortAutomataNative.Flag
          rw [← hnew', List.getElem?_eq_getElem hiNew, ← hactual, Option.some.injEq]
          exact (bool_eq_of_not_bne heq) ▸ hexpect
    · have he : index.val = cases.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (fun _ => he ▸ hp)
  · exact ⟨hi, hp⟩

theorem check_bits_spec (sorts : Slice Decl) (columns : Slice Column) (cases : Slice Case)
    (passed : Slice Bool) (argument left right result : Usize) {states : Nat}
    (hcols : columns.val.length = sorts.val.length) (hmembers : MemberLengths columns.val states)
    (hlen : passed.val.length = states * cases.val.length)
    (hl : left.val < states) (hr : right.val < states) (ho : result.val < states) :
    sort_mutual_automata.check_bits sorts columns cases passed argument left right result ⦃ checked =>
      checked = true → BitsAt sorts.val columns.val cases.val passed.val argument.val left.val right.val result.val
        cases.val.length ⦄ := by
  unfold sort_mutual_automata.check_bits
  have hb := length_bound passed
  have hm (state : Nat) (hs : state ≤ states) : state * cases.val.length ≤ Usize.max :=
    (Nat.mul_le_mul_right _ hs).trans (hlen ▸ hb)
  step with Usize.mul_spec (x := left) (y := cases.len) (hm left.val (Nat.le_of_lt hl)) as ⟨old, hold⟩
  step with Usize.mul_spec (x := result) (y := cases.len) (hm result.val (Nat.le_of_lt ho)) as ⟨new, hnew⟩
  exact check_bits_loop_spec sorts columns cases passed argument right old new 0#usize left.val result.val
    states hcols hmembers hlen hl hr ho hold hnew (by simp) (by simp [BitsAt])

private theorem next_arity_spec (previous overflow : Usize) :
    (if previous < overflow then previous + 1#usize else ok overflow) ⦃ out =>
      out.val = min (previous.val + 1) overflow.val ⦄ := by
  split
  · have hstep : previous.val + 1 ≤ overflow.val := by scalar_tac
    step with Usize.add_spec (x := previous) (y := 1#usize) (by scalar_tac) as ⟨out, ho⟩
    rw [Nat.min_eq_left hstep]
    exact ho
  · have hge : overflow.val ≤ previous.val + 1 := by scalar_tac
    exact (WP.spec_ok _).mpr (Nat.min_eq_right hge).symm

private theorem check_transition_loop_spec (sorts : Slice Decl) (candidate : Candidate)
    (left right result arity index : Usize)
    (hwidth : candidate.columns.val.length = sorts.val.length)
    (hcols : ColumnsLayout sorts.val candidate)
    (hmembers : MemberLengths candidate.columns.val candidate.shapes.val.length)
    (hl : left.val < candidate.shapes.val.length) (hr : right.val < candidate.shapes.val.length)
    (ho : result.val < candidate.shapes.val.length) (hi : index.val ≤ sorts.val.length)
    (hp : ColumnTransitions sorts.val candidate.columns.val arity.val left.val right.val result.val index.val) :
    sort_mutual_automata.check_transition_loop sorts candidate.columns left right result arity index ⦃ checked =>
      checked = true → ColumnTransitions sorts.val candidate.columns.val arity.val left.val right.val result.val
        sorts.val.length ⦄ := by
  unfold sort_mutual_automata.check_transition_loop
  apply loop.spec_decr_nat (fun i : Usize => sorts.val.length - i.val)
    (fun i => i.val ≤ sorts.val.length ∧
      ColumnTransitions sorts.val candidate.columns.val arity.val left.val right.val result.val i.val)
  · intro index ⟨hi, hp⟩
    unfold sort_mutual_automata.check_transition_loop.body
    dsimp only
    split
    · have hidx : index.val < sorts.val.length := by scalar_tac
      have hcol : index.val < candidate.columns.val.length := hwidth.symm ▸ hidx
      step with Slice.index_usize_spec sorts index hidx as ⟨decl, hd⟩
      step with Slice.index_usize_spec candidate.columns index hcol as ⟨column, hc⟩
      obtain ⟨checkedCol, hcheckedCol, hchecked⟩ := hcols index.val hidx
      have hentry := (List.getElem?_eq_getElem hcol).trans (congrArg some hc.symm)
      rw [hentry] at hcheckedCol
      obtain rfl := Option.some.inj hcheckedCol
      rw [← hd] at hchecked
      have hCases : decl.cases.deref.val = decl.cases.val := by simp [Vec.deref]
      have hPassed : column.passed.deref.val = column.passed.val := by simp [Vec.deref]
      have hlen : column.passed.deref.val.length = candidate.shapes.val.length * decl.cases.deref.val.length := by
        rw [hCases, hPassed]
        exact hchecked
      step with check_bits_spec sorts candidate.columns decl.cases.deref column.passed.deref arity left right
        result hwidth hmembers hlen hl hr ho as ⟨accept, ha⟩
      split
      · rename_i ht
        have hbits := ha ht
        rw [hCases, hPassed, hd] at hbits
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
        have he : next.val = index.val + 1 := hnext
        refine ⟨by omega, ?_, by omega⟩
        intro col hcol hcheck
        by_cases hbefore : col < index.val
        · exact hp col hcol hbefore
        · have hcurrent : col = index.val := by omega
          subst col
          exact ⟨column, hentry, hbits⟩
      · exact (WP.spec_ok _).mpr (by simp)
    · have he : index.val = sorts.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (fun _ => he ▸ hp)
  · exact ⟨hi, hp⟩

theorem check_transition_layout_spec (sorts : Slice Decl) (candidate : Candidate) (overflow left right result : Usize)
    (hwidth : candidate.columns.val.length = sorts.val.length)
    (hcols : ColumnsLayout sorts.val candidate)
    (hmembers : MemberLengths candidate.columns.val candidate.shapes.val.length)
    (hl : left.val < candidate.shapes.val.length) (hr : right.val < candidate.shapes.val.length)
    (ho : result.val < candidate.shapes.val.length) :
    sort_mutual_automata.check_transition sorts candidate.columns candidate.shapes overflow left right result ⦃ checked =>
      checked = true → TransitionAt sorts.val candidate overflow.val left.val right.val result.val ⦄ := by
  unfold sort_mutual_automata.check_transition
  step with Slice.index_usize_spec candidate.shapes left hl as ⟨old, hold⟩
  step with Slice.index_usize_spec candidate.shapes result ho as ⟨updated, hupdated⟩
  split
  · exact (WP.spec_ok _).mpr (by simp)
  · rename_i hr'
    step with next_arity_spec old.arity overflow as ⟨arity, ha⟩
    split
    · exact (WP.spec_ok _).mpr (by simp)
    · rename_i harity
      refine WP.spec_mono (check_transition_loop_spec sorts candidate left right result old.arity 0#usize
        hwidth hcols hmembers hl hr ho (by simp) (by simp [ColumnTransitions])) ?_
      intro checked hbits ht
      exact ⟨old, updated, (List.getElem?_eq_getElem hl).trans (congrArg some hold.symm),
        (List.getElem?_eq_getElem ho).trans (congrArg some hupdated.symm),
        scalar_eq_of_not_bne hr', (congrArg UScalar.val (scalar_eq_of_not_bne harity)).trans ha,
        hbits ht⟩

private theorem check_pairs_loop_spec (sorts : Slice Decl) (candidate : Candidate)
    (overflow pair : Usize)
    (hwidth : candidate.columns.val.length = sorts.val.length)
    (hcols : ColumnsLayout sorts.val candidate)
    (hmembers : MemberLengths candidate.columns.val candidate.shapes.val.length)
    (hshape : candidate.applications.val.length = candidate.shapes.val.length * candidate.shapes.val.length)
    (hbound : ∀ result ∈ candidate.applications.val, result.val < candidate.shapes.val.length)
    (hi : pair.val ≤ candidate.applications.val.length)
    (hp : PairsAt sorts.val candidate overflow.val pair.val) :
    sort_mutual_automata.check_pairs_loop sorts candidate.columns candidate.shapes candidate.applications
      overflow candidate.shapes.len pair ⦃ checked =>
        checked = true → PairsAt sorts.val candidate overflow.val candidate.applications.val.length ⦄ := by
  unfold sort_mutual_automata.check_pairs_loop
  apply loop.spec_decr_nat (fun pair : Usize => candidate.applications.val.length - pair.val)
    (fun pair => pair.val ≤ candidate.applications.val.length ∧ PairsAt sorts.val candidate overflow.val pair.val)
  · intro pair ⟨hi, hp⟩
    unfold sort_mutual_automata.check_pairs_loop.body
    dsimp only
    split
    · have hidx : pair.val < candidate.applications.val.length := by scalar_tac
      have hpos : 0 < candidate.shapes.val.length := by
        by_contra hn
        have hz : candidate.shapes.val.length = 0 := by omega
        rw [hshape, hz] at hidx
        exact Nat.not_lt_zero _ hidx
      have hnz : candidate.shapes.len.val ≠ 0 := Nat.ne_of_gt hpos
      step with Usize.div_spec pair (y := candidate.shapes.len) hnz as ⟨left, hleft⟩
      step with Usize.rem_spec pair (y := candidate.shapes.len) hnz as ⟨right, hright⟩
      have hl : left.val < candidate.shapes.val.length := by
        rw [hleft]
        exact (Nat.div_lt_iff_lt_mul hpos).mpr (hshape ▸ hidx)
      have hr : right.val < candidate.shapes.val.length := by
        rw [hright]
        exact Nat.mod_lt _ hpos
      step with Slice.index_usize_spec candidate.applications pair hidx as ⟨result, hresult⟩
      have hresultMem : result ∈ candidate.applications.val := by rw [hresult]; exact List.getElem_mem _
      step with check_transition_layout_spec sorts candidate overflow left right result
        hwidth hcols hmembers hl hr (hbound result hresultMem) as ⟨checked, hchecked⟩
      split
      · rename_i hok
        have ht := hchecked hok
        rw [hleft, hright] at ht
        step with Usize.add_spec (x := pair) (y := 1#usize) (by scalar_tac) as ⟨after, ha⟩
        have hval : after.val = pair.val + 1 := ha
        refine ⟨by omega, ?_, by omega⟩
        intro index hbefore
        by_cases he : index = pair.val
        · subst index
          exact ⟨result, (List.getElem?_eq_getElem hidx).trans (congrArg some hresult.symm), ht⟩
        · exact hp index (by omega)
      · exact (WP.spec_ok _).mpr (by simp)
    · have he : pair.val = candidate.applications.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (fun _ => he ▸ hp)
  · exact ⟨hi, hp⟩

theorem check_pairs_layout_spec (sorts : Slice Decl) (candidate : Candidate) (overflow : Usize)
    (hwidth : candidate.columns.val.length = sorts.val.length)
    (hcols : ColumnsLayout sorts.val candidate)
    (hmembers : MemberLengths candidate.columns.val candidate.shapes.val.length)
    (hshape : candidate.applications.val.length = candidate.shapes.val.length * candidate.shapes.val.length)
    (hbound : ∀ result ∈ candidate.applications.val, result.val < candidate.shapes.val.length) :
    sort_mutual_automata.check_pairs sorts candidate.columns candidate.shapes candidate.applications overflow
      ⦃ checked => checked = true → PairsAt sorts.val candidate overflow.val candidate.applications.val.length ⦄ := by
  unfold sort_mutual_automata.check_pairs
  exact check_pairs_loop_spec sorts candidate overflow 0#usize hwidth hcols hmembers hshape hbound
    (by simp) (by simp [PairsAt])

theorem check_transition_spec (sorts : Slice Decl) (candidate : Candidate) (overflow left right result : Usize)
    {limit largest : Nat} (hwidth : candidate.columns.val.length = sorts.val.length)
    (hcols : ColumnsAt sorts.val candidate limit largest sorts.val.length)
    (hmembers : MemberLengths candidate.columns.val candidate.shapes.val.length)
    (hl : left.val < candidate.shapes.val.length) (hr : right.val < candidate.shapes.val.length)
    (ho : result.val < candidate.shapes.val.length) :
    sort_mutual_automata.check_transition sorts candidate.columns candidate.shapes overflow left right result ⦃ checked =>
      checked = true → TransitionAt sorts.val candidate overflow.val left.val right.val result.val ⦄ :=
  check_transition_layout_spec sorts candidate overflow left right result hwidth (columns_layout hcols)
    hmembers hl hr ho

theorem check_pairs_spec (sorts : Slice Decl) (candidate : Candidate) (overflow : Usize)
    {limit largest : Nat} (hwidth : candidate.columns.val.length = sorts.val.length)
    (hcols : ColumnsAt sorts.val candidate limit largest sorts.val.length)
    (hmembers : MemberLengths candidate.columns.val candidate.shapes.val.length)
    (hshape : candidate.applications.val.length = candidate.shapes.val.length * candidate.shapes.val.length)
    (hbound : ∀ result ∈ candidate.applications.val, result.val < candidate.shapes.val.length) :
    sort_mutual_automata.check_pairs sorts candidate.columns candidate.shapes candidate.applications overflow
      ⦃ checked => checked = true → PairsAt sorts.val candidate overflow.val candidate.applications.val.length ⦄ :=
  check_pairs_layout_spec sorts candidate overflow hwidth (columns_layout hcols) hmembers hshape hbound

def SelectedAt (selected : Option (Slice Bool)) (state : Nat) : Prop :=
  (selected.bind fun member => member.val[state]?) = some true

private theorem check_query_loop_spec (accepting : Slice Bool) (selected : Option (Slice Bool)) (state : Usize)
    (hlen : ∀ member, selected = some member → member.val.length = accepting.val.length)
    (hi : state.val ≤ accepting.val.length)
    (hp : ∀ i < state.val, accepting.val[i]? = some true ↔ SelectedAt selected i) :
    sort_mutual_automata.check_query_loop accepting selected state ⦃ result =>
      result = true → ∀ i < accepting.val.length, accepting.val[i]? = some true ↔ SelectedAt selected i ⦄ := by
  unfold sort_mutual_automata.check_query_loop
  apply loop.spec_decr_nat (fun i : Usize => accepting.val.length - i.val)
    (fun i => i.val ≤ accepting.val.length ∧ ∀ j < i.val, accepting.val[j]? = some true ↔ SelectedAt selected j)
  · intro state ⟨hi, hp⟩
    unfold sort_mutual_automata.check_query_loop.body
    dsimp only
    split
    · have hs : state.val < accepting.val.length := by scalar_tac
      have hselect :
          (match selected with
          | none => ok false
          | some member => Slice.index_usize member state) ⦃ result =>
            result = true ↔ SelectedAt selected state.val ⦄ := by
        cases he : selected with
        | none => exact (WP.spec_ok _).mpr (by simp [SelectedAt])
        | some member =>
          have hm : state.val < member.val.length := (hlen member he).symm ▸ hs
          step with Slice.index_usize_spec member state hm as ⟨result, hresult⟩
          simp [SelectedAt, List.getElem?_eq_getElem hm, ← hresult]
      refine WP.spec_bind hselect ?_
      intro expected hexpected
      step with Slice.index_usize_spec accepting state hs as ⟨actual, hactual⟩
      split
      · exact (WP.spec_ok _).mpr (by simp)
      · rename_i heq
        step with Usize.add_spec (x := state) (y := 1#usize) (by scalar_tac) as ⟨after, ha⟩
        have hval : after.val = state.val + 1 := ha
        refine ⟨by omega, ?_, by omega⟩
        intro index ht
        by_cases he : index = state.val
        · subst index
          rw [List.getElem?_eq_getElem hs, ← hactual, Option.some.injEq, bool_eq_of_not_bne heq]
          exact hexpected
        · exact hp index (by omega)
    · have he : state.val = accepting.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (fun _ => he ▸ hp)
  · exact ⟨hi, hp⟩

theorem check_query_spec (accepting : Slice Bool) (selected : Option (Slice Bool))
    (hlen : ∀ member, selected = some member → member.val.length = accepting.val.length) :
    sort_mutual_automata.check_query accepting selected ⦃ result =>
      result = true → ∀ i < accepting.val.length, accepting.val[i]? = some true ↔ SelectedAt selected i ⦄ := by
  unfold sort_mutual_automata.check_query
  exact check_query_loop_spec accepting selected 0#usize hlen (by simp) (by simp)

theorem selected_correct (cols : List Column) (index state : Nat) :
    SelectedAt ((cols[index]?).map fun c => c.member.deref) state ↔ ColumnFlag cols index state := by
  cases he : cols[index]? <;> simp [SelectedAt, ColumnFlag, he, Vec.deref]

private theorem max_arity_spec (left right : Usize) :
    sort_automata.max_arity left right ⦃ result => result.val = max left.val right.val ⦄ := by
  unfold sort_automata.max_arity
  split
  · have he : left.val ≤ right.val := by scalar_tac
    exact (WP.spec_ok _).mpr (max_eq_right he).symm
  · have he : right.val ≤ left.val := by scalar_tac
    exact (WP.spec_ok _).mpr (max_eq_left he).symm

def CaseCount (sorts : List Decl) : Nat := (sorts.map fun row => row.cases.val.length).sum

def ColumnsResult (sorts : List Decl) (candidate : Candidate) (limit budget : Nat) :
    core.result.Result Usize sort_automata.CheckError → Prop
  | .Ok upper => (upper.val = 0 ∨ upper.val < limit) ∧ CaseCount sorts ≤ budget ∧
    ColumnsAt sorts candidate limit upper.val sorts.length
  | .Err _ => True

private theorem positive_arity_bound (cases : Slice Case) (symbols : Slice SymbolRow) (limit largest : Usize)
    (h : Coverage cases.val symbols.val limit.val largest.val) : largest.val = 0 ∨ largest.val < limit.val := by
  rcases h.maximum with hz | ⟨row, hmem, he⟩
  · exact Or.inl hz
  · exact Or.inr (he ▸ (h.rows row hmem).2.1)

private theorem no_larger (left right : Usize) (h : ¬ left > right) : left.val ≤ right.val := by
  scalar_tac

private theorem check_columns_loop_spec (sorts : Slice Decl) (candidate : Candidate)
    (work cap maxArity index : Usize) (budget : Nat)
    (hwidth : candidate.columns.val.length = sorts.val.length)
    (hv : TreeAutomataNative.Valid (TableOf candidate))
    (hshapes : candidate.shapes.val.length = candidate.accepting.val.length)
    (hi : index.val ≤ sorts.val.length)
    (hmax : maxArity.val = 0 ∨ maxArity.val < cap.val)
    (hb : work.val + CaseCount (sorts.val.take index.val) = budget)
    (hp : ColumnsAt sorts.val candidate cap.val maxArity.val index.val) :
    sort_mutual_automata.check_columns_loop sorts candidate.columns candidate.symbols candidate.shapes
      candidate.default work cap maxArity index ⦃ result => ColumnsResult sorts.val candidate cap.val budget result ⦄ := by
  unfold sort_mutual_automata.check_columns_loop
  apply loop.spec_decr_nat (fun s : Usize × Usize × Usize => sorts.val.length - s.2.2.val)
    (fun s => s.2.2.val ≤ sorts.val.length ∧ (s.2.1.val = 0 ∨ s.2.1.val < cap.val) ∧
      s.1.val + CaseCount (sorts.val.take s.2.2.val) = budget ∧
      ColumnsAt sorts.val candidate cap.val s.2.1.val s.2.2.val)
  · rintro ⟨work, maxArity, index⟩ ⟨hi, hmax, hb, hp⟩
    unfold sort_mutual_automata.check_columns_loop.body
    dsimp only
    split
    · have hdIndex : index.val < sorts.val.length := by scalar_tac
      step with Slice.index_usize_spec sorts index hdIndex as ⟨decl, hd⟩
      change (if decl.default.isSome then
        ok (done (core.result.Result.Err sort_automata.CheckError.UnsupportedSource)) else _) ⦃ _ => _ ⦄
      split
      · exact (WP.spec_ok _).mpr trivial
      · rename_i hdef
        have hnone : decl.default = none := by cases he : decl.default <;> simp [he] at hdef ⊢
        have hColIndex : index.val < candidate.columns.val.length := hwidth.symm ▸ hdIndex
        step with Slice.index_usize_spec candidate.columns index hColIndex as ⟨column, hcolumn⟩
        split
        · exact (WP.spec_ok _).mpr trivial
        · rename_i hWork
          have hwork := no_larger decl.cases.deref.len work hWork
          step with Usize.sub_spec (x := work) (y := decl.cases.deref.len) hwork as ⟨rem, hrem⟩
          simp only [lift, bind_ok]
          have hmul := Usize.checked_mul_bv_spec candidate.shapes.len decl.cases.deref.len
          cases hWidth : Usize.checked_mul candidate.shapes.len decl.cases.deref.len with
          | none => exact (WP.spec_ok _).mpr trivial
          | some width =>
            rw [hWidth] at hmul
            dsimp only at hmul ⊢
            split
            · exact (WP.spec_ok _).mpr trivial
            · rename_i hmask
              split
              · exact (WP.spec_ok _).mpr trivial
              · rename_i hmemberWidth
                have hp' : column.passed.deref.val = column.passed.val := by simp [Vec.deref]
                have hm' : column.member.deref.val = column.member.val := by simp [Vec.deref]
                have hd' : decl.cases.deref.val = decl.cases.val := by simp [Vec.deref]
                have hmaskLen : column.passed.deref.val.length =
                    candidate.shapes.val.length * decl.cases.deref.val.length := by
                  rw [hp']
                  exact (congrArg UScalar.val (scalar_eq_of_not_bne hmask)).trans hmul.2.1
                have hmemberLen : column.member.deref.val.length = candidate.shapes.val.length := by
                  rw [hm']
                  exact congrArg UScalar.val (scalar_eq_of_not_bne hmemberWidth)
                have hsym : ∀ row ∈ candidate.symbols.val, row.destination.val < candidate.shapes.val.length := by
                  intro row hm
                  rw [hshapes]
                  exact hv.symbols.bounds row hm
                have hdefault : candidate.default.val < candidate.shapes.val.length := by
                  rw [hshapes]
                  exact hv.default
                step with SortAutomataNative.arity_bound_spec decl.cases.deref candidate.symbols cap
                  as ⟨bound, hbound⟩
                cases bound with
                | none => exact (WP.spec_ok _).mpr trivial
                | some largest =>
                  have hc := hbound largest rfl
                  have hlocal := positive_arity_bound decl.cases.deref candidate.symbols cap largest hc
                  step with max_arity_spec maxArity largest as ⟨newMax, hnewMax⟩
                  step with SortAutomataNative.check_atoms_spec decl.cases.deref candidate.symbols candidate.shapes
                    column.passed.deref candidate.default hmaskLen hsym hdefault as ⟨atoms, hatoms⟩
                  split
                  · rename_i hAtom
                    step with SortAutomataNative.check_states_spec decl.cases.deref candidate.symbols candidate.shapes
                      column.passed.deref column.member.deref true hmaskLen hmemberLen.symm as ⟨members, hmembers⟩
                    split
                    · rename_i hMember
                      step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
                      have hn : next.val = index.val + 1 := hnext
                      have hboundMax : newMax.val = maxArity.val ∨ newMax.val = largest.val := by
                        rw [hnewMax]
                        by_cases hle : maxArity.val ≤ largest.val
                        · exact Or.inr (max_eq_right hle)
                        · exact Or.inl (max_eq_left (Nat.le_of_not_ge hle))
                      have hcert : ColumnAt candidate cap.val newMax.val decl column := by
                        refine ⟨hnone, ?_, ?_, ?_, ?_, ?_⟩
                        · simpa only [hp', hd'] using hmaskLen
                        · simpa only [hm'] using hmemberLen
                        · intro c hMem
                          have hc' := hc.rows c (hd'.symm ▸ hMem)
                          refine ⟨hc'.1.trans ?_, hc'.2⟩
                          rw [hnewMax]
                          exact le_max_right _ _
                        · simpa only [hd', hp'] using hatoms hAtom
                        · simpa only [hd', hp', hm'] using hmembers hMember
                      refine ⟨by omega, ?_, ?_, ?_, by omega⟩
                      · rcases hboundMax with hOld | hNew
                        · exact hOld.symm ▸ hmax
                        · exact hNew.symm ▸ hlocal
                      · change work.val + CaseCount (sorts.val.take index.val) = budget at hb
                        rw [hn, List.take_succ_eq_append_getElem hdIndex, ← hd]
                        have he : CaseCount (sorts.val.take index.val ++ [decl]) =
                            CaseCount (sorts.val.take index.val) + decl.cases.val.length := by
                          simp [CaseCount]
                        rw [he]
                        have hrem' : rem.val = work.val - decl.cases.val.length := by
                          rw [← hd']
                          exact hrem
                        have hwork' : decl.cases.val.length ≤ work.val := by
                          rw [← hd']
                          exact hwork
                        omega
                      · intro i hi hChecked
                        by_cases hPrior : i < index.val
                        · obtain ⟨col, hcol, hprior⟩ := hp i hi hPrior
                          refine ⟨col, hcol, hprior.mono ?_⟩
                          rw [hnewMax]
                          exact le_max_left _ _
                        · have he : i = index.val := by omega
                          subst i
                          refine ⟨column, (List.getElem?_eq_getElem hColIndex).trans (congrArg some hcolumn.symm), ?_⟩
                          rw [← hd]
                          exact hcert
                    · exact (WP.spec_ok _).mpr trivial
                  · exact (WP.spec_ok _).mpr trivial
    · have he : index.val = sorts.val.length := by scalar_tac
      rw [he, List.take_length] at hb
      exact (WP.spec_ok _).mpr ⟨hmax, by omega, he ▸ hp⟩
  · exact ⟨hi, hmax, hb, hp⟩

theorem check_columns_spec (sorts : Slice Decl) (candidate : Candidate) (work cap : Usize)
    (hwidth : candidate.columns.val.length = sorts.val.length)
    (hv : TreeAutomataNative.Valid (TableOf candidate))
    (hshapes : candidate.shapes.val.length = candidate.accepting.val.length) :
    sort_mutual_automata.check_columns sorts candidate.columns candidate.symbols candidate.shapes
      candidate.default work cap ⦃ result => ColumnsResult sorts.val candidate cap.val work.val result ⦄ := by
  unfold sort_mutual_automata.check_columns
  exact check_columns_loop_spec sorts candidate work cap 0#usize 0#usize work.val hwidth hv hshapes
    (by simp) (by simp) (by simp [CaseCount]) (by simp [ColumnsAt])

def CheckedAt (sorts : List Decl) (candidate : Candidate) (query : U32) (limits : sort_mutual_automata.Limits) :
    core.result.Result TreeAutomataNative.Machine sort_automata.CheckError → Prop
  | .Ok machine => ∃ upper : Nat, machine = TableOf candidate ∧
      CaseCount sorts ≤ limits.cases.val ∧ sorts.length ≤ limits.declarations.val ∧
      candidate.applications.val.length ≤ limits.pairs.val ∧
      TableChecks sorts candidate query limits.arity.val upper
  | .Err _ => True

private theorem arity_room (cap largest : Usize) (h : largest.val = 0 ∨ largest.val < cap.val) :
    largest.val + (1#usize).val ≤ Usize.max := by
  rcases h with hz | hlt <;> scalar_tac

theorem check_spec (sorts : Slice Decl) (query : U32) (candidate : Candidate)
    (limits : sort_mutual_automata.Limits) :
    sort_mutual_automata.check sorts query candidate limits ⦃ result =>
      CheckedAt sorts.val candidate query limits result ⦄ := by
  unfold sort_mutual_automata.check
  step with core.slice.Slice.is_empty_spec sorts as ⟨empty, hempty⟩
  split
  · exact (WP.spec_ok _).mpr trivial
  · rename_i hNonempty
    have hn : 0 < sorts.val.length := by
      apply Nat.pos_of_ne_zero
      intro hz
      exact hNonempty (by simp [hempty, Slice.length, hz])
    split
    · exact (WP.spec_ok _).mpr trivial
    · rename_i hSortBound
      have hsortBudget := no_larger sorts.len limits.declarations hSortBound
      split
      · exact (WP.spec_ok _).mpr trivial
      · rename_i hPairBound
        have hpairBudget := no_larger candidate.applications.len limits.pairs hPairBound
        split
        · exact (WP.spec_ok _).mpr trivial
        · rename_i hCols
          have hwidth : candidate.columns.val.length = sorts.val.length :=
            congrArg UScalar.val (scalar_eq_of_not_bne hCols)
          split
          · exact (WP.spec_ok _).mpr trivial
          · rename_i hShapes
            have hshape : candidate.shapes.val.length = candidate.accepting.val.length :=
              congrArg UScalar.val (scalar_eq_of_not_bne hShapes)
            step with TreeAutomataNative.validate_spec candidate.symbols candidate.default candidate.applications
              candidate.accepting limits.symbols limits.states as ⟨validated, hvalidated⟩
            cases validated with
            | Err error => cases error <;> exact (WP.spec_ok _).mpr trivial
            | Ok machine =>
              obtain ⟨hMachine, hv⟩ := hvalidated
              subst machine
              step with check_columns_spec sorts candidate limits.cases limits.arity hwidth hv hshape
                as ⟨columns, hcolumns⟩
              cases columns with
              | Err error =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                refine WP.spec_mono
                  (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
                    tree_automata.Machine (core.convert.FromSame sort_automata.CheckError) error error rfl) ?_
                rintro _ rfl
                trivial
              | Ok largest =>
                obtain ⟨hupper, hcases, hcols⟩ := hcolumns
                simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                let hm := member_lengths hwidth hcols
                step with member_column_spec sorts candidate.columns query hwidth
                  as ⟨selected, pos, hpos, hsel⟩
                have hlen (member : Slice Bool) (h : selected = some member) :
                    member.val.length = candidate.accepting.val.length := by
                  rw [hsel] at h
                  cases he : candidate.columns.val[pos.val]? with
                  | none => simp [he] at h
                  | some col =>
                    rw [he] at h
                    obtain rfl := Option.some.inj h
                    have hcol := hm col (List.mem_of_getElem? he)
                    simpa only [Vec.deref, Slice.from_val, hshape] using hcol
                step with check_query_spec candidate.accepting selected hlen as ⟨qvalid, hquery⟩
                split
                · rename_i hQ
                  step with Usize.add_spec (x := largest) (y := 1#usize) (arity_room limits.arity largest hupper)
                    as ⟨overflow, hoverflow⟩
                  have hpairShape : candidate.applications.val.length =
                      candidate.shapes.val.length * candidate.shapes.val.length := by
                    rw [hshape]
                    exact hv.shape
                  have hpairValid : ∀ value ∈ candidate.applications.val,
                      value.val < candidate.shapes.val.length := by
                    intro value hvalue
                    rw [hshape]
                    exact hv.applications value hvalue
                  step with check_pairs_spec sorts candidate overflow hwidth hcols hm hpairShape hpairValid
                    as ⟨pvalid, hpair⟩
                  split
                  · rename_i hP
                    have hn' : overflow.val = largest.val + 1 := hoverflow
                    refine (WP.spec_ok _).mpr ⟨largest.val, rfl, hcases, hsortBudget, hpairBudget,
                      hv, hn, hshape, hwidth, hcols, hn' ▸ hpair hP, ?_⟩
                    intro state hstate
                    refine (hquery hQ state (hshape ▸ hstate)).trans ?_
                    rw [hsel, selected_correct, admittance_at hpos]
                  · exact (WP.spec_ok _).mpr trivial
                · exact (WP.spec_ok _).mpr trivial
open RwLog.Optimized.SortAutomata (groundSpine groundSpine_eq PrefixOK ArgumentOK prefix_append)

def decoded (nm : Option Nat → Sym) (sorts : List Decl) : Sorts :=
  sorts.map (decodeDeclaration nm)

def knownHeads (nm : Option Nat → Sym) (candidate : Candidate) : Finset Sym :=
  (candidate.symbols.val.map fun row => symbol nm row.symbol).toFinset

def Encoded (nm : Option Nat → Sym) (sorts : List Decl) (candidate : Candidate)
    (overflow state : Nat) (term : GTerm) : Prop :=
  ∃ shape : sort_automata.Shape, candidate.shapes.val[state]? = some shape ∧
    ((candidate.symbols.val[shape.root.val]?).map tree_automata.SymbolRow.symbol).map (symbol nm) =
      (if (groundSpine term).1 ∈ knownHeads nm candidate then some (groundSpine term).1 else none) ∧
    shape.arity.val = min (groundSpine term).2.length overflow ∧
    ∀ (i : Nat) (hi : i < sorts.length) column, candidate.columns.val[i]? = some column →
      ∀ j (hj : j < sorts[i].cases.val.length),
        SortAutomataNative.Flag column.passed.val sorts[i].cases.val.length state j ↔
          PrefixOK (decoded nm sorts) (decodeCase nm (sorts[i].cases.val[j]'hj)).2 (groundSpine term).2

private theorem decoded_member_at {sorts : Sorts} {key : Name} {d : SortDef} {term : GTerm}
    (hlookup : sorts.lookup key = some d) (hexplicit : d.rest = none) :
    sorts.Mem key term ↔ ∃ req,
      d.caseOf (groundSpine term).1 (groundSpine term).2.length = some req ∧
      PrefixOK sorts req (groundSpine term).2 := by
  constructor
  · intro hm
    cases hm with
    | case hd hh hc ha =>
      rw [hlookup] at hd
      obtain rfl := Option.some.inj hd
      rw [groundSpine_eq] at hh
      have hr := congrArg Prod.fst (Option.some.inj hh)
      have ha' := congrArg Prod.snd (Option.some.inj hh)
      rw [hr, ha']
      exact ⟨_, hc, ha⟩
    | rest hd _ _ he _ _ =>
      rw [hlookup] at hd
      obtain rfl := Option.some.inj hd
      rw [hexplicit] at he
      cases he
  · rintro ⟨req, hc, ha⟩
    exact .case hlookup (groundSpine_eq term) hc ha

theorem case_found (decl : Decl) {head : Sym} {arity : Nat}
    {requirements : List (Option Name)}
    (h : (decodeDeclaration nm decl).2.caseOf head arity = some requirements) :
    ∃ row ∈ decl.cases.val, symbol nm row.constructor = head ∧ row.children.val.length = arity := by
  unfold decodeDeclaration SortDef.caseOf at h
  dsimp only at h
  cases hm : (decl.cases.val.map (decodeCase nm)).find?
      (fun c => decide (c.1 = head ∧ c.2.length = arity)) with
  | none => rw [hm] at h; cases h
  | some entry =>
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hm)
    have hf := List.find?_some (p := fun c : RwLog.Optimized.SortAutomata.Case =>
      decide (c.1 = head ∧ c.2.length = arity)) hm
    exact ⟨row, hrow, by simpa [decodeCase] using of_decide_eq_true hf⟩

theorem case_overflow (decl : Decl) {largest : Nat}
    (hbound : ∀ row ∈ decl.cases.val, row.children.val.length ≤ largest)
    (head : Sym) (n : Nat) :
    (decodeDeclaration nm decl).2.caseOf head (min n (largest + 1)) =
      (decodeDeclaration nm decl).2.caseOf head n := by
  by_cases hn : n ≤ largest + 1
  · rw [Nat.min_eq_left hn]
  · have hnone (k : Nat) (hk : largest < k) :
        (decodeDeclaration nm decl).2.caseOf head k = none := by
      cases hc : (decodeDeclaration nm decl).2.caseOf head k with
      | none => rfl
      | some requirements =>
        obtain ⟨row, hm, _, he⟩ := case_found decl hc
        have h := hbound row hm
        rw [he] at h
        exact (Nat.not_lt_of_ge h hk).elim
    rw [Nat.min_eq_right (by omega), hnone _ (by omega), hnone _ (by omega)]

private theorem member_by_case (hnm : Function.Injective nm) (sorts : List Decl) (candidate : Candidate)
    {limit largest state : Nat} {decl : Decl} {column : Column} (hc : ColumnAt candidate limit largest decl column)
    (term : GTerm) (shape : sort_automata.Shape)
    (hshape : candidate.shapes.val[state]? = some shape)
    (hhead : ((candidate.symbols.val[shape.root.val]?).map tree_automata.SymbolRow.symbol).map (symbol nm) =
      (if (groundSpine term).1 ∈ knownHeads nm candidate then some (groundSpine term).1 else none))
    (harity : shape.arity.val = min (groundSpine term).2.length (largest + 1))
    (hbits : ∀ i (hi : i < decl.cases.val.length),
      SortAutomataNative.Flag column.passed.val decl.cases.val.length state i ↔
        PrefixOK (decoded nm sorts) (decodeCase nm (decl.cases.val[i]'hi)).2 (groundSpine term).2) :
    MemberAt decl.cases.val candidate.symbols.val candidate.shapes.val column.passed.val state ↔
      ∃ req, (decodeDeclaration nm decl).2.caseOf (groundSpine term).1 (groundSpine term).2.length =
        some req ∧ PrefixOK (decoded nm sorts) req (groundSpine term).2 := by
  let head := (groundSpine term).1
  let args := (groundSpine term).2
  change ((candidate.symbols.val[shape.root.val]?).map tree_automata.SymbolRow.symbol).map (symbol nm) =
    (if head ∈ knownHeads nm candidate then some head else none) at hhead
  cases hcode : (candidate.symbols.val[shape.root.val]?).map tree_automata.SymbolRow.symbol with
  | none =>
    rw [hcode] at hhead
    have hUntracked : head ∉ knownHeads nm candidate := by
      intro hm
      simp [hm] at hhead
    constructor
    · rintro ⟨other, code, _, hother, ht, _, _, _⟩
      rw [hshape] at hother
      obtain rfl := Option.some.inj hother
      rw [hcode] at ht
      cases ht
    · rintro ⟨req, hr, _⟩
      obtain ⟨row, hrow, he, _⟩ := case_found decl hr
      obtain ⟨_, _, code, hmem, hcode⟩ := hc.coverage row hrow
      apply (hUntracked ?_).elim
      unfold knownHeads
      rw [List.mem_toFinset]
      exact List.mem_map.mpr ⟨code, hmem, by rw [hcode, he]⟩
  | some code =>
    rw [hcode] at hhead
    have hHead : symbol nm code = head := by
      by_cases hm : head ∈ knownHeads nm candidate
      · simpa [hm] using hhead
      · simp [hm] at hhead
    obtain ⟨selected, hselected⟩ := WP.spec_exists
      (SortAutomataNative.case_position_spec decl.cases.deref code shape.arity)
    have hderef : decl.cases.deref.val = decl.cases.val := by simp [Vec.deref]
    rw [hderef] at hselected
    have hexact : (decodeDeclaration nm decl).2.caseOf head args.length =
        (decl.cases.val[selected.val]?).map (fun row => (decodeCase nm row).2) := by
      have hs := SortAutomataNative.case_position_source hnm hselected
      rw [hHead, harity] at hs
      have hdef : (decodeDeclaration nm decl).2 = ⟨decl.cases.val.map (decodeCase nm), none⟩ := by
        simp [decodeDeclaration, hc.explicit]
      rw [← hdef, case_overflow (nm := nm) decl (fun row hm => (hc.coverage row hm).1) head args.length] at hs
      exact hs
    have hmember : MemberAt decl.cases.val candidate.symbols.val candidate.shapes.val
          column.passed.val state ↔
        selected.val < decl.cases.val.length ∧ SortAutomataNative.Flag column.passed.val decl.cases.val.length state selected.val := by
      constructor
      · rintro ⟨other, otherCode, otherIndex, hother, hg, hfirst, hi, hf⟩
        rw [hshape] at hother
        obtain rfl := Option.some.inj hother
        rw [hcode] at hg
        obtain rfl := Option.some.inj hg
        obtain rfl := hfirst.unique hselected
        exact ⟨hi, hf⟩
      · rintro ⟨hi, hf⟩
        exact ⟨shape, code, selected, hshape, hcode, hselected, hi, hf⟩
    change _ ↔ ∃ req, (decodeDeclaration nm decl).2.caseOf head args.length = some req ∧ _
    rw [hmember, hexact]
    by_cases hi : selected.val < decl.cases.val.length
    · rw [List.getElem?_eq_getElem hi]
      simp [hi, hbits selected.val hi]
    · rw [List.getElem?_eq_none (Nat.le_of_not_gt hi)]
      simp [hi]

theorem admits_exact (hnm : Function.Injective nm) (sorts : Slice Decl) (candidate : Candidate)
    (hwidth : candidate.columns.val.length = sorts.val.length) {limit largest state : Nat}
    (hcols : ColumnsAt sorts.val candidate limit largest sorts.val.length) (key : U32) (term : GTerm)
    (hstate : state < candidate.shapes.val.length)
    (henc : Encoded nm sorts.val candidate (largest + 1) state term) :
    Admits sorts.val candidate.columns.val key state ↔ (decoded nm sorts.val).Mem (symbol nm key) term := by
  obtain ⟨pos, hpos⟩ := WP.spec_exists (name_position_spec sorts key)
  have hl := source_lookup hnm hpos
  change (decoded nm sorts.val).lookup (symbol nm key) = _ at hl
  rw [admittance_at hpos]
  by_cases hi : pos.val < sorts.val.length
  · obtain ⟨column, hcolumn, hc⟩ := hcols pos.val hi hi
    rw [List.getElem?_eq_getElem hi] at hl
    rw [decoded_member_at hl (by simp [decodeDeclaration, hc.explicit])]
    have ha := hc.member state hstate
    unfold AcceptingAt at ha
    have he : ColumnFlag candidate.columns.val pos.val state ↔
        MemberAt sorts.val[pos.val].cases.val candidate.symbols.val candidate.shapes.val column.passed.val state := by
      simp [ColumnFlag, hcolumn, ha]
    rw [he]
    obtain ⟨shape, hs, hr, ha, hf⟩ := henc
    exact member_by_case hnm sorts.val candidate hc term shape hs hr ha (hf pos.val hi column hcolumn)
  · have hn : sorts.val[pos.val]? = none := List.getElem?_eq_none (Nat.le_of_not_gt hi)
    have hc : candidate.columns.val[pos.val]? = none :=
      List.getElem?_eq_none (by omega)
    rw [hn] at hl
    constructor
    · simp [ColumnFlag, hc]
    · intro hm
      cases hm with
      | case hlook _ _ _ => rw [hl] at hlook; cases hlook
      | rest hlook _ _ _ _ _ => rw [hl] at hlook; cases hlook


theorem find_symbol_row {rows : List SymbolRow} {row : SymbolRow}
    (distinct : (rows.map tree_automata.SymbolRow.symbol).Nodup) (hm : row ∈ rows) :
    (rows.find? fun entry => entry.symbol == row.symbol) = some row := by
  induction rows with
  | nil => simp at hm
  | cons entry tail ih =>
    obtain ⟨hhead, htail⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp hm with he | ht
    · subst entry
      simp
    · have hne : entry.symbol ≠ row.symbol :=
        fun he => hhead (he.symm ▸ List.mem_map.mpr ⟨row, ht, rfl⟩)
      simp [List.find?, beq_eq_false_iff_ne.mpr hne, ih htail ht]

theorem encoded_atom (sorts : List Decl) (candidate : Candidate) {largest : Nat}
    (hne : 0 < sorts.length) (hwidth : candidate.columns.val.length = sorts.length)
    (head : Sym) (state root : Nat)
    (hroot : ((candidate.symbols.val[root]?).map tree_automata.SymbolRow.symbol).map (symbol nm) =
      (if head ∈ knownHeads nm candidate then some head else none))
    (hatoms : ∀ (i : Nat) (hi : i < sorts.length) (col : Column),
       candidate.columns.val[i]? = some col →
       SortAutomataNative.AtomAt candidate.shapes.val col.passed.val sorts[i].cases.val.length state root) :
    Encoded nm sorts candidate (largest + 1) state (.sym head) := by
  have h0 : 0 < candidate.columns.val.length := hwidth.symm ▸ hne
  obtain ⟨shape, hshape, hr, ha, _⟩ :=
    hatoms 0 hne candidate.columns.val[0] (List.getElem?_eq_getElem h0)
  refine ⟨shape, hshape, ?_, ?_, ?_⟩
  · rw [hr]
    change ((candidate.symbols.val[root]?).map tree_automata.SymbolRow.symbol).map (symbol nm) =
      (if head ∈ knownHeads nm candidate then some head else none)
    exact hroot
  · simpa [groundSpine] using ha
  · intro i hi col hcol j hj
    obtain ⟨_, _, _, _, hf⟩ := hatoms i hi col hcol
    exact ⟨fun _ => by simp [groundSpine, PrefixOK], fun _ => hf j hj⟩

theorem encoded_symbol_of_atoms (hnm : Function.Injective nm) (sorts : List Decl) (candidate : Candidate)
    {largest : Nat} (hv : TreeAutomataNative.Valid (TableOf candidate)) (hne : 0 < sorts.length)
    (hwidth : candidate.columns.val.length = sorts.length)
    (hatoms : ∀ i (hi : i < sorts.length) col, candidate.columns.val[i]? = some col →
      AtomsAt sorts[i].cases.val candidate.symbols.val candidate.shapes.val col.passed.val candidate.default)
    (head : Sym) :
    Encoded nm sorts candidate (largest + 1)
      ((TreeAutomataNative.model nm (TableOf candidate) hv).symbol head).val (.sym head) := by
  let machine := TreeAutomataNative.model nm (TableOf candidate) hv
  change Encoded nm sorts candidate (largest + 1) (machine.symbol head).val (.sym head)
  by_cases hp : head ∈ knownHeads nm candidate
  · obtain ⟨row, hrow, hcode⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    obtain ⟨i, hi, hrowi⟩ := List.getElem_of_mem hrow
    have hstate : (machine.symbol head).val = row.destination.val := by
      rw [← hcode]
      change ((TreeAutomataNative.model nm (TableOf candidate) hv).symbol (nm (some row.symbol.val))).val =
        row.destination.val
      rw [← TreeAutomataNative.symbol_model hnm (TableOf candidate) hv row.symbol]
      have hd : (candidate.symbols.val.map tree_automata.SymbolRow.symbol).Nodup :=
        hv.symbols.distinct
      simp only [TreeAutomataNative.lookupSymbol, TableOf, find_symbol_row hd hrow]
      rfl
    rw [hstate]
    refine encoded_atom sorts candidate hne hwidth head row.destination.val i ?_ ?_
    · rw [ite_eq_left hp, List.getElem?_eq_getElem hi, hrowi]
      exact congrArg some hcode
    · intro d hd col hcol
      have hatom := (hatoms d hd col hcol).tracked i hi
      rw [hrowi] at hatom
      exact hatom
  · have hp' : head ∉ machine.tracked := hp
    rw [machine.symbol_untracked hp']
    change Encoded nm sorts candidate (largest + 1) candidate.default.val (.sym head)
    refine encoded_atom sorts candidate hne hwidth head candidate.default.val
      candidate.symbols.val.length ?_ ?_
    · rw [ite_eq_right hp, List.getElem?_eq_none (Nat.le_refl _)]
      rfl
    · intro d hd col hcol
      exact (hatoms d hd col hcol).other


private theorem encoded_symbol (hnm : Function.Injective nm) (sorts : List Decl) (candidate : Candidate)
    {query : U32} {limit largest : Nat} (h : TableChecks sorts candidate query limit largest) (head : Sym) :
    Encoded nm sorts candidate (largest + 1)
      ((TreeAutomataNative.model nm (TableOf candidate) h.valid).symbol head).val (.sym head) := by
  refine encoded_symbol_of_atoms hnm sorts candidate h.valid h.nonempty h.columnsWidth ?_ head
  intro i hi col hc
  obtain ⟨column, hcol, hchecked⟩ := h.columns i hi hi
  rw [hc] at hcol
  obtain rfl := Option.some.inj hcol
  exact hchecked.atoms

theorem bounded_succ (i bound : Nat) :
    min (min i bound + 1) bound = min (i + 1) bound := by
  by_cases hi : i ≤ bound
  · rw [Nat.min_eq_left hi]
  · have h1 : bound ≤ i := by omega
    have h2 : bound ≤ i + 1 := by omega
    rw [Nat.min_eq_right h1, Nat.min_eq_right (Nat.le_succ _), Nat.min_eq_right h2]

theorem clipped_argument {requirements : List (Option Name)} {bound i : Nat}
    (hlen : requirements.length ≤ bound) :
    requirements[min i (bound + 1)]? = requirements[i]? := by
  by_cases hi : i ≤ bound + 1
  · rw [Nat.min_eq_left hi]
  · rw [Nat.min_eq_right (by omega), List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem requires_exact_of (sorts : List Decl) (columns : List Column) {state : Nat} (term : GTerm)
    (hread : ∀ key, Admits sorts columns key state ↔ (decoded nm sorts).Mem (symbol nm key) term)
    (row : Case) (argument : Nat) :
    Requires sorts columns row argument state ↔ ArgumentOK (decoded nm sorts) (decodeCase nm row).2 argument term := by
  unfold Requires ArgumentOK
  simp only [decodeCase, List.getElem?_map]
  cases hh : row.children.val[argument]? with
  | none => simp
  | some opt =>
    cases opt with
    | none => simp
    | some key =>
      simp only [Option.map_some, Option.some.injEq, forall_eq']
      exact hread key


theorem application_pair_index (candidate : Candidate) (hv : TreeAutomataNative.Valid (TableOf candidate))
    (hwidth : candidate.shapes.val.length = candidate.accepting.val.length)
    (left right : TreeAutomataNative.State (TableOf candidate)) :
    ∃ (index : Nat) (hi : index < candidate.applications.val.length),
      index / candidate.shapes.val.length = left.val ∧ index % candidate.shapes.val.length = right.val ∧
        candidate.applications.val[index].val = (TreeAutomataNative.applicationAt (TableOf candidate) hv left right).val := by
  let count := candidate.accepting.val.length
  let index := left.val * count + right.val
  have hi : index < candidate.applications.val.length :=
    TreeAutomataNative.application_index_lt (TableOf candidate) hv left right
  have hrbound : right.val < count := right.isLt
  have hn : 0 < count := Nat.zero_lt_of_lt hrbound
  have hdiv : index / count = left.val := by
    change (left.val * count + right.val) / count = left.val
    rw [Nat.mul_comm left.val count, Nat.mul_add_div hn, Nat.div_eq_of_lt hrbound, Nat.add_zero]
  have hmod : index % count = right.val := Nat.mul_add_mod_of_lt hrbound
  refine ⟨index, hi, ?_, ?_, rfl⟩
  · rw [hwidth]
    exact hdiv
  · rw [hwidth]
    exact hmod

theorem encoded_application_of (sorts : List Decl) (candidate : Candidate)
    {largest : Nat} (hv : TreeAutomataNative.Valid (TableOf candidate))
    (hwidth : candidate.shapes.val.length = candidate.accepting.val.length)
    (hpairs : PairsAt sorts candidate (largest + 1) candidate.applications.val.length)
    (hArity : ∀ decl ∈ sorts, ∀ row ∈ decl.cases.val, row.children.val.length ≤ largest)
    (left right : TreeAutomataNative.State (TableOf candidate)) (l r : GTerm)
    (hl : Encoded nm sorts candidate (largest + 1) left.val l)
    (hread : ∀ key, Admits sorts candidate.columns.val key right.val ↔ (decoded nm sorts).Mem (symbol nm key) r) :
    Encoded nm sorts candidate (largest + 1)
      (TreeAutomataNative.applicationAt (TableOf candidate) hv left right).val (.app l r) := by
  obtain ⟨index, hi, hdiv, hmod, hactual⟩ := application_pair_index candidate hv hwidth left right
  obtain ⟨output, houtput, ht⟩ := hpairs index hi
  rw [hdiv, hmod] at ht
  have hout : (TreeAutomataNative.applicationAt (TableOf candidate) hv left right).val = output.val := by
    rw [List.getElem?_eq_getElem hi] at houtput
    exact hactual.symm.trans (congrArg UScalar.val (Option.some.inj houtput))
  rw [hout]
  obtain ⟨old, updated, hold, hupdated, hsRoot, hsArity, hbits⟩ := ht
  obtain ⟨leftShape, hshape, hroot, harity, hleftBits⟩ := hl
  rw [hshape] at hold
  obtain rfl := Option.some.inj hold
  refine ⟨updated, hupdated, ?_, ?_, ?_⟩
  · rw [hsRoot]
    change ((candidate.symbols.val[leftShape.root.val]?).map tree_automata.SymbolRow.symbol).map (symbol nm) =
      (if (groundSpine l).1 ∈ knownHeads nm candidate then some (groundSpine l).1 else none)
    exact hroot
  · rw [hsArity, harity, bounded_succ]
    simp only [groundSpine, List.length_append, List.length_singleton]
  · intro d hd col hcol i hi
    obtain ⟨other, he, htc⟩ := hbits d hd hd
    rw [hcol] at he
    obtain rfl := Option.some.inj he
    have hm := hArity sorts[d] (List.getElem_mem hd) _ (List.getElem_mem hi)
    have harg := requires_exact_of sorts candidate.columns.val r hread (sorts[d].cases.val[i]'hi) leftShape.arity.val
    have hlen : (decodeCase nm sorts[d].cases.val[i]).2.length ≤ largest := by
      simpa [decodeCase] using hm
    have he := clipped_argument (i := (groundSpine l).2.length) hlen
    rw [← harity] at he
    unfold ArgumentOK at harg
    rw [he] at harg
    have hh := (htc i hi hi).trans (and_congr (hleftBits d hd col hcol i hi) harg)
    exact hh.trans (prefix_append _ _ _ _).symm


private theorem encoded_application (hnm : Function.Injective nm) (sorts : Slice Decl) (candidate : Candidate)
    {query : U32} {limit largest : Nat} (h : TableChecks sorts.val candidate query limit largest)
    (left right : TreeAutomataNative.State (TableOf candidate)) (l r : GTerm)
    (hl : Encoded nm sorts.val candidate (largest + 1) left.val l)
    (hr : Encoded nm sorts.val candidate (largest + 1) right.val r) :
    Encoded nm sorts.val candidate (largest + 1)
      (TreeAutomataNative.applicationAt (TableOf candidate) h.valid left right).val (.app l r) := by
  refine encoded_application_of sorts.val candidate h.valid h.width h.pairs ?_ left right l r hl
    (fun key => admits_exact hnm sorts candidate h.columnsWidth h.columns key r (h.width.symm ▸ right.isLt) hr)
  intro decl hdecl row hrow
  obtain ⟨index, hi, he⟩ := List.getElem_of_mem hdecl
  obtain ⟨column, _, hcol⟩ := h.columns index hi hi
  rw [he] at hcol
  exact (hcol.coverage row hrow).1

theorem encoded_run (hnm : Function.Injective nm) (sorts : Slice Decl) (candidate : Candidate)
    {query : U32} {limit largest : Nat} (h : TableChecks sorts.val candidate query limit largest)
    (term : GTerm) :
    Encoded nm sorts.val candidate (largest + 1)
      ((TreeAutomataNative.model nm (TableOf candidate) h.valid).run term).val term := by
  induction term with
  | var impossible => nomatch impossible
  | sym head => exact encoded_symbol hnm sorts.val candidate h head
  | app left right hl hr =>
    exact encoded_application hnm sorts candidate h _ _ left right hl hr

theorem language_exact (hnm : Function.Injective nm) (sorts : Slice Decl) (candidate : Candidate)
    {query : U32} {limit largest : Nat} (h : TableChecks sorts.val candidate query limit largest)
    (term : GTerm) :
    (TreeAutomataNative.model nm (TableOf candidate) h.valid).accepts term = true ↔
      (decoded nm sorts.val).Mem (symbol nm query) term := by
  let state := (TreeAutomataNative.model nm (TableOf candidate) h.valid).run term
  have hs : state.val < candidate.shapes.val.length := h.width.symm ▸ state.isLt
  have ha := h.accepting state.val hs
  have hmem := admits_exact hnm sorts candidate h.columnsWidth h.columns query term hs
    (encoded_run hnm sorts candidate h term)
  have hi : state.val < candidate.accepting.val.length := state.isLt
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at ha
  change candidate.accepting.val[state.val] = true ↔ _
  exact ha.trans hmem


/-- A successful native certificate decides the named source sort in the
original, ordered, mutually recursive declaration table. -/
theorem check_source_spec (hnm : Function.Injective nm) (sorts : Slice Decl) (query : U32)
    (candidate : Candidate) (limits : sort_mutual_automata.Limits) (S : Sorts)
    (hS : SortDecision.SortsAt nm sorts S) :
    sort_mutual_automata.check sorts query candidate limits ⦃ result =>
      match result with
      | .Ok machine => ∃ hv : TreeAutomataNative.Valid machine,
          ∀ term, (TreeAutomataNative.model nm machine hv).accepts term = true ↔ S.Mem (symbol nm query) term
      | .Err _ => True ⦄ := by
  refine WP.spec_mono (check_spec sorts query candidate limits) ?_
  intro result hr
  cases result with
  | Err error => trivial
  | Ok machine =>
    obtain ⟨_, hMachine, _, _, _, h⟩ := hr
    subst machine
    exact ⟨h.valid, fun term => hS ▸ language_exact hnm sorts candidate h term⟩

end RwLogVerified.SortMutualAutomata
