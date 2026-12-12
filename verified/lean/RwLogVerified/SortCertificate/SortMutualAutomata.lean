import RwLogVerified.SortCertificate.SortAutomataNative

/-!
# Native certificates for mutually recursive explicit sorts

One closed state table is shared by every declaration. Each column records
the prefix validity of its original cases and the first matching case's
membership for each state.
-/

open Aeneas Aeneas.Std Result ControlFlow RwLog rwlog_certificate.rwlog_sorts alloc.vec

namespace RwLogVerified.Runtime.Sorts.SortMutualAutomata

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

def ColumnsLayout (sorts : List Decl) (candidate : Candidate) : Prop :=
  ∀ i (hi : i < sorts.length), ∃ column, candidate.columns.val[i]? = some column ∧
    column.passed.val.length = candidate.shapes.val.length * sorts[i].cases.val.length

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

def CaseCount (sorts : List Decl) : Nat := (sorts.map fun row => row.cases.val.length).sum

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

end RwLogVerified.Runtime.Sorts.SortMutualAutomata
