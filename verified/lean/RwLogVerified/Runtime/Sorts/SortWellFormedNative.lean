import RwLog.SpanLayer.Sorts
import RwLog.Optimized.SortCardinalityPairs
import RwLogVerified.Runtime.Sorts.TreeCardinalityNative
import RwLogVerified.Runtime.Sorts.SortRegularAutomata

/-!
# Well-formed sorts at native startup

The native checker certifies an infinite covering fiber for every pair
of distinct possible terms using their common sort memberships.
-/

open Aeneas Aeneas.Std Result ControlFlow RwLog rwlog_sorts

namespace RwLogVerified.Runtime.Sorts.SortWellFormedNative

open SortMutualAutomata (Decl Column MemberLengths Admits Candidate decoded)
open SortRegularAutomata (CommonColumn satisfies_spec Satisfies)
open TreeCardinalityNative (Witness gradeAt decodeGrade GradesAt stateGrades)
open TreeAutomataNative (Machine State Valid model)
open RwLog.Optimized.TreeAutomata.CardinalityCertificate (GradeAt Live fiber)

variable {nm : Option Nat → Sym}

def RowCover (sorts : List Decl) (columns : List Column) (left right cover : Nat) (row : Decl) : Prop :=
  Admits sorts columns row.name left → Admits sorts columns row.name right →
    Admits sorts columns row.name cover

def CoversRows (sorts : List Decl) (columns : List Column) (left right cover count : Nat) : Prop :=
  ∀ row ∈ sorts.take count, RowCover sorts columns left right cover row

private theorem selected_spec (sorts : Slice Decl) (columns : Slice Column) (key : U32) (state : Usize)
    {states : Nat} (hw : columns.val.length = sorts.val.length) (hm : MemberLengths columns.val states)
    (hs : state.val < states) :
    sort_regular_automata.satisfies sorts columns (some key) state ⦃ out =>
      out = true ↔ Admits sorts.val columns.val key state.val ⦄ := by
  refine WP.spec_mono (satisfies_spec sorts columns (some key) state hw hm hs) ?_
  intro out h
  simpa [Satisfies] using h

private theorem covers_loop_spec (sorts : Slice Decl) (columns : Slice Column)
    (left right cover index : Usize) {states : Nat}
    (hw : columns.val.length = sorts.val.length) (hm : MemberLengths columns.val states)
    (hl : left.val < states) (hr : right.val < states) (hc : cover.val < states)
    (hi : index.val ≤ sorts.val.length)
    (hp : CoversRows sorts.val columns.val left.val right.val cover.val index.val) :
    sort_wellformed.covers_loop sorts columns left right cover index ⦃ out =>
      out = true ↔ CoversRows sorts.val columns.val left.val right.val cover.val sorts.val.length ⦄ := by
  unfold sort_wellformed.covers_loop
  apply loop.spec_decr_nat (fun i : Usize => sorts.val.length - i.val)
    (fun i => i.val ≤ sorts.val.length ∧ CoversRows sorts.val columns.val left.val right.val cover.val i.val)
  · intro index ⟨hi, hp⟩
    unfold sort_wellformed.covers_loop.body
    dsimp only
    split
    · have hidx : index.val < sorts.val.length := by scalar_tac
      step with Slice.index_usize_spec sorts index hidx as ⟨row, hrow⟩
      have hNext (hRow : RowCover sorts.val columns.val left.val right.val cover.val row) (next : Usize)
          (hn : next.val = index.val + 1) :
          next.val ≤ sorts.val.length ∧ CoversRows sorts.val columns.val left.val right.val cover.val next.val ∧
            sorts.val.length - next.val < sorts.val.length - index.val := by
        refine ⟨by omega, ?_, by omega⟩
        unfold CoversRows
        rw [hn, List.take_succ_eq_append_getElem hidx, ← hrow]
        intro other hm
        rcases List.mem_append.mp hm with hm | hm
        · exact hp other hm
        · obtain rfl := List.mem_singleton.mp hm
          exact hRow
      step with selected_spec sorts columns row.name left hw hm hl as ⟨usedL, hL⟩
      split
      · rename_i htL
        step with selected_spec sorts columns row.name right hw hm hr as ⟨usedR, hR⟩
        split
        · rename_i htR
          step with selected_spec sorts columns row.name cover hw hm hc as ⟨usedC, hC⟩
          split
          · rename_i htC
            step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
            exact hNext (fun _ _ => hC.mp htC) next hn
          · rename_i hfC
            have hnone : ¬ CoversRows sorts.val columns.val left.val right.val cover.val sorts.val.length := by
              intro h
              have ha : row ∈ sorts.val.take sorts.val.length := by
                rw [List.take_length, hrow]
                exact List.getElem_mem hidx
              exact hfC (hC.mpr (h row ha (hL.mp htL) (hR.mp htR)))
            exact (WP.spec_ok _).mpr (by simp [hnone])
        · rename_i hfR
          step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
          exact hNext (fun _ hr => (hfR (hR.mpr hr)).elim) next hn
      · rename_i hfL
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        exact hNext (fun hl _ => (hfL (hL.mpr hl)).elim) next hn
    · have he : index.val = sorts.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (by simp [he ▸ hp])
  · exact ⟨hi, hp⟩

theorem covers_spec (sorts : Slice Decl) (columns : Slice Column) (left right cover : Usize) {states : Nat}
    (hw : columns.val.length = sorts.val.length) (hm : MemberLengths columns.val states)
    (hl : left.val < states) (hr : right.val < states) (hc : cover.val < states) :
    sort_wellformed.covers sorts columns left right cover ⦃ out =>
      out = true ↔ CoversRows sorts.val columns.val left.val right.val cover.val sorts.val.length ⦄ := by
  unfold sort_wellformed.covers
  exact covers_loop_spec sorts columns left right cover 0#usize hw hm hl hr hc (by simp) (by simp [CoversRows])

def HasCover (sorts : List Decl) (columns : List Column) (rows : List Witness) (left right : Nat) : Prop :=
  ∃ cover < rows.length, gradeAt rows cover = .Infinite ∧ CoversRows sorts columns left right cover sorts.length

private theorem find_cover_loop_spec (sorts : Slice Decl) (columns : Slice Column) (rows : Slice Witness)
    (left right state : Usize) (hw : columns.val.length = sorts.val.length)
    (hm : MemberLengths columns.val rows.val.length)
    (hl : left.val < rows.val.length) (hr : right.val < rows.val.length) (hs : state.val ≤ rows.val.length)
    (hp : ∀ i < state.val, gradeAt rows.val i ≠ .Infinite ∨
      ¬ CoversRows sorts.val columns.val left.val right.val i sorts.val.length) :
    sort_wellformed.find_cover_loop sorts columns rows left right state ⦃ out =>
      out = true ↔ HasCover sorts.val columns.val rows.val left.val right.val ⦄ := by
  unfold sort_wellformed.find_cover_loop
  apply loop.spec_decr_nat (fun i : Usize => rows.val.length - i.val)
    (fun i => i.val ≤ rows.val.length ∧ ∀ j < i.val, gradeAt rows.val j ≠ .Infinite ∨
      ¬ CoversRows sorts.val columns.val left.val right.val j sorts.val.length)
  · intro state ⟨hi, hp⟩
    unfold sort_wellformed.find_cover_loop.body
    dsimp only
    split
    · have hidx : state.val < rows.val.length := by scalar_tac
      step with Slice.index_usize_spec rows state hidx as ⟨row, hrow⟩
      have hg : gradeAt rows.val state.val = row.grade := by simp [gradeAt, List.getElem?_eq_getElem hidx, ← hrow]
      have hNext (hBad : gradeAt rows.val state.val ≠ .Infinite ∨
          ¬ CoversRows sorts.val columns.val left.val right.val state.val sorts.val.length)
          (next : Usize) (hn : next.val = state.val + 1) :
          next.val ≤ rows.val.length ∧ (∀ i < next.val, gradeAt rows.val i ≠ .Infinite ∨
            ¬ CoversRows sorts.val columns.val left.val right.val i sorts.val.length) ∧
            rows.val.length - next.val < rows.val.length - state.val := by
        refine ⟨by omega, ?_, by omega⟩
        intro i h
        by_cases he : i = state.val
        · exact he.symm ▸ hBad
        · exact hp i (by omega)
      step with TreeCardinalityNative.infinite_spec row.grade as ⟨inf, hInf⟩
      split
      · rename_i hinf
        step with covers_spec sorts columns left right state hw hm hl hr hidx as ⟨cov, hCov⟩
        split
        · rename_i hC
          have h : HasCover sorts.val columns.val rows.val left.val right.val :=
            ⟨state.val, hidx, hg.trans (hInf.mp hinf), hCov.mp hC⟩
          exact (WP.spec_ok _).mpr (by simp [h])
        · rename_i hN
          step with Usize.add_spec (x := state) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
          exact hNext (.inr (hN ∘ hCov.mpr)) next hn
      · rename_i hN
        step with Usize.add_spec (x := state) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        exact hNext (.inl (fun h => hN (hInf.mpr (hg.symm.trans h)))) next hn
    · have he : state.val = rows.val.length := by scalar_tac
      have hn : ¬ HasCover sorts.val columns.val rows.val left.val right.val := by
        rintro ⟨i, hi, hI, hC⟩
        rcases hp i (he.symm ▸ hi) with h | h
        · exact h hI
        · exact h hC
      exact (WP.spec_ok _).mpr (by simp [hn])
  · exact ⟨hs, hp⟩

theorem find_cover_spec (sorts : Slice Decl) (columns : Slice Column) (rows : Slice Witness) (left right : Usize)
    (hw : columns.val.length = sorts.val.length) (hm : MemberLengths columns.val rows.val.length)
    (hl : left.val < rows.val.length) (hr : right.val < rows.val.length) :
    sort_wellformed.find_cover sorts columns rows left right ⦃ out =>
      out = true ↔ HasCover sorts.val columns.val rows.val left.val right.val ⦄ := by
  unfold sort_wellformed.find_cover
  exact find_cover_loop_spec sorts columns rows left right 0#usize hw hm hl hr (by simp) (by simp)

def Needs (rows : List Witness) (left right : Nat) : Prop :=
  gradeAt rows left ≠ .Empty ∧ gradeAt rows right ≠ .Empty ∧
    (left ≠ right ∨ gradeAt rows left ≠ .One)

theorem needs_cover_spec (rows : Slice Witness) (left right : Usize)
    (hl : left.val < rows.val.length) (hr : right.val < rows.val.length) :
    sort_wellformed.needs_cover rows left right ⦃ out => out = true ↔ Needs rows.val left.val right.val ⦄ := by
  unfold sort_wellformed.needs_cover
  step with Slice.index_usize_spec rows left hl as ⟨l, hL⟩
  step with Slice.index_usize_spec rows right hr as ⟨r, hR⟩
  have hL' : gradeAt rows.val left.val = l.grade := by simp [gradeAt, List.getElem?_eq_getElem hl, ← hL]
  have hR' : gradeAt rows.val right.val = r.grade := by simp [gradeAt, List.getElem?_eq_getElem hr, ← hR]
  step with TreeCardinalityNative.productive_spec l.grade as ⟨liveL, hLiveL⟩
  split
  · rename_i hTrueL
    step with TreeCardinalityNative.productive_spec r.grade as ⟨liveR, hLiveR⟩
    split
    · rename_i hTrueR
      split
      · rename_i hDifferent
        have hne : left.val ≠ right.val := by scalar_tac
        exact (WP.spec_ok _).mpr (by simp [Needs, hL', hR', hLiveL.mp hTrueL, hLiveR.mp hTrueR, hne])
      · have he : left.val = right.val := by scalar_tac
        step with TreeCardinalityNative.one_spec l.grade as ⟨single, hSingle⟩
        have hOut : (!single) = true ↔ Needs rows.val left.val right.val := by
          rw [Needs, hL', hR']
          simp [hLiveL.mp hTrueL, hLiveR.mp hTrueR, he, ← hSingle]
        exact hOut
    · rename_i hN
      have hn : r.grade = .Empty := by by_contra he; exact hN (hLiveR.mpr he)
      exact (WP.spec_ok _).mpr (by simp [Needs, hR', hn])
  · rename_i hN
    have hn : l.grade = .Empty := by by_contra he; exact hN (hLiveL.mpr he)
    exact (WP.spec_ok _).mpr (by simp [Needs, hL', hn])

def PairsChecked (sorts : List Decl) (columns : List Column) (rows : List Witness) (checked : Nat) : Prop :=
  ∀ i < checked, Needs rows (i / rows.length) (i % rows.length) →
    HasCover sorts columns rows (i / rows.length) (i % rows.length)

private theorem check_pairs_loop_spec (sorts : Slice Decl) (columns : Slice Column) (rows : Slice Witness)
    (pairs index : Usize) (hw : columns.val.length = sorts.val.length)
    (hm : MemberLengths columns.val rows.val.length) (hshape : pairs.val = rows.val.length * rows.val.length)
    (hi : index.val ≤ pairs.val) (hp : PairsChecked sorts.val columns.val rows.val index.val) :
    sort_wellformed.check_pairs_loop sorts columns rows pairs rows.len index ⦃ out =>
      out = true ↔ PairsChecked sorts.val columns.val rows.val pairs.val ⦄ := by
  unfold sort_wellformed.check_pairs_loop
  apply loop.spec_decr_nat (fun i : Usize => pairs.val - i.val)
    (fun i => i.val ≤ pairs.val ∧ PairsChecked sorts.val columns.val rows.val i.val)
  · intro index ⟨hi, hp⟩
    unfold sort_wellformed.check_pairs_loop.body
    split
    · have hidx : index.val < pairs.val := by scalar_tac
      have hpos : 0 < rows.val.length := by
        by_contra h
        have hz : rows.val.length = 0 := by omega
        rw [hshape, hz] at hidx
        exact Nat.not_lt_zero _ hidx
      step with Usize.div_spec index (y := rows.len) (Nat.ne_of_gt hpos) as ⟨left, hleft⟩
      step with Usize.rem_spec index (y := rows.len) (Nat.ne_of_gt hpos) as ⟨right, hright⟩
      change left.val = index.val / rows.val.length at hleft
      change right.val = index.val % rows.val.length at hright
      have hl : left.val < rows.val.length := by
        rw [hleft]
        exact (Nat.div_lt_iff_lt_mul hpos).mpr (hshape ▸ hidx)
      have hr : right.val < rows.val.length := by rw [hright]; exact Nat.mod_lt _ hpos
      have hNext (hPair : Needs rows.val left.val right.val →
          HasCover sorts.val columns.val rows.val left.val right.val) (next : Usize) (hn : next.val = index.val + 1) :
          next.val ≤ pairs.val ∧ PairsChecked sorts.val columns.val rows.val next.val ∧
            pairs.val - next.val < pairs.val - index.val := by
        refine ⟨by omega, ?_, by omega⟩
        intro i ht
        by_cases he : i = index.val
        · subst i
          simpa only [hleft, hright] using hPair
        · exact hp i (by omega)
      step with needs_cover_spec rows left right hl hr as ⟨need, hNeed⟩
      split
      · rename_i ht
        step with find_cover_spec sorts columns rows left right hw hm hl hr as ⟨found, hFound⟩
        split
        · rename_i hF
          step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
          exact hNext (fun _ => hFound.mp hF) next hn
        · rename_i hN
          have hn : ¬ PairsChecked sorts.val columns.val rows.val pairs.val := by
            intro h
            have hNeeds := hNeed.mp ht
            rw [hleft, hright] at hNeeds
            have hHas := h index.val hidx hNeeds
            rw [← hleft, ← hright] at hHas
            exact hN (hFound.mpr hHas)
          exact (WP.spec_ok _).mpr (by simp [hn])
      · rename_i hf
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        exact hNext (fun he => (hf (hNeed.mpr he)).elim) next hn
    · have he : index.val = pairs.val := by scalar_tac
      exact (WP.spec_ok _).mpr (by simp [he ▸ hp])
  · exact ⟨hi, hp⟩

theorem check_pairs_spec (sorts : Slice Decl) (columns : Slice Column) (rows : Slice Witness)
    (pairs : Usize) (hw : columns.val.length = sorts.val.length)
    (hm : MemberLengths columns.val rows.val.length) (hshape : pairs.val = rows.val.length * rows.val.length) :
    sort_wellformed.check_pairs sorts columns rows pairs ⦃ out =>
      out = true ↔ PairsChecked sorts.val columns.val rows.val pairs.val ⦄ := by
  unfold sort_wellformed.check_pairs
  exact check_pairs_loop_spec sorts columns rows pairs 0#usize hw hm hshape (by simp) (by simp [PairsChecked])


open RwLog.Optimized.SortCardinalityPairs (Checks Covers NeedsCover checks_iff_wellFormed)
open RwLog.Optimized.SortAutomata (declared)
open RwLog.Optimized.TreeAutomata.CardinalityCertificate (Live)
open SortDecision (symbol decodeDeclaration)

def ReadsName (nm : Option Nat → Sym) (sorts : List Decl) (columns : List Column) (state : Nat) (key : Name) :
    Prop :=
  ∃ code : U32, symbol nm code = key ∧ Admits sorts columns code state

private theorem names_at (nm : Option Nat → Sym) (sorts : List Decl) (key : Name) :
    key ∈ declared (decoded nm sorts) ↔ ∃ row ∈ sorts, symbol nm row.name = key := by
  unfold declared decoded
  rw [List.mem_toFinset, List.map_map]
  exact List.mem_map

private theorem symbol_injective (hnm : Function.Injective nm) : Function.Injective (symbol nm) :=
  fun _ _ he => UScalar.eq_of_val_eq (Option.some.inj (hnm he))

private theorem covers_equiv (hnm : Function.Injective nm) (sorts : List Decl) (columns : List Column)
    (left right cover : Nat) :
    CoversRows sorts columns left right cover sorts.length ↔
      Covers (ReadsName nm sorts columns) (declared (decoded nm sorts)) left right cover := by
  unfold CoversRows
  rw [List.take_length]
  constructor
  · intro h key hk hL hR
    obtain ⟨row, hrow, he⟩ := (names_at nm sorts key).mp hk
    obtain ⟨lc, hlc, hl⟩ := hL
    obtain ⟨rc, hrc, hr⟩ := hR
    have hle := symbol_injective hnm (hlc.trans he.symm)
    have hre := symbol_injective hnm (hrc.trans he.symm)
    exact ⟨row.name, he, h row hrow (hle ▸ hl) (hre ▸ hr)⟩
  · intro h row hrow hl hr
    have hn := (names_at nm sorts (symbol nm row.name)).mpr ⟨row, hrow, rfl⟩
    obtain ⟨key, he, hcover⟩ := h _ hn ⟨row.name, rfl, hl⟩ ⟨row.name, rfl, hr⟩
    exact (symbol_injective hnm he) ▸ hcover

private theorem needs_equiv (rows : List Witness) (machine : Machine) (left right : State machine) :
    Needs rows left.val right.val ↔ NeedsCover (stateGrades machine rows) left right := by
  have he (grade : TreeCardinalityNative.NativeGrade) : Live (decodeGrade grade) ↔ grade ≠ .Empty := by
    cases grade <;> simp [Live, decodeGrade]
  have ho (grade : TreeCardinalityNative.NativeGrade) : decodeGrade grade = .one ↔ grade = .One := by
    cases grade <;> simp [decodeGrade]
  simp only [Needs, NeedsCover, stateGrades, he, ne_eq, ho, Fin.ext_iff]

private theorem cover_exists_equiv (hnm : Function.Injective nm) (sorts : List Decl) (columns : List Column)
    (machine : Machine) (rows : List Witness) (hwidth : rows.length = machine.accepting.val.length)
    (left right : State machine) :
    HasCover sorts columns rows left.val right.val ↔
      ∃ cover : State machine, stateGrades machine rows cover = .infinite ∧
        Covers (fun s : State machine => ReadsName nm sorts columns s.val) (declared (decoded nm sorts))
          left right cover := by
  have hi (grade : TreeCardinalityNative.NativeGrade) :
      decodeGrade grade = .infinite ↔ grade = .Infinite := by cases grade <;> simp [decodeGrade]
  constructor
  · rintro ⟨cover, hb, hgrade, hc⟩
    exact ⟨⟨cover, hwidth ▸ hb⟩, (hi _).mpr hgrade, (covers_equiv hnm sorts columns left.val right.val cover).mp hc⟩
  · rintro ⟨cover, hgrade, hc⟩
    exact ⟨cover.val, hwidth.symm ▸ cover.isLt, (hi _).mp hgrade,
      (covers_equiv hnm sorts columns left.val right.val cover.val).mpr hc⟩

private theorem pairs_equiv (hnm : Function.Injective nm) (sorts : List Decl) (columns : List Column)
    (machine : Machine) (rows : List Witness) (hwidth : rows.length = machine.accepting.val.length)
    (pairs : Nat) (hshape : pairs = rows.length * rows.length) :
    PairsChecked sorts columns rows pairs ↔
      Checks (fun state : State machine => ReadsName nm sorts columns state.val)
        (declared (decoded nm sorts)) (stateGrades machine rows) := by
  constructor
  · intro h left right hNeed
    have hl : left.val < rows.length := hwidth.symm ▸ left.isLt
    have hr : right.val < rows.length := hwidth.symm ▸ right.isLt
    have hpos := Nat.zero_lt_of_lt hr
    let index := left.val * rows.length + right.val
    have hi : index < pairs := by
      calc
        index < left.val * rows.length + rows.length := Nat.add_lt_add_left hr _
        _ = (left.val + 1) * rows.length := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ pairs := by rw [hshape]; exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hl)
    have hdiv : index / rows.length = left.val := by
      change (left.val * rows.length + right.val) / rows.length = left.val
      rw [Nat.mul_comm left.val rows.length, Nat.mul_add_div hpos, Nat.div_eq_of_lt hr, Nat.add_zero]
    have hmod : index % rows.length = right.val := Nat.mul_add_mod_of_lt hr
    have hraw := h index hi
    rw [hdiv, hmod] at hraw
    exact (cover_exists_equiv hnm sorts columns machine rows hwidth left right).mp
      (hraw ((needs_equiv rows machine left right).mpr hNeed))
  · intro h i hi hNeed
    have hpos : 0 < rows.length := by
      by_contra hn
      have hz : rows.length = 0 := by omega
      rw [hshape, hz] at hi
      exact Nat.not_lt_zero _ hi
    have hl := (Nat.div_lt_iff_lt_mul hpos).mpr (hshape ▸ hi)
    have hr := Nat.mod_lt i hpos
    let left : State machine := ⟨i / rows.length, hwidth ▸ hl⟩
    let right : State machine := ⟨i % rows.length, hwidth ▸ hr⟩
    have hc := h left right ((needs_equiv rows machine left right).mp hNeed)
    exact (cover_exists_equiv hnm sorts columns machine rows hwidth left right).mpr hc

private theorem member_lengths {sorts : List Decl} {candidate : Candidate} {common : List CommonColumn}
    {limit largest : Nat} (hwidth : candidate.columns.val.length = sorts.length)
    (h : SortRegularAutomata.CheckedColumns sorts candidate common limit largest sorts.length) :
    MemberLengths candidate.columns.val candidate.shapes.val.length := by
  intro col hcol
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hcol
  have hs : i < sorts.length := hwidth ▸ hi
  obtain ⟨column, common, hcolumn, _, hc⟩ := h i hs hs
  rw [List.getElem?_eq_getElem hi, he] at hcolumn
  obtain rfl := Option.some.inj hcolumn
  exact hc.members

theorem pairs_wellformed (hnm : Function.Injective nm) (sorts : Slice Decl) (candidate : Candidate)
    (common : Slice CommonColumn) {anchor : U32} {limit largest : Nat}
    (source : SortRegularAutomata.TableChecks sorts.val candidate common.val anchor limit largest)
    (cardinality : Slice Witness)
    (grades : GradesAt nm (SortMutualAutomata.TableOf candidate) source.valid cardinality.val) :
    PairsChecked sorts.val candidate.columns.val cardinality.val candidate.applications.val.length ↔
      (decoded nm sorts.val).WellFormed := by
  let machine := SortMutualAutomata.TableOf candidate
  have hshape : candidate.applications.val.length = cardinality.val.length * cardinality.val.length := by
    rw [grades.1]
    exact source.valid.shape
  rw [pairs_equiv hnm _ _ machine cardinality.val grades.1 _ hshape]
  refine checks_iff_wellFormed (model nm machine source.valid) _ grades.2 (decoded nm sorts.val) ?_
  intro term key hkey
  obtain ⟨row, hrow, he⟩ := (names_at nm sorts.val key).mp hkey
  subst key
  let state := (model nm machine source.valid).run term
  have hmem := SortRegularAutomata.admits_exact hnm sorts candidate common.val source.columnsWidth
    source.columns row.name term (source.width.symm ▸ state.isLt)
    (SortRegularAutomata.encoded_run hnm sorts candidate common.val source term)
  constructor
  · rintro ⟨code, he, hadmits⟩
    have hcode := symbol_injective hnm he
    exact hmem.mp (hcode ▸ hadmits)
  · intro hs
    exact ⟨row.name, rfl, hmem.mpr hs⟩

def CertificateAt (nm : Option Nat → Sym) (sorts : Slice Decl)
    (certificate : sort_wellformed.Certificate) (limits : sort_wellformed.Limits) : Prop :=
  ∃ largest : Nat, ∃ checked : SortRegularAutomata.TableChecks sorts.val certificate.states
      certificate.defaults.val certificate.anchor limits.sorts.arity.val largest,
    GradesAt nm (SortMutualAutomata.TableOf certificate.states) checked.valid certificate.cardinalities.val

/-- Every successful check decides the complete source sort condition. An
invalid or oversized certificate may decline independently of that condition. -/
theorem check_certificate_spec (hnm : Function.Injective nm) (sorts : Slice Decl)
    (certificate : sort_wellformed.Certificate) (limits : sort_wellformed.Limits)
    (S : Sorts) (hS : SortDecision.SortsAt nm sorts S) :
    sort_wellformed.check sorts certificate limits ⦃ result =>
      match result with
      | .Ok out => (out = true ↔ S.WellFormed) ∧
          (sorts.val ≠ [] → CertificateAt nm sorts certificate limits)
      | .Err _ => True ⦄ := by
  unfold sort_wellformed.check
  step with core.slice.Slice.is_empty_spec sorts as ⟨empty, hempty⟩
  split
  · rename_i he
    have hz : sorts.val = [] := List.length_eq_zero_iff.mp (by simpa [he, Slice.length] using hempty)
    have hnil : S = [] := by
      unfold SortDecision.SortsAt at hS
      simpa [hz] using hS.symm
    exact (WP.spec_ok _).mpr ⟨⟨fun _ => hnil.symm ▸ Sorts.wellFormed_nil, fun _ => rfl⟩,
      fun nonempty => (nonempty hz).elim⟩
  · simp only [lift, bind_ok]
    split
    · exact (WP.spec_ok _).mpr trivial
    · split
      · exact (WP.spec_ok _).mpr trivial
      · step with SortRegularAutomata.check_spec sorts certificate.anchor certificate.states
          certificate.defaults limits.sorts as ⟨regular, hregular⟩
        cases regular with
        | Err reason => exact (WP.spec_ok _).mpr trivial
        | Ok machine =>
          obtain ⟨largest, rfl, _, _, _, _, source⟩ := hregular
          step with TreeCardinalityNative.check_cardinalities_spec hnm _ source.valid
            certificate.cardinalities _ as ⟨graded, hgraded⟩
          cases graded with
          | Err reason => exact (WP.spec_ok _).mpr trivial
          | Ok checked =>
            obtain ⟨hrows, hgrades⟩ := hgraded
            have hwidth := hgrades.1.trans source.width.symm
            have hshape : certificate.states.applications.val.length =
                checked.rows.val.length * checked.rows.val.length := by
              rw [hgrades.1]
              exact source.valid.shape
            have hm : MemberLengths certificate.states.columns.val checked.rows.val.length :=
              hwidth.symm ▸ member_lengths source.columnsWidth source.columns
            step with check_pairs_spec sorts certificate.states.columns checked.rows
              certificate.states.applications.len source.columnsWidth hm hshape as ⟨out, hout⟩
            have hcorrect := pairs_wellformed hnm sorts certificate.states certificate.defaults source
              checked.rows hgrades
            change decoded nm sorts.val = S at hS
            rw [hS] at hcorrect
            exact ⟨hout.trans hcorrect, fun _ => ⟨largest, source, hrows ▸ hgrades⟩⟩

theorem check_spec (hnm : Function.Injective nm) (sorts : Slice Decl)
    (certificate : sort_wellformed.Certificate) (limits : sort_wellformed.Limits)
    (S : Sorts) (hS : SortDecision.SortsAt nm sorts S) :
    sort_wellformed.check sorts certificate limits ⦃ result =>
      match result with
      | .Ok out => out = true ↔ S.WellFormed
      | .Err _ => True ⦄ := by
  apply WP.spec_mono (check_certificate_spec hnm sorts certificate limits S hS)
  intro result checked
  cases result with
  | Err => trivial
  | Ok => exact checked.1

def InhabitedRows (rows : List Witness) : Prop :=
  ∀ row ∈ rows, row.grade ≠ .Empty

theorem all_inhabited_spec (rows : Slice Witness) :
    sort_wellformed.all_inhabited rows ⦃ accepted => accepted = true ↔ InhabitedRows rows.val ⦄ := by
  unfold sort_wellformed.all_inhabited sort_wellformed.all_inhabited_loop
  apply loop.spec_decr_nat (fun state : Usize => rows.val.length - state.val)
    (fun state : Usize => state.val ≤ rows.val.length ∧ InhabitedRows (rows.val.take state.val))
  · intro state ⟨bound, checked⟩
    unfold sort_wellformed.all_inhabited_loop.body
    dsimp only
    split
    · have inside : state.val < rows.val.length := by scalar_tac
      step with Slice.index_usize_spec rows state inside as ⟨row, read⟩
      step with TreeCardinalityNative.productive_spec row.grade as ⟨live, inhabited⟩
      split
      · rename_i yes
        step with Usize.add_spec (x := state) (y := 1#usize) (by scalar_tac) as ⟨next, advanced⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [advanced, List.take_succ_eq_append_getElem inside, ← read]
        intro other present
        rcases List.mem_append.mp present with earlier | current
        · exact checked other earlier
        · rw [List.mem_singleton.mp current]
          exact inhabited.mp yes
      · rename_i no
        apply (WP.spec_ok _).mpr
        constructor
        · simp
        · intro all
          have present : row ∈ rows.val := by rw [read]; exact List.getElem_mem inside
          exact (no (inhabited.mpr (all row present))).elim
    · rename_i endOfRows
      have endAt : state.val = rows.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (by simpa [endAt] using checked)
  · exact ⟨by simp, by simp [InhabitedRows]⟩

/-- The production check retains the exact automaton and the certificate
that every available state can witness a ground term. -/
theorem check_prepared_spec (hnm : Function.Injective nm) (sorts : Slice Decl)
    (certificate : sort_wellformed.Certificate) (limits : sort_wellformed.Limits)
    (S : Sorts) (hS : SortDecision.SortsAt nm sorts S) :
    sort_wellformed.check_prepared sorts certificate limits ⦃ result =>
      match result with
      | .Ok accepted => (accepted = true ↔ S.WellFormed) ∧
          (accepted = true → sorts.val ≠ [] →
            CertificateAt nm sorts certificate limits ∧ InhabitedRows certificate.cardinalities.val)
      | .Err _ => True ⦄ := by
  unfold sort_wellformed.check_prepared
  step with check_certificate_spec hnm sorts certificate limits S hS as ⟨outcome, checked⟩
  cases outcome with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok]
  | Ok accepted =>
    obtain ⟨wellFormed, retained⟩ := checked
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    cases accepted with
    | false => exact (WP.spec_ok _).mpr ⟨wellFormed, by simp⟩
    | true =>
      simp only [ite_true]
      step with core.slice.Slice.is_empty_spec sorts as ⟨empty, measured⟩
      cases empty with
      | true =>
        have noSorts : sorts.val = [] := List.length_eq_zero_iff.mp (by simpa [Slice.length] using measured)
        exact (WP.spec_ok _).mpr ⟨wellFormed, fun _ nonempty => (nonempty noSorts).elim⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        step with all_inhabited_spec certificate.cardinalities as ⟨tested, reflects⟩
        cases tested with
        | false => exact (WP.spec_ok _).mpr trivial
        | true => exact (WP.spec_ok _).mpr ⟨wellFormed, fun _ nonempty => ⟨retained nonempty, reflects.mp rfl⟩⟩

end RwLogVerified.Runtime.Sorts.SortWellFormedNative
