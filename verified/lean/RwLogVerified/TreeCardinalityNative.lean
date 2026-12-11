import RwLog.Optimized.TreeCardinalityCertificate
import RwLogVerified.TreeAutomataNative

/-!
# Native cardinality certificates

An accepted immutable table classifies each fiber of the run function.
Independent acceptance masks can reuse the checked grades.
-/

open Aeneas Aeneas.Std Result ControlFlow RwLog rwlog_core
open RwLog.Optimized.TreeAutomata (Automaton)

namespace RwLogVerified.TreeCardinalityNative

open TreeAutomataNative (Machine SymbolRow State Valid model)
open RwLog.Optimized.TreeAutomata.CardinalityCertificate (GradeAt fiber)

abbrev Witness := tree_cardinality.StateWitness
abbrev NativeGrade := tree_cardinality.Grade
abbrev NativeProduction := tree_cardinality.Production

variable {nm : Option Nat → Sym}

def decodeGrade : NativeGrade → RwLog.Optimized.TreeAutomata.CardinalityCertificate.Grade
  | .Empty => .empty
  | .One => .one
  | .FiniteMany => .finiteMany
  | .Infinite => .infinite

def gradeAt (rows : List Witness) (state : Nat) : NativeGrade :=
  (rows[state]?.map tree_cardinality.StateWitness.grade).getD .Empty

def rankAt (rows : List Witness) (state : Nat) : Nat :=
  (rows[state]?.map fun row => row.reach_rank.val).getD 0

def finiteAt (rows : List Witness) (state : Nat) : Nat :=
  (rows[state]?.map fun row => row.finite_rank.val).getD 0

def ProducesApp (applications : List Usize) (rows : List Witness) (state left right : Nat) : Prop :=
  left < rows.length ∧ right < rows.length ∧ gradeAt rows left ≠ .Empty ∧ gradeAt rows right ≠ .Empty ∧
    (applications[left * rows.length + right]?).map UScalar.val = some state

def Produces (symbols : List SymbolRow) (default : Usize) (applications : List Usize)
    (rows : List Witness) (state : Nat) : NativeProduction → Prop
  | .Tracked index =>
    (symbols[index.val]?.map fun row => row.destination.val) = some state
  | .Other => state = default.val
  | .Application left right => ProducesApp applications rows state left.val right.val

private theorem length_bound {α : Type} (slice : Slice α) : slice.val.length ≤ Usize.max := by
  scalar_tac

private theorem index_bound {n left right : Nat} (hl : left < n) (hr : right < n) :
    left * n + right < n * n := by
  calc
    _ < left * n + n := Nat.add_lt_add_left hr _
    _ = (left + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hl)

theorem productive_spec (grade : NativeGrade) :
    tree_cardinality.productive grade ⦃ b => b = true ↔ grade ≠ .Empty ⦄ := by
  cases grade <;> simp [tree_cardinality.productive]

theorem one_spec (grade : NativeGrade) :
    tree_cardinality.one grade ⦃ b => b = true ↔ grade = .One ⦄ := by
  cases grade <;> simp [tree_cardinality.one]

theorem many_spec (grade : NativeGrade) :
    tree_cardinality.many grade ⦃ b => b = true ↔ grade = .FiniteMany ⦄ := by
  cases grade <;> simp [tree_cardinality.many]

theorem infinite_spec (grade : NativeGrade) :
    tree_cardinality.infinite grade ⦃ b => b = true ↔ grade = .Infinite ⦄ := by
  cases grade <;> simp [tree_cardinality.infinite]

theorem same_spec (left right : NativeProduction) :
    tree_cardinality.same left right ⦃ b => b = true ↔ left = right ⦄ := by
  cases left <;> cases right <;> simp [tree_cardinality.same]
  split <;> simp_all

private theorem row_eq_at {rows : Slice Witness} {state : Usize}
    (hstate : state.val < rows.val.length) {row : Witness} (he : row = rows.val[state.val]) :
    rows.val[state.val]? = some row :=
  (List.getElem?_eq_getElem hstate).trans (congrArg some he.symm)

theorem app_produces_spec (rows : Slice Witness) (applications : Slice Usize)
    (state left right : Usize) (hlen : applications.val.length = rows.val.length * rows.val.length) :
    tree_cardinality.app_produces rows applications state left right ⦃ b =>
      b = true ↔ ProducesApp applications.val rows.val state.val left.val right.val ⦄ := by
  unfold tree_cardinality.app_produces
  dsimp only
  split
  · have hn : ¬ left.val < rows.val.length := by scalar_tac
    exact (WP.spec_ok _).mpr (by simp [ProducesApp, hn])
  · have hl : left.val < rows.val.length := by scalar_tac
    split
    · have hn : ¬ right.val < rows.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (by simp [ProducesApp, hn])
    · have hr : right.val < rows.val.length := by scalar_tac
      step with Slice.index_usize_spec rows left hl as ⟨l, hL⟩
      have hL' := row_eq_at hl hL
      step with productive_spec l.grade as ⟨liveL, hLiveL⟩
      split
      · rename_i hLive
        step with Slice.index_usize_spec rows right hr as ⟨r, hR⟩
        have hR' := row_eq_at hr hR
        step with productive_spec r.grade as ⟨liveR, hLiveR⟩
        split
        · rename_i hLive'
          have hp : left.val * rows.val.length + right.val < applications.val.length :=
            hlen.symm ▸ index_bound hl hr
          have hmax := length_bound applications
          have hmul : left.val * rows.len.val ≤ Usize.max := by
            change left.val * rows.val.length ≤ Usize.max
            omega
          step with Usize.mul_spec (x := left) (y := rows.len) hmul as ⟨start, hStart⟩
          change start.val = left.val * rows.val.length at hStart
          step with Usize.add_spec (x := start) (y := right) (by omega) as ⟨index, hIndex⟩
          have hi : index.val < applications.val.length := by omega
          have he : index.val = left.val * rows.val.length + right.val := by omega
          step with Slice.index_usize_spec applications index hi as ⟨result, hResult⟩
          simp only [ProducesApp, hl, hr, gradeAt, hL', hR', Option.map_some, Option.getD_some,
            true_and, ← he, List.getElem?_eq_getElem hi, ← hResult, Option.some.injEq, decide_eq_true_eq]
          exact ⟨fun h => ⟨hLiveL.mp hLive, hLiveR.mp hLive', congrArg UScalar.val h⟩,
            fun h => UScalar.eq_of_val_eq h.2.2⟩
        · rename_i noRight
          have hn : r.grade = .Empty := by by_contra he; exact noRight (hLiveR.mpr he)
          exact (WP.spec_ok _).mpr (by simp [ProducesApp, gradeAt, hR', hn])
      · rename_i noLeft
        have hn : l.grade = .Empty := by by_contra he; exact noLeft (hLiveL.mpr he)
        exact (WP.spec_ok _).mpr (by simp [ProducesApp, gradeAt, hL', hn])

theorem produces_spec (symbols : Slice SymbolRow) (default : Usize) (applications : Slice Usize)
    (rows : Slice Witness) (state : Usize) (production : NativeProduction)
    (hlen : applications.val.length = rows.val.length * rows.val.length) :
    tree_cardinality.produces symbols default applications rows state production ⦃ b =>
      b = true ↔ Produces symbols.val default applications.val rows.val state.val production ⦄ := by
  unfold tree_cardinality.produces
  cases production with
  | Tracked index =>
    dsimp only
    split
    · have hi : index.val < symbols.val.length := by scalar_tac
      step with Slice.index_usize_spec symbols index hi as ⟨row, hr⟩
      simp [Produces, List.getElem?_eq_getElem hi, ← hr]
      exact ⟨fun h => congrArg UScalar.val h, UScalar.eq_of_val_eq⟩
    · have hn : symbols.val[index.val]? = none := List.getElem?_eq_none (by scalar_tac)
      exact (WP.spec_ok _).mpr (by simp [Produces, hn])
  | Other =>
    exact (WP.spec_ok _).mpr (by
      simp only [Produces, decide_eq_true_eq]
      exact ⟨fun h => congrArg UScalar.val h, UScalar.eq_of_val_eq⟩)
  | Application left right => exact app_produces_spec rows applications state left right hlen

def OriginsBounded (rows : List Witness) : NativeProduction → Prop
  | .Application left right => left.val < rows.length ∧ right.val < rows.length
  | _ => True

private theorem produces_bounds {symbols : List SymbolRow} {default : Usize} {apps : List Usize}
    {rows : List Witness} {state : Nat} {production : NativeProduction}
    (h : Produces symbols default apps rows state production) : OriginsBounded rows production := by
  cases production with
  | Application left right => exact ⟨h.1, h.2.1⟩
  | Tracked index => trivial
  | Other => trivial

def OriginRank (rows : List Witness) (rank : Usize) : NativeProduction → Prop
  | .Application left right => rankAt rows left.val < rank.val ∧ rankAt rows right.val < rank.val
  | _ => True

def SingletonChildren (rows : List Witness) : NativeProduction → Prop
  | .Application left right => gradeAt rows left.val = .One ∧ gradeAt rows right.val = .One
  | _ => True

theorem ranks_descend_spec (rows : Slice Witness) (origin : NativeProduction) (rank : Usize)
    (h : OriginsBounded rows.val origin) :
    tree_cardinality.ranks_descend rows origin rank ⦃ b => b = true ↔ OriginRank rows.val rank origin ⦄ := by
  unfold tree_cardinality.ranks_descend
  cases origin with
  | Tracked index => exact (WP.spec_ok _).mpr (by simp [OriginRank])
  | Other => exact (WP.spec_ok _).mpr (by simp [OriginRank])
  | Application left right =>
    obtain ⟨hl, hr⟩ := h
    step with Slice.index_usize_spec rows left hl as ⟨l, hL⟩
    have hL' := row_eq_at hl hL
    split
    · have hLow : l.reach_rank.val < rank.val := by scalar_tac
      step with Slice.index_usize_spec rows right hr as ⟨r, hR⟩
      have hR' := row_eq_at hr hR
      simp [OriginRank, rankAt, hL', hR', hLow]
    · have hNo : ¬ l.reach_rank.val < rank.val := by scalar_tac
      exact (WP.spec_ok _).mpr (by simp [OriginRank, rankAt, hL', hNo])

theorem singleton_children_spec (rows : Slice Witness) (origin : NativeProduction)
    (h : OriginsBounded rows.val origin) :
    tree_cardinality.singleton_children rows origin ⦃ b => b = true ↔ SingletonChildren rows.val origin ⦄ := by
  unfold tree_cardinality.singleton_children
  cases origin with
  | Tracked index => exact (WP.spec_ok _).mpr (by simp [SingletonChildren])
  | Other => exact (WP.spec_ok _).mpr (by simp [SingletonChildren])
  | Application left right =>
    obtain ⟨hl, hr⟩ := h
    step with Slice.index_usize_spec rows left hl as ⟨l, hL⟩
    have hL' := row_eq_at hl hL
    step with one_spec l.grade as ⟨b, hb⟩
    split
    · rename_i ht
      step with Slice.index_usize_spec rows right hr as ⟨r, hR⟩
      have hR' := row_eq_at hr hR
      exact WP.spec_mono (one_spec r.grade) (by intro out ho; simpa [SingletonChildren, gradeAt, hL', hR', hb.mp ht] using ho)
    · rename_i hf
      have hn : l.grade ≠ .One := hf ∘ hb.mpr
      exact (WP.spec_ok _).mpr (by simp [SingletonChildren, gradeAt, hL', hn])

def BranchGrade (needInfinite : Bool) : NativeGrade :=
  if needInfinite then .Infinite else .FiniteMany

def BranchAt (rows : List Witness) (applications : List Usize) (state left right : Nat)
    (needInfinite : Bool) : Prop :=
  ProducesApp applications rows state left right ∧
    (gradeAt rows left = BranchGrade needInfinite ∨ gradeAt rows right = BranchGrade needInfinite)

theorem branch_child_spec (grade : NativeGrade) (needInfinite : Bool) :
    tree_cardinality.branch_child grade needInfinite ⦃ b => b = true ↔ grade = BranchGrade needInfinite ⦄ := by
  cases needInfinite
  · exact many_spec grade
  · exact infinite_spec grade

theorem branch_spec (rows : Slice Witness) (applications : Slice Usize) (state left right : Usize)
    (needInfinite : Bool) (hlen : applications.val.length = rows.val.length * rows.val.length) :
    tree_cardinality.branch rows applications state left right needInfinite ⦃ b =>
      b = true ↔ BranchAt rows.val applications.val state.val left.val right.val needInfinite ⦄ := by
  unfold tree_cardinality.branch
  step with app_produces_spec rows applications state left right hlen as ⟨productive, hProd⟩
  split
  · rename_i htrue
    have hp := hProd.mp htrue
    step with Slice.index_usize_spec rows left hp.1 as ⟨l, hl⟩
    have hL := row_eq_at hp.1 hl
    step with branch_child_spec l.grade needInfinite as ⟨b, hb⟩
    split
    · rename_i ht
      exact (WP.spec_ok _).mpr (by simp [BranchAt, hp, gradeAt, hL, hb.mp ht])
    · rename_i hn
      have he : l.grade ≠ BranchGrade needInfinite := hn ∘ hb.mpr
      step with Slice.index_usize_spec rows right hp.2.1 as ⟨r, hr⟩
      have hR := row_eq_at hp.2.1 hr
      exact WP.spec_mono (branch_child_spec r.grade needInfinite) (by
        intro out ho
        simpa [BranchAt, hp, gradeAt, hL, hR, he] using ho)
  · rename_i hf
    have hp : ¬ ProducesApp applications.val rows.val state.val left.val right.val := hf ∘ hProd.mpr
    exact (WP.spec_ok _).mpr (by simp [BranchAt, hp])


def originAt (rows : List Witness) (state : Nat) : NativeProduction :=
  (rows[state]?.map tree_cardinality.StateWitness.origin).getD .Other

def EvidenceAt (symbols : List SymbolRow) (default : Usize) (applications : List Usize)
    (rows : List Witness) (state : Nat) (row : Witness) : Prop :=
  match row.grade with
  | .Empty => False
  | .One => SingletonChildren rows row.origin
  | .FiniteMany =>
    (∃ second, row.origin ≠ second ∧ Produces symbols default applications rows state second) ∨
      ∃ left right, BranchAt rows applications state left right false
  | .Infinite =>
    state = default.val ∨ ∃ left right, BranchAt rows applications state left right true

def RowAt (symbols : List SymbolRow) (default : Usize) (applications : List Usize)
    (rows : List Witness) (state : Nat) : Prop :=
  ∃ row, rows[state]? = some row ∧ (row.grade ≠ .Empty →
    Produces symbols default applications rows state row.origin ∧ OriginRank rows row.reach_rank row.origin ∧
      EvidenceAt symbols default applications rows state row)

theorem check_state_spec (symbols : Slice SymbolRow) (default : Usize) (applications : Slice Usize)
    (rows : Slice Witness) (state : Usize) (hshape : applications.val.length = rows.val.length * rows.val.length)
    (hs : state.val < rows.val.length) :
    tree_cardinality.check_state symbols default applications rows state ⦃ answer =>
      answer = true → RowAt symbols.val default applications.val rows.val state.val ⦄ := by
  unfold tree_cardinality.check_state
  step with Slice.index_usize_spec rows state hs as ⟨row, hrow⟩
  have hAt := row_eq_at hs hrow
  step with productive_spec row.grade as ⟨productive, hProductive⟩
  split
  · step with produces_spec symbols default applications rows state row.origin hshape as ⟨p, hProd⟩
    split
    · rename_i hP
      have hp := hProd.mp hP
      have hsafe := produces_bounds hp
      step with ranks_descend_spec rows row.origin row.reach_rank hsafe as ⟨ranked, hRanked⟩
      split
      · rename_i hR
        have finish (h : EvidenceAt symbols.val default applications.val rows.val state.val row) :
            RowAt symbols.val default applications.val rows.val state.val :=
          ⟨row, hAt, fun _ => ⟨hp, hRanked.mp hR, h⟩⟩
        cases he : row.grade with
        | Empty => exact (WP.spec_ok _).mpr (by simp)
        | One =>
          refine WP.spec_mono (singleton_children_spec rows row.origin hsafe) ?_
          intro out hout htrue
          apply finish
          simpa only [EvidenceAt, he] using hout.mp htrue
        | FiniteMany =>
          cases hw : row.evidence with
          | None => exact (WP.spec_ok _).mpr (by simp)
          | Distinct second =>
            step with same_spec row.origin second as ⟨equal, hequal⟩
            split
            · exact (WP.spec_ok _).mpr (by simp)
            · rename_i hne
              refine WP.spec_mono (produces_spec symbols default applications rows state second hshape) ?_
              intro out hout htrue
              apply finish
              rw [EvidenceAt, he]
              exact .inl ⟨second, hne ∘ hequal.mpr, hout.mp htrue⟩
          | Branch left right =>
            refine WP.spec_mono (branch_spec rows applications state left right false hshape) ?_
            intro out hout htrue
            apply finish
            rw [EvidenceAt, he]
            exact .inr ⟨left.val, right.val, hout.mp htrue⟩
        | Infinite =>
          change (if state = default then ok true else _) ⦃ out =>
            out = true → RowAt symbols.val default applications.val rows.val state.val ⦄
          split
          · rename_i hequal
            exact (WP.spec_ok _).mpr (by
              intro _
              apply finish
              rw [EvidenceAt, he]
              exact .inl (congrArg UScalar.val hequal))
          · cases row.evidence with
            | None => exact (WP.spec_ok _).mpr (by simp)
            | Distinct second => exact (WP.spec_ok _).mpr (by simp)
            | Branch left right =>
              refine WP.spec_mono (branch_spec rows applications state left right true hshape) ?_
              intro out hout htrue
              apply finish
              rw [EvidenceAt, he]
              exact .inr ⟨left.val, right.val, hout.mp htrue⟩
      · exact (WP.spec_ok _).mpr (by simp)
    · exact (WP.spec_ok _).mpr (by simp)
  · rename_i hn
    exact (WP.spec_ok _).mpr (fun _ => ⟨row, hAt, fun he => (hn (hProductive.mpr he)).elim⟩)

private theorem check_states_loop_spec (symbols : Slice SymbolRow) (default : Usize)
    (applications : Slice Usize) (rows : Slice Witness) (state : Usize)
    (hshape : applications.val.length = rows.val.length * rows.val.length) (hs : state.val ≤ rows.val.length)
    (hp : ∀ i < state.val, RowAt symbols.val default applications.val rows.val i) :
    tree_cardinality.check_states_loop symbols default applications rows state ⦃ answer =>
      answer = true → ∀ i < rows.val.length, RowAt symbols.val default applications.val rows.val i ⦄ := by
  unfold tree_cardinality.check_states_loop
  apply loop.spec_decr_nat (fun i : Usize => rows.val.length - i.val)
    (fun i => i.val ≤ rows.val.length ∧ ∀ j < i.val, RowAt symbols.val default applications.val rows.val j)
  · intro state ⟨hs, hs'⟩
    unfold tree_cardinality.check_states_loop.body
    dsimp only
    split
    · have hi : state.val < rows.val.length := by scalar_tac
      step with check_state_spec symbols default applications rows state hshape hi as ⟨out, hOut⟩
      split
      · rename_i ht
        step with Usize.add_spec (x := state) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
        have hval : next.val = state.val + 1 := hnext
        refine ⟨by omega, ?_, by omega⟩
        intro i hBound
        by_cases he : i = state.val
        · exact he.symm ▸ hOut ht
        · exact hs' i (by omega)
      · exact (WP.spec_ok _).mpr (by simp)
    · have he : state.val = rows.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (fun _ => he ▸ hs')
  · exact ⟨hs, hp⟩

theorem check_states_spec (symbols : Slice SymbolRow) (default : Usize)
    (applications : Slice Usize) (rows : Slice Witness)
    (hshape : applications.val.length = rows.val.length * rows.val.length) :
    tree_cardinality.check_states symbols default applications rows ⦃ answer =>
      answer = true → ∀ i < rows.val.length, RowAt symbols.val default applications.val rows.val i ⦄ := by
  unfold tree_cardinality.check_states
  exact check_states_loop_spec symbols default applications rows 0#usize hshape (by simp) (by simp)

def SymbolAt (symbols : List SymbolRow) (rows : List Witness) (index : Nat) : Prop :=
  ∀ sym, symbols[index]? = some sym → gradeAt rows sym.destination.val ≠ .Empty ∧
    (gradeAt rows sym.destination.val = .One →
      ∃ position : Usize, position.val = index ∧ originAt rows sym.destination.val = .Tracked position)

private theorem check_symbols_loop_spec (symbols : Slice SymbolRow) (rows : Slice Witness) (index : Usize)
    (hbound : ∀ symbol ∈ symbols.val, symbol.destination.val < rows.val.length)
    (hi : index.val ≤ symbols.val.length) (hp : ∀ i < index.val, SymbolAt symbols.val rows.val i) :
    tree_cardinality.check_symbols_loop symbols rows index ⦃ answer =>
      answer = true → ∀ i < symbols.val.length, SymbolAt symbols.val rows.val i ⦄ := by
  unfold tree_cardinality.check_symbols_loop
  apply loop.spec_decr_nat (fun i : Usize => symbols.val.length - i.val)
    (fun i => i.val ≤ symbols.val.length ∧ ∀ j < i.val, SymbolAt symbols.val rows.val j)
  · intro index ⟨hi, hp⟩
    unfold tree_cardinality.check_symbols_loop.body
    dsimp only
    split
    · have hidx : index.val < symbols.val.length := by scalar_tac
      step with Slice.index_usize_spec symbols index hidx as ⟨symbol, hsymbol⟩
      have hs : symbol ∈ symbols.val := by rw [hsymbol]; exact List.getElem_mem hidx
      have ht := hbound symbol hs
      step with Slice.index_usize_spec rows symbol.destination ht as ⟨row, hrow⟩
      have hRow := row_eq_at ht hrow
      step with productive_spec row.grade as ⟨productive, hProd⟩
      split
      · rename_i hP
        have finish (hone : row.grade = .One → row.origin = .Tracked index) (next : Usize)
            (hn : next.val = index.val + 1) :
            next.val ≤ symbols.val.length ∧ (∀ j < next.val, SymbolAt symbols.val rows.val j) ∧
              symbols.val.length - next.val < symbols.val.length - index.val := by
          refine ⟨by omega, ?_, by omega⟩
          intro j hj
          by_cases he : j = index.val
          · subst j
            intro sym he
            rw [List.getElem?_eq_getElem hidx, ← hsymbol] at he
            obtain rfl := Option.some.inj he
            simp only [gradeAt, originAt, hRow, Option.map_some, Option.getD_some]
            exact ⟨hProd.mp hP, fun hs => ⟨index, rfl, hone hs⟩⟩
          · exact hp j (by omega)
        step with one_spec row.grade as ⟨single, hsingle⟩
        split
        · step with same_spec row.origin (.Tracked index) as ⟨same, hSame⟩
          split
          · rename_i hS
            step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
            exact finish (fun _ => hSame.mp hS) next hnext
          · exact (WP.spec_ok _).mpr (by simp)
        · rename_i hN
          step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
          exact finish (fun h => (hN (hsingle.mpr h)).elim) next hnext
      · exact (WP.spec_ok _).mpr (by simp)
    · have he : index.val = symbols.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (fun _ => he ▸ hp)
  · exact ⟨hi, hp⟩

theorem check_symbols_spec (symbols : Slice SymbolRow) (default : Usize) (rows : Slice Witness)
    (hbound : ∀ symbol ∈ symbols.val, symbol.destination.val < rows.val.length)
    (hd : default.val < rows.val.length) :
    tree_cardinality.check_symbols symbols default rows ⦃ answer =>
      answer = true → gradeAt rows.val default.val = .Infinite ∧
        ∀ i < symbols.val.length, SymbolAt symbols.val rows.val i ⦄ := by
  unfold tree_cardinality.check_symbols
  step with Slice.index_usize_spec rows default hd as ⟨row, hrow⟩
  have hAt := row_eq_at hd hrow
  step with infinite_spec row.grade as ⟨inf, hInf⟩
  split
  · rename_i ht
    refine WP.spec_mono (check_symbols_loop_spec symbols rows 0#usize hbound (by simp) (by simp)) ?_
    intro out hOut htrue
    refine ⟨?_, hOut htrue⟩
    simpa only [gradeAt, hAt, Option.map_some, Option.getD_some] using hInf.mp ht
  · exact (WP.spec_ok _).mpr (by simp)

def PairAt (rows : List Witness) (left right target : Nat) : Prop :=
  gradeAt rows left ≠ .Empty → gradeAt rows right ≠ .Empty →
    gradeAt rows target ≠ .Empty ∧
    (gradeAt rows target ≠ .Infinite →
      gradeAt rows left ≠ .Infinite ∧ gradeAt rows right ≠ .Infinite ∧
        finiteAt rows left < finiteAt rows target ∧ finiteAt rows right < finiteAt rows target) ∧
    (gradeAt rows target = .One → ∃ l r : Usize, l.val = left ∧ r.val = right ∧
      originAt rows target = .Application l r)

theorem check_pair_spec (rows : Slice Witness) (left right target : Usize)
    (hl : left.val < rows.val.length) (hr : right.val < rows.val.length) (ht : target.val < rows.val.length) :
    tree_cardinality.check_pair rows left right target ⦃ answer =>
      answer = true → PairAt rows.val left.val right.val target.val ⦄ := by
  unfold tree_cardinality.check_pair
  step with Slice.index_usize_spec rows left hl as ⟨l, hL⟩
  step with Slice.index_usize_spec rows right hr as ⟨r, hR⟩
  have hL' := row_eq_at hl hL
  have hR' := row_eq_at hr hR
  step with productive_spec l.grade as ⟨liveL, hpL⟩
  split
  · step with productive_spec r.grade as ⟨liveR, hpR⟩
    split
    · step with Slice.index_usize_spec rows target ht as ⟨out, hOut⟩
      have hOut' := row_eq_at ht hOut
      step with infinite_spec out.grade as ⟨inf, hInf⟩
      split
      · rename_i hI
        exact (WP.spec_ok _).mpr (by
          simp [PairAt, gradeAt, hOut', hInf.mp hI])
      · step with productive_spec out.grade as ⟨live, hLive⟩
        split
        · rename_i hO
          step with infinite_spec l.grade as ⟨iL, hiL⟩
          split
          · exact (WP.spec_ok _).mpr (by simp)
          · rename_i nL
            step with infinite_spec r.grade as ⟨iR, hiR⟩
            split
            · exact (WP.spec_ok _).mpr (by simp)
            · rename_i nR
              split
              · have hLowerL : l.finite_rank.val < out.finite_rank.val := by scalar_tac
                split
                · have hLowerR : r.finite_rank.val < out.finite_rank.val := by scalar_tac
                  have finish (hone : out.grade = .One → out.origin = .Application left right) :
                      PairAt rows.val left.val right.val target.val := by
                    simp only [PairAt, gradeAt, originAt, finiteAt, hL', hR', hOut', Option.map_some, Option.getD_some]
                    intro _ _
                    exact ⟨hLive.mp hO, fun _ => ⟨nL ∘ hiL.mpr, nR ∘ hiR.mpr, hLowerL, hLowerR⟩,
                      fun he => ⟨left, right, rfl, rfl, hone he⟩⟩
                  step with one_spec out.grade as ⟨single, hSingle⟩
                  split
                  · refine WP.spec_mono (same_spec out.origin (.Application left right)) ?_
                    intro b hb h
                    exact finish (fun _ => hb.mp h)
                  · rename_i hn
                    exact (WP.spec_ok _).mpr (fun _ => finish (fun hs => (hn (hSingle.mpr hs)).elim))
                · exact (WP.spec_ok _).mpr (by simp)
              · exact (WP.spec_ok _).mpr (by simp)
        · exact (WP.spec_ok _).mpr (by simp)
    · rename_i hN
      exact (WP.spec_ok _).mpr (by
        intro _ _ hm
        exact (hN (hpR.mpr (by simpa only [gradeAt, hR', Option.map_some, Option.getD_some] using hm))).elim)
  · rename_i hN
    exact (WP.spec_ok _).mpr (by
      intro _ hm
      exact (hN (hpL.mpr (by simpa only [gradeAt, hL', Option.map_some, Option.getD_some] using hm))).elim)


def PairRows (rows : List Witness) (applications : List Usize) (checked : Nat) : Prop :=
  ∀ i < checked, ∃ out, applications[i]? = some out ∧
    PairAt rows (i / rows.length) (i % rows.length) out.val

private theorem check_pairs_loop_spec (rows : Slice Witness) (applications : Slice Usize) (index : Usize)
    (hshape : applications.val.length = rows.val.length * rows.val.length)
    (happs : ∀ target ∈ applications.val, target.val < rows.val.length)
    (hi : index.val ≤ applications.val.length) (hp : PairRows rows.val applications.val index.val) :
    tree_cardinality.check_pairs_loop rows applications rows.len index ⦃ answer =>
      answer = true → PairRows rows.val applications.val applications.val.length ⦄ := by
  unfold tree_cardinality.check_pairs_loop
  apply loop.spec_decr_nat (fun i : Usize => applications.val.length - i.val)
    (fun i => i.val ≤ applications.val.length ∧ PairRows rows.val applications.val i.val)
  · intro index ⟨hi, hp⟩
    unfold tree_cardinality.check_pairs_loop.body
    dsimp only
    split
    · have hidx : index.val < applications.val.length := by scalar_tac
      have hp0 : 0 < rows.val.length := by
        by_contra h
        have h0 : rows.val.length = 0 := by omega
        rw [hshape, h0] at hidx
        exact Nat.not_lt_zero _ hidx
      have hpos : rows.len.val ≠ 0 := Nat.ne_of_gt hp0
      step with Usize.div_spec index (y := rows.len) hpos as ⟨left, hleft⟩
      step with Usize.rem_spec index (y := rows.len) hpos as ⟨right, hright⟩
      have hl : left.val < rows.val.length := by
        rw [hleft]
        exact (Nat.div_lt_iff_lt_mul hp0).mpr (hshape ▸ hidx)
      have hr : right.val < rows.val.length := by rw [hright]; exact Nat.mod_lt _ hp0
      step with Slice.index_usize_spec applications index hidx as ⟨target, htarget⟩
      have hm : target ∈ applications.val := by rw [htarget]; exact List.getElem_mem hidx
      step with check_pair_spec rows left right target hl hr (happs target hm) as ⟨accept, hAccept⟩
      split
      · rename_i ht
        have hPair := hAccept ht
        rw [hleft, hright] at hPair
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
        have hn : next.val = index.val + 1 := hnext
        refine ⟨by omega, ?_, by omega⟩
        intro i h
        by_cases he : i = index.val
        · subst i
          exact ⟨target, (List.getElem?_eq_getElem hidx).trans (congrArg some htarget.symm), hPair⟩
        · exact hp i (by omega)
      · exact (WP.spec_ok _).mpr (by simp)
    · have he : index.val = applications.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (fun _ => he ▸ hp)
  · exact ⟨hi, hp⟩

theorem check_pairs_spec (rows : Slice Witness) (applications : Slice Usize)
    (hshape : applications.val.length = rows.val.length * rows.val.length)
    (happs : ∀ target ∈ applications.val, target.val < rows.val.length) :
    tree_cardinality.check_pairs rows applications ⦃ answer =>
      answer = true → PairRows rows.val applications.val applications.val.length ⦄ := by
  unfold tree_cardinality.check_pairs
  exact check_pairs_loop_spec rows applications 0#usize hshape happs (by simp) (by simp [PairRows])

structure TableChecks (machine : Machine) (rows : List Witness) (limits : tree_cardinality.Limits) : Prop where
  width : rows.length = machine.accepting.val.length
  stateCap : rows.length ≤ limits.states.val
  symbolCap : machine.symbols.val.length ≤ limits.symbols.val
  pairCap : machine.application.val.length ≤ limits.pairs.val
  default : gradeAt rows machine.default.val = .Infinite
  symbols : ∀ i < machine.symbols.val.length, SymbolAt machine.symbols.val rows i
  pairs : PairRows rows machine.application.val machine.application.val.length
  states : ∀ i < rows.length, RowAt machine.symbols.val machine.default machine.application.val rows i

def CheckedAt (machine : Machine) (rows : Slice Witness) (limits : tree_cardinality.Limits) :
    core.result.Result tree_cardinality.Checked tree_cardinality.Failure → Prop
  | .Ok checked => checked.rows = rows ∧ TableChecks machine rows.val limits
  | .Err _ => True

private theorem length_le (x y : Usize) (h : ¬ x > y) : x.val ≤ y.val := by scalar_tac

theorem check_spec (machine : Machine) (hv : Valid machine)
    (rows : Slice Witness) (limits : tree_cardinality.Limits) :
    tree_cardinality.check machine rows limits ⦃ answer => CheckedAt machine rows limits answer ⦄ := by
  unfold tree_cardinality.check tree_automata.parts
  simp only [bind_ok]
  change (if machine.accepting.len > limits.states then ok (.Err .Capacity) else _) ⦃ answer =>
    CheckedAt machine rows limits answer ⦄
  split
  · exact (WP.spec_ok _).mpr trivial
  · rename_i hstate
    have hState := length_le machine.accepting.len limits.states hstate
    split
    · exact (WP.spec_ok _).mpr trivial
    · rename_i hsymbol
      have hSymbol := length_le machine.symbols.len limits.symbols hsymbol
      split
      · exact (WP.spec_ok _).mpr trivial
      · rename_i hpair
        have hPair := length_le machine.application.len limits.pairs hpair
        split
        · exact (WP.spec_ok _).mpr trivial
        · rename_i hWidth
          have hWidth' : rows.val.length = machine.accepting.val.length :=
            congrArg UScalar.val (not_ne_iff.mp (fun h => hWidth (bne_iff_ne.mpr h)))
          have hs : ∀ symbol ∈ machine.symbols.val, symbol.destination.val < rows.val.length := by
            intro symbol hm
            rw [hWidth']
            exact hv.symbols.bounds symbol hm
          have hd : machine.default.val < rows.val.length := hWidth'.symm ▸ hv.default
          have hshape : machine.application.val.length = rows.val.length * rows.val.length := by
            rw [hWidth']
            exact hv.shape
          have hbound : ∀ state ∈ machine.application.val, state.val < rows.val.length := by
            intro state hm
            rw [hWidth']
            exact hv.applications state hm
          step with check_symbols_spec machine.symbols machine.default rows hs hd as ⟨symbols, hSymbols⟩
          split
          · rename_i hs
            step with check_pairs_spec rows machine.application hshape hbound as ⟨pairs, hPairs⟩
            split
            · rename_i hp
              step with check_states_spec machine.symbols machine.default machine.application rows hshape as ⟨states, hStates⟩
              split
              · rename_i ht
                exact (WP.spec_ok _).mpr ⟨rfl, hWidth', hWidth'.symm ▸ hState, hSymbol, hPair,
                  (hSymbols hs).1, (hSymbols hs).2, hPairs hp, hStates ht⟩
              · exact (WP.spec_ok _).mpr trivial
            · exact (WP.spec_ok _).mpr trivial
          · exact (WP.spec_ok _).mpr trivial


open RwLog.Optimized.TreeAutomata.Cardinality (Production productionTarget)
open RwLog.Optimized.TreeAutomata.CardinalityCertificate (Certificate Live Bounded Usable Ranked)

def asState (machine : Machine) (index : Nat) : Option (State machine) :=
  if hi : index < machine.accepting.val.length then some ⟨index, hi⟩ else none

def decodeProduction (nm : Option Nat → Sym) (machine : Machine) : NativeProduction → Option (Production (State machine))
  | .Tracked index => (machine.symbols.val[index.val]?).map
      (fun row => .symbol (some (TreeAutomataNative.nameOf nm row)))
  | .Other => some (.symbol none)
  | .Application left right => do
    let l ← asState machine left.val
    let r ← asState machine right.val
    some (.application l r)

def stateGrades (machine : Machine) (rows : List Witness) (state : State machine) :
    RwLog.Optimized.TreeAutomata.CardinalityCertificate.Grade :=
  decodeGrade (gradeAt rows state.val)

def originProduction (nm : Option Nat → Sym) (machine : Machine) (rows : List Witness)
    (state : State machine) : Production (State machine) :=
  (decodeProduction nm machine (originAt rows state.val)).getD (.symbol none)

private theorem grade_ne_empty (grade : NativeGrade) :
    Live (decodeGrade grade) ↔ grade ≠ .Empty := by
  cases grade <;> simp [Live, decodeGrade]

private theorem grade_one (grade : NativeGrade) :
    decodeGrade grade = .one ↔ grade = .One := by
  cases grade <;> simp [decodeGrade]

private theorem grade_many (grade : NativeGrade) :
    decodeGrade grade = .finiteMany ↔ grade = .FiniteMany := by
  cases grade <;> simp [decodeGrade]

private theorem grade_infinite (grade : NativeGrade) :
    decodeGrade grade = .infinite ↔ grade = .Infinite := by
  cases grade <;> simp [decodeGrade]

private theorem grade_bounded (grade : NativeGrade) :
    Bounded (decodeGrade grade) ↔ grade ≠ .Empty ∧ grade ≠ .Infinite := by
  cases grade <;> simp [Bounded, decodeGrade]

private theorem as_state_eq (machine : Machine) (s : State machine) :
    asState machine s.val = some s := by
  simp [asState, s.isLt]

private theorem decode_app (nm : Option Nat → Sym) (machine : Machine)
    (left right : Usize) (l r : State machine) (hl : left.val = l.val) (hr : right.val = r.val) :
    decodeProduction nm machine (.Application left right) = some (.application l r) := by
  simp [decodeProduction, hl, hr, as_state_eq]

private theorem find_symbol_row {rows : List SymbolRow} {row : SymbolRow}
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

private theorem tracked_destination (hnm : Function.Injective nm) (machine : Machine) (hv : Valid machine)
    (row : SymbolRow) (hm : row ∈ machine.symbols.val) :
    ((model nm machine hv).symbol (TreeAutomataNative.nameOf nm row)).val = row.destination.val := by
  change ((model nm machine hv).symbol (nm (some row.symbol.val))).val = row.destination.val
  rw [← TreeAutomataNative.symbol_model hnm machine hv row.symbol]
  simp [TreeAutomataNative.lookupSymbol, find_symbol_row hv.symbols.distinct hm]

private theorem app_values (machine : Machine) (hv : Valid machine) (rows : List Witness)
    (hWidth : rows.length = machine.accepting.val.length)
    {target left right : Nat} (hp : ProducesApp machine.application.val rows target left right) :
    ∃ (l r : State machine), l.val = left ∧ r.val = right ∧
      gradeAt rows l.val ≠ .Empty ∧ gradeAt rows r.val ≠ .Empty ∧
      (TreeAutomataNative.applicationAt machine hv l r).val = target := by
  obtain ⟨hl, hr, hL, hR, hApp⟩ := hp
  let l : State machine := ⟨left, hWidth ▸ hl⟩
  let r : State machine := ⟨right, hWidth ▸ hr⟩
  have hi : left * rows.length + right < machine.application.val.length := by
    rw [hWidth]
    exact TreeAutomataNative.application_index_lt machine hv l r
  rw [hWidth, List.getElem?_eq_getElem (TreeAutomataNative.application_index_lt machine hv l r)] at hApp
  exact ⟨l, r, rfl, rfl, hL, hR, Option.some.inj hApp⟩

private theorem produces_decode (hnm : Function.Injective nm) (machine : Machine) (hv : Valid machine)
    (rows : List Witness) (hWidth : rows.length = machine.accepting.val.length) {target : Nat}
    {raw : NativeProduction}
    (hp : Produces machine.symbols.val machine.default machine.application.val rows target raw) :
    ∃ prod, decodeProduction nm machine raw = some prod ∧
      Usable (model nm machine hv) (stateGrades machine rows) prod ∧
        (productionTarget (model nm machine hv) prod).val = target := by
  cases raw with
  | Tracked index =>
    cases he : machine.symbols.val[index.val]? with
    | none => simp [Produces, he] at hp
    | some row =>
      have hm := List.mem_of_getElem? he
      refine ⟨.symbol (some (TreeAutomataNative.nameOf nm row)), by simp [decodeProduction, he], ?_, ?_⟩
      · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨row, hm, rfl⟩)
      · change ((model nm machine hv).symbol (TreeAutomataNative.nameOf nm row)).val = target
        simpa only [Produces, he, Option.map_some, Option.some.injEq,
          tracked_destination hnm machine hv row hm] using hp
  | Other =>
    exact ⟨.symbol none, rfl, trivial, hp.symm⟩
  | Application left right =>
    obtain ⟨l, r, hl, hr, hL, hR, happ⟩ := app_values machine hv rows hWidth hp
    exact ⟨.application l r, decode_app nm machine left right l r hl.symm hr.symm,
      ⟨(grade_ne_empty _).mpr hL, (grade_ne_empty _).mpr hR⟩, happ⟩

private theorem decoded_inj (hnm : Function.Injective nm) (machine : Machine) (hv : Valid machine)
    {left right : NativeProduction} {out : Production (State machine)}
    (hl : decodeProduction nm machine left = some out) (hr : decodeProduction nm machine right = some out) :
    left = right := by
  cases left with
  | Tracked i =>
    cases hI : machine.symbols.val[i.val]? with
    | none => simp [decodeProduction, hI] at hl
    | some l =>
      simp only [decodeProduction, hI, Option.map_some, Option.some.injEq] at hl
      subst out
      cases right with
      | Other => simp [decodeProduction] at hr
      | Tracked j =>
        cases hJ : machine.symbols.val[j.val]? with
        | none => simp [decodeProduction, hJ] at hr
        | some r =>
          simp only [decodeProduction, hJ, Option.map_some, Option.some.injEq, Production.symbol.injEq] at hr
          have he : r.symbol = l.symbol := UScalar.eq_of_val_eq (Option.some.inj (hnm hr))
          have hi := (List.getElem?_eq_some_iff.mp hI).1
          have hEq :
              (machine.symbols.val.map tree_automata.SymbolRow.symbol)[i.val]? =
                (machine.symbols.val.map tree_automata.SymbolRow.symbol)[j.val]? := by
            simp [List.getElem?_map, hI, hJ, he]
          have hv' : i.val = j.val :=
            hv.symbols.distinct.eq_of_getElem?_eq (by simpa using hi) hEq
          exact congrArg tree_cardinality.Production.Tracked (UScalar.eq_of_val_eq hv')
      | Application a b =>
        cases ha : asState machine a.val <;> cases hb : asState machine b.val <;>
          simp [decodeProduction, ha, hb] at hr
  | Other =>
    simp only [decodeProduction, Option.some.injEq] at hl
    subst out
    cases right with
    | Other => rfl
    | Tracked j => cases hj : machine.symbols.val[j.val]? <;> simp [decodeProduction, hj] at hr
    | Application a b =>
      cases ha : asState machine a.val <;> cases hb : asState machine b.val <;>
        simp [decodeProduction, ha, hb] at hr
  | Application a b =>
    cases ha : asState machine a.val with
    | none => simp [decodeProduction, ha] at hl
    | some l =>
      cases hb : asState machine b.val with
      | none => simp [decodeProduction, ha, hb] at hl
      | some r =>
        rw [decodeProduction, ha, hb] at hl
        change some (Production.application l r) = some out at hl
        obtain rfl := Option.some.inj hl
        cases right with
        | Other => simp [decodeProduction] at hr
        | Tracked j => cases hj : machine.symbols.val[j.val]? <;> simp [decodeProduction, hj] at hr
        | Application c d =>
          cases hc : asState machine c.val with
          | none => simp [decodeProduction, hc] at hr
          | some l' =>
            cases hd : asState machine d.val with
            | none => simp [decodeProduction, hc, hd] at hr
            | some r' =>
              rw [decodeProduction, hc, hd] at hr
              change some (Production.application l' r') = some (Production.application l r) at hr
              have hm := Production.application.inj (Option.some.inj hr)
              have hv' (x : Nat) (q : State machine) (h : asState machine x = some q) : x = q.val := by
                unfold asState at h
                split at h
                · exact congrArg Fin.val (Option.some.inj h)
                · cases h
              exact congrArg₂ tree_cardinality.Production.Application
                (UScalar.eq_of_val_eq ((hv' _ _ ha).trans ((congrArg Fin.val hm.1).symm.trans (hv' _ _ hc).symm)))
                (UScalar.eq_of_val_eq ((hv' _ _ hb).trans ((congrArg Fin.val hm.2).symm.trans (hv' _ _ hd).symm)))

private theorem pair_rows_at (machine : Machine) (hv : Valid machine) (rows : List Witness)
    (width : rows.length = machine.accepting.val.length)
    (hPairs : PairRows rows machine.application.val machine.application.val.length)
    (left right : State machine) :
    PairAt rows left.val right.val (TreeAutomataNative.applicationAt machine hv left right).val := by
  let states := rows.length
  let index := left.val * states + right.val
  have hi : index < machine.application.val.length := by
    change left.val * rows.length + right.val < _
    rw [width]
    exact TreeAutomataNative.application_index_lt machine hv left right
  have hr : right.val < states := by dsimp only [states]; rw [width]; exact right.isLt
  have hp : 0 < states := Nat.zero_lt_of_lt hr
  have hdiv : index / states = left.val := by
    change (left.val * states + right.val) / states = left.val
    rw [Nat.mul_comm left.val states, Nat.mul_add_div hp, Nat.div_eq_of_lt hr, Nat.add_zero]
  have hmod : index % states = right.val := Nat.mul_add_mod_of_lt hr
  obtain ⟨target, ht, hPair⟩ := hPairs index hi
  rw [hdiv, hmod] at hPair
  have hi' : index = left.val * machine.accepting.val.length + right.val := by
    simp [index, states, width]
  rw [hi', List.getElem?_eq_getElem (TreeAutomataNative.application_index_lt machine hv left right)] at ht
  have he : (TreeAutomataNative.applicationAt machine hv left right).val = target.val :=
    congrArg UScalar.val (Option.some.inj ht)
  exact he.symm ▸ hPair


private theorem tracked_row (hnm : Function.Injective nm) (machine : Machine) (hv : Valid machine)
    (head : Sym) (h : head ∈ (model nm machine hv).tracked) :
    ∃ (index : Nat) (row : SymbolRow), machine.symbols.val[index]? = some row ∧ index < machine.symbols.val.length ∧
      head = TreeAutomataNative.nameOf nm row ∧ ((model nm machine hv).symbol head).val = row.destination.val := by
  obtain ⟨row, hrow, hhead⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  obtain ⟨i, hi, hslot⟩ := List.getElem_of_mem hrow
  exact ⟨i, row, (List.getElem?_eq_getElem hi).trans (congrArg some hslot), hi, hhead.symm,
    hhead ▸ tracked_destination hnm machine hv row hrow⟩

private theorem as_state_value (machine : Machine) (index : Nat) (q : State machine)
    (h : asState machine index = some q) : index = q.val := by
  unfold asState at h
  split at h
  · exact congrArg Fin.val (Option.some.inj h)
  · cases h

private theorem app_decode_shape (nm : Option Nat → Sym) (machine : Machine)
    (left right : Usize) {out : Production (State machine)}
    (hd : decodeProduction nm machine (.Application left right) = some out) :
    ∃ (l r : State machine), left.val = l.val ∧ right.val = r.val ∧ out = .application l r := by
  cases hL : asState machine left.val with
  | none =>
    rw [decodeProduction, hL] at hd
    change none = some _ at hd
    cases hd
  | some l =>
    cases hR : asState machine right.val with
    | none =>
      rw [decodeProduction, hL, hR] at hd
      change none = some _ at hd
      cases hd
    | some r =>
      rw [decodeProduction, hL, hR] at hd
      change some (Production.application l r) = some out at hd
      exact ⟨l, r, as_state_value machine left.val l hL, as_state_value machine right.val r hR,
        (Option.some.inj hd).symm⟩

private theorem rank_decode (nm : Option Nat → Sym) (machine : Machine) (rows : List Witness)
    {bound : Usize} {raw : NativeProduction} {out : Production (State machine)}
    (hd : decodeProduction nm machine raw = some out) (hr : OriginRank rows bound raw)
    (state : State machine) (he : bound.val = rankAt rows state.val) :
    Ranked (fun q : State machine => rankAt rows q.val) state out := by
  cases raw with
  | Other =>
    obtain rfl := Option.some.inj hd
    trivial
  | Tracked index =>
    cases h : machine.symbols.val[index.val]? with
    | none => simp [decodeProduction, h] at hd
    | some row =>
      rw [decodeProduction, h, Option.map_some] at hd
      obtain rfl := Option.some.inj hd
      trivial
  | Application left right =>
    obtain ⟨l, r, hL, hR, rfl⟩ := app_decode_shape nm machine left right hd
    change rankAt rows l.val < rankAt rows state.val ∧ rankAt rows r.val < rankAt rows state.val
    rw [← hL, ← hR, ← he]
    exact hr

private theorem single_decode (nm : Option Nat → Sym) (machine : Machine) (rows : List Witness)
    {raw : NativeProduction} {left right : State machine}
    (hd : decodeProduction nm machine raw = some (.application left right))
    (hs : SingletonChildren rows raw) :
    stateGrades machine rows left = .one ∧ stateGrades machine rows right = .one := by
  cases raw with
  | Other => simp [decodeProduction] at hd
  | Tracked index => cases h : machine.symbols.val[index.val]? <;> simp [decodeProduction, h] at hd
  | Application l r =>
    obtain ⟨ll, rr, hL, hR, he⟩ := app_decode_shape nm machine l r hd
    obtain ⟨heL, heR⟩ := Production.application.inj he
    have hl := hL.trans (congrArg Fin.val heL.symm)
    have hr := hR.trans (congrArg Fin.val heR.symm)
    change decodeGrade (gradeAt rows left.val) = .one ∧ decodeGrade (gradeAt rows right.val) = .one
    rw [← hl, ← hr]
    exact ⟨(grade_one _).mpr hs.1, (grade_one _).mpr hs.2⟩

private theorem row_evidence (machine : Machine) (rows : List Witness) (limits : tree_cardinality.Limits)
    (h : TableChecks machine rows limits) (state : State machine) (live : gradeAt rows state.val ≠ .Empty) :
    ∃ row, gradeAt rows state.val = row.grade ∧ originAt rows state.val = row.origin ∧
      rankAt rows state.val = row.reach_rank.val ∧ Produces machine.symbols.val machine.default
        machine.application.val rows state.val row.origin ∧ OriginRank rows row.reach_rank row.origin ∧
        EvidenceAt machine.symbols.val machine.default machine.application.val rows state.val row := by
  obtain ⟨row, hrow, hrs⟩ := h.states state.val (h.width.symm ▸ state.isLt)
  have hg : gradeAt rows state.val = row.grade := by simp [gradeAt, hrow]
  have hp := hrs (hg ▸ live)
  exact ⟨row, hg, by simp [originAt, hrow], by simp [rankAt, hrow], hp⟩

theorem certificate_of (hnm : Function.Injective nm) (machine : Machine) (hv : Valid machine)
    (rows : List Witness) (limits : tree_cardinality.Limits) (h : TableChecks machine rows limits) :
    Certificate (model nm machine hv) (stateGrades machine rows)
      (originProduction nm machine rows) (fun q => rankAt rows q.val) (fun q => finiteAt rows q.val) := by
  constructor
  · exact (grade_infinite _).mpr h.default
  · intro prod hp
    cases prod with
    | symbol head =>
      cases head with
      | none =>
        apply (grade_ne_empty _).mpr
        change gradeAt rows machine.default.val ≠ .Empty
        rw [h.default]
        simp
      | some head =>
        obtain ⟨index, row, hrow, hi, _, hstate⟩ := tracked_row hnm machine hv head hp
        have hLive := (h.symbols index hi row hrow).1
        change Live (decodeGrade (gradeAt rows ((model nm machine hv).symbol head).val))
        rw [hstate, grade_ne_empty]
        exact hLive
    | application left right =>
      exact (grade_ne_empty _).mpr ((pair_rows_at machine hv rows h.width h.pairs left right
        ((grade_ne_empty _).mp hp.1) ((grade_ne_empty _).mp hp.2)).1)
  · intro state live
    obtain ⟨row, hg, ho, hr, hProd, hRank, _⟩ :=
      row_evidence machine rows limits h state ((grade_ne_empty _).mp live)
    obtain ⟨prod, hDecode, hUsable, ht⟩ := produces_decode hnm machine hv rows h.width hProd
    have hChoice : originProduction nm machine rows state = prod := by
      simp [originProduction, ho, hDecode]
    rw [hChoice]
    exact ⟨hUsable, Fin.ext ht, rank_decode nm machine rows hDecode hRank state hr.symm⟩
  · intro left right hl hr hb
    have he := pair_rows_at machine hv rows h.width h.pairs left right
      ((grade_ne_empty _).mp hl) ((grade_ne_empty _).mp hr)
    have hFinite := (grade_bounded _).mp hb
    obtain ⟨hL, hR, hdL, hdR⟩ := he.2.1 hFinite.2
    exact ⟨(grade_bounded _).mpr ⟨(grade_ne_empty _).mp hl, hL⟩,
      (grade_bounded _).mpr ⟨(grade_ne_empty _).mp hr, hR⟩, hdL, hdR⟩
  · intro state hs prod hp ht
    subst state
    cases prod with
    | symbol head =>
      cases head with
      | none =>
        have he := (grade_one _).mp hs
        change gradeAt rows machine.default.val = .One at he
        rw [h.default] at he
        cases he
      | some head =>
        obtain ⟨i, row, hrow, hi, hhead, hstate⟩ := tracked_row hnm machine hv head hp
        have hs' := (grade_one _).mp hs
        change gradeAt rows ((model nm machine hv).symbol head).val = .One at hs'
        rw [hstate] at hs'
        obtain ⟨position, hp, hOrigin⟩ := (h.symbols i hi row hrow).2 hs'
        change .symbol (some head) =
          (decodeProduction nm machine (originAt rows ((model nm machine hv).symbol head).val)).getD (.symbol none)
        rw [hstate, hOrigin]
        simp [decodeProduction, hp, hrow, hhead]
    | application left right =>
      have hPair := pair_rows_at machine hv rows h.width h.pairs left right
        ((grade_ne_empty _).mp hp.1) ((grade_ne_empty _).mp hp.2)
      obtain ⟨l, r, hl, hr, he⟩ := hPair.2.2 ((grade_one _).mp hs)
      unfold originProduction
      change .application left right =
        (decodeProduction nm machine (originAt rows (TreeAutomataNative.applicationAt machine hv left right).val)).getD
          (.symbol none)
      rw [he, decode_app nm machine l r left right hl hr]
      rfl
  · intro state hs left right ht
    have he : gradeAt rows state.val = .One := (grade_one _).mp hs
    obtain ⟨row, hg, ho, _, hp, _, hEvidence⟩ := row_evidence machine rows limits h state
      (by rw [he]; simp)
    obtain ⟨prod, hDecode, _, _⟩ := produces_decode hnm machine hv rows h.width hp
    unfold originProduction at ht
    rw [ho, hDecode] at ht
    have he' : row.grade = .One := hg.symm.trans he
    rw [EvidenceAt, he'] at hEvidence
    exact single_decode nm machine rows (hDecode.trans (congrArg some ht)) hEvidence
  · intro state hm
    have he : gradeAt rows state.val = .FiniteMany := (grade_many _).mp hm
    obtain ⟨row, hg, _, _, hp, _, hEvidence⟩ := row_evidence machine rows limits h state
      (by rw [he]; simp)
    rw [EvidenceAt, hg.symm.trans he] at hEvidence
    rcases hEvidence with ⟨second, hne, hSecond⟩ | ⟨left, right, hApp, hMany⟩
    · obtain ⟨first, hF, hFU, hFT⟩ := produces_decode hnm machine hv rows h.width hp
      obtain ⟨other, hOther, hOU, hOT⟩ := produces_decode hnm machine hv rows h.width hSecond
      exact .inl ⟨first, other, hFU, hOU, Fin.ext hFT, Fin.ext hOT,
        fun same => hne (decoded_inj hnm machine hv hF (same.symm ▸ hOther))⟩
    · obtain ⟨l, r, hl, hr, hL, hR, hTarget⟩ := app_values machine hv rows h.width hApp
      exact .inr ⟨l, r, (grade_ne_empty _).mpr hL, (grade_ne_empty _).mpr hR, Fin.ext hTarget,
        hMany.elim (fun h => .inl ((grade_many _).mpr (hl.symm ▸ h)))
          (fun h => .inr ((grade_many _).mpr (hr.symm ▸ h)))⟩
  · intro state hi
    have he : gradeAt rows state.val = .Infinite := (grade_infinite _).mp hi
    obtain ⟨row, hg, _, _, _, _, hEvidence⟩ := row_evidence machine rows limits h state
      (by rw [he]; simp)
    rw [EvidenceAt, hg.symm.trans he] at hEvidence
    rcases hEvidence with hs | ⟨left, right, hApp, hInf⟩
    · exact .inl (Fin.ext hs)
    · obtain ⟨l, r, hl, hr, hL, hR, htarget⟩ := app_values machine hv rows h.width hApp
      exact .inr ⟨l, r, (grade_ne_empty _).mpr hL, (grade_ne_empty _).mpr hR, Fin.ext htarget,
        hInf.elim (fun h => .inl ((grade_infinite _).mpr (hl.symm ▸ h)))
          (fun h => .inr ((grade_infinite _).mpr (hr.symm ▸ h)))⟩

def GradesAt (nm : Option Nat → Sym) (machine : Machine) (hv : Valid machine) (rows : List Witness) : Prop :=
  rows.length = machine.accepting.val.length ∧
    ∀ state : State machine, GradeAt (fiber (model nm machine hv) state) (stateGrades machine rows state)

theorem check_cardinalities_spec (hnm : Function.Injective nm) (machine : Machine) (hv : Valid machine)
    (rows : Slice Witness) (limits : tree_cardinality.Limits) :
    tree_cardinality.check machine rows limits ⦃ answer =>
      match answer with
      | .Ok checked => checked.rows = rows ∧ GradesAt nm machine hv checked.rows.val
      | .Err _ => True ⦄ := by
  refine WP.spec_mono (check_spec machine hv rows limits) ?_
  intro out h
  cases out with
  | Err error => trivial
  | Ok checked =>
    obtain ⟨hrows, hc⟩ := h
    exact ⟨hrows, hrows.symm ▸ ⟨hc.width, (certificate_of hnm machine hv rows.val limits hc).exact⟩⟩


open RwLog.Optimized.TreeAutomata.CardinalityCertificate (merge merge_exact)

theorem merge_spec (left right : NativeGrade) :
    tree_cardinality.merge left right ⦃ result =>
      decodeGrade result = merge (decodeGrade left) (decodeGrade right) ⦄ := by
  cases left <;> cases right <;> exact (WP.spec_ok _).mpr rfl

/-- The grades can be reused for any acceptance mask on the same transition
table, because each term has a single final state. -/
def maskedLanguage (nm : Option Nat → Sym) (machine : Machine) (hv : Valid machine) (accepting : List Bool) :
    Set GTerm :=
  {term | accepting[((model nm machine hv).run term).val]? = some true}

def prefixLanguage (nm : Option Nat → Sym) (machine : Machine) (hv : Valid machine) (accepting : List Bool)
    (bound : Nat) : Set GTerm :=
  {term | ((model nm machine hv).run term).val < bound ∧ accepting[((model nm machine hv).run term).val]? = some true}

private theorem prefix_enter (nm : Option Nat → Sym) (machine : Machine) (hv : Valid machine)
    (accepting : List Bool) (state : State machine) (ht : accepting[state.val]? = some true) :
    prefixLanguage nm machine hv accepting (state.val + 1) =
      prefixLanguage nm machine hv accepting state.val ∪ fiber (model nm machine hv) state := by
  ext term
  let q := (model nm machine hv).run term
  change q.val < state.val + 1 ∧ accepting[q.val]? = some true ↔
    (q.val < state.val ∧ accepting[q.val]? = some true) ∨ q = state
  constructor
  · rintro ⟨hi, h⟩
    by_cases hist : q.val < state.val
    · exact .inl ⟨hist, h⟩
    · exact .inr (Fin.ext (by omega))
  · rintro (⟨hi, h⟩ | he)
    · exact ⟨by omega, h⟩
    · rw [he]
      exact ⟨Nat.lt_succ_self _, ht⟩

private theorem prefix_skip (nm : Option Nat → Sym) (machine : Machine) (hv : Valid machine)
    (accepting : List Bool) (state : Nat) (hf : accepting[state]? = some false) :
    prefixLanguage nm machine hv accepting (state + 1) = prefixLanguage nm machine hv accepting state := by
  ext term
  let q := (model nm machine hv).run term
  change q.val < state + 1 ∧ accepting[q.val]? = some true ↔ q.val < state ∧ accepting[q.val]? = some true
  constructor
  · rintro ⟨hi, hp⟩
    have hne : q.val ≠ state := by
      intro he
      rw [he, hf] at hp
      cases hp
    exact ⟨by omega, hp⟩
  · rintro ⟨hi, hp⟩
    exact ⟨by omega, hp⟩

private theorem prefix_disjoint (nm : Option Nat → Sym) (machine : Machine) (hv : Valid machine)
    (accepting : List Bool) (state : State machine) :
    Disjoint (prefixLanguage nm machine hv accepting state.val) (fiber (model nm machine hv) state) := by
  apply Set.disjoint_left.mpr
  intro term hp he
  change (model nm machine hv).run term = state at he
  exact (Nat.lt_irrefl _) (by simpa only [he] using hp.1)

private theorem classify_loop_spec (nm : Option Nat → Sym) (machine : Machine) (hv : Valid machine)
    (checked : tree_cardinality.Checked) (accepting : Slice Bool) (state : Usize) (grade : NativeGrade)
    (hcert : GradesAt nm machine hv checked.rows.val)
    (hlen : accepting.val.length = checked.rows.val.length)
    (hs : state.val ≤ accepting.val.length)
    (hp : GradeAt (prefixLanguage nm machine hv accepting.val state.val) (decodeGrade grade)) :
    tree_cardinality.classify_loop checked.rows accepting state grade ⦃ result =>
      GradeAt (maskedLanguage nm machine hv accepting.val) (decodeGrade result) ⦄ := by
  unfold tree_cardinality.classify_loop
  apply loop.spec_decr_nat (fun s : Usize × NativeGrade => accepting.val.length - s.1.val)
    (fun s => s.1.val ≤ accepting.val.length ∧
      GradeAt (prefixLanguage nm machine hv accepting.val s.1.val) (decodeGrade s.2))
  · rintro ⟨state, grade⟩ ⟨hs, hp⟩
    unfold tree_cardinality.classify_loop.body
    dsimp only
    split
    · have hidx : state.val < accepting.val.length := by scalar_tac
      step with Slice.index_usize_spec accepting state hidx as ⟨bit, hb⟩
      have hbit : accepting.val[state.val]? = some bit :=
        (List.getElem?_eq_getElem hidx).trans (congrArg some hb.symm)
      have hResult :
          (if bit then do
            let row ← Slice.index_usize checked.rows state
            tree_cardinality.merge grade row.grade
          else ok grade) ⦃ next =>
            GradeAt (prefixLanguage nm machine hv accepting.val (state.val + 1)) (decodeGrade next) ⦄ := by
        split
        · rename_i hTrue
          have hr : state.val < checked.rows.val.length := hlen ▸ hidx
          step with Slice.index_usize_spec checked.rows state hr as ⟨row, hrow⟩
          have hi := row_eq_at hr hrow
          refine WP.spec_mono (merge_spec grade row.grade) ?_
          intro next hnext
          let q : State machine := ⟨state.val, hcert.1 ▸ hr⟩
          have hLanguage := prefix_enter nm machine hv accepting.val q (hTrue ▸ hbit)
          change prefixLanguage nm machine hv accepting.val (state.val + 1) = _ at hLanguage
          rw [hLanguage, hnext]
          have hGrade := hcert.2 q
          have hsame : stateGrades machine checked.rows.val q = decodeGrade row.grade := by
            simp [stateGrades, gradeAt, show q.val = state.val from rfl, hi]
          rw [hsame] at hGrade
          exact merge_exact (prefix_disjoint nm machine hv accepting.val q) hp hGrade
        · rename_i hf
          have hFalse : bit = false := Bool.eq_false_iff.mpr hf
          apply (WP.spec_ok _).mpr
          rw [prefix_skip nm machine hv accepting.val state.val (hFalse ▸ hbit)]
          exact hp
      refine WP.spec_bind hResult ?_
      intro next hNext
      step with Usize.add_spec (x := state) (y := 1#usize) (by scalar_tac) as ⟨after, ha⟩
      have hafter : after.val = state.val + 1 := ha
      exact ⟨by omega, hafter.symm ▸ hNext, by omega⟩
    · have he : state.val = accepting.val.length := by scalar_tac
      have hEq : prefixLanguage nm machine hv accepting.val state.val = maskedLanguage nm machine hv accepting.val := by
        ext term
        have hb : ((model nm machine hv).run term).val < state.val := by
          rw [he, hlen, hcert.1]
          exact ((model nm machine hv).run term).isLt
        simp [prefixLanguage, maskedLanguage, hb]
      exact (WP.spec_ok _).mpr (hEq ▸ hp)
  · exact ⟨hs, hp⟩

theorem classify_spec (nm : Option Nat → Sym) (machine : Machine) (hv : Valid machine)
    (checked : tree_cardinality.Checked) (accepting : Slice Bool)
    (hcert : GradesAt nm machine hv checked.rows.val) :
    tree_cardinality.classify checked accepting ⦃ out =>
      match out with
      | .Ok result => GradeAt (maskedLanguage nm machine hv accepting.val) (decodeGrade result)
      | .Err _ => True ⦄ := by
  unfold tree_cardinality.classify
  dsimp only
  split
  · exact (WP.spec_ok _).mpr trivial
  · rename_i h
    have he : accepting.val.length = checked.rows.val.length :=
      congrArg UScalar.val (not_ne_iff.mp (fun hn => h (bne_iff_ne.mpr hn)))
    have hp : GradeAt (prefixLanguage nm machine hv accepting.val 0) (decodeGrade .Empty) := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro term ht
      exact Nat.not_lt_zero _ ht.1
    refine WP.spec_bind (classify_loop_spec nm machine hv checked accepting 0#usize .Empty hcert he
      (by simp) hp) ?_
    intro result hresult
    exact (WP.spec_ok _).mpr hresult

end RwLogVerified.TreeCardinalityNative
