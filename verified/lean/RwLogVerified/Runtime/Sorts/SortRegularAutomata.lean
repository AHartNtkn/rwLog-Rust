import RwLog.Optimized.RegularSorts
import RwLogVerified.Runtime.Sorts.SortMutualAutomata

/-!
# Checked native defaults for ordered recursive sorts

The finite machine retains the explicit prefix bits and one common-child
bit per declaration. Coverage includes the head and arity of every
explicit case and every key excluded by a default.
-/

open Aeneas Aeneas.Std Result ControlFlow RwLog rwlog_sorts alloc.vec

namespace RwLogVerified.Runtime.Sorts.SortRegularAutomata

open SortAutomataNative (FirstAt SymbolRow Coverage AtomsAt)
open SortMutualAutomata (Decl Case Candidate Column ColumnsLayout MemberLengths Admits ColumnFlag
  PairsAt ResultAt TableOf decoded knownHeads)
open SortDecision (symbol decodeCase decodeDeclaration)

abbrev CommonColumn := sort_regular_automata.DefaultColumn
abbrev Exclusion := U32 × Usize

variable {nm : Option Nat → Sym}

private theorem scalar_eq_of_not_bne {x y : Usize} (h : ¬ (x != y) = true) : x = y :=
  not_ne_iff.mp (fun hn => h (bne_iff_ne.mpr hn))

private theorem bool_eq_of_not_bne {x y : Bool} (h : ¬ (x != y) = true) : x = y :=
  not_ne_iff.mp (fun hn => h (bne_iff_ne.mpr hn))

private theorem no_larger (x y : Usize) (h : ¬ x > y) : x.val ≤ y.val := by scalar_tac

private theorem max_arity_spec (left right : Usize) :
    sort_automata.max_arity left right ⦃ result => result.val = max left.val right.val ⦄ := by
  unfold sort_automata.max_arity
  split
  · have he : left.val ≤ right.val := by scalar_tac
    exact (WP.spec_ok _).mpr (max_eq_right he).symm
  · have he : right.val ≤ left.val := by scalar_tac
    exact (WP.spec_ok _).mpr (max_eq_left he).symm

structure KeyCoverage (keys : List Exclusion) (symbols : List SymbolRow) (limit largest : Nat) : Prop where
  rows : ∀ key ∈ keys, key.2.val ≤ largest ∧ key.2.val < limit ∧
    ∃ row ∈ symbols, row.symbol = key.1
  maximum : largest = 0 ∨ ∃ key ∈ keys, key.2.val = largest

private theorem coverage_step {keys : List Exclusion} {symbols : List SymbolRow} {limit largest : Nat}
    (h : KeyCoverage keys symbols limit largest) (key : Exclusion)
    (hlt : key.2.val < limit) (hsym : ∃ row ∈ symbols, row.symbol = key.1) :
    KeyCoverage (keys ++ [key]) symbols limit (max largest key.2.val) := by
  constructor
  · intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · obtain ⟨hb, hr⟩ := h.rows k hk
      exact ⟨hb.trans (le_max_left _ _), hr⟩
    · obtain rfl := List.mem_singleton.mp hk
      exact ⟨le_max_right _ _, hlt, hsym⟩
  · by_cases he : largest ≤ key.2.val
    · exact Or.inr ⟨key, List.mem_append_right _ List.mem_cons_self, (max_eq_right he).symm⟩
    · rw [max_eq_left (Nat.le_of_not_ge he)]
      rcases h.maximum with hzero | ⟨old, hold, hval⟩
      · exact Or.inl hzero
      · exact Or.inr ⟨old, List.mem_append_left _ hold, hval⟩

private theorem exclusion_bound_loop_spec (keys : Slice Exclusion) (symbols : Slice SymbolRow)
    (limit largest index : Usize) (hi : index.val ≤ keys.val.length)
    (hp : KeyCoverage (keys.val.take index.val) symbols.val limit.val largest.val) :
    sort_regular_automata.exclusion_bound_loop keys symbols limit largest index ⦃ output =>
      ∀ upper, output = some upper → KeyCoverage keys.val symbols.val limit.val upper.val ⦄ := by
  unfold sort_regular_automata.exclusion_bound_loop
  apply loop.spec_decr_nat (fun s : Usize × Usize => keys.val.length - s.2.val)
    (fun s => s.2.val ≤ keys.val.length ∧
      KeyCoverage (keys.val.take s.2.val) symbols.val limit.val s.1.val)
  · rintro ⟨largest, index⟩ ⟨hi, hp⟩
    unfold sort_regular_automata.exclusion_bound_loop.body
    dsimp only
    split
    · have hidx : index.val < keys.val.length := by scalar_tac
      step with Slice.index_usize_spec keys index hidx as ⟨key, hkey⟩
      obtain ⟨code, arity⟩ := key
      change WP.spec (if arity ≥ limit then ok (done (none : Option Usize)) else _) _
      split
      · exact (WP.spec_ok _).mpr (by simp)
      · have hlt : arity.val < limit.val := by scalar_tac
        step with SortAutomataNative.symbol_position_spec symbols code as ⟨position, hpos⟩
        split
        · exact (WP.spec_ok _).mpr (by simp)
        · have hb := hpos.bound
          have hl : position.val < symbols.val.length := by scalar_tac
          have hsym : ∃ row ∈ symbols.val, row.symbol = code :=
            ⟨symbols.val[position.val], List.getElem_mem hl, hpos.matched hl⟩
          step with max_arity_spec largest arity as ⟨new, hnew⟩
          step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
          have hn : next.val = index.val + 1 := hnext
          refine ⟨by omega, ?_, by omega⟩
          rw [hnew, hn, List.take_succ_eq_append_getElem hidx, ← hkey]
          exact coverage_step hp (code, arity) hlt hsym
    · have he : index.val = keys.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (by rintro _ ⟨rfl⟩; simpa only [he, List.take_length] using hp)
  · exact ⟨hi, hp⟩

theorem exclusion_bound_spec (keys : Slice Exclusion) (symbols : Slice SymbolRow) (limit : Usize) :
    sort_regular_automata.exclusion_bound keys symbols limit ⦃ output =>
      ∀ upper, output = some upper → KeyCoverage keys.val symbols.val limit.val upper.val ⦄ := by
  unfold sort_regular_automata.exclusion_bound
  exact exclusion_bound_loop_spec keys symbols limit 0#usize 0#usize (by simp)
    ⟨by simp, Or.inl rfl⟩

def AllowedAt (keys : List Exclusion) (root : Option U32) (arity : Usize) : Prop :=
  ∀ code, root = some code → (code, arity) ∉ keys

private theorem allowed_loop_spec (keys : Slice Exclusion) (code : U32) (arity index : Usize)
    (hi : index.val ≤ keys.val.length) (hp : (code, arity) ∉ keys.val.take index.val) :
    sort_regular_automata.allowed_loop keys arity code index ⦃ result =>
      result = true ↔ (code, arity) ∉ keys.val ⦄ := by
  unfold sort_regular_automata.allowed_loop
  apply loop.spec_decr_nat (fun index : Usize => keys.val.length - index.val)
    (fun i => i.val ≤ keys.val.length ∧ (code, arity) ∉ keys.val.take i.val)
  · intro index ⟨hi, hp⟩
    unfold sort_regular_automata.allowed_loop.body
    dsimp only
    split
    · have hidx : index.val < keys.val.length := by scalar_tac
      step with Slice.index_usize_spec keys index hidx as ⟨entry, hentry⟩
      obtain ⟨head, amount⟩ := entry
      have hnext (hne : (head, amount) ≠ (code, arity)) (next : Usize)
          (hv : next.val = index.val + 1) :
          next.val ≤ keys.val.length ∧ (code, arity) ∉ keys.val.take next.val ∧
            keys.val.length - next.val < keys.val.length - index.val := by
        refine ⟨by omega, ?_, by omega⟩
        rw [hv, List.take_succ_eq_append_getElem hidx, ← hentry]
        simp [hp, Ne.symm hne]
      change WP.spec (if head = code then if amount = arity then ok (done false) else _ else _) _
      split
      · rename_i hc
        split
        · rename_i ha
          have he : (head, amount) = (code, arity) := Prod.ext hc ha
          have hf : (code, arity) ∈ keys.val := by
            rw [← he, hentry]
            exact List.getElem_mem _
          exact (WP.spec_ok _).mpr (by simp [hf])
        · rename_i ha
          step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
          exact hnext (fun he => ha (congrArg Prod.snd he)) next hn
      · rename_i hc
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        exact hnext (fun he => hc (congrArg Prod.fst he)) next hn
    · have he : index.val = keys.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (by simpa [he] using hp)
  · exact ⟨hi, hp⟩

theorem allowed_spec (keys : Slice Exclusion) (root : Option U32) (arity : Usize) :
    sort_regular_automata.allowed keys root arity ⦃ result =>
      result = true ↔ AllowedAt keys.val root arity ⦄ := by
  unfold sort_regular_automata.allowed
  cases root with
  | none => exact (WP.spec_ok _).mpr (by simp [AllowedAt])
  | some code =>
    simpa only [AllowedAt, Option.some.injEq, forall_eq'] using
      allowed_loop_spec keys code arity 0#usize (by simp) (by simp)


private theorem first_index {α : Type} {rows : List α} {p : α → Prop} [DecidablePred p]
    {index : Usize} (h : FirstAt rows p index) :
    rows.findIdx? (fun row => decide (p row)) = if index.val < rows.length then some index.val else none := by
  by_cases hi : index.val < rows.length
  · rw [ite_eq_left hi, List.findIdx?_eq_some_iff_getElem]
    refine ⟨hi, decide_eq_true (h.matched hi), ?_⟩
    intro j hj hguard
    have hj' : j < (rows.take index.val).length := by rw [List.length_take]; omega
    have hm : rows[j] ∈ rows.take index.val := by
      simpa only [List.getElem_take] using List.getElem_mem (l := rows.take index.val) hj'
    exact h.earlier rows[j] hm (of_decide_eq_true hguard)
  · have hb := h.bound
    have he : index.val = rows.length := by omega
    rw [ite_eq_right hi, List.findIdx?_eq_none_iff]
    intro row hr
    exact decide_eq_false (h.earlier row (by simpa only [he, List.take_length] using hr))

def selectedIndex (cases : List Case) (root : Option U32) (arity : Usize) : Option Nat :=
  root.bind fun code => cases.findIdx? fun row =>
    decide (row.constructor = code ∧ row.children.val.length = arity.val)

def CaseBitAt (cases : List Case) (root : Option U32) (arity : Usize) (passed : List Bool) (state : Nat)
    (out : Option Bool) : Prop :=
  match selectedIndex cases root arity with
  | none => out = none
  | some selected => ∃ bit, out = some bit ∧
    (bit = true ↔ SortAutomataNative.Flag passed cases.length state selected)

def rootOf (symbols : List SymbolRow) (shape : sort_automata.Shape) : Option U32 :=
  symbols[shape.root.val]?.map tree_automata.SymbolRow.symbol

theorem case_bit_spec (decl : Decl) (symbols : Slice SymbolRow) (passed : Slice Bool)
    (shape : sort_automata.Shape) (state : Usize) {states : Nat}
    (hlen : passed.val.length = states * decl.cases.val.length) (hs : state.val < states) :
    sort_regular_automata.case_bit decl symbols passed shape state ⦃ out =>
      CaseBitAt decl.cases.val (rootOf symbols.val shape) shape.arity passed.val state.val out ⦄ := by
  unfold sort_regular_automata.case_bit
  step with SortAutomataNative.root_code_spec symbols shape.root as ⟨root, hr⟩
  change root = rootOf symbols.val shape at hr
  cases root with
  | none => exact (WP.spec_ok _).mpr (by simp [CaseBitAt, selectedIndex, ← hr])
  | some key =>
    step with SortAutomataNative.case_position_spec decl.cases.deref key shape.arity as ⟨pos, hpos⟩
    have he : decl.cases.deref.val = decl.cases.val := by simp [Vec.deref]
    have hsel := first_index hpos
    rw [he] at hsel
    split
    · have hb : pos.val < decl.cases.deref.val.length := by scalar_tac
      have hc : pos.val < decl.cases.val.length := he ▸ hb
      have hWidth : passed.val.length = states * decl.cases.deref.len.val := by
        change passed.val.length = states * decl.cases.deref.val.length
        rwa [he]
      step with SortAutomataNative.bit_spec passed decl.cases.deref.len state pos states hWidth hs hb as ⟨bit, hbit⟩
      unfold CaseBitAt selectedIndex
      rw [← hr]
      simp only [Option.bind_some, hsel, ite_eq_left hc]
      change bit = true ↔ SortAutomataNative.Flag passed.val decl.cases.deref.val.length state.val pos.val at hbit
      rw [he] at hbit
      exact ⟨bit, rfl, hbit⟩
    · have hc : ¬ pos.val < decl.cases.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (by
        simp only [CaseBitAt, selectedIndex, ← hr, Option.bind_some, hsel, ite_eq_right hc])

def DefaultAllows (decl : Decl) (root : Option U32) (arity : Usize) (uniform : Prop) : Prop :=
  ∃ row, decl.default = some row ∧ AllowedAt row.excluded.val root arity ∧ (row.child_sort = none ∨ uniform)

def Reads (decl : Decl) (symbols : List SymbolRow) (passed uniform : List Bool)
    (shape : sort_automata.Shape) (state : Nat) : Prop :=
  match selectedIndex decl.cases.val (rootOf symbols shape) shape.arity with
  | some selected => SortAutomataNative.Flag passed decl.cases.val.length state selected
  | none => DefaultAllows decl (rootOf symbols shape) shape.arity (uniform[state]? = some true)

theorem allowed_default_spec (d : sort_decision.DefaultCase) (symbols : Slice SymbolRow)
    (shape : sort_automata.Shape) (uniform : Bool) :
    sort_regular_automata.allowed_default d symbols shape uniform ⦃ out =>
      out = true ↔ AllowedAt d.excluded.val (rootOf symbols.val shape) shape.arity ∧
        (d.child_sort = none ∨ uniform = true) ⦄ := by
  unfold sort_regular_automata.allowed_default
  step with SortAutomataNative.root_code_spec symbols shape.root as ⟨root, hr⟩
  change root = rootOf symbols.val shape at hr
  step with allowed_spec d.excluded.deref root shape.arity as ⟨allowed, ha⟩
  have hkeys : d.excluded.deref.val = d.excluded.val := by simp [Vec.deref]
  rw [hkeys, hr] at ha
  split
  · rename_i ht
    change (if d.child_sort.isNone then ok true else ok uniform) ⦃ _ => _ ⦄
    cases d.child_sort <;> simp [ha.mp ht]
  · rename_i hf
    have hnone : ¬ AllowedAt d.excluded.val (rootOf symbols.val shape) shape.arity := fun ht => hf (ha.mpr ht)
    exact (WP.spec_ok _).mpr (by simp [hnone])

theorem read_member_spec (decl : Decl) (symbols : Slice SymbolRow) (passed uniform : Slice Bool)
    (shape : sort_automata.Shape) (state : Usize) {states : Nat}
    (hlen : passed.val.length = states * decl.cases.val.length)
    (huniform : uniform.val.length = states) (hs : state.val < states) :
    sort_regular_automata.read_member decl symbols passed uniform shape state ⦃ out =>
      out = true ↔ Reads decl symbols.val passed.val uniform.val shape state.val ⦄ := by
  unfold sort_regular_automata.read_member
  step with case_bit_spec decl symbols passed shape state hlen hs as ⟨bit, hbit⟩
  cases he : selectedIndex decl.cases.val (rootOf symbols.val shape) shape.arity with
  | some pos =>
    unfold CaseBitAt at hbit
    rw [he] at hbit
    obtain ⟨b, rfl, hb⟩ := hbit
    exact (WP.spec_ok _).mpr (by simpa only [Reads, he] using hb)
  | none =>
    unfold CaseBitAt at hbit
    rw [he] at hbit
    subst bit
    cases hd : decl.default with
    | none =>
      exact (WP.spec_ok _).mpr (by simp [Reads, he, DefaultAllows, hd])
    | some row =>
      have hu : state.val < uniform.val.length := huniform.symm ▸ hs
      step with Slice.index_usize_spec uniform state hu as ⟨bit, hbit⟩
      step with allowed_default_spec row symbols shape bit as ⟨out, hout⟩
      simp only [Reads, he, DefaultAllows, hd, Option.some.injEq, List.getElem?_eq_getElem hu, ← hbit]
      exact ⟨fun ht => ⟨row, rfl, hout.mp ht⟩, by rintro ⟨_, rfl, ht⟩; exact hout.mpr ht⟩

def MemberReadAt (decl : Decl) (symbols : List SymbolRow) (shapes : List sort_automata.Shape)
    (passed uniform member : List Bool) (state : Nat) : Prop :=
  member[state]? = some true ↔
    ∃ shape, shapes[state]? = some shape ∧ Reads decl symbols passed uniform shape state

private theorem check_members_loop_spec (decl : Decl) (symbols : Slice SymbolRow)
    (shapes : Slice sort_automata.Shape) (passed uniform member : Slice Bool) (state : Usize)
    (hmask : passed.val.length = shapes.val.length * decl.cases.val.length)
    (hu : uniform.val.length = shapes.val.length) (hm : member.val.length = shapes.val.length)
    (hs : state.val ≤ shapes.val.length)
    (hp : ∀ index < state.val, MemberReadAt decl symbols.val shapes.val passed.val uniform.val member.val index) :
    sort_regular_automata.check_members_loop decl symbols shapes passed uniform member state ⦃ out =>
      out = true → ∀ i < shapes.val.length, MemberReadAt decl symbols.val shapes.val passed.val uniform.val member.val i ⦄ := by
  unfold sort_regular_automata.check_members_loop
  apply loop.spec_decr_nat (fun i : Usize => shapes.val.length - i.val)
    (fun i => i.val ≤ shapes.val.length ∧
      ∀ j < i.val, MemberReadAt decl symbols.val shapes.val passed.val uniform.val member.val j)
  · intro state ⟨hi, hp⟩
    unfold sort_regular_automata.check_members_loop.body
    dsimp only
    split
    · have hidx : state.val < shapes.val.length := by scalar_tac
      step with Slice.index_usize_spec shapes state hidx as ⟨shape, hshape⟩
      step with read_member_spec decl symbols passed uniform shape state hmask hu hidx as ⟨expected, he⟩
      have hmember : state.val < member.val.length := hm.symm ▸ hidx
      step with Slice.index_usize_spec member state hmember as ⟨actual, ha⟩
      split
      · exact (WP.spec_ok _).mpr (by simp)
      · rename_i heq
        step with Usize.add_spec (x := state) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
        have hn : next.val = state.val + 1 := hnext
        refine ⟨by omega, ?_, by omega⟩
        intro i hbefore
        by_cases hd : i = state.val
        · subst i
          simp only [MemberReadAt, List.getElem?_eq_getElem hidx, List.getElem?_eq_getElem hmember, ← hshape,
            ← ha, Option.some.injEq, bool_eq_of_not_bne heq]
          exact ⟨fun ht => ⟨shape, rfl, he.mp ht⟩, by rintro ⟨_, rfl, h⟩; exact he.mpr h⟩
        · exact hp i (by omega)
    · have he : state.val = shapes.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (fun _ => he ▸ hp)
  · exact ⟨hs, hp⟩

theorem check_members_spec (decl : Decl) (symbols : Slice SymbolRow)
    (shapes : Slice sort_automata.Shape) (passed uniform member : Slice Bool)
    (hmask : passed.val.length = shapes.val.length * decl.cases.val.length)
    (hu : uniform.val.length = shapes.val.length) (hm : member.val.length = shapes.val.length) :
    sort_regular_automata.check_members decl symbols shapes passed uniform member ⦃ out =>
      out = true → ∀ i < shapes.val.length, MemberReadAt decl symbols.val shapes.val passed.val uniform.val member.val i ⦄ := by
  unfold sort_regular_automata.check_members
  exact check_members_loop_spec decl symbols shapes passed uniform member 0#usize hmask hu hm
    (by simp) (by simp)


def UniformFlag (uniform : List Bool) (state : Nat) : Prop := uniform[state]? = some true

def UniformAtoms (symbols : List SymbolRow) (default : Usize) (uniform : List Bool) : Prop :=
  UniformFlag uniform default.val ∧ ∀ row ∈ symbols, UniformFlag uniform row.destination.val

private theorem check_uniform_atoms_loop_spec (symbols : Slice SymbolRow) (uniform : Slice Bool)
    (index : Usize) (hi : index.val ≤ symbols.val.length)
    (hs : ∀ row ∈ symbols.val, row.destination.val < uniform.val.length)
    (hp : ∀ row ∈ symbols.val.take index.val, UniformFlag uniform.val row.destination.val) :
    sort_regular_automata.check_uniform_atoms_loop symbols uniform index ⦃ out =>
      out = true → ∀ row ∈ symbols.val, UniformFlag uniform.val row.destination.val ⦄ := by
  unfold sort_regular_automata.check_uniform_atoms_loop
  apply loop.spec_decr_nat (fun i : Usize => symbols.val.length - i.val)
    (fun i => i.val ≤ symbols.val.length ∧
      ∀ row ∈ symbols.val.take i.val, UniformFlag uniform.val row.destination.val)
  · intro index ⟨hi, hp⟩
    unfold sort_regular_automata.check_uniform_atoms_loop.body
    dsimp only
    split
    · have hidx : index.val < symbols.val.length := by scalar_tac
      step with Slice.index_usize_spec symbols index hidx as ⟨row, hrow⟩
      have hd : row.destination.val < uniform.val.length := hs row (by rw [hrow]; exact List.getElem_mem hidx)
      step with Slice.index_usize_spec uniform row.destination hd as ⟨bit, hb⟩
      split
      · rename_i ht
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
        have hn : next.val = index.val + 1 := hnext
        refine ⟨by omega, ?_, by omega⟩
        rw [hn, List.take_succ_eq_append_getElem hidx, ← hrow]
        intro other hmem
        rcases List.mem_append.mp hmem with hmem | hmem
        · exact hp other hmem
        · obtain rfl := List.mem_singleton.mp hmem
          simp only [UniformFlag, List.getElem?_eq_getElem hd, ← hb, ht]
      · exact (WP.spec_ok _).mpr (by simp)
    · have he : index.val = symbols.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (by rw [he, List.take_length] at hp; exact fun _ => hp)
  · exact ⟨hi, hp⟩

theorem check_uniform_atoms_spec (symbols : Slice SymbolRow) (default : Usize) (uniform : Slice Bool)
    (hs : ∀ row ∈ symbols.val, row.destination.val < uniform.val.length)
    (hd : default.val < uniform.val.length) :
    sort_regular_automata.check_uniform_atoms symbols default uniform ⦃ out =>
      out = true → UniformAtoms symbols.val default uniform.val ⦄ := by
  unfold sort_regular_automata.check_uniform_atoms
  step with Slice.index_usize_spec uniform default hd as ⟨bit, hb⟩
  split
  · rename_i ht
    refine WP.spec_mono (check_uniform_atoms_loop_spec symbols uniform 0#usize (by simp) hs
      (by simp)) ?_
    intro out ho htrue
    refine ⟨?_, ho htrue⟩
    simp only [UniformFlag, List.getElem?_eq_getElem hd, ← hb, ht]
  · exact (WP.spec_ok _).mpr (by simp)

def required (decl : Decl) : Option U32 :=
  decl.default.bind sort_decision.DefaultCase.child_sort

theorem default_requirement_spec (decl : Decl) :
    sort_regular_automata.default_requirement decl ⦃ out => out = required decl ⦄ := by
  unfold sort_regular_automata.default_requirement required
  cases decl.default <;> exact (WP.spec_ok _).mpr rfl

def Satisfies (sorts : List Decl) (columns : List Column) (demand : Option U32) (state : Nat) : Prop :=
  ∀ key, demand = some key → Admits sorts columns key state

theorem satisfies_spec (sorts : Slice Decl) (columns : Slice Column) (demand : Option U32) (state : Usize)
    {states : Nat} (hwidth : columns.val.length = sorts.val.length)
    (hm : MemberLengths columns.val states) (hs : state.val < states) :
    sort_regular_automata.satisfies sorts columns demand state ⦃ out =>
      out = true ↔ Satisfies sorts.val columns.val demand state.val ⦄ := by
  unfold sort_regular_automata.satisfies
  cases demand with
  | none => exact (WP.spec_ok _).mpr (by simp [Satisfies])
  | some key =>
    step with SortMutualAutomata.member_column_spec sorts columns key hwidth as ⟨selected, pos, hpos, hsel⟩
    have hrel := (SortMutualAutomata.selected_correct columns.val pos.val state.val).trans
      (SortMutualAutomata.admittance_at hpos).symm
    have hrel : Satisfies sorts.val columns.val (some key) state.val ↔
        SortMutualAutomata.SelectedAt selected state.val := by
      rw [hsel]
      simpa [Satisfies] using hrel.symm
    cases he : columns.val[pos.val]? with
    | none =>
      have hnone : selected = none := by simpa only [he, Option.map_none] using hsel
      rw [hnone] at hrel ⊢
      exact (WP.spec_ok _).mpr (by simp [hrel, SortMutualAutomata.SelectedAt])
    | some col =>
      have hsome : selected = some col.member.deref := by simpa only [he, Option.map_some] using hsel
      rw [hsome] at hrel ⊢
      have hc : col.member.deref.val.length = states := by
        simpa only [Vec.deref, Slice.from_val] using hm col (List.mem_of_getElem? he)
      have hbound : state.val < col.member.deref.val.length := hc.symm ▸ hs
      step with Slice.index_usize_spec col.member.deref state hbound as ⟨out, ho⟩
      simpa only [SortMutualAutomata.SelectedAt, Option.bind_some, List.getElem?_eq_getElem hbound,
        ← ho, Option.some.injEq] using hrel.symm

def UniformLengths (uniform : List CommonColumn) (states : Nat) : Prop :=
  ∀ col ∈ uniform, col.uniform.val.length = states

def UniformTransitionAt (sorts : List Decl) (columns : List Column) (common : List CommonColumn)
    (left right result checked : Nat) : Prop :=
  ∀ i (hi : i < sorts.length), i < checked → ∃ col, common[i]? = some col ∧
    (UniformFlag col.uniform.val result ↔ UniformFlag col.uniform.val left ∧
      Satisfies sorts columns (required sorts[i]) right)

private theorem check_uniform_columns_loop_spec (sorts : Slice Decl) (columns : Slice Column)
    (common : Slice CommonColumn) (left right result index : Usize) {states : Nat}
    (hc : columns.val.length = sorts.val.length) (hu : common.val.length = sorts.val.length)
    (hm : MemberLengths columns.val states) (hul : UniformLengths common.val states)
    (hl : left.val < states) (hr : right.val < states) (ho : result.val < states)
    (hi : index.val ≤ sorts.val.length)
    (hp : UniformTransitionAt sorts.val columns.val common.val left.val right.val result.val index.val) :
    sort_regular_automata.check_uniform_columns_loop sorts columns common left right result index ⦃ out =>
      out = true → UniformTransitionAt sorts.val columns.val common.val left.val right.val result.val
        sorts.val.length ⦄ := by
  unfold sort_regular_automata.check_uniform_columns_loop
  apply loop.spec_decr_nat (fun i : Usize => sorts.val.length - i.val)
    (fun i => i.val ≤ sorts.val.length ∧
      UniformTransitionAt sorts.val columns.val common.val left.val right.val result.val i.val)
  · intro index ⟨hi, hp⟩
    unfold sort_regular_automata.check_uniform_columns_loop.body
    dsimp only
    split
    · have hidx : index.val < sorts.val.length := by scalar_tac
      have hcol : index.val < common.val.length := hu.symm ▸ hidx
      step with Slice.index_usize_spec common index hcol as ⟨col, hcolVal⟩
      step with Slice.index_usize_spec sorts index hidx as ⟨decl, hdecl⟩
      step with default_requirement_spec decl as ⟨demand, hdemand⟩
      have hentry : common.val[index.val]? = some col :=
        (List.getElem?_eq_getElem hcol).trans (congrArg some hcolVal.symm)
      have hlen : col.uniform.deref.val.length = states := by
        simpa only [Vec.deref, Slice.from_val] using hul col (List.mem_of_getElem? hentry)
      have hl' : left.val < col.uniform.deref.val.length := hlen.symm ▸ hl
      step with Slice.index_usize_spec col.uniform.deref left hl' as ⟨previous, hprev⟩
      have hExpected :
          (if previous then sort_regular_automata.satisfies sorts columns demand right else ok false) ⦃ out =>
            out = true ↔ previous = true ∧ Satisfies sorts.val columns.val demand right.val ⦄ := by
        split
        · rename_i ht
          simpa only [ht, true_and] using satisfies_spec sorts columns demand right hc hm hr
        · rename_i hf
          exact (WP.spec_ok _).mpr (by simp [hf])
      refine WP.spec_bind hExpected ?_
      intro expected hExpected
      have ho' : result.val < col.uniform.deref.val.length := hlen.symm ▸ ho
      step with Slice.index_usize_spec col.uniform.deref result ho' as ⟨actual, hactual⟩
      split
      · exact (WP.spec_ok _).mpr (by simp)
      · rename_i heq
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
        have hn : next.val = index.val + 1 := hnext
        refine ⟨by omega, ?_, by omega⟩
        intro i hi ht
        by_cases he : i = index.val
        · subst i
          refine ⟨col, hentry, ?_⟩
          have hd : col.uniform.deref.val = col.uniform.val := by simp [Vec.deref]
          rw [← hd]
          simpa only [UniformFlag, List.getElem?_eq_getElem hl', List.getElem?_eq_getElem ho',
            Option.some.injEq, ← hprev, ← hactual, bool_eq_of_not_bne heq, ← hdecl, ← hdemand] using hExpected
        · exact hp i hi (by omega)
    · have he : index.val = sorts.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (fun _ => he ▸ hp)
  · exact ⟨hi, hp⟩

theorem check_uniform_columns_spec (sorts : Slice Decl) (columns : Slice Column)
    (common : Slice CommonColumn) (left right result : Usize) {states : Nat}
    (hc : columns.val.length = sorts.val.length) (hu : common.val.length = sorts.val.length)
    (hm : MemberLengths columns.val states) (hul : UniformLengths common.val states)
    (hl : left.val < states) (hr : right.val < states) (ho : result.val < states) :
    sort_regular_automata.check_uniform_columns sorts columns common left right result ⦃ out =>
      out = true → UniformTransitionAt sorts.val columns.val common.val left.val right.val result.val
        sorts.val.length ⦄ := by
  unfold sort_regular_automata.check_uniform_columns
  exact check_uniform_columns_loop_spec sorts columns common left right result 0#usize hc hu hm hul hl hr ho
    (by simp) (by simp [UniformTransitionAt])

def UniformPairsAt (sorts : List Decl) (columns : List Column) (common : List CommonColumn)
    (applications : List Usize) (states checked : Nat) : Prop :=
  ∀ pair < checked, ∃ result, applications[pair]? = some result ∧
    UniformTransitionAt sorts columns common (pair / states) (pair % states) result.val sorts.length

private theorem check_uniform_pairs_loop_spec (sorts : Slice Decl) (columns : Slice Column)
    (common : Slice CommonColumn) (applications : Slice Usize) (states pair : Usize)
    (hc : columns.val.length = sorts.val.length) (hu : common.val.length = sorts.val.length)
    (hm : MemberLengths columns.val states.val) (hul : UniformLengths common.val states.val)
    (hshape : applications.val.length = states.val * states.val)
    (hbound : ∀ result ∈ applications.val, result.val < states.val)
    (hi : pair.val ≤ applications.val.length)
    (hp : UniformPairsAt sorts.val columns.val common.val applications.val states.val pair.val) :
    sort_regular_automata.check_uniform_pairs_loop sorts columns common applications states pair ⦃ out =>
      out = true → UniformPairsAt sorts.val columns.val common.val applications.val states.val
        applications.val.length ⦄ := by
  unfold sort_regular_automata.check_uniform_pairs_loop
  apply loop.spec_decr_nat (fun i : Usize => applications.val.length - i.val)
    (fun i => i.val ≤ applications.val.length ∧ UniformPairsAt sorts.val columns.val common.val
      applications.val states.val i.val)
  · intro pair ⟨hi, hp⟩
    unfold sort_regular_automata.check_uniform_pairs_loop.body
    dsimp only
    split
    · have hidx : pair.val < applications.val.length := by scalar_tac
      have hpos : 0 < states.val := by
        by_contra hn
        have hz : states.val = 0 := by omega
        rw [hshape, hz] at hidx
        exact Nat.not_lt_zero _ hidx
      step with Usize.div_spec pair (y := states) (Nat.ne_of_gt hpos) as ⟨left, hleft⟩
      step with Usize.rem_spec pair (y := states) (Nat.ne_of_gt hpos) as ⟨right, hright⟩
      have hl : left.val < states.val := by
        rw [hleft]
        exact (Nat.div_lt_iff_lt_mul hpos).mpr (hshape ▸ hidx)
      have hr : right.val < states.val := by rw [hright]; exact Nat.mod_lt _ hpos
      step with Slice.index_usize_spec applications pair hidx as ⟨result, hresult⟩
      have hmem : result ∈ applications.val := by rw [hresult]; exact List.getElem_mem hidx
      step with check_uniform_columns_spec sorts columns common left right result hc hu hm hul hl hr
        (hbound result hmem) as ⟨out, hout⟩
      split
      · rename_i ht
        have hrel := hout ht
        rw [hleft, hright] at hrel
        step with Usize.add_spec (x := pair) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
        have hn : next.val = pair.val + 1 := hnext
        refine ⟨by omega, ?_, by omega⟩
        intro index hchecked
        by_cases he : index = pair.val
        · subst index
          exact ⟨result, (List.getElem?_eq_getElem hidx).trans (congrArg some hresult.symm), hrel⟩
        · exact hp index (by omega)
      · exact (WP.spec_ok _).mpr (by simp)
    · have he : pair.val = applications.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (fun _ => he ▸ hp)
  · exact ⟨hi, hp⟩

theorem check_uniform_pairs_spec (sorts : Slice Decl) (columns : Slice Column) (common : Slice CommonColumn)
    (applications : Slice Usize) (states : Usize)
    (hc : columns.val.length = sorts.val.length) (hu : common.val.length = sorts.val.length)
    (hm : MemberLengths columns.val states.val) (hul : UniformLengths common.val states.val)
    (hshape : applications.val.length = states.val * states.val)
    (hbound : ∀ result ∈ applications.val, result.val < states.val) :
    sort_regular_automata.check_uniform_pairs sorts columns common applications states ⦃ out =>
      out = true → UniformPairsAt sorts.val columns.val common.val applications.val states.val
        applications.val.length ⦄ := by
  unfold sort_regular_automata.check_uniform_pairs
  exact check_uniform_pairs_loop_spec sorts columns common applications states 0#usize hc hu hm hul hshape
    hbound (by simp) (by simp [UniformPairsAt])


def keysOf (decl : Decl) : List Exclusion :=
  (decl.default.map fun row => row.excluded.val).getD []

def ExclusionCount (sorts : List Decl) : Nat := (sorts.map fun row => (keysOf row).length).sum

def KeyRows (decl : Decl) (symbols : List SymbolRow) (limit largest : Nat) : Prop :=
  ∀ key ∈ keysOf decl, key.2.val ≤ largest ∧ key.2.val < limit ∧ ∃ row ∈ symbols, row.symbol = key.1

def KeysResult (decl : Decl) (symbols : List SymbolRow) (work limit : Nat) :
    core.result.Result (Usize × Usize) sort_automata.CheckError → Prop
  | .Ok (remaining, largest) => remaining.val + (keysOf decl).length = work ∧
      (largest.val = 0 ∨ largest.val < limit) ∧ KeyRows decl symbols limit largest.val
  | .Err _ => True

theorem check_exclusions_spec (decl : Decl) (symbols : Slice SymbolRow) (work limit : Usize) :
    sort_regular_automata.check_exclusions decl symbols work limit ⦃ result =>
      KeysResult decl symbols.val work.val limit.val result ⦄ := by
  unfold sort_regular_automata.check_exclusions
  cases h : decl.default with
  | none => exact (WP.spec_ok _).mpr (by simp [KeysResult, KeyRows, keysOf, h])
  | some row =>
    dsimp only
    split
    · exact (WP.spec_ok _).mpr trivial
    · rename_i hlimit
      have hroom := no_larger row.excluded.deref.len work hlimit
      step with exclusion_bound_spec row.excluded.deref symbols limit as ⟨bound, hbound⟩
      cases bound with
      | none => exact (WP.spec_ok _).mpr trivial
      | some largest =>
        have hc := hbound largest rfl
        step with Usize.sub_spec (x := work) (y := row.excluded.deref.len) hroom as ⟨remaining, hremaining⟩
        have he : (keysOf decl).length = row.excluded.deref.len.val := by simp [keysOf, h, Vec.deref]
        refine ⟨by rw [he]; omega, ?_, ?_⟩
        · rcases hc.maximum with hz | ⟨key, hkey, he⟩
          · exact Or.inl hz
          · exact Or.inr (he ▸ (hc.rows key hkey).2.1)
        · simpa only [KeyRows, keysOf, h, Option.map_some, Option.getD_some, Vec.deref, Slice.from_val]
            using hc.rows

structure ColumnChecks (candidate : Candidate) (limit largest : Nat) (decl : Decl)
    (column : Column) (common : CommonColumn) : Prop where
  width : column.passed.val.length = candidate.shapes.val.length * decl.cases.val.length
  members : column.member.val.length = candidate.shapes.val.length
  uniform : common.uniform.val.length = candidate.shapes.val.length
  cases : ∀ row ∈ decl.cases.val, row.children.val.length ≤ largest ∧ row.children.val.length < limit ∧
    ∃ sym ∈ candidate.symbols.val, sym.symbol = row.constructor
  keys : KeyRows decl candidate.symbols.val limit largest
  atoms : AtomsAt decl.cases.val candidate.symbols.val candidate.shapes.val column.passed.val candidate.default
  uniformAtoms : UniformAtoms candidate.symbols.val candidate.default common.uniform.val
  reads : ∀ state < candidate.shapes.val.length, MemberReadAt decl candidate.symbols.val candidate.shapes.val
    column.passed.val common.uniform.val column.member.val state

private theorem ColumnChecks.mono {candidate : Candidate} {limit low high : Nat}
    {decl : Decl} {col : Column} {common : CommonColumn}
    (h : ColumnChecks candidate limit low decl col common) (hle : low ≤ high) :
    ColumnChecks candidate limit high decl col common :=
  ⟨h.width, h.members, h.uniform, fun row hr => let hc := h.cases row hr; ⟨hc.1.trans hle, hc.2⟩,
    fun key hk => let hc := h.keys key hk; ⟨hc.1.trans hle, hc.2⟩, h.atoms, h.uniformAtoms, h.reads⟩

def CheckedColumns (sorts : List Decl) (candidate : Candidate) (common : List CommonColumn)
    (limit largest checked : Nat) : Prop :=
  ∀ i (hi : i < sorts.length), i < checked →
    ∃ col uniform, candidate.columns.val[i]? = some col ∧ common[i]? = some uniform ∧
      ColumnChecks candidate limit largest sorts[i] col uniform

theorem columns_layout {sorts : List Decl} {candidate : Candidate} {common : List CommonColumn}
    {limit largest : Nat} (h : CheckedColumns sorts candidate common limit largest sorts.length) :
    ColumnsLayout sorts candidate := by
  intro i hi
  obtain ⟨col, uniform, hcol, hUniform, hc⟩ := h i hi hi
  exact ⟨col, hcol, hc.width⟩

private theorem member_lengths {sorts : List Decl} {candidate : Candidate} {common : List CommonColumn}
    {limit largest : Nat} (hwidth : candidate.columns.val.length = sorts.length)
    (h : CheckedColumns sorts candidate common limit largest sorts.length) :
    MemberLengths candidate.columns.val candidate.shapes.val.length := by
  intro col hcol
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hcol
  have hs : i < sorts.length := hwidth ▸ hi
  obtain ⟨column, common, hcolumn, _, hc⟩ := h i hs hs
  rw [List.getElem?_eq_getElem hi, he] at hcolumn
  obtain rfl := Option.some.inj hcolumn
  exact hc.members

private theorem uniform_lengths {sorts : List Decl} {candidate : Candidate} {common : List CommonColumn}
    {limit largest : Nat} (hwidth : common.length = sorts.length)
    (h : CheckedColumns sorts candidate common limit largest sorts.length) :
    UniformLengths common candidate.shapes.val.length := by
  intro uniform hmem
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hmem
  have hs : i < sorts.length := hwidth ▸ hi
  obtain ⟨column, uniform', _, hUniform, hc⟩ := h i hs hs
  rw [List.getElem?_eq_getElem hi, he] at hUniform
  obtain rfl := Option.some.inj hUniform
  exact hc.uniform

def ColumnsResult (sorts : List Decl) (candidate : Candidate) (common : List CommonColumn)
    (limit cases keys : Nat) : core.result.Result Usize sort_automata.CheckError → Prop
  | .Ok largest => (largest.val = 0 ∨ largest.val < limit) ∧
    SortMutualAutomata.CaseCount sorts ≤ cases ∧ ExclusionCount sorts ≤ keys ∧
      CheckedColumns sorts candidate common limit largest.val sorts.length
  | .Err _ => True

private theorem max_bound {a b limit : Nat} (ha : a = 0 ∨ a < limit) (hb : b = 0 ∨ b < limit) :
    max a b = 0 ∨ max a b < limit := by
  by_cases h : a ≤ b
  · rwa [max_eq_right h]
  · rwa [max_eq_left (Nat.le_of_not_ge h)]

private theorem max_cases_bound {cases : List Case} {symbols : List SymbolRow} {limit largest : Nat}
    (h : Coverage cases symbols limit largest) : largest = 0 ∨ largest < limit := by
  rcases h.maximum with hz | ⟨row, hr, he⟩
  · exact Or.inl hz
  · exact Or.inr (he ▸ (h.rows row hr).2.1)

private theorem residual_spec {α : Type} (error : sort_automata.CheckError) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α
      (core.convert.FromSame sort_automata.CheckError) (.Err error) ⦃ result => result = .Err error ⦄ :=
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
    α (core.convert.FromSame sort_automata.CheckError) error error rfl

private theorem check_columns_loop_spec (sorts : Slice Decl) (candidate : Candidate) (common : Slice CommonColumn)
    (cases keys cap largest index : Usize) (caseBudget keyBudget : Nat)
    (hcols : candidate.columns.val.length = sorts.val.length)
    (hcommon : common.val.length = sorts.val.length)
    (hshape : candidate.shapes.val.length = candidate.accepting.val.length)
    (hv : TreeAutomataNative.Valid (TableOf candidate))
    (hi : index.val ≤ sorts.val.length) (hmax : largest.val = 0 ∨ largest.val < cap.val)
    (hcases : cases.val + SortMutualAutomata.CaseCount (sorts.val.take index.val) = caseBudget)
    (hkeys : keys.val + ExclusionCount (sorts.val.take index.val) = keyBudget)
    (hp : CheckedColumns sorts.val candidate common.val cap.val largest.val index.val) :
    sort_regular_automata.check_columns_loop sorts candidate.columns common candidate.symbols
      candidate.shapes candidate.default cases keys cap largest index ⦃ result =>
        ColumnsResult sorts.val candidate common.val cap.val caseBudget keyBudget result ⦄ := by
  unfold sort_regular_automata.check_columns_loop
  apply loop.spec_decr_nat (fun s : Usize × Usize × Usize × Usize => sorts.val.length - s.2.2.2.val)
    (fun s => s.2.2.2.val ≤ sorts.val.length ∧ (s.2.2.1.val = 0 ∨ s.2.2.1.val < cap.val) ∧
      s.1.val + SortMutualAutomata.CaseCount (sorts.val.take s.2.2.2.val) = caseBudget ∧
      s.2.1.val + ExclusionCount (sorts.val.take s.2.2.2.val) = keyBudget ∧
      CheckedColumns sorts.val candidate common.val cap.val s.2.2.1.val s.2.2.2.val)
  · rintro ⟨cases, keys, largest, index⟩ ⟨hi, hmax, hcases, hkeys, hp⟩
    unfold sort_regular_automata.check_columns_loop.body
    dsimp only
    split
    · have hidx : index.val < sorts.val.length := by scalar_tac
      step with Slice.index_usize_spec sorts index hidx as ⟨decl, hdecl⟩
      split
      · exact (WP.spec_ok _).mpr trivial
      · rename_i hguard
        have hcaseRoom := no_larger decl.cases.deref.len cases hguard
        step with Usize.sub_spec (x := cases) (y := decl.cases.deref.len) hcaseRoom as ⟨caseRest, hcaseRest⟩
        step with SortAutomataNative.arity_bound_spec decl.cases.deref candidate.symbols cap as ⟨bound, hb⟩
        cases bound with
        | none => exact (WP.spec_ok _).mpr trivial
        | some caseMax =>
          have hcaseMax := hb caseMax rfl
          step with max_arity_spec largest caseMax as ⟨intermediate, hintermediate⟩
          step with check_exclusions_spec decl candidate.symbols keys cap as ⟨excluded, hexcluded⟩
          cases excluded with
          | Err error =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
            step with residual_spec (α := Usize) error as ⟨res, hres⟩
            subst res
            trivial
          | Ok summary =>
            obtain ⟨keyRest, keyMax⟩ := summary
            obtain ⟨hkeyRest, hkeyMax, hk⟩ := hexcluded
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
            step with max_arity_spec intermediate keyMax as ⟨newMax, hnewMax⟩
            have hcoli : index.val < candidate.columns.val.length := hcols.symm ▸ hidx
            have huni : index.val < common.val.length := hcommon.symm ▸ hidx
            step with Slice.index_usize_spec candidate.columns index hcoli as ⟨col, hcol⟩
            step with Slice.index_usize_spec common index huni as ⟨uniform, hunif⟩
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
                · rename_i hmember
                  split
                  · exact (WP.spec_ok _).mpr trivial
                  · rename_i hUniform
                    have hpv : col.passed.deref.val = col.passed.val := by simp [Vec.deref]
                    have hmv : col.member.deref.val = col.member.val := by simp [Vec.deref]
                    have huv : uniform.uniform.deref.val = uniform.uniform.val := by simp [Vec.deref]
                    have hcv : decl.cases.deref.val = decl.cases.val := by simp [Vec.deref]
                    have hmaskLen : col.passed.deref.val.length =
                        candidate.shapes.val.length * decl.cases.deref.val.length := by
                      rw [hpv]
                      exact (congrArg UScalar.val (scalar_eq_of_not_bne hmask)).trans hmul.2.1
                    have hmemberLen : col.member.deref.val.length = candidate.shapes.val.length := by
                      rw [hmv]
                      exact congrArg UScalar.val (scalar_eq_of_not_bne hmember)
                    have hUniformLen : uniform.uniform.deref.val.length = candidate.shapes.val.length :=
                      congrArg UScalar.val (scalar_eq_of_not_bne hUniform)
                    have hsym : ∀ row ∈ candidate.symbols.val, row.destination.val < candidate.shapes.val.length := by
                      intro row hm
                      rw [hshape]
                      exact hv.symbols.bounds row hm
                    have hd : candidate.default.val < candidate.shapes.val.length := by
                      rw [hshape]
                      exact hv.default
                    step with SortAutomataNative.check_atoms_spec decl.cases.deref candidate.symbols candidate.shapes
                      col.passed.deref candidate.default hmaskLen hsym hd as ⟨atoms, hatoms⟩
                    split
                    · rename_i hA
                      step with check_uniform_atoms_spec candidate.symbols candidate.default uniform.uniform.deref
                        (by simpa only [hUniformLen] using hsym) (by simpa only [hUniformLen] using hd)
                        as ⟨uniformAtoms, huniformAtoms⟩
                      split
                      · rename_i hU
                        have hwidth : col.passed.deref.val.length = candidate.shapes.val.length * decl.cases.val.length := by
                          simpa only [hcv] using hmaskLen
                        step with check_members_spec decl candidate.symbols candidate.shapes col.passed.deref
                          uniform.uniform.deref col.member.deref hwidth hUniformLen hmemberLen as ⟨reads, hreads⟩
                        split
                        · rename_i hR
                          step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
                          have hn : next.val = index.val + 1 := hnext
                          have holdBound : largest.val ≤ newMax.val := by
                            rw [hnewMax, hintermediate]
                            exact (le_max_left _ _).trans (le_max_left _ _)
                          have hlocalBound : caseMax.val ≤ newMax.val := by
                            rw [hnewMax, hintermediate]
                            exact (le_max_right _ _).trans (le_max_left _ _)
                          have hkeyBound : keyMax.val ≤ newMax.val := by rw [hnewMax]; exact le_max_right _ _
                          have hcert : ColumnChecks candidate cap.val newMax.val decl col uniform := by
                            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                            · simpa only [hpv] using hwidth
                            · simpa only [hmv] using hmemberLen
                            · simpa only [huv] using hUniformLen
                            · intro row hr
                              have hb := hcaseMax.rows row (hcv.symm ▸ hr)
                              exact ⟨hb.1.trans hlocalBound, hb.2⟩
                            · intro key hkey
                              have hb := hk key hkey
                              exact ⟨hb.1.trans hkeyBound, hb.2⟩
                            · simpa only [hpv, hcv] using hatoms hA
                            · simpa only [huv] using huniformAtoms hU
                            · simpa only [hpv, huv, hmv] using hreads hR
                          refine ⟨by omega, ?_, ?_, ?_, ?_, by omega⟩
                          · rw [hnewMax, hintermediate]
                            exact max_bound (max_bound hmax (max_cases_bound hcaseMax)) hkeyMax
                          · change cases.val + SortMutualAutomata.CaseCount (sorts.val.take index.val) = caseBudget at hcases
                            rw [hn, List.take_succ_eq_append_getElem hidx, ← hdecl]
                            have he : SortMutualAutomata.CaseCount (sorts.val.take index.val ++ [decl]) =
                                SortMutualAutomata.CaseCount (sorts.val.take index.val) + decl.cases.val.length := by
                              simp [SortMutualAutomata.CaseCount]
                            rw [he]
                            have hr : caseRest.val = cases.val - decl.cases.val.length := by rw [← hcv]; exact hcaseRest
                            have hroom : decl.cases.val.length ≤ cases.val := by rw [← hcv]; exact hcaseRoom
                            omega
                          · change keys.val + ExclusionCount (sorts.val.take index.val) = keyBudget at hkeys
                            rw [hn, List.take_succ_eq_append_getElem hidx, ← hdecl]
                            have he : ExclusionCount (sorts.val.take index.val ++ [decl]) =
                                ExclusionCount (sorts.val.take index.val) + (keysOf decl).length := by simp [ExclusionCount]
                            rw [he]
                            omega
                          · intro i hi hchecked
                            by_cases hd : i = index.val
                            · subst i
                              exact ⟨col, uniform, (List.getElem?_eq_getElem hcoli).trans (congrArg some hcol.symm),
                                (List.getElem?_eq_getElem huni).trans (congrArg some hunif.symm), hdecl ▸ hcert⟩
                            · change i < next.val at hchecked
                              rw [hn] at hchecked
                              have hi' : i < index.val := by omega
                              obtain ⟨previous, previousUniform, hprevious, hprevUniform, hprev⟩ := hp i hi hi'
                              exact ⟨previous, previousUniform, hprevious, hprevUniform, hprev.mono holdBound⟩
                        · exact (WP.spec_ok _).mpr trivial
                      · exact (WP.spec_ok _).mpr trivial
                    · exact (WP.spec_ok _).mpr trivial
    · have he : index.val = sorts.val.length := by scalar_tac
      rw [he, List.take_length] at hcases hkeys
      exact (WP.spec_ok _).mpr ⟨hmax, by omega, by omega, he ▸ hp⟩
  · exact ⟨hi, hmax, hcases, hkeys, hp⟩

theorem check_columns_spec (sorts : Slice Decl) (candidate : Candidate) (common : Slice CommonColumn)
    (cases keys cap : Usize) (hcols : candidate.columns.val.length = sorts.val.length)
    (hcommon : common.val.length = sorts.val.length)
    (hshape : candidate.shapes.val.length = candidate.accepting.val.length)
    (hv : TreeAutomataNative.Valid (TableOf candidate)) :
    sort_regular_automata.check_columns sorts candidate.columns common candidate.symbols candidate.shapes
      candidate.default cases keys cap ⦃ result =>
        ColumnsResult sorts.val candidate common.val cap.val cases.val keys.val result ⦄ := by
  unfold sort_regular_automata.check_columns
  exact check_columns_loop_spec sorts candidate common cases keys cap 0#usize 0#usize cases.val keys.val
    hcols hcommon hshape hv (by simp) (by simp) (by simp [SortMutualAutomata.CaseCount])
    (by simp [ExclusionCount]) (by simp [CheckedColumns])


structure TableChecks (sorts : List Decl) (candidate : Candidate) (common : List CommonColumn)
    (query : U32) (limit largest : Nat) : Prop where
  valid : TreeAutomataNative.Valid (TableOf candidate)
  nonempty : 0 < sorts.length
  width : candidate.shapes.val.length = candidate.accepting.val.length
  columnsWidth : candidate.columns.val.length = sorts.length
  commonWidth : common.length = sorts.length
  columns : CheckedColumns sorts candidate common limit largest sorts.length
  explicitPairs : PairsAt sorts candidate (largest + 1) candidate.applications.val.length
  uniformPairs : UniformPairsAt sorts candidate.columns.val common candidate.applications.val
    candidate.shapes.val.length candidate.applications.val.length
  accepting : ResultAt sorts candidate query

def CheckedAt (sorts : List Decl) (candidate : Candidate) (common : List CommonColumn) (query : U32)
    (limits : sort_regular_automata.Limits) :
    core.result.Result TreeAutomataNative.Machine sort_automata.CheckError → Prop
  | .Ok machine => ∃ largest, machine = TableOf candidate ∧
      SortMutualAutomata.CaseCount sorts ≤ limits.cases.val ∧ ExclusionCount sorts ≤ limits.exclusions.val ∧
      sorts.length ≤ limits.declarations.val ∧ candidate.applications.val.length ≤ limits.pairs.val ∧
      TableChecks sorts candidate common query limits.arity.val largest
  | .Err _ => True

private theorem arity_room (cap largest : Usize) (h : largest.val = 0 ∨ largest.val < cap.val) :
    largest.val + (1#usize).val ≤ Usize.max := by
  rcases h with hz | hlt <;> scalar_tac

theorem check_spec (sorts : Slice Decl) (query : U32) (candidate : Candidate) (common : Slice CommonColumn)
    (limits : sort_regular_automata.Limits) :
    sort_regular_automata.check sorts query candidate common limits ⦃ result =>
      CheckedAt sorts.val candidate common.val query limits result ⦄ := by
  unfold sort_regular_automata.check
  step with core.slice.Slice.is_empty_spec sorts as ⟨empty, hempty⟩
  split
  · exact (WP.spec_ok _).mpr trivial
  · rename_i hNonempty
    have hne : 0 < sorts.val.length := by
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
          have hcolsWidth : candidate.columns.val.length = sorts.val.length :=
            congrArg UScalar.val (scalar_eq_of_not_bne hCols)
          split
          · exact (WP.spec_ok _).mpr trivial
          · rename_i hCommon
            have hcommonWidth : common.val.length = sorts.val.length :=
              congrArg UScalar.val (scalar_eq_of_not_bne hCommon)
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
                obtain ⟨hmachine, hv⟩ := hvalidated
                subst machine
                step with check_columns_spec sorts candidate common limits.cases limits.exclusions limits.arity
                  hcolsWidth hcommonWidth hshape hv as ⟨columns, hcolumns⟩
                cases columns with
                | Err error =>
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                  refine WP.spec_mono (residual_spec error) ?_
                  rintro _ rfl
                  trivial
                | Ok largest =>
                  obtain ⟨hupper, hcases, hkeys, hcols⟩ := hcolumns
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
                  have hMem := member_lengths hcolsWidth hcols
                  have hUniform := uniform_lengths hcommonWidth hcols
                  step with SortMutualAutomata.member_column_spec sorts candidate.columns query hcolsWidth
                    as ⟨selected, pos, hpos, hsel⟩
                  have hlen (member : Slice Bool) (h : selected = some member) :
                      member.val.length = candidate.accepting.val.length := by
                    rw [hsel] at h
                    cases he : candidate.columns.val[pos.val]? with
                    | none => simp [he] at h
                    | some col =>
                      rw [he] at h
                      obtain rfl := Option.some.inj h
                      have hcol := hMem col (List.mem_of_getElem? he)
                      simpa only [Vec.deref, Slice.from_val, hshape] using hcol
                  step with SortMutualAutomata.check_query_spec candidate.accepting selected hlen as ⟨qvalid, hq⟩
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
                    step with SortMutualAutomata.check_pairs_layout_spec sorts candidate overflow hcolsWidth
                      (columns_layout hcols) hMem hpairShape hpairValid as ⟨pairs, hpairs⟩
                    split
                    · rename_i hP
                      step with check_uniform_pairs_spec sorts candidate.columns common candidate.applications
                        candidate.shapes.len hcolsWidth hcommonWidth hMem hUniform hpairShape hpairValid
                        as ⟨uniformPairs, huniformPairs⟩
                      split
                      · rename_i hU
                        have hO : overflow.val = largest.val + 1 := hoverflow
                        refine (WP.spec_ok _).mpr ⟨largest.val, rfl, hcases, hkeys, hsortBudget, hpairBudget,
                          hv, hne, hshape, hcolsWidth, hcommonWidth, hcols, hO ▸ hpairs hP, huniformPairs hU, ?_⟩
                        intro state hstate
                        refine (hq hQ state (hshape ▸ hstate)).trans ?_
                        rw [hsel, SortMutualAutomata.selected_correct, SortMutualAutomata.admittance_at hpos]
                      · exact (WP.spec_ok _).mpr trivial
                    · exact (WP.spec_ok _).mpr trivial
                  · exact (WP.spec_ok _).mpr trivial


open RwLog.Optimized.SortAutomata (groundSpine groundSpine_eq PrefixOK)

def UniformSource (nm : Option Nat → Sym) (S : Sorts) (demand : Option U32) (args : List GTerm) : Prop :=
  ∀ key term, demand = some key → term ∈ args → S.Mem (symbol nm key) term

def FullEncoded (nm : Option Nat → Sym) (sorts : List Decl) (candidate : Candidate) (common : List CommonColumn)
    (overflow state : Nat) (term : GTerm) : Prop :=
  SortMutualAutomata.Encoded nm sorts candidate overflow state term ∧
  ∀ i (hi : i < sorts.length) col, common[i]? = some col →
    (UniformFlag col.uniform.val state ↔ UniformSource nm (decoded nm sorts) (required sorts[i]) (groundSpine term).2)

private def decodeKey (nm : Option Nat → Sym) (key : Exclusion) : Sym × Nat :=
  (symbol nm key.1, key.2.val)

private def decodeRest (nm : Option Nat → Sym) (row : sort_decision.DefaultCase) :
    List (Sym × Nat) × Option Name :=
  (row.excluded.val.map (decodeKey nm), row.child_sort.map (symbol nm))

private theorem selected_exact (hnm : Function.Injective nm) (candidate : Candidate) {limit largest : Nat}
    {decl : Decl} {column : Column} {common : CommonColumn} (hc : ColumnChecks candidate limit largest decl column common)
    (shape : sort_automata.Shape) (head : Sym) (arity : Nat)
    (hroot : (rootOf candidate.symbols.val shape).map (symbol nm) =
      (if head ∈ knownHeads nm candidate then some head else none))
    (harity : shape.arity.val = min arity (largest + 1)) :
    (decodeDeclaration nm decl).2.caseOf head arity =
      (selectedIndex decl.cases.val (rootOf candidate.symbols.val shape) shape.arity).bind
        fun pos => (decl.cases.val[pos]?).map fun c => (decodeCase nm c).2 := by
  cases hr : rootOf candidate.symbols.val shape with
  | none =>
    rw [hr] at hroot
    have hn : head ∉ knownHeads nm candidate := by intro hm; simp [hm] at hroot
    cases he : (decodeDeclaration nm decl).2.caseOf head arity with
    | none => rfl
    | some requirements =>
      obtain ⟨row, hrow, he, _⟩ := SortMutualAutomata.case_found decl he
      obtain ⟨_, _, code, hcode, hkey⟩ := hc.cases row hrow
      exact (hn (List.mem_toFinset.mpr (List.mem_map.mpr ⟨code, hcode, by rw [hkey, he]⟩))).elim
  | some code =>
    rw [hr] at hroot
    have hh : symbol nm code = head := by
      by_cases hp : head ∈ knownHeads nm candidate
      · simpa [hp] using hroot
      · simp [hp] at hroot
    obtain ⟨chosen, hchosen⟩ := WP.spec_exists
      (SortAutomataNative.case_position_spec decl.cases.deref code shape.arity)
    have hderef : decl.cases.deref.val = decl.cases.val := by simp [Vec.deref]
    rw [hderef] at hchosen
    have he := SortAutomataNative.case_position_source hnm hchosen
    rw [hh, harity] at he
    change (decodeDeclaration nm decl).2.caseOf head (min arity (largest + 1)) = _ at he
    rw [SortMutualAutomata.case_overflow decl (fun row hm => (hc.cases row hm).1) head arity] at he
    rw [selectedIndex, Option.bind_some, first_index hchosen]
    by_cases hi : chosen.val < decl.cases.val.length
    · simpa only [ite_eq_left hi, Option.bind_some] using he
    · rw [ite_eq_right hi]
      rw [List.getElem?_eq_none (Nat.le_of_not_gt hi)] at he
      exact he

private theorem selected_lt {cases : List Case} {root : Option U32} {arity : Usize} {i : Nat}
    (h : selectedIndex cases root arity = some i) : i < cases.length := by
  cases root with
  | none => simp [selectedIndex] at h
  | some code =>
    obtain ⟨hi, _, _⟩ := List.findIdx?_eq_some_iff_getElem.mp h
    exact hi

private theorem allowed_exact (hnm : Function.Injective nm) (candidate : Candidate) {limit largest : Nat}
    {decl : Decl} (hkeys : KeyRows decl candidate.symbols.val limit largest)
    (shape : sort_automata.Shape) (head : Sym) (arity : Nat)
    (hroot : (rootOf candidate.symbols.val shape).map (symbol nm) =
      (if head ∈ knownHeads nm candidate then some head else none))
    (harity : shape.arity.val = min arity (largest + 1)) :
    AllowedAt (keysOf decl) (rootOf candidate.symbols.val shape) shape.arity ↔
      (head, arity) ∉ (keysOf decl).map (decodeKey nm) := by
  have hTracked (key) (hk : key ∈ keysOf decl) :
      symbol nm key.1 ∈ knownHeads nm candidate := by
    obtain ⟨_, _, row, hrow, he⟩ := hkeys key hk
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨row, hrow, by rw [he]⟩)
  cases hr : rootOf candidate.symbols.val shape with
  | none =>
    rw [hr] at hroot
    have hu : head ∉ knownHeads nm candidate := by intro hm; simp [hm] at hroot
    have hnone : (head, arity) ∉ (keysOf decl).map (decodeKey nm) := by
      intro hm
      obtain ⟨key, hk, he⟩ := List.mem_map.mp hm
      have he' : symbol nm key.1 = head := congrArg Prod.fst he
      exact hu (he' ▸ hTracked key hk)
    simp [AllowedAt, hnone]
  | some code =>
    rw [hr] at hroot
    have hh : symbol nm code = head := by
      by_cases hp : head ∈ knownHeads nm candidate
      · simpa [hp] using hroot
      · simp [hp] at hroot
    simp only [AllowedAt, Option.some.injEq, forall_eq']
    constructor
    · intro hnot hmem
      obtain ⟨key, hk, he⟩ := List.mem_map.mp hmem
      have hkey : key.1 = code :=
        UScalar.eq_of_val_eq (Option.some.inj (hnm ((congrArg Prod.fst he).trans hh.symm)))
      have hn : key.2.val = arity := congrArg Prod.snd he
      have hb := (hkeys key hk).1
      have hmin : min arity (largest + 1) = arity := Nat.min_eq_left (by omega)
      have hs : key.2 = shape.arity := UScalar.eq_of_val_eq (hn.trans (harity.trans hmin).symm)
      have hmatch : key = (code, shape.arity) := Prod.ext hkey hs
      exact hnot (hmatch ▸ hk)
    · intro hnot hmem
      have hb := (hkeys (code, shape.arity) hmem).1
      change shape.arity.val ≤ largest at hb
      have hlen : shape.arity.val = arity := by
        by_cases hm : arity ≤ largest + 1
        · exact harity.trans (Nat.min_eq_left hm)
        · rw [Nat.min_eq_right (by omega)] at harity
          omega
      exact hnot (List.mem_map.mpr ⟨_, hmem, Prod.ext hh hlen⟩)

private def SourceReads (S : Sorts) (decl : SortDef) (head : Sym) (args : List GTerm) : Prop :=
  match decl.caseOf head args.length with
  | some req => PrefixOK S req args
  | none => ∃ keys requirement, decl.rest = some (keys, requirement) ∧ (head, args.length) ∉ keys ∧
      ∀ key term, requirement = some key → term ∈ args → S.Mem key term

private theorem source_reads_iff {S : Sorts} {key : Name} {decl : SortDef} {term : GTerm}
    (hd : S.lookup key = some decl) : S.Mem key term ↔ SourceReads S decl (groundSpine term).1 (groundSpine term).2 := by
  constructor
  · intro ht
    cases ht with
    | case hd' hsp hcase hargs =>
      rw [hd] at hd'
      obtain rfl := Option.some.inj hd'
      rw [groundSpine_eq] at hsp
      rw [congrArg Prod.fst (Option.some.inj hsp), congrArg Prod.snd (Option.some.inj hsp)]
      simpa only [SourceReads, hcase, PrefixOK] using hargs
    | rest hd' hsp hcase hrest hkey hargs =>
      rw [hd] at hd'
      obtain rfl := Option.some.inj hd'
      rw [groundSpine_eq] at hsp
      rw [congrArg Prod.fst (Option.some.inj hsp), congrArg Prod.snd (Option.some.inj hsp)]
      exact (show SourceReads S _ _ _ from by
        rw [SourceReads, hcase]
        exact ⟨_, _, hrest, hkey, hargs⟩)
  · intro ht
    cases he : decl.caseOf (groundSpine term).1 (groundSpine term).2.length with
    | some req =>
      exact .case hd (groundSpine_eq term) he (by simpa only [SourceReads, he, PrefixOK] using ht)
    | none =>
      simp only [SourceReads, he] at ht
      obtain ⟨keys, common, hrest, allowed, hargs⟩ := ht
      exact .rest hd (groundSpine_eq term) he hrest allowed hargs

private theorem uniform_exact (nm : Option Nat → Sym) (S : Sorts) (row : sort_decision.DefaultCase)
    (args : List GTerm) (flag : Prop)
    (h : flag ↔ UniformSource nm S row.child_sort args) :
    row.child_sort = none ∨ flag ↔
      ∀ key term, row.child_sort.map (symbol nm) = some key → term ∈ args → S.Mem key term := by
  cases he : row.child_sort with
  | none => simp
  | some code =>
    rw [he] at h
    constructor
    · intro hf key term hkey hterm
      rcases hf with hfalse | htrue
      · cases hfalse
      · have hkey' : symbol nm code = key := Option.some.inj hkey
        exact hkey' ▸ h.mp htrue code term rfl hterm
    · intro hread
      apply Or.inr
      apply h.mpr
      intro key term hkey hterm
      obtain rfl := Option.some.inj hkey
      exact hread (symbol nm code) term rfl hterm

private theorem default_exact (hnm : Function.Injective nm) (sorts : List Decl) (candidate : Candidate)
    {decl : Decl} {limit largest : Nat} (hkeys : KeyRows decl candidate.symbols.val limit largest)
    (shape : sort_automata.Shape) (head : Sym) (args : List GTerm) (flag : Prop)
    (hroot : (rootOf candidate.symbols.val shape).map (symbol nm) =
      (if head ∈ knownHeads nm candidate then some head else none))
    (harity : shape.arity.val = min args.length (largest + 1))
    (huniform : flag ↔ UniformSource nm (decoded nm sorts) (required decl) args) :
    DefaultAllows decl (rootOf candidate.symbols.val shape) shape.arity flag ↔
      ∃ keys requirement, (decodeDeclaration nm decl).2.rest = some (keys, requirement) ∧
        (head, args.length) ∉ keys ∧
        ∀ key term, requirement = some key → term ∈ args → (decoded nm sorts).Mem key term := by
  have hr : (decodeDeclaration nm decl).2.rest = decl.default.map (decodeRest nm) := rfl
  rw [hr]
  cases hd : decl.default with
  | none => simp [DefaultAllows, hd]
  | some row =>
    have hAllowed := allowed_exact hnm candidate hkeys shape head args.length hroot harity
    have hkeys : keysOf decl = row.excluded.val := by simp [keysOf, hd]
    rw [hkeys] at hAllowed
    have hDemand : required decl = row.child_sort := by simp [required, hd]
    rw [hDemand] at huniform
    have hCommon := uniform_exact nm (decoded nm sorts) row args flag huniform
    simp only [DefaultAllows, hd, Option.map_some, Option.some.injEq, decodeRest, Prod.mk.injEq]
    constructor
    · rintro ⟨_, rfl, hallow, hcommon⟩
      exact ⟨_, _, ⟨rfl, rfl⟩, hAllowed.mp hallow, hCommon.mp hcommon⟩
    · rintro ⟨_, _, ⟨rfl, rfl⟩, hallow, hcommon⟩
      exact ⟨row, rfl, hAllowed.mpr hallow, hCommon.mpr hcommon⟩

theorem admits_exact (hnm : Function.Injective nm) (sorts : Slice Decl) (candidate : Candidate)
    (common : List CommonColumn) {limit largest state : Nat}
    (hwidth : candidate.columns.val.length = sorts.val.length)
    (hcols : CheckedColumns sorts.val candidate common limit largest sorts.val.length) (key : U32) (term : GTerm)
    (hstate : state < candidate.shapes.val.length)
    (henc : FullEncoded nm sorts.val candidate common (largest + 1) state term) :
    Admits sorts.val candidate.columns.val key state ↔ (decoded nm sorts.val).Mem (symbol nm key) term := by
  obtain ⟨pos, hpos⟩ := WP.spec_exists (SortMutualAutomata.name_position_spec sorts key)
  have hl := SortMutualAutomata.source_lookup hnm hpos
  change (decoded nm sorts.val).lookup (symbol nm key) = _ at hl
  rw [SortMutualAutomata.admittance_at hpos]
  by_cases hi : pos.val < sorts.val.length
  · obtain ⟨column, uniform, hcolumn, huniform, hc⟩ := hcols pos.val hi hi
    rw [List.getElem?_eq_getElem hi] at hl
    rw [source_reads_iff hl]
    have hread := hc.reads state hstate
    obtain ⟨⟨shape, hshape, hroot, harity, hflags⟩, hCommon⟩ := henc
    change (rootOf candidate.symbols.val shape).map (symbol nm) = _ at hroot
    have hm : ColumnFlag candidate.columns.val pos.val state ↔
        Reads sorts.val[pos.val] candidate.symbols.val column.passed.val uniform.uniform.val shape state := by
      simp only [ColumnFlag, hcolumn, Option.some.injEq, MemberReadAt, hshape] at hread ⊢
      constructor
      · rintro ⟨_, rfl, h⟩
        obtain ⟨_, he, hgood⟩ := hread.mp h
        obtain rfl := he.symm
        exact hgood
      · intro h
        exact ⟨column, rfl, hread.mpr ⟨shape, rfl, h⟩⟩
    rw [hm]
    have hSelected := selected_exact hnm candidate hc shape (groundSpine term).1
      (groundSpine term).2.length hroot harity
    unfold Reads SourceReads
    rw [hSelected]
    cases he : selectedIndex sorts.val[pos.val].cases.val (rootOf candidate.symbols.val shape) shape.arity with
    | none =>
      exact default_exact hnm sorts.val candidate hc.keys shape _ _ _ hroot harity
        (hCommon pos.val hi uniform huniform)
    | some chosen =>
      have hj := selected_lt he
      simpa only [Option.bind_some, List.getElem?_eq_getElem hj, Option.map_some] using hflags pos.val
        hi column hcolumn chosen hj
  · have hn : sorts.val[pos.val]? = none := List.getElem?_eq_none (Nat.le_of_not_gt hi)
    have hc : candidate.columns.val[pos.val]? = none := List.getElem?_eq_none (by omega)
    rw [hn] at hl
    constructor
    · simp [ColumnFlag, hc]
    · intro hm
      cases hm with
      | case hlook _ _ _ => rw [hl] at hlook; cases hlook
      | rest hlook _ _ _ _ _ => rw [hl] at hlook; cases hlook


private theorem uniform_symbol (hnm : Function.Injective nm) (candidate : Candidate)
    (hv : TreeAutomataNative.Valid (TableOf candidate)) (uniform : List Bool)
    (hatoms : UniformAtoms candidate.symbols.val candidate.default uniform) (head : Sym) :
    UniformFlag uniform ((TreeAutomataNative.model nm (TableOf candidate) hv).symbol head).val := by
  let machine := TreeAutomataNative.model nm (TableOf candidate) hv
  by_cases hp : head ∈ knownHeads nm candidate
  · obtain ⟨row, hrow, hcode⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    have hs : (machine.symbol head).val = row.destination.val := by
      rw [← hcode]
      change ((TreeAutomataNative.model nm (TableOf candidate) hv).symbol (nm (some row.symbol.val))).val =
        row.destination.val
      rw [← TreeAutomataNative.symbol_model hnm (TableOf candidate) hv row.symbol]
      have hd : (candidate.symbols.val.map tree_automata.SymbolRow.symbol).Nodup := hv.symbols.distinct
      simp only [TreeAutomataNative.lookupSymbol, TableOf, SortMutualAutomata.find_symbol_row hd hrow]
      rfl
    change UniformFlag uniform (machine.symbol head).val
    rw [hs]
    exact hatoms.2 row hrow
  · have hp' : head ∉ machine.tracked := hp
    change UniformFlag uniform (machine.symbol head).val
    rw [machine.symbol_untracked hp']
    exact hatoms.1

private theorem encoded_symbol (hnm : Function.Injective nm) (sorts : List Decl) (candidate : Candidate)
    (common : List CommonColumn) {query : U32} {limit largest : Nat}
    (h : TableChecks sorts candidate common query limit largest) (head : Sym) :
    FullEncoded nm sorts candidate common (largest + 1)
      ((TreeAutomataNative.model nm (TableOf candidate) h.valid).symbol head).val (.sym head) := by
  refine ⟨SortMutualAutomata.encoded_symbol_of_atoms hnm sorts candidate h.valid h.nonempty h.columnsWidth ?_ head, ?_⟩
  · intro i hi col hcol
    obtain ⟨checked, uniform, hchecked, huniform, hc⟩ := h.columns i hi hi
    rw [hcol] at hchecked
    obtain rfl := Option.some.inj hchecked
    exact hc.atoms
  · intro i hi uniform huniform
    obtain ⟨checked, other, hchecked, hother, hc⟩ := h.columns i hi hi
    rw [huniform] at hother
    obtain rfl := Option.some.inj hother
    refine ⟨?_, fun _ => uniform_symbol hnm candidate h.valid uniform.uniform.val hc.uniformAtoms head⟩
    intro _ key term hd hm
    simp [groundSpine] at hm

private theorem uniform_append (nm : Option Nat → Sym) (S : Sorts) (demand : Option U32)
    (args : List GTerm) (r : GTerm) :
    UniformSource nm S demand (args ++ [r]) ↔
      UniformSource nm S demand args ∧ ∀ key, demand = some key → S.Mem (symbol nm key) r := by
  constructor
  · intro h
    exact ⟨fun key term hd ht => h key term hd (List.mem_append_left _ ht),
      fun key hd => h key r hd (List.mem_append_right _ List.mem_cons_self)⟩
  · rintro ⟨prior, last⟩ key term hd hterm
    rcases List.mem_append.mp hterm with hprior | hlast
    · exact prior key term hd hprior
    · obtain rfl := List.mem_singleton.mp hlast
      exact last key hd

private theorem encoded_application (hnm : Function.Injective nm) (sorts : Slice Decl) (candidate : Candidate)
    (common : List CommonColumn) {query : U32} {limit largest : Nat}
    (h : TableChecks sorts.val candidate common query limit largest)
    (left right : TreeAutomataNative.State (TableOf candidate)) (l r : GTerm)
    (hl : FullEncoded nm sorts.val candidate common (largest + 1) left.val l)
    (hr : FullEncoded nm sorts.val candidate common (largest + 1) right.val r) :
    FullEncoded nm sorts.val candidate common (largest + 1)
      (TreeAutomataNative.applicationAt (TableOf candidate) h.valid left right).val (.app l r) := by
  have hRight (key : U32) : Admits sorts.val candidate.columns.val key right.val ↔
      (decoded nm sorts.val).Mem (symbol nm key) r :=
    admits_exact hnm sorts candidate common h.columnsWidth h.columns key r (h.width.symm ▸ right.isLt) hr
  refine ⟨SortMutualAutomata.encoded_application_of sorts.val candidate h.valid h.width h.explicitPairs
    ?_ left right l r hl.1 hRight, ?_⟩
  · intro decl hdecl caseRow hrow
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hdecl
    obtain ⟨col, uniform, _, _, hc⟩ := h.columns i hi hi
    rw [he] at hc
    exact (hc.cases caseRow hrow).1
  · obtain ⟨index, hi, hdiv, hmod, hentry⟩ :=
      SortMutualAutomata.application_pair_index candidate h.valid h.width left right
    obtain ⟨output, houtput, huniform⟩ := h.uniformPairs index hi
    rw [hdiv, hmod] at huniform
    have hResult : (TreeAutomataNative.applicationAt (TableOf candidate) h.valid left right).val =
        output.val := by
      rw [List.getElem?_eq_getElem hi] at houtput
      exact hentry.symm.trans (congrArg UScalar.val (Option.some.inj houtput))
    rw [hResult]
    intro i hi uniform hU
    obtain ⟨updated, hupdated, htrans⟩ := huniform i hi hi
    rw [hU] at hupdated
    obtain rfl := Option.some.inj hupdated
    have hprevious := hl.2 i hi uniform hU
    have hlast : Satisfies sorts.val candidate.columns.val (required sorts.val[i]) right.val ↔
        ∀ key, required sorts.val[i] = some key → (decoded nm sorts.val).Mem (symbol nm key) r :=
      forall_congr' fun key => imp_congr_right fun _ => hRight key
    have hTransform := htrans.trans (and_congr hprevious hlast)
    exact hTransform.trans (uniform_append nm (decoded nm sorts.val) _ _ r).symm

theorem encoded_run (hnm : Function.Injective nm) (sorts : Slice Decl) (candidate : Candidate)
    (common : List CommonColumn) {query : U32} {limit largest : Nat}
    (h : TableChecks sorts.val candidate common query limit largest) (term : GTerm) :
    FullEncoded nm sorts.val candidate common (largest + 1)
      ((TreeAutomataNative.model nm (TableOf candidate) h.valid).run term).val term := by
  induction term with
  | var impossible => nomatch impossible
  | sym head => exact encoded_symbol hnm sorts.val candidate common h head
  | app left right hl hr =>
    exact encoded_application hnm sorts candidate common h _ _ left right hl hr

theorem language_exact (hnm : Function.Injective nm) (sorts : Slice Decl) (candidate : Candidate)
    (common : List CommonColumn) {query : U32} {limit largest : Nat}
    (h : TableChecks sorts.val candidate common query limit largest) (term : GTerm) :
    (TreeAutomataNative.model nm (TableOf candidate) h.valid).accepts term = true ↔
      (decoded nm sorts.val).Mem (symbol nm query) term := by
  let state := (TreeAutomataNative.model nm (TableOf candidate) h.valid).run term
  have hs : state.val < candidate.shapes.val.length := h.width.symm ▸ state.isLt
  have ha := h.accepting state.val hs
  have hm := admits_exact hnm sorts candidate common h.columnsWidth h.columns query term hs
    (encoded_run hnm sorts candidate common h term)
  have hi : state.val < candidate.accepting.val.length := state.isLt
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at ha
  change candidate.accepting.val[state.val] = true ↔ _
  exact ha.trans hm

/-- The checked native machine implements the named sort in the actual
source declaration table read by the checker. -/
theorem check_source_spec (hnm : Function.Injective nm) (sorts : Slice Decl) (query : U32)
    (candidate : Candidate) (common : Slice CommonColumn) (limits : sort_regular_automata.Limits) (S : Sorts)
    (hS : SortDecision.SortsAt nm sorts S) :
    sort_regular_automata.check sorts query candidate common limits ⦃ result =>
      match result with
      | .Ok machine => ∃ hv : TreeAutomataNative.Valid machine,
          ∀ term, (TreeAutomataNative.model nm machine hv).accepts term = true ↔ S.Mem (symbol nm query) term
      | .Err _ => True ⦄ := by
  refine WP.spec_mono (check_spec sorts query candidate common limits) ?_
  intro result hr
  cases result with
  | Err error => trivial
  | Ok machine =>
    obtain ⟨_, hmachine, _, _, _, _, h⟩ := hr
    subst machine
    exact ⟨h.valid, fun term => hS ▸ language_exact hnm sorts candidate common.val h term⟩

/-- The runtime certificate and the complete regular-sort compiler accept
the same ground language for the selected name. -/
theorem check_regular_spec (hnm : Function.Injective nm) (sorts : Slice Decl) (query : U32)
    (candidate : Candidate) (common : Slice CommonColumn) (limits : sort_regular_automata.Limits) (S : Sorts)
    (hS : SortDecision.SortsAt nm sorts S) :
    sort_regular_automata.check sorts query candidate common limits ⦃ result =>
      match result with
      | .Ok machine => ∃ hv : TreeAutomataNative.Valid machine,
          ∀ term, (TreeAutomataNative.model nm machine hv).accepts term =
            (RwLog.Optimized.RegularSorts.automaton S (symbol nm query)).accepts term
      | .Err _ => True ⦄ := by
  refine WP.spec_mono (check_source_spec hnm sorts query candidate common limits S hS) ?_
  intro result h
  cases result with
  | Err error => trivial
  | Ok machine =>
    obtain ⟨hv, h⟩ := h
    exact ⟨hv, fun term => Bool.eq_iff_iff.mpr
      ((h term).trans (RwLog.Optimized.RegularSorts.accepts_exact S (symbol nm query) term).symm)⟩

end RwLogVerified.Runtime.Sorts.SortRegularAutomata
