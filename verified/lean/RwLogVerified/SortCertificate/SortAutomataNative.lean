import RwLog.Optimized.SortAutomata
import RwLogVerified.SortCertificate.SortDecision
import RwLogVerified.SortCertificate.TreeAutomataNative

/-!
# Native checked explicit-sort automaton tables

The checker reads the original ordered case rows and verifies prefix
requirements in a bounded table of proposed states.
-/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_certificate.rwlog_sorts alloc.vec RwLog

namespace RwLogVerified.Runtime.Sorts.SortAutomataNative

open RwLog.Optimized.SortAutomata (ArgumentOK PrefixOK)
open SortDecision (symbol decodeCase)

variable {nm : Option Nat → Sym}

abbrev Case := sort_decision.Case
abbrev SymbolRow := tree_automata.SymbolRow

structure FirstAt {α : Type} (rows : List α) (p : α → Prop) (index : Usize) : Prop where
  bound : index.val ≤ rows.length
  earlier : ∀ row ∈ rows.take index.val, ¬ p row
  matched : ∀ h : index.val < rows.length, p (rows[index.val]'h)

private theorem case_matches_spec (row : Case) (code : U32) (arity : Usize) :
    sort_automata.case_matches row code arity ⦃ result =>
      result = true ↔ row.constructor = code ∧ row.children.val.length = arity.val ⦄ := by
  unfold sort_automata.case_matches
  dsimp only
  split
  · rename_i he
    apply (WP.spec_ok _).mpr
    rw [decide_eq_true_eq]
    exact ⟨fun h => ⟨he, by scalar_tac⟩, fun ⟨_, h⟩ => by scalar_tac⟩
  · rename_i hn
    exact (WP.spec_ok _).mpr (by simp [hn])

private theorem case_position_loop_spec (cases : Slice Case) (code : U32) (arity index : Usize)
    (hi : index.val ≤ cases.val.length)
    (hp : ∀ row ∈ cases.val.take index.val,
      ¬ (row.constructor = code ∧ row.children.val.length = arity.val)) :
    sort_automata.case_position_loop cases code arity index ⦃ result =>
      FirstAt cases.val (fun row => row.constructor = code ∧ row.children.val.length = arity.val) result ⦄ := by
  unfold sort_automata.case_position_loop
  apply loop.spec_decr_nat (fun i : Usize => cases.val.length - i.val)
    (fun i => i.val ≤ cases.val.length ∧ ∀ row ∈ cases.val.take i.val,
      ¬ (row.constructor = code ∧ row.children.val.length = arity.val))
  · intro index ⟨hi, hp⟩
    unfold sort_automata.case_position_loop.body
    dsimp only
    split
    · have hidx : index.val < cases.val.length := by scalar_tac
      step with Slice.index_usize_spec cases index hidx as ⟨row, hrow⟩
      step with case_matches_spec row code arity as ⟨ok, he⟩
      split
      · rename_i hm
        exact (WP.spec_ok _).mpr ⟨hi, hp, fun _ => hrow ▸ he.mp hm⟩
      · rename_i hm
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        have hval : next.val = index.val + 1 := by scalar_tac
        refine ⟨by omega, ?_, by omega⟩
        rw [hval, List.take_succ_eq_append_getElem hidx, ← hrow]
        intro candidate hmem
        rcases List.mem_append.mp hmem with hmem | hmem
        · exact hp candidate hmem
        · obtain rfl := List.mem_singleton.mp hmem
          exact hm ∘ he.mpr
    · exact (WP.spec_ok _).mpr ⟨hi, hp, fun _ => by scalar_tac⟩
  · exact ⟨hi, hp⟩

/-- A matching row is chosen before inspecting any requirement bit. -/
theorem case_position_spec (cases : Slice Case) (code : U32) (arity : Usize) :
    sort_automata.case_position cases code arity ⦃ result =>
      FirstAt cases.val (fun row => row.constructor = code ∧ row.children.val.length = arity.val) result ⦄ := by
  unfold sort_automata.case_position
  exact case_position_loop_spec cases code arity 0#usize (by simp) (by simp)

private theorem symbol_position_loop_spec (symbols : Slice SymbolRow) (code : U32) (index : Usize)
    (hi : index.val ≤ symbols.val.length)
    (hp : ∀ row ∈ symbols.val.take index.val, row.symbol ≠ code) :
    sort_automata.symbol_position_loop symbols code index ⦃ result =>
      FirstAt symbols.val (fun row => row.symbol = code) result ⦄ := by
  unfold sort_automata.symbol_position_loop
  apply loop.spec_decr_nat (fun i : Usize => symbols.val.length - i.val)
    (fun i => i.val ≤ symbols.val.length ∧ ∀ row ∈ symbols.val.take i.val, row.symbol ≠ code)
  · intro index ⟨hi, hp⟩
    unfold sort_automata.symbol_position_loop.body
    dsimp only
    split
    · have hidx : index.val < symbols.val.length := by scalar_tac
      step with Slice.index_usize_spec symbols index hidx as ⟨row, hrow⟩
      split
      · rename_i hm
        exact (WP.spec_ok _).mpr ⟨hi, hp, fun _ => hrow ▸ hm⟩
      · rename_i hne
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        have hval : next.val = index.val + 1 := by scalar_tac
        refine ⟨by omega, ?_, by omega⟩
        rw [hval, List.take_succ_eq_append_getElem hidx, ← hrow]
        intro candidate hmem
        rcases List.mem_append.mp hmem with hmem | hmem
        · exact hp candidate hmem
        · obtain rfl := List.mem_singleton.mp hmem
          exact hne
    · exact (WP.spec_ok _).mpr ⟨hi, hp, fun _ => by scalar_tac⟩
  · exact ⟨hi, hp⟩

theorem symbol_position_spec (symbols : Slice SymbolRow) (code : U32) :
    sort_automata.symbol_position symbols code ⦃ result =>
      FirstAt symbols.val (fun row => row.symbol = code) result ⦄ := by
  unfold sort_automata.symbol_position
  exact symbol_position_loop_spec symbols code 0#usize (by simp) (by simp)

private theorem symbol_injective (hnm : Function.Injective nm) :
    Function.Injective (symbol nm) := by
  intro left right he
  exact UScalar.eq_of_val_eq (Option.some.inj (hnm he))

theorem FirstAt.find_eq_getElem? {α : Type} {rows : List α} {p : α → Prop} [DecidablePred p]
    {index : Usize} (h : FirstAt rows p index) :
    rows.find? (fun row => decide (p row)) = rows[index.val]? := by
  by_cases hi : index.val < rows.length
  · rw [List.getElem?_eq_getElem hi]
    apply List.find?_eq_some_iff_append.mpr
    refine ⟨?_, rows.take index.val, rows.drop (index.val + 1), ?_, ?_⟩
    · simpa only [decide_eq_true_eq] using h.matched hi
    · rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
    · intro row hm
      simpa using h.earlier row hm
  · have hb := h.bound
    have he : index.val = rows.length := by omega
    rw [List.getElem?_eq_none (by omega), List.find?_eq_none]
    intro row hm hmatch
    apply (h.earlier row (by simpa only [he, List.take_length] using hm))
    exact of_decide_eq_true hmatch

theorem case_position_source {cases : List Case} {code : U32} {arity index : Usize}
    (hnm : Function.Injective nm)
    (h : FirstAt cases (fun row => row.constructor = code ∧ row.children.val.length = arity.val) index) :
    (SortDef.mk (cases.map (decodeCase nm)) none).caseOf (symbol nm code) arity.val =
      (cases[index.val]?).map (fun row => (decodeCase nm row).2) := by
  have hp (row : Case) : (decide ((decodeCase nm row).1 = symbol nm code ∧
      (decodeCase nm row).2.length = arity.val)) =
        decide (row.constructor = code ∧ row.children.val.length = arity.val) := by
    simp [decodeCase, (symbol_injective hnm).eq_iff]
  unfold SortDef.caseOf
  change ((cases.map (decodeCase nm)).find? (fun row => decide
    (row.1 = symbol nm code ∧ row.2.length = arity.val))).map Prod.snd = _
  rw [List.find?_map]
  simp only [Function.comp_def, hp, h.find_eq_getElem?, Option.map_map]

structure Coverage (cases : List Case) (symbols : List SymbolRow) (limit largest : Nat) : Prop where
  rows : ∀ row ∈ cases, row.children.val.length ≤ largest ∧ row.children.val.length < limit ∧
    ∃ sym ∈ symbols, sym.symbol = row.constructor
  maximum : largest = 0 ∨ ∃ row ∈ cases, row.children.val.length = largest

private theorem max_arity_spec (left right : Usize) :
    sort_automata.max_arity left right ⦃ result => result.val = max left.val right.val ⦄ := by
  unfold sort_automata.max_arity
  split
  · have he : left.val ≤ right.val := by scalar_tac
    exact (WP.spec_ok _).mpr (max_eq_right he).symm
  · have he : right.val ≤ left.val := by scalar_tac
    exact (WP.spec_ok _).mpr (max_eq_left he).symm

private theorem arity_bound_loop_spec (cases : Slice Case) (symbols : Slice SymbolRow)
    (limit largest index : Usize) (hi : index.val ≤ cases.val.length)
    (hp : Coverage (cases.val.take index.val) symbols.val limit.val largest.val) :
    sort_automata.arity_bound_loop cases symbols limit largest index ⦃ result =>
      ∀ largest, result = some largest → Coverage cases.val symbols.val limit.val largest.val ⦄ := by
  unfold sort_automata.arity_bound_loop
  apply loop.spec_decr_nat (fun s : Usize × Usize => cases.val.length - s.2.val)
    (fun s => s.2.val ≤ cases.val.length ∧ Coverage (cases.val.take s.2.val) symbols.val limit.val s.1.val)
  · rintro ⟨largest, index⟩ ⟨hi, hp⟩
    unfold sort_automata.arity_bound_loop.body
    dsimp only at hi hp ⊢
    split
    · have hidx : index.val < cases.val.length := by scalar_tac
      step with Slice.index_usize_spec cases index hidx as ⟨row, hrow⟩
      split
      · exact (WP.spec_ok _).mpr (by simp)
      · have hlimit : row.children.val.length < limit.val := by scalar_tac
        step with symbol_position_spec symbols row.constructor as ⟨position, hpos⟩
        split
        · exact (WP.spec_ok _).mpr (by simp)
        · have hposlt : position.val < symbols.val.length := by
            have hb := hpos.bound
            scalar_tac
          have hhas : ∃ sym ∈ symbols.val, sym.symbol = row.constructor :=
            ⟨symbols.val[position.val], List.getElem_mem hposlt, hpos.matched hposlt⟩
          step with max_arity_spec largest row.children.len as ⟨nextLargest, hmaxRaw⟩
          have hmax : nextLargest.val = max largest.val row.children.val.length := hmaxRaw
          step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
          have hval : next.val = index.val + 1 := by scalar_tac
          refine ⟨by omega, ?_, by omega⟩
          rw [hval, List.take_succ_eq_append_getElem hidx, ← hrow]
          refine ⟨?_, ?_⟩
          · intro other hm
            rcases List.mem_append.mp hm with hm | hm
            · obtain ⟨hl, ht, hh⟩ := hp.rows other hm
              exact ⟨hl.trans (hmax.symm ▸ le_max_left _ _), ht, hh⟩
            · obtain rfl := List.mem_singleton.mp hm
              exact ⟨hmax.symm ▸ le_max_right _ _, hlimit, hhas⟩
          · by_cases hle : largest.val ≤ row.children.val.length
            · exact Or.inr ⟨row, by simp, (hmax.trans (max_eq_right hle)).symm⟩
            · obtain hzero | ⟨other, hm, he⟩ := hp.maximum
              · exact (hle (by omega)).elim
              · exact Or.inr ⟨other, List.mem_append_left _ hm,
                  he.trans (hmax.trans (max_eq_left (Nat.le_of_not_ge hle))).symm⟩
    · have hlen : index.val = cases.val.length := by scalar_tac
      rw [hlen, List.take_length] at hp
      apply (WP.spec_ok _).mpr
      intro result he
      obtain rfl := Option.some.inj he
      exact hp
  · exact ⟨hi, hp⟩

theorem arity_bound_spec (cases : Slice Case) (symbols : Slice SymbolRow) (limit : Usize) :
    sort_automata.arity_bound cases symbols limit ⦃ result =>
      ∀ largest, result = some largest → Coverage cases.val symbols.val limit.val largest.val ⦄ := by
  unfold sort_automata.arity_bound
  exact arity_bound_loop_spec cases symbols limit 0#usize 0#usize (by simp) ⟨by simp, Or.inl rfl⟩

theorem FirstAt.unique {α : Type} {rows : List α} {p : α → Prop} {i j : Usize}
    (hi : FirstAt rows p i) (hj : FirstAt rows p j) : i = j := by
  have no_lt {left right : Usize} (hl : FirstAt rows p left) (hr : FirstAt rows p right) :
      ¬ left.val < right.val := by
    intro hlt
    have hbound := hr.bound
    have hlidx : left.val < rows.length := by omega
    have ht : left.val < (rows.take right.val).length := by
      rw [List.length_take]
      omega
    have hm : rows[left.val] ∈ rows.take right.val := by
      simpa only [List.getElem_take] using List.getElem_mem (l := rows.take right.val) ht
    exact hr.earlier _ hm (hl.matched hlidx)
  apply UScalar.eq_of_val_eq
  have h₁ := no_lt hi hj
  have h₂ := no_lt hj hi
  omega

abbrev Shape := sort_automata.Shape

def Flag (passed : List Bool) (width state row : Nat) : Prop :=
  passed[state * width + row]? = some true

private theorem slice_length_bound {α : Type} (slice : Slice α) :
    slice.val.length ≤ Usize.max := by scalar_tac

private theorem rectangular_index {rows width state col : Nat} (hs : state < rows) (hc : col < width) :
    state * width + col < rows * width := by
  calc
    _ < state * width + width := Nat.add_lt_add_left hc _
    _ = (state + 1) * width := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hs)

theorem bit_spec (passed : Slice Bool) (width state row : Usize) (states : Nat)
    (hlen : passed.val.length = states * width.val) (hs : state.val < states) (hr : row.val < width.val) :
    sort_automata.bit passed width state row ⦃ out =>
      out = true ↔ Flag passed.val width.val state.val row.val ⦄ := by
  unfold sort_automata.bit
  have hb : state.val * width.val + row.val < passed.val.length :=
    hlen.symm ▸ rectangular_index hs hr
  have hmax := slice_length_bound passed
  have hmul : state.val * width.val ≤ Usize.max := by omega
  step with Usize.mul_spec (x := state) (y := width) hmul as ⟨base, hbase⟩
  have hadd : base.val + row.val ≤ Usize.max := by omega
  step with Usize.add_spec (x := base) (y := row) hadd as ⟨index, hindex⟩
  have he : index.val = state.val * width.val + row.val := by omega
  have hi : index.val < passed.val.length := he ▸ hb
  step with Slice.index_usize_spec passed index hi as ⟨out, ho⟩
  unfold Flag
  rw [← he, List.getElem?_eq_getElem hi, ← ho, Option.some.injEq]

theorem root_code_spec (symbols : Slice SymbolRow) (root : Usize) :
    sort_automata.root_code symbols root ⦃ out =>
      out = (symbols.val[root.val]?).map tree_automata.SymbolRow.symbol ⦄ := by
  unfold sort_automata.root_code
  dsimp only
  split
  · have hidx : root.val < symbols.val.length := by scalar_tac
    step with Slice.index_usize_spec symbols root hidx as ⟨row, hrow⟩
    rw [List.getElem?_eq_getElem hidx, ← hrow]
    rfl
  · have hnone : symbols.val[root.val]? = none := List.getElem?_eq_none (by scalar_tac)
    exact (WP.spec_ok _).mpr (by simp [hnone])

def MemberAt (cases : List Case) (symbols : List SymbolRow) (shapes : List Shape)
    (passed : List Bool) (state : Nat) : Prop :=
  ∃ (shape : Shape) (code : U32) (selected : Usize),
    shapes[state]? = some shape ∧ (symbols[shape.root.val]?).map tree_automata.SymbolRow.symbol = some code ∧
      FirstAt cases (fun row => row.constructor = code ∧ row.children.val.length = shape.arity.val) selected ∧
        selected.val < cases.length ∧ Flag passed cases.length state selected.val

def AtomAt (shapes : List Shape) (passed : List Bool) (width state root : Nat) : Prop :=
  ∃ shape, shapes[state]? = some shape ∧ shape.root.val = root ∧ shape.arity.val = 0 ∧
    ∀ index < width, Flag passed width state index

private theorem check_atom_loop_spec (passed : Slice Bool) (width state index : Usize) (states : Nat)
    (hlen : passed.val.length = states * width.val) (hs : state.val < states)
    (hi : index.val ≤ width.val)
    (hp : ∀ row < index.val, Flag passed.val width.val state.val row) :
    sort_automata.check_atom_loop passed width state index ⦃ checked =>
      checked = true → ∀ row < width.val, Flag passed.val width.val state.val row ⦄ := by
  unfold sort_automata.check_atom_loop
  apply loop.spec_decr_nat (fun i : Usize => width.val - i.val)
    (fun i => i.val ≤ width.val ∧ ∀ row < i.val, Flag passed.val width.val state.val row)
  · intro index ⟨hi, hp⟩
    unfold sort_automata.check_atom_loop.body
    split
    · have hidx : index.val < width.val := by scalar_tac
      step with bit_spec passed width state index states hlen hs hidx as ⟨found, hfound⟩
      split
      · rename_i htrue
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        have hval : next.val = index.val + 1 := by scalar_tac
        refine ⟨by omega, ?_, by omega⟩
        intro row hr
        by_cases he : row = index.val
        · rw [he]
          exact hfound.mp htrue
        · exact hp row (by omega)
      · exact (WP.spec_ok _).mpr (by simp)
    · have he : index.val = width.val := by scalar_tac
      exact (WP.spec_ok _).mpr (fun _ => he ▸ hp)
  · exact ⟨hi, hp⟩

theorem check_atom_spec (shapes : Slice Shape) (passed : Slice Bool) (width state root : Usize)
    (hlen : passed.val.length = shapes.val.length * width.val) (hs : state.val < shapes.val.length) :
    sort_automata.check_atom shapes passed width state root ⦃ checked =>
      checked = true → AtomAt shapes.val passed.val width.val state.val root.val ⦄ := by
  unfold sort_automata.check_atom
  step with Slice.index_usize_spec shapes state hs as ⟨shape, hshape⟩
  split
  · exact (WP.spec_ok _).mpr (by simp)
  · have hroot : shape.root.val = root.val := by scalar_tac
    split
    · exact (WP.spec_ok _).mpr (by simp)
    · have harity : shape.arity.val = 0 := by scalar_tac
      refine WP.spec_mono (check_atom_loop_spec passed width state 0#usize shapes.val.length hlen
        hs (by simp) (by simp)) ?_
      intro found hfound he
      exact ⟨shape, (List.getElem?_eq_getElem hs).trans (congrArg some hshape.symm),
        hroot, harity, hfound he⟩

structure AtomsAt (cases : List Case) (symbols : List SymbolRow) (shapes : List Shape)
    (passed : List Bool) (default : Usize) : Prop where
  other : AtomAt shapes passed cases.length default.val symbols.length
  tracked : ∀ i (hi : i < symbols.length),
    AtomAt shapes passed cases.length (symbols[i]'hi).destination.val i

private theorem check_atoms_loop_spec (cases : Slice Case) (symbols : Slice SymbolRow)
    (shapes : Slice Shape) (passed : Slice Bool) (index : Usize)
    (hlen : passed.val.length = shapes.val.length * cases.val.length)
    (hb : ∀ row ∈ symbols.val, row.destination.val < shapes.val.length)
    (hi : index.val ≤ symbols.val.length)
    (hp : ∀ i (h : i < symbols.val.length), i < index.val →
      AtomAt shapes.val passed.val cases.val.length (symbols.val[i]'h).destination.val i) :
    sort_automata.check_atoms_loop cases symbols shapes passed index ⦃ checked =>
      checked = true → ∀ i (h : i < symbols.val.length),
        AtomAt shapes.val passed.val cases.val.length (symbols.val[i]'h).destination.val i ⦄ := by
  unfold sort_automata.check_atoms_loop
  apply loop.spec_decr_nat (fun i : Usize => symbols.val.length - i.val)
    (fun index => index.val ≤ symbols.val.length ∧
      ∀ i (h : i < symbols.val.length), i < index.val →
        AtomAt shapes.val passed.val cases.val.length (symbols.val[i]'h).destination.val i)
  · intro index ⟨hi, hp⟩
    unfold sort_automata.check_atoms_loop.body
    dsimp only
    split
    · have hidx : index.val < symbols.val.length := by scalar_tac
      step with Slice.index_usize_spec symbols index hidx as ⟨row, hrow⟩
      have hstate : row.destination.val < shapes.val.length := by
        apply hb row
        rw [hrow]
        exact List.getElem_mem _
      step with check_atom_spec shapes passed cases.len row.destination index hlen hstate as ⟨checked, hc⟩
      split
      · rename_i ha
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        have hval : next.val = index.val + 1 := by scalar_tac
        refine ⟨by omega, ?_, by omega⟩
        intro i hSym hBefore
        by_cases he : i = index.val
        · subst i
          simpa only [hrow, Slice.len_val] using hc ha
        · exact hp i hSym (by omega)
      · exact (WP.spec_ok _).mpr (by simp)
    · exact (WP.spec_ok _).mpr (fun _ i hi => hp i hi (by scalar_tac))
  · exact ⟨hi, hp⟩

theorem check_atoms_spec (cases : Slice Case) (symbols : Slice SymbolRow)
    (shapes : Slice Shape) (passed : Slice Bool) (default : Usize)
    (hlen : passed.val.length = shapes.val.length * cases.val.length)
    (hb : ∀ row ∈ symbols.val, row.destination.val < shapes.val.length)
    (hd : default.val < shapes.val.length) :
    sort_automata.check_atoms cases symbols shapes passed default ⦃ checked =>
      checked = true → AtomsAt cases.val symbols.val shapes.val passed.val default ⦄ := by
  unfold sort_automata.check_atoms
  step with check_atom_spec shapes passed cases.len default symbols.len hlen hd as ⟨checked, hcheck⟩
  split
  · rename_i hc
    refine WP.spec_mono (check_atoms_loop_spec cases symbols shapes passed 0#usize hlen hb
      (by simp) ?_) ?_
    · intro i _ hi; simp at hi
    · intro flag hf ht
      exact ⟨hcheck hc, hf ht⟩
  · exact (WP.spec_ok _).mpr (by simp)

def AcceptingAt (cases : List Case) (symbols : List SymbolRow) (shapes : List Shape)
    (passed accepting : List Bool) (ownQuery : Bool) (state : Nat) : Prop :=
  accepting[state]? = some true ↔ ownQuery = true ∧ MemberAt cases symbols shapes passed state

end RwLogVerified.Runtime.Sorts.SortAutomataNative
