import RwLog.Optimized.SortAutomata
import RwLogVerified.SortDecision
import RwLogVerified.TreeAutomataNative
import RwLogVerified.TreeAutomataReach

/-!
# Native checked explicit-sort automaton tables

The checker reads the original ordered case rows and verifies prefix
requirements in a bounded table of proposed states.
-/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_core alloc.vec RwLog

namespace RwLogVerified.SortAutomataNative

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

def Requires (caseRow : Case) (index : Nat) (own : U32) (member : Bool) : Prop :=
  match caseRow.children.val[index]? with
  | some (some bound) => bound = own ∧ member = true
  | none | some none => True

theorem requires_spec (caseRow : Case) (index : Usize) (own : U32) (member : Bool) :
    sort_automata.requires caseRow index own member ⦃ result =>
      result = true ↔ Requires caseRow index.val own member ⦄ := by
  unfold sort_automata.requires
  dsimp only
  split
  · have hn : caseRow.children.val[index.val]? = none := List.getElem?_eq_none (by scalar_tac)
    exact (WP.spec_ok _).mpr (by simp [Requires, hn])
  · have hi : index.val < caseRow.children.val.length := by scalar_tac
    step with Vec.index_usize_spec caseRow.children index hi as ⟨requirement, he⟩
    have hreq : caseRow.children.val[index.val]? = some requirement :=
      (List.getElem?_eq_getElem hi).trans (congrArg some he.symm)
    cases requirement with
    | none => exact (WP.spec_ok _).mpr (by simp [Requires, hreq])
    | some bound =>
      dsimp only
      split
      · rename_i hsort
        exact (WP.spec_ok _).mpr (by simp [Requires, hreq, hsort])
      · rename_i hsort
        exact (WP.spec_ok _).mpr (by simp [Requires, hreq, hsort])

private theorem symbol_injective (hnm : Function.Injective nm) :
    Function.Injective (symbol nm) := by
  intro left right he
  exact UScalar.eq_of_val_eq (Option.some.inj (hnm he))

private theorem only_declared {own sort : Name} {declaration : SortDef} {term : GTerm}
    (h : Sorts.Mem [(own, declaration)] sort term) : sort = own := by
  by_contra he
  have hb : (sort == own) = false := beq_eq_false_iff_ne.mpr he
  cases h with
  | case hd _ _ _ => simp [List.lookup_cons, hb] at hd
  | rest hd _ _ _ _ _ => simp [List.lookup_cons, hb] at hd

theorem requires_exact (hnm : Function.Injective nm) (caseRow : Case) (index : Nat) (own : U32)
    (decl : SortDef) (member : Bool) (term : GTerm)
    (h : member = true ↔ Sorts.Mem [(symbol nm own, decl)] (symbol nm own) term) :
    Requires caseRow index own member ↔
      ArgumentOK [(symbol nm own, decl)] (decodeCase nm caseRow).2 index term := by
  unfold Requires ArgumentOK
  simp only [decodeCase, List.getElem?_map]
  cases he : caseRow.children.val[index]? with
  | none => simp
  | some opt =>
    cases opt with
    | none => simp
    | some bound =>
      simp only [Option.map_some, Option.some.injEq, forall_eq']
      constructor
      · rintro ⟨rfl, hm⟩
        exact h.mp hm
      · intro hm
        obtain rfl := symbol_injective hnm (only_declared hm)
        exact ⟨rfl, h.mpr hm⟩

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

theorem member_spec (cases : Slice Case) (symbols : Slice SymbolRow) (shapes : Slice Shape)
    (passed : Slice Bool) (state : Usize) (hlen : passed.val.length = shapes.val.length * cases.val.length)
    (hs : state.val < shapes.val.length) :
    sort_automata.member cases symbols shapes passed state ⦃ out =>
      out = true ↔ MemberAt cases.val symbols.val shapes.val passed.val state.val ⦄ := by
  unfold sort_automata.member
  step with Slice.index_usize_spec shapes state hs as ⟨shape, hshape⟩
  have hh : shapes.val[state.val]? = some shape :=
    (List.getElem?_eq_getElem hs).trans (congrArg some hshape.symm)
  step with root_code_spec symbols shape.root as ⟨code, hcode⟩
  cases code with
  | none =>
    refine (WP.spec_ok _).mpr ⟨by simp, ?_⟩
    rintro ⟨actual, actualCode, _, hactual, hacode, _, _, _⟩
    rw [hh] at hactual
    obtain rfl := Option.some.inj hactual
    rw [← hcode] at hacode
    cases hacode
  | some code =>
    step with case_position_spec cases code shape.arity as ⟨selected, hselected⟩
    have heq (actual : Shape) (otherCode : U32) (other : Usize)
        (ha : shapes.val[state.val]? = some actual)
        (hc : (symbols.val[actual.root.val]?).map tree_automata.SymbolRow.symbol = some otherCode)
        (hf : FirstAt cases.val (fun row =>
          row.constructor = otherCode ∧ row.children.val.length = actual.arity.val) other) :
        other = selected := by
      rw [hh] at ha
      obtain rfl := Option.some.inj ha
      rw [← hcode] at hc
      obtain rfl := Option.some.inj hc
      exact hf.unique hselected
    split
    · have hidx : selected.val < cases.val.length := by scalar_tac
      refine WP.spec_mono (bit_spec passed cases.len state selected shapes.val.length hlen hs hidx) ?_
      intro out hb
      refine ⟨fun h => ⟨shape, code, selected, hh, hcode.symm, hselected, hidx, hb.mp h⟩, ?_⟩
      rintro ⟨actual, otherCode, other, ha, hc, hf, _, flag⟩
      rw [heq actual otherCode other ha hc hf] at flag
      exact hb.mpr flag
    · refine (WP.spec_ok _).mpr ⟨by simp, ?_⟩
      rintro ⟨actual, otherCode, other, ha, hc, hf, ht, _⟩
      rw [heq actual otherCode other ha hc hf] at ht
      scalar_tac

private theorem bool_eq_of_not_bne {left right : Bool} (h : ¬ (left != right) = true) :
    left = right := by
  cases left <;> cases right <;> simp_all

def BitsTransition (cases : List Case) (passed : List Bool) (own : U32)
    (left next arity : Nat) (rightMember : Bool) (checked : Nat) : Prop :=
  ∀ i (hi : i < cases.length), i < checked →
    (Flag passed cases.length next i ↔
      Flag passed cases.length left i ∧ Requires cases[i] arity own rightMember)

private theorem check_transition_loop_spec (cases : Slice Case) (passed : Slice Bool) (own : U32)
    (left next arity : Usize) (rightMember : Bool) (index : Usize) (states : Nat)
    (hlen : passed.val.length = states * cases.val.length)
    (hl : left.val < states) (hn : next.val < states)
    (hi : index.val ≤ cases.val.length)
    (hp : BitsTransition cases.val passed.val own left.val next.val arity.val rightMember index.val) :
    sort_automata.check_transition_loop cases passed own left next arity rightMember index ⦃ out =>
      out = true → BitsTransition cases.val passed.val own left.val next.val arity.val rightMember cases.val.length ⦄ := by
  unfold sort_automata.check_transition_loop
  apply loop.spec_decr_nat (fun i : Usize => cases.val.length - i.val)
    (fun i => i.val ≤ cases.val.length ∧
      BitsTransition cases.val passed.val own left.val next.val arity.val rightMember i.val)
  · intro index ⟨hi, hp⟩
    unfold sort_automata.check_transition_loop.body
    dsimp only
    split
    · have hidx : index.val < cases.val.length := by scalar_tac
      step with bit_spec passed cases.len left index states hlen hl hidx as ⟨prior, hprior⟩
      have hexpected : (if prior then do
          let row ← Slice.index_usize cases index
          sort_automata.requires row arity own rightMember
          else ok false) ⦃ expected =>
        expected = true ↔ Flag passed.val cases.val.length left.val index.val ∧
          Requires cases.val[index.val] arity.val own rightMember ⦄ := by
        split
        · rename_i htrue
          step with Slice.index_usize_spec cases index hidx as ⟨row, hrow⟩
          refine WP.spec_mono (requires_spec row arity own rightMember) ?_
          intro result hr
          rw [← hrow]
          exact ⟨fun h => ⟨hprior.mp htrue, hr.mp h⟩, fun h => hr.mpr h.2⟩
        · rename_i hfalse
          exact (WP.spec_ok _).mpr ⟨by simp, fun h => False.elim (hfalse (hprior.mpr h.1))⟩
      step with hexpected as ⟨expected, he⟩
      step with bit_spec passed cases.len next index states hlen hn hidx as ⟨actual, ha⟩
      split
      · exact (WP.spec_ok _).mpr (by simp)
      · rename_i hsameTest
        have hsame : actual = expected := bool_eq_of_not_bne hsameTest
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨after, hafter⟩
        have hval : after.val = index.val + 1 := by scalar_tac
        refine ⟨by omega, ?_, by omega⟩
        intro i hrow hchecked
        by_cases h : i = index.val
        · subst i
          rw [hsame] at ha
          exact ha.symm.trans he
        · exact hp i hrow (by omega)
    · have hlen : index.val = cases.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (fun _ => hlen ▸ hp)
  · exact ⟨hi, hp⟩

def TransitionAt (cases : List Case) (symbols : List SymbolRow) (shapes : List Shape)
    (passed : List Bool) (own : U32) (overflow left right result : Nat) : Prop :=
  ∃ old updated rightMember, shapes[left]? = some old ∧ shapes[result]? = some updated ∧
    updated.root = old.root ∧ updated.arity.val = min (old.arity.val + 1) overflow ∧
      (rightMember = true ↔ MemberAt cases symbols shapes passed right) ∧
        BitsTransition cases passed own left result old.arity.val rightMember cases.length

theorem check_transition_spec (cases : Slice Case) (symbols : Slice SymbolRow) (shapes : Slice Shape)
    (passed : Slice Bool) (own : U32) (overflow left right result : Usize)
    (hlen : passed.val.length = shapes.val.length * cases.val.length)
    (hl : left.val < shapes.val.length) (hr : right.val < shapes.val.length)
    (ho : result.val < shapes.val.length) :
    sort_automata.check_transition cases symbols shapes passed own overflow left right result ⦃ checked =>
      checked = true → TransitionAt cases.val symbols.val shapes.val passed.val own overflow.val left.val
        right.val result.val ⦄ := by
  unfold sort_automata.check_transition
  step with Slice.index_usize_spec shapes left hl as ⟨old, hold⟩
  step with Slice.index_usize_spec shapes result ho as ⟨updated, hupdated⟩
  split
  · exact (WP.spec_ok _).mpr (by simp)
  · have hsame : updated.root = old.root := by scalar_tac
    have hinc : (if old.arity < overflow then old.arity + 1#usize else ok overflow) ⦃ out =>
        out.val = min (old.arity.val + 1) overflow.val ⦄ := by
      split
      · have hstep : old.arity.val + 1 ≤ overflow.val := by scalar_tac
        step with Usize.add_spec (x := old.arity) (y := 1#usize) (by scalar_tac) as ⟨out, ho⟩
        rw [Nat.min_eq_left hstep]
        scalar_tac
      · have hge : overflow.val ≤ old.arity.val + 1 := by scalar_tac
        exact (WP.spec_ok _).mpr (Nat.min_eq_right hge).symm
    step with hinc as ⟨arity, ha⟩
    split
    · exact (WP.spec_ok _).mpr (by simp)
    · have hnew : updated.arity.val = min (old.arity.val + 1) overflow.val := by scalar_tac
      step with member_spec cases symbols shapes passed right hlen hr as ⟨rightMember, hm⟩
      refine WP.spec_mono (check_transition_loop_spec cases passed own left result old.arity rightMember
        0#usize shapes.val.length hlen hl ho (by simp) ?_) ?_
      · intro i _ hi; simp at hi
      · intro checked hbits htrue
        exact ⟨old, updated, rightMember,
          (List.getElem?_eq_getElem hl).trans (congrArg some hold.symm),
          (List.getElem?_eq_getElem ho).trans (congrArg some hupdated.symm),
          hsame, hnew, hm, hbits htrue⟩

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

private theorem check_states_loop_spec (cases : Slice Case) (symbols : Slice SymbolRow)
    (shapes : Slice Shape) (passed accepting : Slice Bool) (ownQuery : Bool) (state : Usize)
    (hlen : passed.val.length = shapes.val.length * cases.val.length)
    (hshape : shapes.val.length = accepting.val.length)
    (hi : state.val ≤ shapes.val.length)
    (hp : ∀ i < state.val, AcceptingAt cases.val symbols.val shapes.val passed.val accepting.val ownQuery i) :
    sort_automata.check_states_loop cases symbols shapes passed accepting ownQuery state ⦃ checked =>
      checked = true → ∀ i < shapes.val.length,
        AcceptingAt cases.val symbols.val shapes.val passed.val accepting.val ownQuery i ⦄ := by
  unfold sort_automata.check_states_loop
  apply loop.spec_decr_nat (fun i : Usize => shapes.val.length - i.val)
    (fun i => i.val ≤ shapes.val.length ∧ ∀ j < i.val,
      AcceptingAt cases.val symbols.val shapes.val passed.val accepting.val ownQuery j)
  · intro state ⟨hi,hp⟩
    unfold sort_automata.check_states_loop.body
    dsimp only
    split
    · have hidx : state.val < shapes.val.length := by scalar_tac
      have he : (if ownQuery then sort_automata.member cases symbols shapes passed state else ok false) ⦃ out =>
          out = true ↔ ownQuery = true ∧ MemberAt cases.val symbols.val shapes.val passed.val state.val ⦄ := by
        split
        · rename_i hown
          refine WP.spec_mono (member_spec cases symbols shapes passed state hlen hidx) ?_
          intro out ho
          simpa [hown] using ho
        · rename_i hown
          exact (WP.spec_ok _).mpr (by simp [hown])
      step with he as ⟨expected, hexpected⟩
      have haccept : state.val < accepting.val.length := hshape ▸ hidx
      step with Slice.index_usize_spec accepting state haccept as ⟨actual, hactual⟩
      split
      · exact (WP.spec_ok _).mpr (by simp)
      · rename_i hsameTest
        have hsame : actual = expected := bool_eq_of_not_bne hsameTest
        step with Usize.add_spec (x := state) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        have hval : next.val = state.val + 1 := by scalar_tac
        refine ⟨by omega, ?_, by omega⟩
        intro i hrow
        by_cases heq : i = state.val
        · subst i
          unfold AcceptingAt
          rw [List.getElem?_eq_getElem haccept, ← hactual, hsame, Option.some.injEq]
          exact hexpected
        · exact hp i (by omega)
    · have he : state.val = shapes.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (fun _ => he ▸ hp)
  · exact ⟨hi,hp⟩

theorem check_states_spec (cases : Slice Case) (symbols : Slice SymbolRow) (shapes : Slice Shape)
    (passed accepting : Slice Bool) (ownQuery : Bool)
    (hlen : passed.val.length = shapes.val.length * cases.val.length)
    (hshape : shapes.val.length = accepting.val.length) :
    sort_automata.check_states cases symbols shapes passed accepting ownQuery ⦃ checked =>
      checked = true → ∀ i < shapes.val.length,
        AcceptingAt cases.val symbols.val shapes.val passed.val accepting.val ownQuery i ⦄ := by
  unfold sort_automata.check_states
  exact check_states_loop_spec cases symbols shapes passed accepting ownQuery 0#usize hlen hshape
    (by simp) (by simp)

def PairsAt (cases : List Case) (symbols : List SymbolRow) (shapes : List Shape)
    (passed : List Bool) (applications : List Usize) (own : U32) (overflow checked : Nat) : Prop :=
  ∀ pair < checked, ∃ result, applications[pair]? = some result ∧
    TransitionAt cases symbols shapes passed own overflow
      (pair / shapes.length) (pair % shapes.length) result.val

private theorem check_pairs_loop_spec (cases : Slice Case) (symbols : Slice SymbolRow)
    (shapes : Slice Shape) (passed : Slice Bool) (applications : Slice Usize) (own : U32)
    (overflow pair : Usize) (hlen : passed.val.length = shapes.val.length * cases.val.length)
    (hshape : applications.val.length = shapes.val.length * shapes.val.length)
    (hbound : ∀ result ∈ applications.val, result.val < shapes.val.length)
    (hi : pair.val ≤ applications.val.length)
    (hp : PairsAt cases.val symbols.val shapes.val passed.val applications.val own overflow.val pair.val) :
    sort_automata.check_pairs_loop cases symbols shapes passed applications own overflow shapes.len pair
      ⦃ checked => checked = true →
        PairsAt cases.val symbols.val shapes.val passed.val applications.val own overflow.val applications.val.length ⦄ := by
  unfold sort_automata.check_pairs_loop
  apply loop.spec_decr_nat (fun pair : Usize => applications.val.length - pair.val)
    (fun pair => pair.val ≤ applications.val.length ∧
      PairsAt cases.val symbols.val shapes.val passed.val applications.val own overflow.val pair.val)
  · intro pair ⟨hi, hp⟩
    unfold sort_automata.check_pairs_loop.body
    dsimp only
    split
    · have hidx : pair.val < applications.val.length := by scalar_tac
      have hpos : 0 < shapes.val.length := by
        by_contra hn
        have hz : shapes.val.length = 0 := by omega
        rw [hshape, hz] at hidx
        exact (Nat.not_lt_zero _ hidx)
      have hnz : shapes.len.val ≠ 0 := by scalar_tac
      step with Usize.div_spec pair (y := shapes.len) hnz as ⟨left, hleft⟩
      step with Usize.rem_spec pair (y := shapes.len) hnz as ⟨right, hright⟩
      have hl : left.val < shapes.val.length := by
        rw [hleft]
        exact (Nat.div_lt_iff_lt_mul hpos).mpr (hshape ▸ hidx)
      have hr : right.val < shapes.val.length := by
        rw [hright]
        exact Nat.mod_lt _ hpos
      step with Slice.index_usize_spec applications pair hidx as ⟨result, hresult⟩
      have hresultMem : result ∈ applications.val := by rw [hresult]; exact List.getElem_mem _
      step with check_transition_spec cases symbols shapes passed own overflow left right result
        hlen hl hr (hbound result hresultMem) as ⟨checked, hchecked⟩
      split
      · rename_i hok
        have ht := hchecked hok
        rw [hleft, hright] at ht
        step with Usize.add_spec (x := pair) (y := 1#usize) (by scalar_tac) as ⟨after, ha⟩
        have hval : after.val = pair.val + 1 := by scalar_tac
        refine ⟨by omega, ?_, by omega⟩
        intro index hbefore
        by_cases he : index = pair.val
        · subst index
          exact ⟨result, (List.getElem?_eq_getElem hidx).trans (congrArg some hresult.symm), ht⟩
        · exact hp index (by omega)
      · exact (WP.spec_ok _).mpr (by simp)
    · have he : pair.val = applications.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (fun _ => he ▸ hp)
  · exact ⟨hi, hp⟩

theorem check_pairs_spec (cases : Slice Case) (symbols : Slice SymbolRow)
    (shapes : Slice Shape) (passed : Slice Bool) (applications : Slice Usize) (own : U32)
    (overflow : Usize) (hlen : passed.val.length = shapes.val.length * cases.val.length)
    (hshape : applications.val.length = shapes.val.length * shapes.val.length)
    (hbound : ∀ result ∈ applications.val, result.val < shapes.val.length) :
    sort_automata.check_pairs cases symbols shapes passed applications own overflow ⦃ checked =>
      checked = true →
        PairsAt cases.val symbols.val shapes.val passed.val applications.val own overflow.val applications.val.length ⦄ := by
  unfold sort_automata.check_pairs
  exact check_pairs_loop_spec cases symbols shapes passed applications own overflow 0#usize
    hlen hshape hbound (by simp) (by simp [PairsAt])

def tableOf (candidate : sort_automata.Candidate) : TreeAutomataNative.Machine :=
  ⟨candidate.symbols, candidate.default, candidate.applications, candidate.accepting⟩

private theorem arity_room {cases : List Case} {symbols : List SymbolRow} {limit largest : Usize}
    (h : Coverage cases symbols limit.val largest.val) :
    largest.val + (1#usize).val ≤ Usize.max := by
  obtain hz | ⟨row, hrow, heq⟩ := h.maximum
  · scalar_tac
  · have hlt := (h.rows row hrow).2.1
    scalar_tac

structure TableChecks (decl : sort_decision.Declaration) (query : U32)
    (candidate : sort_automata.Candidate) (limit largest : Usize) : Prop where
  valid : TreeAutomataNative.Valid (tableOf candidate)
  width : candidate.shapes.val.length = candidate.accepting.val.length
  coverage : Coverage decl.cases.val candidate.symbols.val limit.val largest.val
  atoms : AtomsAt decl.cases.val candidate.symbols.val candidate.shapes.val candidate.passed.val candidate.default
  accepting : ∀ state < candidate.shapes.val.length,
    AcceptingAt decl.cases.val candidate.symbols.val candidate.shapes.val candidate.passed.val
      candidate.accepting.val (decide (query = decl.name)) state
  pairs : PairsAt decl.cases.val candidate.symbols.val candidate.shapes.val candidate.passed.val
    candidate.applications.val decl.name (largest.val + 1) candidate.applications.val.length

def CheckedAt (sorts : List sort_decision.Declaration) (query : U32)
    (candidate : sort_automata.Candidate) (limits : sort_automata.Limits) :
    core.result.Result TreeAutomataNative.Machine sort_automata.CheckError → Prop
  | .Ok out => ∃ decl largest, sorts = [decl] ∧ decl.default = none ∧ out = tableOf candidate ∧
      TableChecks decl query candidate limits.arity largest
  | .Err _ => True

theorem check_spec (sorts : Slice sort_decision.Declaration) (query : U32)
    (candidate : sort_automata.Candidate) (limits : sort_automata.Limits) :
    sort_automata.check sorts query candidate limits ⦃ result =>
      CheckedAt sorts.val query candidate limits result ⦄ := by
  unfold sort_automata.check
  dsimp only
  split
  · exact (WP.spec_ok _).mpr trivial
  · have hsingle : sorts.val.length = 1 := by scalar_tac
    have hidx : (0#usize).val < sorts.val.length := by simp [hsingle]
    step with Slice.index_usize_spec sorts 0#usize hidx as ⟨decl, hdecl⟩
    change (if decl.default.isSome then
      ok (core.result.Result.Err sort_automata.CheckError.UnsupportedSource) else _) ⦃ result =>
        CheckedAt sorts.val query candidate limits result ⦄
    have hsource : sorts.val = [decl] := by
      cases ha : sorts.val with
      | nil => simp [ha] at hsingle
      | cons actual tail =>
        have htail : tail = [] := List.length_eq_zero_iff.mp (by simpa [ha] using hsingle)
        subst tail
        have heq : decl = actual := by simpa [ha] using hdecl
        simp [heq]
    split
    · exact (WP.spec_ok _).mpr trivial
    · rename_i hdef
      have hexplicit : decl.default = none := by
        cases he : decl.default with
        | none => rfl
        | some other =>
          apply (hdef ?_).elim
          rw [he]
          rfl
      split
      · exact (WP.spec_ok _).mpr trivial
      · split
        · exact (WP.spec_ok _).mpr trivial
        · step with TreeAutomataNative.validate_spec candidate.symbols candidate.default
            candidate.applications candidate.accepting limits.cases limits.states as ⟨table, htable⟩
          cases table with
          | Err error => cases error <;> exact (WP.spec_ok _).mpr trivial
          | Ok machine =>
            obtain ⟨hMachine, hv⟩ := htable
            dsimp only
            simp only [lift, bind_ok]
            have hmul := Usize.checked_mul_bv_spec candidate.accepting.len decl.cases.deref.len
            cases hmulout : Usize.checked_mul candidate.accepting.len decl.cases.deref.len with
            | none => exact (WP.spec_ok _).mpr trivial
            | some mask =>
              rw [hmulout] at hmul
              dsimp only at hmul ⊢
              split
              · exact (WP.spec_ok _).mpr trivial
              · rename_i hWidth
                have heq : candidate.shapes.len = candidate.accepting.len :=
                  not_ne_iff.mp (fun hn => hWidth (bne_iff_ne.mpr hn))
                have hwidth : candidate.shapes.val.length = candidate.accepting.val.length :=
                  congrArg UScalar.val heq
                split
                · exact (WP.spec_ok _).mpr trivial
                · rename_i hMask
                  have hlen : candidate.passed.val.length =
                      candidate.shapes.val.length * decl.cases.deref.val.length := by
                    rw [hwidth]
                    change candidate.passed.len.val = candidate.accepting.len.val * decl.cases.deref.len.val
                    rw [← hmul.2.1]
                    exact congrArg UScalar.val (not_ne_iff.mp (fun hn => hMask (bne_iff_ne.mpr hn)))
                  subst machine
                  step with arity_bound_spec decl.cases.deref candidate.symbols limits.arity as ⟨arity, harity⟩
                  cases arity with
                  | none => exact (WP.spec_ok _).mpr trivial
                  | some largest =>
                    have hc := harity largest rfl
                    have hroom := arity_room hc
                    step with Usize.add_spec (x := largest) (y := 1#usize) hroom as ⟨overflow, hoverflow⟩
                    have hb : ∀ row ∈ candidate.symbols.val,
                        row.destination.val < candidate.shapes.val.length := by
                      intro row hrow
                      rw [hwidth]
                      exact hv.symbols.bounds row hrow
                    have hd : candidate.default.val < candidate.shapes.val.length := by
                      rw [hwidth]
                      exact hv.default
                    step with check_atoms_spec decl.cases.deref candidate.symbols candidate.shapes
                      candidate.passed candidate.default hlen hb hd as ⟨atoms, hatoms⟩
                    split
                    · rename_i hAtom
                      step with check_states_spec decl.cases.deref candidate.symbols candidate.shapes
                        candidate.passed candidate.accepting (decide (query = decl.name)) hlen hwidth
                        as ⟨states, hstates⟩
                      split
                      · rename_i hState
                        have hshape : candidate.applications.val.length =
                            candidate.shapes.val.length * candidate.shapes.val.length := by
                          rw [hwidth]
                          exact hv.shape
                        have happ : ∀ state ∈ candidate.applications.val, state.val < candidate.shapes.val.length := by
                          intro state hstate
                          rw [hwidth]
                          exact hv.applications state hstate
                        step with check_pairs_spec decl.cases.deref candidate.symbols candidate.shapes
                          candidate.passed candidate.applications decl.name overflow hlen hshape happ
                          as ⟨pairs, hpairs⟩
                        split
                        · rename_i hPair
                          have hcert := hpairs hPair
                          have hval : overflow.val = largest.val + 1 := hoverflow
                          rw [hval] at hcert
                          have hcLen : decl.cases.deref.val = decl.cases.val := by simp [Vec.deref]
                          refine (WP.spec_ok _).mpr ⟨decl, largest, hsource, hexplicit, rfl,
                            hv, hwidth, ?_, ?_, ?_, ?_⟩
                          · simpa only [hcLen] using hc
                          · simpa only [hcLen] using hatoms hAtom
                          · simpa only [hcLen] using hstates hState
                          · simpa only [hcLen] using hcert
                        · exact (WP.spec_ok _).mpr trivial
                      · exact (WP.spec_ok _).mpr trivial
                    · exact (WP.spec_ok _).mpr trivial

open RwLog.Optimized.SortAutomata (groundSpine groundSpine_eq prefix_append)

def oneDeclaration (nm : Option Nat → Sym) (decl : sort_decision.Declaration) : SortDef :=
  ⟨decl.cases.val.map (decodeCase nm), none⟩

def oneSource (nm : Option Nat → Sym) (decl : sort_decision.Declaration) : Sorts :=
  [(symbol nm decl.name, oneDeclaration nm decl)]

def knownHeads (nm : Option Nat → Sym) (candidate : sort_automata.Candidate) : Finset Sym :=
  (candidate.symbols.val.map fun row => symbol nm row.symbol).toFinset

def Encoded (nm : Option Nat → Sym) (decl : sort_decision.Declaration)
    (candidate : sort_automata.Candidate) (overflow state : Nat) (term : GTerm) : Prop :=
  ∃ shape : Shape, candidate.shapes.val[state]? = some shape ∧
    ((candidate.symbols.val[shape.root.val]?).map tree_automata.SymbolRow.symbol).map (symbol nm) =
      (if (groundSpine term).1 ∈ knownHeads nm candidate then some (groundSpine term).1 else none) ∧
    shape.arity.val = min (groundSpine term).2.length overflow ∧
    ∀ i (hi : i < decl.cases.val.length), Flag candidate.passed.val decl.cases.val.length state i ↔
      PrefixOK (oneSource nm decl) (decodeCase nm (decl.cases.val[i]'hi)).2 (groundSpine term).2

private theorem singleton_mem (decl : sort_decision.Declaration) (term : GTerm) :
    (oneSource nm decl).Mem (symbol nm decl.name) term ↔
      ∃ requirements, (oneDeclaration nm decl).caseOf (groundSpine term).1 (groundSpine term).2.length =
          some requirements ∧ PrefixOK (oneSource nm decl) requirements (groundSpine term).2 := by
  have hlook : (oneSource nm decl).lookup (symbol nm decl.name) = some (oneDeclaration nm decl) := by
    simp [oneSource]
  constructor
  · intro h
    cases h with
    | case hd hs hc hargs =>
      rw [hlook] at hd
      obtain rfl := Option.some.inj hd
      rw [groundSpine_eq] at hs
      have hhead := congrArg Prod.fst (Option.some.inj hs)
      have hargs' := congrArg Prod.snd (Option.some.inj hs)
      rw [hhead, hargs']
      exact ⟨_, hc, hargs⟩
    | rest hd _ _ hrest _ _ =>
      rw [hlook] at hd
      obtain rfl := Option.some.inj hd
      cases hrest
  · rintro ⟨requires, hcase, hargs⟩
    exact .case hlook (groundSpine_eq term) hcase hargs

private theorem source_case_found (decl : sort_decision.Declaration) {head : Sym} {arity : Nat}
    {requirements : List (Option Name)}
    (h : (oneDeclaration nm decl).caseOf head arity = some requirements) :
    ∃ row ∈ decl.cases.val, symbol nm row.constructor = head ∧ row.children.val.length = arity := by
  unfold SortDef.caseOf oneDeclaration at h
  dsimp only at h
  cases hm : (decl.cases.val.map (decodeCase nm)).find?
      (fun c => decide (c.1 = head ∧ c.2.length = arity)) with
  | none => rw [hm] at h; cases h
  | some entry =>
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hm)
    have hf : decide ((decodeCase nm row).1 = head ∧ (decodeCase nm row).2.length = arity) = true :=
      List.find?_some (p := fun c : RwLog.Optimized.SortAutomata.Case =>
        decide (c.1 = head ∧ c.2.length = arity)) hm
    exact ⟨row, hrow, by simpa [decodeCase] using of_decide_eq_true hf⟩

private theorem source_case_overflow (decl : sort_decision.Declaration) {largest : Nat}
    (hbound : ∀ row ∈ decl.cases.val, row.children.val.length ≤ largest)
    (head : Sym) (n : Nat) :
    (oneDeclaration nm decl).caseOf head (min n (largest + 1)) = (oneDeclaration nm decl).caseOf head n := by
  by_cases hn : n ≤ largest + 1
  · rw [Nat.min_eq_left hn]
  · have hnone (k : Nat) (hk : largest < k) :
        (oneDeclaration nm decl).caseOf head k = none := by
      cases hc : (oneDeclaration nm decl).caseOf head k with
      | none => rfl
      | some requirements =>
        obtain ⟨row, hm, _, he⟩ := source_case_found decl hc
        have h := hbound row hm
        rw [he] at h
        exact (Nat.not_lt_of_ge h hk).elim
    rw [Nat.min_eq_right (by omega), hnone _ (by omega), hnone _ (by omega)]

theorem member_exact (hnm : Function.Injective nm) (decl : sort_decision.Declaration)
    (candidate : sort_automata.Candidate) (largest limit : Usize) (state : Nat) (term : GTerm)
    (hcovered : Coverage decl.cases.val candidate.symbols.val limit.val largest.val)
    (h : Encoded nm decl candidate (largest.val + 1) state term) :
    MemberAt decl.cases.val candidate.symbols.val candidate.shapes.val candidate.passed.val state ↔
      (oneSource nm decl).Mem (symbol nm decl.name) term := by
  obtain ⟨shape, hshape, hhead, harity, hbits⟩ := h
  let head := (groundSpine term).1
  let args := (groundSpine term).2
  change ((candidate.symbols.val[shape.root.val]?).map tree_automata.SymbolRow.symbol).map (symbol nm) =
    (if head ∈ knownHeads nm candidate then some head else none) at hhead
  rw [singleton_mem]
  cases hcode : (candidate.symbols.val[shape.root.val]?).map tree_automata.SymbolRow.symbol with
  | none =>
    rw [hcode] at hhead
    have hUntracked : head ∉ knownHeads nm candidate := by
      intro hm
      simp [hm] at hhead
    constructor
    · rintro ⟨other, code, _, hother, hc, _, _, _⟩
      rw [hshape] at hother
      obtain rfl := Option.some.inj hother
      rw [hcode] at hc
      cases hc
    · rintro ⟨req, hr, _⟩
      obtain ⟨row, hrow, he, _⟩ := source_case_found decl hr
      obtain ⟨_, _, code, hmem, hcode⟩ := hcovered.rows row hrow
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
      (case_position_spec decl.cases.deref code shape.arity)
    have hderef : decl.cases.deref.val = decl.cases.val := by simp [Vec.deref]
    rw [hderef] at hselected
    have hexact : (oneDeclaration nm decl).caseOf head args.length =
        (decl.cases.val[selected.val]?).map (fun row => (decodeCase nm row).2) := by
      have hs := case_position_source hnm hselected
      rw [hHead, harity] at hs
      change (oneDeclaration nm decl).caseOf head (min args.length (largest.val + 1)) =
        (decl.cases.val[selected.val]?).map (fun row => (decodeCase nm row).2) at hs
      have hmax (row) (hm : row ∈ decl.cases.val) : row.children.val.length ≤ largest.val :=
        (hcovered.rows row hm).1
      rw [source_case_overflow (nm := nm) decl hmax head args.length] at hs
      exact hs
    have hmember : MemberAt decl.cases.val candidate.symbols.val candidate.shapes.val
          candidate.passed.val state ↔
        selected.val < decl.cases.val.length ∧ Flag candidate.passed.val decl.cases.val.length state selected.val := by
      constructor
      · rintro ⟨other, otherCode, otherIndex, hother, hc, hfirst, hi, hf⟩
        rw [hshape] at hother
        obtain rfl := Option.some.inj hother
        rw [hcode] at hc
        obtain rfl := Option.some.inj hc
        obtain rfl := hfirst.unique hselected
        exact ⟨hi, hf⟩
      · rintro ⟨hi, hf⟩
        exact ⟨shape, code, selected, hshape, hcode, hselected, hi, hf⟩
    rw [hmember, hexact]
    by_cases hi : selected.val < decl.cases.val.length
    · rw [List.getElem?_eq_getElem hi]
      have hb := hbits selected.val hi
      simp [hi, hb]
    · rw [List.getElem?_eq_none (Nat.le_of_not_gt hi)]
      simp [hi]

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

private theorem encoded_symbol (hnm : Function.Injective nm) (decl : sort_decision.Declaration)
    (candidate : sort_automata.Candidate) (largest : Usize)
    (hv : TreeAutomataNative.Valid (tableOf candidate))
    (hatoms : AtomsAt decl.cases.val candidate.symbols.val candidate.shapes.val candidate.passed.val
      candidate.default) (head : Sym) :
    Encoded nm decl candidate (largest.val + 1)
      ((TreeAutomataNative.model nm (tableOf candidate) hv).symbol head).val (.sym head) := by
  let machine := TreeAutomataNative.model nm (tableOf candidate) hv
  change Encoded nm decl candidate (largest.val + 1) (machine.symbol head).val (.sym head)
  by_cases hp : head ∈ knownHeads nm candidate
  · obtain ⟨row, hrow, hcode⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    obtain ⟨i, hi, hrowi⟩ := List.getElem_of_mem hrow
    have hval : (machine.symbol head).val = row.destination.val := by
      rw [← hcode]
      change ((TreeAutomataNative.model nm (tableOf candidate) hv).symbol (nm (some row.symbol.val))).val =
        row.destination.val
      rw [← TreeAutomataNative.symbol_model hnm (tableOf candidate) hv row.symbol]
      have hd : (candidate.symbols.val.map tree_automata.SymbolRow.symbol).Nodup :=
        hv.symbols.distinct
      simp only [TreeAutomataNative.lookupSymbol, tableOf, find_symbol_row hd hrow]
      rfl
    rw [hval]
    have ha := hatoms.tracked i hi
    rw [hrowi] at ha
    obtain ⟨shape, hshape, hroot, harity, hbits⟩ := ha
    refine ⟨shape, hshape, ?_, ?_, ?_⟩
    · change ((candidate.symbols.val[shape.root.val]?).map tree_automata.SymbolRow.symbol).map (symbol nm) =
        (if head ∈ knownHeads nm candidate then some head else none)
      rw [ite_eq_left hp, hroot, List.getElem?_eq_getElem hi, hrowi]
      exact congrArg some hcode
    · simpa [groundSpine] using harity
    · intro index hi
      exact ⟨fun _ => by simp [groundSpine, PrefixOK], fun _ => hbits index hi⟩
  · have hp' : head ∉ machine.tracked := hp
    rw [machine.symbol_untracked hp']
    change Encoded nm decl candidate (largest.val + 1) candidate.default.val (.sym head)
    obtain ⟨shape, hshape, hroot, harity, hbits⟩ := hatoms.other
    refine ⟨shape, hshape, ?_, ?_, ?_⟩
    · change ((candidate.symbols.val[shape.root.val]?).map tree_automata.SymbolRow.symbol).map (symbol nm) =
        (if head ∈ knownHeads nm candidate then some head else none)
      rw [ite_eq_right hp, hroot, List.getElem?_eq_none (Nat.le_refl _)]
      rfl
    · simpa [groundSpine] using harity
    · intro index hi
      exact ⟨fun _ => by simp [groundSpine, PrefixOK], fun _ => hbits index hi⟩

private theorem bounded_succ (i bound : Nat) :
    min (min i bound + 1) bound = min (i + 1) bound := by
  by_cases hi : i ≤ bound
  · rw [Nat.min_eq_left hi]
  · have h1 : bound ≤ i := by omega
    have h2 : bound ≤ i + 1 := by omega
    rw [Nat.min_eq_right h1, Nat.min_eq_right (Nat.le_succ _), Nat.min_eq_right h2]

private theorem clipped_argument {requirements : List (Option Name)} {bound i : Nat}
    (hlen : requirements.length ≤ bound) :
    requirements[min i (bound + 1)]? = requirements[i]? := by
  by_cases hi : i ≤ bound + 1
  · rw [Nat.min_eq_left hi]
  · rw [Nat.min_eq_right (by omega), List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

private theorem encoded_application (hnm : Function.Injective nm) (decl : sort_decision.Declaration)
    (candidate : sort_automata.Candidate) (largest limit : Usize)
    (hv : TreeAutomataNative.Valid (tableOf candidate))
    (hwidth : candidate.shapes.val.length = candidate.accepting.val.length)
    (hcovered : Coverage decl.cases.val candidate.symbols.val limit.val largest.val)
    (hpairs : PairsAt decl.cases.val candidate.symbols.val candidate.shapes.val candidate.passed.val
      candidate.applications.val decl.name (largest.val + 1) candidate.applications.val.length)
    (left right : TreeAutomataNative.State (tableOf candidate)) (l r : GTerm)
    (hl : Encoded nm decl candidate (largest.val + 1) left.val l)
    (hr : Encoded nm decl candidate (largest.val + 1) right.val r) :
    Encoded nm decl candidate (largest.val + 1) (TreeAutomataNative.applicationAt (tableOf candidate) hv left right).val
      (.app l r) := by
  let count := candidate.accepting.val.length
  let index := left.val * count + right.val
  have hi : index < candidate.applications.val.length :=
    TreeAutomataNative.application_index_lt (tableOf candidate) hv left right
  have hrbound : right.val < count := right.isLt
  have hn : 0 < count := Nat.zero_lt_of_lt hrbound
  have hdiv : index / count = left.val := by
    change (left.val * count + right.val) / count = left.val
    rw [Nat.mul_comm left.val count, Nat.mul_add_div hn, Nat.div_eq_of_lt hrbound, Nat.add_zero]
  have hmod : index % count = right.val := Nat.mul_add_mod_of_lt hrbound
  obtain ⟨output, houtput, ht⟩ := hpairs index hi
  rw [hwidth, hdiv, hmod] at ht
  have hout : (TreeAutomataNative.applicationAt (tableOf candidate) hv left right).val = output.val := by
    rw [List.getElem?_eq_getElem hi] at houtput
    exact congrArg UScalar.val (Option.some.inj houtput)
  rw [hout]
  obtain ⟨old, updated, rightMember, hold, hupdated, hsRoot, hsArity, hright, hbits⟩ := ht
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
  · intro i hi
    have hm := (hcovered.rows _ (List.getElem_mem hi)).1
    have hrightExact := hright.trans (member_exact hnm decl candidate largest limit right.val r hcovered hr)
    have harg := requires_exact hnm (decl.cases.val[i]'hi) leftShape.arity.val decl.name
      (oneDeclaration nm decl) rightMember r hrightExact
    have hlen : (decodeCase nm decl.cases.val[i]).2.length ≤ largest.val := by
      simpa [decodeCase] using hm
    have he := clipped_argument (i := (groundSpine l).2.length) hlen
    rw [← harity] at he
    unfold ArgumentOK at harg
    rw [he] at harg
    have hh := (hbits i hi hi).trans (and_congr (hleftBits i hi) harg)
    exact hh.trans (prefix_append _ _ _ _).symm

theorem encoded_run (hnm : Function.Injective nm) (decl : sort_decision.Declaration)
    (query : U32) (candidate : sort_automata.Candidate) (largest limit : Usize)
    (h : TableChecks decl query candidate limit largest) (term : GTerm) :
    Encoded nm decl candidate (largest.val + 1)
      ((TreeAutomataNative.model nm (tableOf candidate) h.valid).run term).val term := by
  induction term with
  | var impossible => nomatch impossible
  | sym head => exact encoded_symbol hnm decl candidate largest h.valid h.atoms head
  | app left right hl hr =>
    exact encoded_application hnm decl candidate largest limit h.valid h.width h.coverage h.pairs _ _ left right hl hr

theorem language_exact (hnm : Function.Injective nm) (decl : sort_decision.Declaration)
    (query : U32) (candidate : sort_automata.Candidate) (largest limit : Usize)
    (h : TableChecks decl query candidate limit largest) (term : GTerm) :
    (TreeAutomataNative.model nm (tableOf candidate) h.valid).accepts term = true ↔
      (oneSource nm decl).Mem (symbol nm query) term := by
  let state := (TreeAutomataNative.model nm (tableOf candidate) h.valid).run term
  have hbound : state.val < candidate.shapes.val.length := h.width.symm ▸ state.isLt
  have haccept := h.accepting state.val hbound
  have hmem := member_exact hnm decl candidate largest limit state.val term h.coverage
    (encoded_run hnm decl query candidate largest limit h term)
  unfold AcceptingAt at haccept
  have hidx : state.val < candidate.accepting.val.length := state.isLt
  rw [List.getElem?_eq_getElem hidx, Option.some.injEq, decide_eq_true_eq] at haccept
  change candidate.accepting.val[state.val] = true ↔ _
  rw [haccept, hmem]
  constructor
  · rintro ⟨rfl, hm⟩
    exact hm
  · intro hm
    obtain rfl := symbol_injective hnm (only_declared hm)
    exact ⟨rfl, hm⟩

/-- A successful native certificate implements the fixed source sort
language of the declaration table that the checker inspected. -/
theorem check_source_spec (hnm : Function.Injective nm) (sorts : Slice sort_decision.Declaration)
    (query : U32) (candidate : sort_automata.Candidate) (limits : sort_automata.Limits)
    (S : Sorts) (hS : SortDecision.SortsAt nm sorts S) :
    sort_automata.check sorts query candidate limits ⦃ result =>
      match result with
      | .Ok machine => ∃ hv : TreeAutomataNative.Valid machine,
          ∀ term, (TreeAutomataNative.model nm machine hv).accepts term = true ↔
            S.Mem (symbol nm query) term
      | .Err _ => True ⦄ := by
  refine WP.spec_mono (check_spec sorts query candidate limits) ?_
  intro checked h
  cases checked with
  | Err error => trivial
  | Ok machine =>
    obtain ⟨decl, largest, hsorts, hdefault, hmachine, hc⟩ := h
    subst machine
    have he : S = oneSource nm decl := by
      unfold SortDecision.SortsAt at hS
      rw [hsorts] at hS
      simpa [oneSource, oneDeclaration, SortDecision.decodeDeclaration, hdefault] using hS.symm
    rw [he]
    exact ⟨hc.valid, language_exact hnm decl query candidate largest limits.arity hc⟩

/-- A successful membership result for a ground arena handle is the
fixed source sort judgment. Malformed terms and the two resource limits
are kept distinct. -/
theorem accepts_source_spec (hnm : Function.Injective nm) (machine : TreeAutomataNative.Machine)
    (hv : TreeAutomataNative.Valid machine) (S : Sorts) (query : U32)
    (hexact : ∀ term, (TreeAutomataNative.model nm machine hv).accepts term = true ↔
      S.Mem (symbol nm query) term) (arena : store.Store) (term : store.TermId) (visits : Usize)
    (hi : Inv arena) (hr : Room arena visits.val) :
    tree_automata.accepts machine arena term visits ⦃ result after =>
      RootBoundary.UnchangedWithin arena after visits result.2 ∧
      match result.1 with
      | .Ok accepted => ∃ ground, FinitePlan.GroundAt nm arena.nodes.val term.val ground ∧
          (accepted = true ↔ S.Mem (symbol nm query) ground)
      | .Err .Malformed => ¬ TreeAutomataNative.IsGround nm arena term
      | .Err .VisitLimit | .Err .DepthLimit => True ⦄ := by
  refine WP.spec_mono (TreeAutomataNative.accepts_spec hnm machine hv arena term visits hi hr) ?_
  rintro ⟨⟨result, remaining⟩, after⟩ ⟨hstore, hresult⟩
  refine ⟨hstore, ?_⟩
  cases result with
  | Err error => cases error <;> exact hresult
  | Ok answer =>
    obtain ⟨ground, hterm, haccept⟩ := hresult
    refine ⟨ground, hterm, ?_⟩
    rw [haccept]
    exact hexact ground

/-- If checked tables are used for a reachability query, every exact
answer decides source-sort emptiness. Exhausting either bound leaves
the checked machine available for later membership queries. -/
theorem is_empty_source_spec (hnm : Function.Injective nm) (machine : TreeAutomataNative.Machine)
    (hv : TreeAutomataNative.Valid machine) (S : Sorts) (query : U32)
    (hexact : ∀ term, (TreeAutomataNative.model nm machine hv).accepts term = true ↔
      S.Mem (symbol nm query) term) (seedLimit pairLimit : Usize) :
    tree_automata.is_empty machine seedLimit pairLimit ⦃ result =>
      match result with
      | .Exact empty reached pairs =>
        (empty = true ↔ ∀ term, ¬ S.Mem (symbol nm query) term) ∧
          reached.val = (TreeAutomataNative.model nm machine hv).reachable.card ∧
          pairs.val = reached.val ^ 2 ∧ pairs.val ≤ pairLimit.val
      | .SeedLimit | .PairLimit => True ⦄ := by
  refine WP.spec_mono (TreeAutomataNative.is_empty_spec hnm machine hv seedLimit pairLimit) ?_
  intro result hresult
  cases result with
  | SeedLimit => trivial
  | PairLimit => trivial
  | Exact empty reached pairs =>
    obtain ⟨hempty, hcounts⟩ := hresult
    refine ⟨?_, hcounts⟩
    rw [hempty, RwLog.Optimized.TreeAutomata.Automaton.isEmpty_iff]
    constructor
    · intro hnone term hmem
      have ht := (hexact term).mpr hmem
      rw [hnone term] at ht
      cases ht
    · intro hnone term
      cases hresult : (TreeAutomataNative.model nm machine hv).accepts term with
      | false => rfl
      | true => exact (hnone term ((hexact term).mp hresult)).elim

end RwLogVerified.SortAutomataNative
