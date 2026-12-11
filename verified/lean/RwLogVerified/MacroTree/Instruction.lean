import RwLogVerified.MacroTree.Rank
import RwLogVerified.MacroTree.Scope
import RwLogVerified.TreeAutomataNative

/-! One emitted instruction evaluates either a constructor or an exact prior-state lookup. -/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_core alloc.vec RwLog

namespace RwLogVerified.MacroTree

def BoundedStates (width : Nat) (states : List Usize) : Prop :=
  ∀ value ∈ states, value.val < width

def TablesAt (width length : Nat) (tables : List (Vec Usize)) : Prop :=
  ∀ row ∈ tables, row.val.length = length ∧ BoundedStates width row.val

def InstructionAt (nm : Option Nat → Sym) (machine : tree_automata.Machine)
    (checked : TreeAutomataNative.Valid machine) (layout : macro_tree.Layout) (valuation : Usize)
    (tables : List (Vec Usize)) (children values : List Usize)
    (instruction : macro_tree.Instruction) (out : Usize) : Prop :=
  match instruction with
  | .Symbol code =>
    out.val = ((TreeAutomataNative.model nm machine checked).symbol (nm (some code.val))).val
  | .Application left right =>
    ∃ l r : Usize, values[left.val]? = some l ∧ values[right.val]? = some r ∧
      ∃ (hl : l.val < machine.accepting.val.length) (hr : r.val < machine.accepting.val.length),
        out.val = ((TreeAutomataNative.model nm machine checked).apply ⟨l.val, hl⟩ ⟨r.val, hr⟩).val
  | .Parameter index => out.val = Valuation.read layout.width.val valuation.val index.val
  | .Child state position arguments =>
    ∃ child : Usize, ∃ row : Vec Usize, children[position.val]? = some child ∧ tables[child.val]? = some row ∧
      row.val[state.val * layout.valuations.val +
        Valuation.rank layout.width.val ((argumentDigits arguments.val values).map UScalar.val)]? = some out

theorem evaluate_instruction_spec {nm : Option Nat → Sym} (hnm : Function.Injective nm)
    {parameters states width capacity : Nat} (layout : macro_tree.Layout) (h : LayoutAt parameters states width capacity layout)
    (machine : tree_automata.Machine) (checked : TreeAutomataNative.Valid machine)
    (machineWidth : machine.accepting.val.length = width) (valuation fuel : Usize)
    (tables : Slice (Vec Usize)) (tablesValid : TablesAt width layout.summary.val tables.val)
    (children values : Slice Usize) (hchildren : ∀ child ∈ children.val, child.val < tables.val.length)
    (hvalues : BoundedStates width values.val) (flags : List Bool) (hflags : flags.length = values.val.length)
    (instruction : macro_tree.Instruction) (restricted : Bool)
    (scope : Scoped states parameters children.val.length flags instruction restricted) :
    macro_tree.evaluate_instruction layout machine tables children instruction valuation values fuel ⦃ result left =>
      left.val ≤ fuel.val ∧ (∀ out, result = some out → out.val < width ∧
        InstructionAt nm machine checked layout valuation tables.val children.val values.val instruction out) ⦄ := by
  unfold macro_tree.evaluate_instruction
  step with spend_spec fuel 1#usize as ⟨paid, left, hpaid, hleft⟩
  have leftBound : left.val ≤ fuel.val := by split at hleft <;> omega
  split
  · cases instruction <;> dsimp only
    case Symbol code =>
      step with spend_spec left machine.symbols.len as ⟨read, fuel2, hread, hfuel2⟩
      have readBound : fuel2.val ≤ fuel.val := by split at hfuel2 <;> omega
      split
      · have modeled : tree_automata.Machine.transition_symbol machine code ⦃ out =>
            out.val = ((TreeAutomataNative.model nm machine checked).symbol (nm (some code.val))).val ⦄ := by
          unfold tree_automata.Machine.transition_symbol
          refine WP.spec_mono (TreeAutomataNative.symbol_state_spec machine.symbols machine.default code) ?_
          intro out eq
          rw [eq, TreeAutomataNative.symbol_model hnm machine checked code]
        step with modeled as ⟨out, hout⟩
        refine ⟨readBound, ?_⟩
        intro result equality
        cases equality
        have bound := ((TreeAutomataNative.model nm machine checked).symbol (nm (some code.val))).isLt
        exact ⟨by omega, hout⟩
      · exact (WP.spec_ok _).mpr ⟨readBound, by simp⟩
    case Application l r =>
      obtain ⟨p, q, hp, hq, _⟩ := scope
      have lBound := (List.getElem?_eq_some_iff.mp hp).1
      have rBound := (List.getElem?_eq_some_iff.mp hq).1
      have hl : l.val < values.val.length := by omega
      have hr : r.val < values.val.length := by omega
      step with Slice.index_usize_spec values l hl as ⟨lv, hlv⟩
      step with Slice.index_usize_spec values r hr as ⟨rv, hrv⟩
      have hlMachine : lv.val < machine.accepting.val.length := by
        rw [machineWidth, hlv]
        exact hvalues _ (List.getElem_mem hl)
      have hrMachine : rv.val < machine.accepting.val.length := by
        rw [machineWidth, hrv]
        exact hvalues _ (List.getElem_mem hr)
      have modeled : tree_automata.Machine.transition_application machine lv rv ⦃ out =>
          out.val = ((TreeAutomataNative.model nm machine checked).apply ⟨lv.val, hlMachine⟩ ⟨rv.val, hrMachine⟩).val ⦄ := by
        unfold tree_automata.Machine.transition_application
        exact TreeAutomataNative.application_state_spec machine checked lv rv hlMachine hrMachine
      step with modeled as ⟨out, hout⟩
      refine ⟨leftBound, ?_⟩
      intro result equality
      cases equality
      have fit := ((TreeAutomataNative.model nm machine checked).apply ⟨lv.val, hlMachine⟩ ⟨rv.val, hrMachine⟩).isLt
      refine ⟨by omega, lv, rv, ?_, ?_, hlMachine, hrMachine, hout⟩
      · rw [hlv, List.getElem?_eq_getElem hl]
      · rw [hrv, List.getElem?_eq_getElem hr]
    case Parameter index =>
      have hi : index.val < layout.powers.val.length := by rw [h.parameter_count]; exact scope.1
      step with Vec.index_usize_spec layout.powers index hi as ⟨weight, hweight⟩
      have weightEq : weight.val = width ^ index.val := by rw [hweight]; exact h.powers.lookup _ hi
      have weightPos : weight.val ≠ 0 := by rw [weightEq]; exact (Nat.pow_pos h.width_pos).ne'
      step with Usize.div_spec valuation (y := weight) weightPos as ⟨scaled, hscaled⟩
      have widthPos : layout.width.val ≠ 0 := by rw [h.width_eq]; exact h.width_pos.ne'
      step with Usize.rem_spec scaled (y := layout.width) widthPos as ⟨out, hout⟩
      refine ⟨leftBound, ?_⟩
      intro result equality
      cases equality
      rw [hout]
      refine ⟨by rw [h.width_eq]; exact Nat.mod_lt _ h.width_pos, ?_⟩
      simp only [InstructionAt, Valuation.read, hout, hscaled, weightEq, h.width_eq]
    case Child state position arguments =>
      obtain ⟨hs, hp, hcount, harguments, _⟩ := scope
      step with spend_spec left arguments.len as ⟨paidArgs, rest, hpaidArgs, hrest⟩
      have argsBound : rest.val ≤ fuel.val := by split at hrest <;> omega
      split
      · have count : arguments.deref.val.length = parameters := by simpa only [Vec.deref, Slice.from_val] using hcount
        have hrefs : ∀ i ∈ arguments.deref.val, i.val < values.val.length := by
          intro i member
          have inFlags := harguments i (by simpa only [Vec.deref, Slice.from_val] using member)
          rw [← hflags]
          exact (List.getElem?_eq_some_iff.mp inFlags).1
        step with arguments_rank_spec layout h arguments.deref values count hrefs hvalues as ⟨rank, rankEq, rankBound⟩
        step with Slice.index_usize_spec children position hp as ⟨child, hchild⟩
        have childIn : child.val < tables.val.length := hchildren child (hchild ▸ List.getElem_mem hp)
        step with Slice.index_usize_spec tables child childIn as ⟨row, hrow⟩
        have hRow := tablesValid row (hrow ▸ List.getElem_mem childIn)
        have indexBound : state.val * layout.valuations.val + rank.val < layout.summary.val := by
          rw [h.summary_length]
          have hs' : state.val + 1 ≤ states := by omega
          have fit := Nat.mul_le_mul_right layout.valuations.val hs'
          rw [Nat.add_mul, Nat.one_mul] at fit
          omega
        have mulFit : state.val * layout.valuations.val ≤ Usize.max := by scalar_tac
        step with Usize.mul_spec (x := state) (y := layout.valuations) mulFit as ⟨offset, hoffset⟩
        have addFit : offset.val + rank.val ≤ Usize.max := by scalar_tac
        step with Usize.add_spec (x := offset) (y := rank) addFit as ⟨index, hindex⟩
        have indexEq : index.val = state.val * layout.valuations.val + rank.val := hindex.trans (by rw [hoffset])
        have fit : index.val < row.val.length := by rw [indexEq, hRow.1]; exact indexBound
        step with Vec.index_usize_spec row index fit as ⟨out, hout⟩
        refine ⟨argsBound, ?_⟩
        intro result equality
        cases equality
        refine ⟨hRow.2 _ (hout ▸ List.getElem_mem fit), child, row, ?_, ?_, ?_⟩
        · rw [hchild, List.getElem?_eq_getElem hp]
        · rw [hrow, List.getElem?_eq_getElem childIn]
        · have rawRank : rank.val = Valuation.rank layout.width.val ((argumentDigits arguments.val values.val).map UScalar.val) := by
            simpa only [Vec.deref, Slice.from_val, h.width_eq] using rankEq
          rw [← rawRank, ← indexEq, hout, List.getElem?_eq_getElem fit]
      · exact (WP.spec_ok _).mpr ⟨argsBound, by simp⟩
  · exact (WP.spec_ok _).mpr ⟨leftBound, by simp⟩

end RwLogVerified.MacroTree
