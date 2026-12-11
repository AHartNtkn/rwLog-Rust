import RwLog.Optimized.TreeAutomata
import RwlogSorts.Funs

/-!
# Native tree automata

Checked immutable views supply the symbol partition and every dense
application transition of the bottom-up source model.
-/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_sorts RwLog

namespace RwLogVerified.Runtime.Sorts.TreeAutomataNative

open RwLog.Optimized.TreeAutomata (Automaton)
variable {nm : Option Nat → Sym}

abbrev Machine := tree_automata.Machine
abbrev SymbolRow := tree_automata.SymbolRow

structure SymbolsAt (rows : List SymbolRow) (states : Nat) : Prop where
  bounds : ∀ row ∈ rows, row.destination.val < states
  distinct : (rows.map tree_automata.SymbolRow.symbol).Nodup

structure Valid (machine : Machine) : Prop where
  default : machine.default.val < machine.accepting.val.length
  shape : machine.application.val.length = machine.accepting.val.length * machine.accepting.val.length
  symbols : SymbolsAt machine.symbols.val machine.accepting.val.length
  applications : ∀ destination ∈ machine.application.val, destination.val < machine.accepting.val.length

abbrev State (machine : Machine) := Fin machine.accepting.val.length

private theorem valid_symbol_spec (row : SymbolRow) (previous : Option U32) (states : Usize) :
    tree_automata.valid_symbol row previous states ⦃ result =>
      result = true → row.destination.val < states.val ∧
        ∀ key, previous = some key → key.val < row.symbol.val ⦄ := by
  unfold tree_automata.valid_symbol
  split
  · exact (WP.spec_ok _).mpr (by simp)
  · have hb : row.destination.val < states.val := by scalar_tac
    cases previous with
    | none => exact (WP.spec_ok _).mpr (fun _ => ⟨hb, by simp⟩)
    | some key =>
      apply (WP.spec_ok _).mpr
      intro hok
      refine ⟨hb, ?_⟩
      intro other he
      have heq := Option.some.inj he
      subst other
      scalar_tac

private def PreviousAt (rows : List SymbolRow) (previous : Option U32) : Prop :=
  ∀ row ∈ rows, ∃ key, previous = some key ∧ row.symbol.val ≤ key.val

private theorem extend_symbols {rows : List SymbolRow} {previous : Option U32}
    {row : SymbolRow} {n : Nat} (hp : SymbolsAt rows n) (ho : PreviousAt rows previous)
    (hb : row.destination.val < n)
    (hnew : ∀ key, previous = some key → key.val < row.symbol.val) :
    SymbolsAt (rows ++ [row]) n ∧ PreviousAt (rows ++ [row]) (some row.symbol) := by
  have hlt (entry : SymbolRow) (h : entry ∈ rows) : entry.symbol.val < row.symbol.val := by
    obtain ⟨key, hk, hle⟩ := ho entry h
    exact hle.trans_lt (hnew key hk)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro entry hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hp.bounds entry hm
    · obtain rfl := List.mem_singleton.mp hm
      exact hb
  · rw [List.map_append, List.map_singleton, ← List.concat_eq_append, List.nodup_concat]
    refine ⟨?_, hp.distinct⟩
    intro hm
    obtain ⟨entry, hm, he⟩ := List.mem_map.mp hm
    have := hlt entry hm
    rw [he] at this
    exact (Nat.lt_irrefl _ this)
  · intro entry hm
    refine ⟨row.symbol, rfl, ?_⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact (hlt entry hm).le
    · obtain rfl := List.mem_singleton.mp hm
      exact le_rfl

private theorem valid_symbols_loop_spec (rows : Slice SymbolRow) (states index : Usize)
    (previous : Option U32) (hi : index.val ≤ rows.val.length)
    (hprefix : SymbolsAt (rows.val.take index.val) states.val)
    (hprev : PreviousAt (rows.val.take index.val) previous) :
    tree_automata.valid_symbols_loop rows states index previous ⦃ result =>
      result = true → SymbolsAt rows.val states.val ⦄ := by
  unfold tree_automata.valid_symbols_loop
  apply loop.spec_decr_nat (fun cursor : Usize × Option U32 => rows.val.length - cursor.1.val)
    (fun cursor => cursor.1.val ≤ rows.val.length ∧
      SymbolsAt (rows.val.take cursor.1.val) states.val ∧
        PreviousAt (rows.val.take cursor.1.val) cursor.2)
  · rintro ⟨index, previous⟩ ⟨hi, hp, hprev⟩
    unfold tree_automata.valid_symbols_loop.body
    dsimp only at hi hp hprev ⊢
    split
    · have hidx : index.val < rows.val.length := by scalar_tac
      step with Slice.index_usize_spec rows index hidx as ⟨row, hrow⟩
      step with valid_symbol_spec row previous states as ⟨ok, hok⟩
      split
      · rename_i hchecked
        obtain ⟨hb, hnext⟩ := hok hchecked
        obtain ⟨hs, hl⟩ := extend_symbols hp hprev hb hnext
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        have hval : next.val = index.val + 1 := by scalar_tac
        refine ⟨by omega, ?_, ?_, by omega⟩
        · rw [hval, List.take_succ_eq_append_getElem hidx, ← hrow]
          exact hs
        · rw [hval, List.take_succ_eq_append_getElem hidx, ← hrow]
          exact hl
      · exact (WP.spec_ok _).mpr (by simp)
    · have he : index.val = rows.val.length := by scalar_tac
      rw [he, List.take_length] at hp
      exact (WP.spec_ok _).mpr (fun _ => hp)
  · exact ⟨hi, hprefix, hprev⟩

theorem valid_symbols_spec (rows : Slice SymbolRow) (states : Usize) :
    tree_automata.valid_symbols rows states ⦃ result =>
      result = true → SymbolsAt rows.val states.val ⦄ := by
  unfold tree_automata.valid_symbols
  exact valid_symbols_loop_spec rows states 0#usize none (by simp)
    ⟨by simp, by simp⟩ (by simp [PreviousAt])

private theorem valid_application_loop_spec (rows : Slice Usize) (states index : Usize)
    (hi : index.val ≤ rows.val.length)
    (hp : ∀ destination ∈ rows.val.take index.val, destination.val < states.val) :
    tree_automata.valid_application_loop rows states index ⦃ result =>
      result = true → ∀ destination ∈ rows.val, destination.val < states.val ⦄ := by
  unfold tree_automata.valid_application_loop
  apply loop.spec_decr_nat (fun i : Usize => rows.val.length - i.val)
    (fun i => i.val ≤ rows.val.length ∧
      ∀ destination ∈ rows.val.take i.val, destination.val < states.val)
  · intro index ⟨hi, hp⟩
    unfold tree_automata.valid_application_loop.body
    dsimp only
    split
    · have hidx : index.val < rows.val.length := by scalar_tac
      step with Slice.index_usize_spec rows index hidx as ⟨state, hstate⟩
      split
      · exact (WP.spec_ok _).mpr (by simp)
      · have hb : state.val < states.val := by scalar_tac
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        have hval : next.val = index.val + 1 := by scalar_tac
        refine ⟨by omega, ?_, by omega⟩
        rw [hval, List.take_succ_eq_append_getElem hidx, ← hstate]
        intro other hm
        rcases List.mem_append.mp hm with hm | hm
        · exact hp other hm
        · obtain rfl := List.mem_singleton.mp hm
          exact hb
    · have he : index.val = rows.val.length := by scalar_tac
      rw [he, List.take_length] at hp
      exact (WP.spec_ok _).mpr (fun _ => hp)
  · exact ⟨hi, hp⟩

theorem valid_application_spec (rows : Slice Usize) (states : Usize) :
    tree_automata.valid_application rows states ⦃ result =>
      result = true → ∀ destination ∈ rows.val, destination.val < states.val ⦄ := by
  unfold tree_automata.valid_application
  exact valid_application_loop_spec rows states 0#usize (by simp) (by simp)

private def maxStates : Nat := core.num.Isize.MAX.val.toNat / System.Platform.numBits

private theorem max_states_spec : tree_automata.MAX_STATES
    ⦃ limit => limit.val = maxStates ⦄ := by
  unfold tree_automata.MAX_STATES
  have hs : 0 ≤ core.num.Isize.MAX.val ∧ core.num.Isize.MAX.val ≤ UScalar.max .Usize := by
    rcases System.Platform.numBits_eq with h | h <;>
      norm_num [core.num.Isize.MAX, UScalar.max_USize_eq, Isize.max, Isize.numBits,
        IScalarTy.Isize_numBits_eq, Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq, h]
  step with IScalar.hcast_inBounds_spec .Usize core.num.Isize.MAX hs as ⟨signedMax, hmax⟩
  have hbits : core.num.Usize.BITS.val = System.Platform.numBits := by simp [core.num.Usize.BITS]
  have hb : core.num.Usize.BITS.val ≤ UScalar.max .Usize := by
    rw [hbits]
    rcases System.Platform.numBits_eq with h | h <;>
      norm_num [UScalar.max_USize_eq, Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq, h]
  step with UScalar.cast_inBounds_spec .Usize core.num.Usize.BITS hb as ⟨bits, hcast⟩
  have hv : bits.val = System.Platform.numBits := hcast.trans hbits
  have hnz : bits.val ≠ 0 := by rw [hv]; rcases System.Platform.numBits_eq with h | h <;> simp [h]
  step with Usize.div_spec signedMax (y := bits) hnz as ⟨limit, hlimit⟩
  have hm : signedMax.val = core.num.Isize.MAX.val.toNat := by
    simpa [core.num.Isize.MAX] using congrArg Int.toNat hmax
  rw [hlimit, hm, hv, maxStates]

def ValidationAt (symbols : Slice SymbolRow) (default : Usize) (application : Slice Usize)
    (accepting : Slice Bool) : core.result.Result Machine tree_automata.TableError → Prop
  | .Ok machine => machine = ⟨symbols, default, application, accepting⟩ ∧ Valid machine
  | .Err _ => True

theorem validate_spec (symbols : Slice SymbolRow) (default : Usize) (application : Slice Usize)
    (accepting : Slice Bool) (symbolLimit stateLimit : Usize) :
    tree_automata.validate symbols default application accepting symbolLimit stateLimit ⦃ result =>
      ValidationAt symbols default application accepting result ⦄ := by
  unfold tree_automata.validate
  dsimp only
  split
  · exact (WP.spec_ok _).mpr trivial
  · split
    · exact (WP.spec_ok _).mpr trivial
    · step with max_states_spec as ⟨maxStates, _⟩
      split
      · exact (WP.spec_ok _).mpr trivial
      · simp only [lift, bind_ok]
        have hmul := Usize.checked_mul_bv_spec accepting.len accepting.len
        cases cellCount : Usize.checked_mul accepting.len accepting.len with
        | none => exact (WP.spec_ok _).mpr trivial
        | some cells =>
          rw [cellCount] at hmul
          dsimp only at hmul ⊢
          split
          · exact (WP.spec_ok _).mpr trivial
          · have hd : default.val < accepting.val.length := by scalar_tac
            split
            · exact (WP.spec_ok _).mpr trivial
            · have hlen : application.val.length = accepting.val.length * accepting.val.length := by
                change application.len.val = accepting.len.val * accepting.len.val
                rw [← hmul.2.1]
                scalar_tac
              step with valid_symbols_spec symbols accepting.len as ⟨sok, hs⟩
              split
              · rename_i hsymbol
                step with valid_application_spec application accepting.len as ⟨aok, ha⟩
                split
                · rename_i happ
                  exact (WP.spec_ok _).mpr ⟨rfl, hd, hlen, hs hsymbol, ha happ⟩
                · exact (WP.spec_ok _).mpr trivial
              · exact (WP.spec_ok _).mpr trivial

def nameOf (nm : Option Nat → Sym) (row : SymbolRow) : Sym :=
  nm (some row.symbol.val)

private def atomAt (nm : Option Nat → Sym) (machine : Machine) (hv : Valid machine)
    (symbol : Sym) : State machine :=
  match h : machine.symbols.val.find? (fun row => nameOf nm row == symbol) with
  | none => ⟨machine.default.val, hv.default⟩
  | some row => ⟨row.destination.val, hv.symbols.bounds row (List.mem_of_find?_eq_some h)⟩

theorem application_index_lt (machine : Machine) (hv : Valid machine)
    (left right : State machine) :
    left.val * machine.accepting.val.length + right.val < machine.application.val.length := by
  rw [hv.shape]
  calc
    _ < left.val * machine.accepting.val.length + machine.accepting.val.length :=
      Nat.add_lt_add_left right.isLt _
    _ = (left.val + 1) * machine.accepting.val.length := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt left.isLt)

def applicationAt (machine : Machine) (hv : Valid machine) (left right : State machine) :
    State machine :=
  let index := left.val * machine.accepting.val.length + right.val
  let bound : index < machine.application.val.length := application_index_lt machine hv left right
  let destination := machine.application.val[index]
  ⟨destination.val, hv.applications destination (List.getElem_mem bound)⟩

/-- Decode the immutable native table over the entire source alphabet. -/
def model (nm : Option Nat → Sym) (machine : Machine) (hv : Valid machine) :
    Automaton (State machine) where
  tracked := (machine.symbols.val.map (nameOf nm)).toFinset
  atom
    | none => ⟨machine.default.val, hv.default⟩
    | some symbol => atomAt nm machine hv symbol.val
  apply := applicationAt machine hv
  accepting state := machine.accepting.val[state.val]

def lookupSymbol (rows : List SymbolRow) (default : Usize) (code : U32) : Usize :=
  ((rows.find? fun row => row.symbol == code).map tree_automata.SymbolRow.destination).getD default

private theorem symbol_predicate_eq (hnm : Function.Injective nm) (code : U32) :
    (fun row : SymbolRow => nameOf nm row == nm (some code.val)) =
      (fun row => row.symbol == code) := by
  funext row
  apply Bool.eq_iff_iff.mpr
  simp only [nameOf, beq_iff_eq, hnm.eq_iff, Option.some.injEq]
  exact ⟨fun h => UScalar.eq_of_val_eq h, fun h => congrArg UScalar.val h⟩

theorem symbol_model (hnm : Function.Injective nm) (machine : Machine) (hv : Valid machine)
    (code : U32) :
    (lookupSymbol machine.symbols.val machine.default code).val =
      ((model nm machine hv).symbol (nm (some code.val))).val := by
  have he := symbol_predicate_eq hnm code
  by_cases tracked : nm (some code.val) ∈ (model nm machine hv).tracked
  · rw [(model nm machine hv).symbol_tracked tracked]
    change (lookupSymbol machine.symbols.val machine.default code).val =
      (atomAt nm machine hv (nm (some code.val))).val
    unfold atomAt
    split
    · rename_i hnone
      rw [he] at hnone
      simp [lookupSymbol, hnone]
    · rename_i row hsome
      rw [he] at hsome
      simp [lookupSymbol, hsome]
  · rw [(model nm machine hv).symbol_untracked tracked]
    change (lookupSymbol machine.symbols.val machine.default code).val = machine.default.val
    have hnone : (machine.symbols.val.find? fun row => row.symbol == code) = none := by
      apply List.find?_eq_none.mpr
      intro row hm heq
      have hc : row.symbol = code := beq_iff_eq.mp heq
      apply tracked
      change nm (some code.val) ∈ (machine.symbols.val.map (nameOf nm)).toFinset
      rw [List.mem_toFinset]
      exact List.mem_map.mpr ⟨row, hm, by simp [nameOf, hc]⟩
    simp [lookupSymbol, hnone]

theorem application_state_spec (machine : Machine) (hv : Valid machine) (left right : Usize)
    (hl : left.val < machine.accepting.val.length) (hr : right.val < machine.accepting.val.length) :
    tree_automata.application_state machine.application machine.accepting.len left right ⦃ out =>
      out.val = (applicationAt machine hv ⟨left.val, hl⟩ ⟨right.val, hr⟩).val ⦄ := by
  unfold tree_automata.application_state
  have hb := application_index_lt machine hv ⟨left.val, hl⟩ ⟨right.val, hr⟩
  have hmul : left.val * machine.accepting.len.val ≤ Usize.max := by scalar_tac
  step with Usize.mul_spec (x := left) (y := machine.accepting.len) hmul as ⟨base, hbase⟩
  have hadd : base.val + right.val ≤ Usize.max := by scalar_tac
  step with Usize.add_spec (x := base) (y := right) hadd as ⟨index, hindex⟩
  have he : index.val = left.val * machine.accepting.val.length + right.val := by scalar_tac
  have hi : index.val < machine.application.val.length := he ▸ hb
  step with Slice.index_usize_spec machine.application index hi as ⟨out, hout⟩
  rw [hout]
  simp [applicationAt, he]

end RwLogVerified.Runtime.Sorts.TreeAutomataNative
