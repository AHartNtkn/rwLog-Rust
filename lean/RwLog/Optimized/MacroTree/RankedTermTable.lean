import RwLog.Optimized.MacroTree.RankedTermCode
import Mathlib.Data.List.Nodup

/-! Executable row-major tables for the coded ranked term recognizer. -/

namespace RwLog.Optimized.MacroTree.Separated.Alphabet

variable {count : Nat} {State : Type}

/-- The finite representation of a coded ranked term automaton. The number
of states is the length of `accepting`. -/
structure RankedTermTable where
  symbols : List (Nat × Nat)
  default : Nat
  application : List Nat
  accepting : List Bool

namespace RankedTermTable

/-- Find the row for an interned code, using the default state for all other
symbols and the distinguished source symbol represented by `none`. -/
def symbolState (table : RankedTermTable) : Option Nat → Nat
  | none => table.default
  | some code => ((table.symbols.find? (fun row => row.1 == code)).map Prod.snd).getD table.default

end RankedTermTable

private def codeLE (a b : Nat × Nat) : Bool := decide (a.1 ≤ b.1)

private theorem codeLE_trans (a b c : Nat × Nat) (ab : codeLE a b) (bc : codeLE b c) : codeLE a c := by
  simp only [codeLE, decide_eq_true_eq] at *
  exact ab.trans bc

private theorem codeLE_total (a b : Nat × Nat) : codeLE a b || codeLE b a := by
  simp [codeLE, Nat.le_total]

private def rawSymbolRows (alphabet : Alphabet count) [DecidableEq State] (codes : StateCodes State)
    (machine : BottomUp alphabet.arity State) (rawCode : Fin count → Nat) : List (Nat × Nat) :=
  (List.finRange count).map fun label =>
    (rawCode label, ((alphabet.codedTermAutomaton codes machine).symbol (alphabet.symbol label)).val)

private def applicationRows {width : Nat} (machine : TreeAutomata.Automaton (Fin width)) : List Nat :=
  let positive : 0 < width := Nat.zero_lt_of_lt (machine.atom none).isLt
  List.ofFn fun index : Fin (width * width) =>
    let left : Fin width := ⟨index.val / width, (Nat.div_lt_iff_lt_mul positive).mpr index.isLt⟩
    let right : Fin width := ⟨index.val % width, Nat.mod_lt _ positive⟩
    (machine.apply left right).val

/-- Tabulate the coded recognizer with symbol rows sorted by their native
codes, and application states stored in left-state major order. -/
def rankedTermTable (alphabet : Alphabet count) [DecidableEq State] (codes : StateCodes State)
    (machine : BottomUp alphabet.arity State) (rawCode : Fin count → Nat) : RankedTermTable :=
  let coded := alphabet.codedTermAutomaton codes machine
  { symbols := (rawSymbolRows alphabet codes machine rawCode).mergeSort codeLE
    default := ((coded).atom none).val
    application := applicationRows coded
    accepting := List.ofFn (coded).accepting }

variable (alphabet : Alphabet count) [DecidableEq State] (codes : StateCodes State)
variable (machine : BottomUp alphabet.arity State) (rawCode : Fin count → Nat)

local notation "compiled" => alphabet.rankedTermTable codes machine rawCode
local notation "coded" => alphabet.codedTermAutomaton codes machine
local notation "width" => alphabet.rankedWidth codes

theorem rankedTermTable_symbols (row : Nat × Nat) : row ∈ (compiled).symbols ↔
    ∃ label, row = (rawCode label, ((coded).symbol (alphabet.symbol label)).val) := by
  simp only [rankedTermTable, rawSymbolRows, List.mem_mergeSort, List.mem_map, List.mem_finRange,
    true_and, eq_comm]

theorem rankedTermTable_symbols_length : (compiled).symbols.length = count := by
  simp [rankedTermTable, rawSymbolRows]

/-- Distinct code assignments give strictly ascending keys, as required by
the native lookup. -/
theorem rankedTermTable_sorted (injective : Function.Injective rawCode) :
    (compiled).symbols.Pairwise (fun a b => a.1 < b.1) := by
  have sorted : (compiled).symbols.Pairwise (fun a b => a.1 ≤ b.1) := by
    simpa [rankedTermTable, codeLE] using List.pairwise_mergeSort codeLE_trans codeLE_total
      (rawSymbolRows alphabet codes machine rawCode)
  have perm : (compiled).symbols.Perm (rawSymbolRows alphabet codes machine rawCode) :=
    List.mergeSort_perm _ _
  have keys : ((compiled).symbols.map Prod.fst).Nodup := (perm.map Prod.fst).nodup_iff.mpr (by
    simpa [rawSymbolRows, List.map_map, Function.comp_def] using (List.nodup_finRange count).map injective)
  have distinct : (compiled).symbols.Pairwise (fun a b => a.1 ≠ b.1) := List.pairwise_map.mp keys
  exact (sorted.and distinct).imp fun h => Nat.lt_of_le_of_ne h.1 h.2

theorem rankedTermTable_default : (compiled).default = ((coded).atom none).val := rfl

theorem rankedTermTable_application_length : (compiled).application.length = width * width := by
  simp [rankedTermTable, applicationRows]

theorem rankedTermTable_accepting_length : (compiled).accepting.length = width := by
  simp [rankedTermTable]

theorem rankedTermTable_accepting (state : Fin width) :
    (compiled).accepting[state.val]? = some ((coded).accepting state) := by
  change (List.ofFn (coded).accepting)[state.val]? = _
  have inside : state.val < (List.ofFn (coded).accepting).length := by
    simpa only [List.length_ofFn] using state.isLt
  rw [List.getElem?_eq_getElem inside, List.getElem_ofFn]

theorem rankedTermTable_application (left right : Fin width) :
    (compiled).application[left.val * width + right.val]? = some ((coded).apply left right).val := by
  have pos : 0 < width := Nat.zero_lt_of_lt right.isLt
  have inside : left.val * width + right.val < width * width := by
    calc
      _ < left.val * width + width := Nat.add_lt_add_left right.isLt _
      _ = (left.val + 1) * width := (Nat.succ_mul _ _).symm
      _ ≤ width * width := Nat.mul_le_mul_right width (Nat.succ_le_of_lt left.isLt)
  have listed : left.val * width + right.val < (compiled).application.length := by
    rwa [rankedTermTable_application_length]
  have chooseLeft : (left.val * width + right.val) / width = left.val := by
    rw [Nat.mul_comm left.val width, Nat.mul_add_div pos, Nat.div_eq_of_lt right.isLt, Nat.add_zero]
  have chooseRight : (left.val * width + right.val) % width = right.val := Nat.mul_add_mod_of_lt right.isLt
  rw [List.getElem?_eq_getElem listed]
  simp only [rankedTermTable, applicationRows, List.getElem_ofFn]
  exact congrArg (fun s : Fin width => some s.val)
    (congrArg₂ (coded).apply (Fin.ext chooseLeft) (Fin.ext chooseRight))

/-- An assigned native code reads exactly the transition of its source
constructor. -/
theorem rankedTermTable_symbol_code (injective : Function.Injective rawCode) (label : Fin count) :
    (compiled).symbolState (some (rawCode label)) = ((coded).symbol (alphabet.symbol label)).val := by
  let rows := (compiled).symbols
  have present : (rawCode label, ((coded).symbol (alphabet.symbol label)).val) ∈ rows :=
    (rankedTermTable_symbols alphabet codes machine rawCode _).mpr ⟨label, rfl⟩
  cases found : rows.find? (fun row => row.1 == rawCode label) with
  | none =>
    exact ((List.find?_eq_none.mp found) _ present (by simp)).elim
  | some row =>
    have checkKey : (row.1 == rawCode label) = true :=
      List.find?_some (p := fun row : Nat × Nat => row.1 == rawCode label) found
    have key := beq_iff_eq.mp checkKey
    obtain ⟨other, assigned⟩ := (rankedTermTable_symbols alphabet codes machine rawCode row).mp
      (List.mem_of_find?_eq_some found)
    have equal : other = label := injective (by simpa only [assigned] using key)
    change ((rows.find? (fun row => row.1 == rawCode label)).map Prod.snd).getD (compiled).default = _
    simp [found, assigned, equal]

/-- Native codes with no symbol row use the single untracked transition. -/
theorem rankedTermTable_symbol_unassigned (raw : Nat) (absent : ∀ label, rawCode label ≠ raw) :
    (compiled).symbolState (some raw) = ((coded).atom none).val := by
  have missing : (compiled).symbols.find? (fun row => row.1 == raw) = none := by
    apply List.find?_eq_none.mpr
    intro row hr he
    obtain ⟨label, rfl⟩ := (rankedTermTable_symbols alphabet codes machine rawCode row).mp hr
    exact absent label (beq_iff_eq.mp he)
  simp [RankedTermTable.symbolState, missing, rankedTermTable_default]

theorem codedTermAutomaton_tracked (name : Sym) : name ∈ (coded).tracked ↔ ∃ label, alphabet.symbol label = name := by
  change name ∈ Finset.univ.image alphabet.symbol ↔ _
  simp

/-- The table's raw symbol lookup agrees with the coded automaton for all
encoded symbols, including the distinguished default and unassigned codes. -/
theorem rankedTermTable_symbol_encoded (distinct : Function.Injective alphabet.symbol)
    (nm : Option Nat → Sym) (hnm : Function.Injective nm)
    (encoding : ∀ label, nm (some (rawCode label)) = alphabet.symbol label) (raw : Option Nat) :
    (compiled).symbolState raw = ((coded).symbol (nm raw)).val := by
  have codeInjective : Function.Injective rawCode := by
    intro i j equal
    apply distinct
    rw [← encoding i, ← encoding j, equal]
  have untracked (absent : ∀ label, some (rawCode label) ≠ raw) : nm raw ∉ (coded).tracked := by
    intro tracked
    obtain ⟨label, h⟩ := (codedTermAutomaton_tracked alphabet codes machine _).mp tracked
    exact absent label (hnm ((encoding label).trans h))
  cases raw with
  | none =>
    rw [(coded).symbol_untracked (untracked (by simp))]
    exact rankedTermTable_default alphabet codes machine rawCode
  | some key =>
    by_cases found : ∃ label, rawCode label = key
    · obtain ⟨label, rfl⟩ := found
      rw [encoding]
      exact rankedTermTable_symbol_code alphabet codes machine rawCode codeInjective label
    · have absent (label : Fin count) : rawCode label ≠ key := fun equal => found ⟨label, equal⟩
      rw [(coded).symbol_untracked (untracked (fun label equal => absent label (Option.some.inj equal)))]
      exact rankedTermTable_symbol_unassigned alphabet codes machine rawCode key absent

private def regressionAlphabet : Alphabet 2 where
  symbol label := if label.val = 0 then "a" else "b"
  arity label := if label.val = 0 then 1 else 0

private def regressionMachine : BottomUp regressionAlphabet.arity (Fin 2) where
  transition label args := if first : label.val = 0 then args ⟨0, by
    change 0 < (if label.val = 0 then 1 else 0)
    simp only [ite_eq_left first]
    decide⟩ else 1
  accepting state := state == 1

private def regressionTable : RankedTermTable :=
  regressionAlphabet.rankedTermTable (finCodes 2) regressionMachine (fun label => if label.val = 0 then 4 else 9)

#guard regressionTable.symbols == [(4, 1), (9, 4)]
#guard regressionTable.default == 0
#guard regressionTable.accepting == [false, false, false, true, true]
#guard regressionTable.application == [0, 0, 0, 0, 0, 0, 0, 2, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

end RwLog.Optimized.MacroTree.Separated.Alphabet
