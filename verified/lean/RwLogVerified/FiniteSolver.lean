import RwLog.Optimized.FiniteSolver
import RwlogCore.Funs

/-!
# Extracted finite Boolean solving

The executable table shares subcircuits by their backward row indices. Its
Lean interpretation uses the source circuit at each row, and the machine
width check bounds the exact search visit counter.
-/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_core alloc.vec

namespace RwLogVerified.FiniteSolver

open RwLog.Optimized.FiniteSolver (Circuit solveFrom solveFrom_visited_le nodeBound nodeBound_eq)

/-- Every operand refers to a declared input or a previously evaluated row. -/
def GateValid (inputs index : Nat) : finite_solver.Gate → Prop
  | .Const _ => True
  | .Input j => j.val < inputs
  | .Neg j => j.val < index
  | .Conj i j | .Xor i j => i.val < index ∧ j.val < index

/-- All rows before the scan cursor have valid operands. -/
def RowsValid (inputs : Nat) (gates : List finite_solver.Gate) (cursor : Nat) : Prop :=
  ∀ i < cursor, ∀ gate, gates[i]? = some gate → GateValid inputs i gate

/-- The native validator checks the whole immutable table. -/
structure Valid (c : finite_solver.Circuit) : Prop where
  output : c.output.val < c.gates.val.length
  gates : RowsValid c.inputs.val c.gates.val c.gates.val.length
  width : c.inputs.val ≤ 63

private theorem valid_gate_spec (inputs index : Usize) (gate : finite_solver.Gate) :
    finite_solver.valid_gate inputs index gate ⦃ b => b = true ↔ GateValid inputs.val index.val gate ⦄ := by
  rw [finite_solver.valid_gate.eq_def]
  cases gate with
  | Const bit => simp [WP.spec_ok, GateValid]
  | Input i | Neg i => rw [WP.spec_ok, GateValid]; scalar_tac
  | Conj i j | Xor i j =>
    dsimp only
    split <;> rw [WP.spec_ok, GateValid] <;> scalar_tac

private theorem validate_loop_spec (inputs : Usize) (gates : Slice finite_solver.Gate) (cursor : Usize)
    (hindex : cursor.val ≤ gates.val.length) (hprefix : RowsValid inputs.val gates.val cursor.val) :
    finite_solver.validate_loop inputs gates cursor ⦃ stop =>
      stop.val ≤ gates.val.length ∧ RowsValid inputs.val gates.val stop.val ∧
      ∀ h : stop.val < gates.val.length, ¬ GateValid inputs.val stop.val (gates.val[stop.val]'h) ⦄ := by
  unfold finite_solver.validate_loop
  apply loop.spec_decr_nat (fun i : Usize => gates.val.length - i.val)
    (fun i => i.val ≤ gates.val.length ∧ RowsValid inputs.val gates.val i.val)
  · intro index ⟨hb, hp⟩
    unfold finite_solver.validate_loop.body
    dsimp only
    split
    · have hi : index.val < gates.val.length := by scalar_tac
      step with Slice.index_usize_spec gates index hi as ⟨gate, hg⟩
      step with valid_gate_spec inputs index gate as ⟨accepted, ha⟩
      split
      · rename_i hyes
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        have hnext : next.val = index.val + 1 := by scalar_tac
        refine ⟨by omega, ?_, by omega⟩
        intro i hi' g he
        by_cases hlt : i < index.val
        · exact hp i hlt g he
        · have heq : i = index.val := by omega
          subst i
          rw [List.getElem?_eq_getElem hi, ← hg, Option.some.injEq] at he
          subst g
          exact ha.mp hyes
      · rename_i hno
        rw [WP.spec_ok]
        exact ⟨hb, hp, fun _ h => hno (ha.mpr (hg ▸ h))⟩
    · rw [WP.spec_ok]
      exact ⟨hb, hp, fun h _ => by scalar_tac⟩
  · exact ⟨hindex, hprefix⟩

/-- Malformed outputs and rows are distinguished from the arity resource
limit. Successful validation keeps the caller's table and output. -/
theorem validate_spec (inputs : Usize) (gates : Slice finite_solver.Gate) (output : Usize) :
    finite_solver.validate inputs gates output ⦃ result =>
      match result with
      | .Ok c => c = ⟨inputs, gates, output⟩ ∧ Valid c
      | .Err .InvalidOutput => gates.val.length ≤ output.val
      | .Err (.InvalidGate cursor) => output.val < gates.val.length ∧
          ∃ h : cursor.val < gates.val.length, RowsValid inputs.val gates.val cursor.val ∧
            ¬ GateValid inputs.val cursor.val (gates.val[cursor.val]'h)
      | .Err .WidthLimit => output.val < gates.val.length ∧
          RowsValid inputs.val gates.val gates.val.length ∧ 63 < inputs.val ⦄ := by
  rw [finite_solver.validate]
  dsimp only
  split
  · rw [WP.spec_ok]; scalar_tac
  · have hout : output.val < gates.val.length := by scalar_tac
    step with validate_loop_spec inputs gates 0#usize (by simp)
      (by intro i h; scalar_tac) as ⟨cursor, hb, hp, hbad⟩
    split
    · rw [WP.spec_ok]
      exact ⟨hout, by scalar_tac, hp, hbad _⟩
    · have hlen : cursor.val = gates.val.length := by scalar_tac
      rw [hlen] at hp
      have hmax : finite_solver.MAX_INPUTS.val = 63 := by unfold finite_solver.MAX_INPUTS; scalar_tac
      split
      · rw [WP.spec_ok]
        exact ⟨hout, hp, by scalar_tac⟩
      · rw [WP.spec_ok]
        exact ⟨rfl, hout, hp, by scalar_tac⟩

private inductive GateAt {n : Nat} (previous : List (Circuit n)) : finite_solver.Gate → Circuit n → Prop
  | const (bit : Bool) : GateAt previous (.Const bit) (.const bit)
  | input (i : Usize) (hi : i.val < n) : GateAt previous (.Input i) (.input ⟨i.val, hi⟩)
  | neg {i : Usize} {a : Circuit n} : previous[i.val]? = some a → GateAt previous (.Neg i) (.neg a)
  | conj {i j : Usize} {a b : Circuit n} : previous[i.val]? = some a → previous[j.val]? = some b →
      GateAt previous (.Conj i j) (.conj a b)
  | xor {i j : Usize} {a b : Circuit n} : previous[i.val]? = some a → previous[j.val]? = some b →
      GateAt previous (.Xor i j) (.xor a b)

private theorem GateAt.of_valid {n : Nat} {previous : List (Circuit n)} {gate : finite_solver.Gate}
    (h : GateValid n previous.length gate) : ∃ c, GateAt previous gate c := by
  cases gate with
  | Const b => exact ⟨_, .const b⟩
  | Input i => exact ⟨_, .input i h⟩
  | Neg _ => exact ⟨_, .neg (List.getElem?_eq_getElem h)⟩
  | Conj _ _ => exact ⟨_, .conj (List.getElem?_eq_getElem h.1) (List.getElem?_eq_getElem h.2)⟩
  | Xor _ _ => exact ⟨_, .xor (List.getElem?_eq_getElem h.1) (List.getElem?_eq_getElem h.2)⟩

private inductive RowsAt (n : Nat) : List finite_solver.Gate → List (Circuit n) → Prop
  | nil : RowsAt n [] []
  | snoc {gates : List finite_solver.Gate} {meanings : List (Circuit n)} {gate : finite_solver.Gate} {c : Circuit n} :
      RowsAt n gates meanings → GateAt meanings gate c → RowsAt n (gates ++ [gate]) (meanings ++ [c])

private theorem RowsAt.length_eq {n : Nat} {gates : List finite_solver.Gate} {meanings : List (Circuit n)}
    (h : RowsAt n gates meanings) : meanings.length = gates.length := by
  induction h with
  | nil => rfl
  | snoc _ _ ih => simp [ih]

private theorem RowsAt.of_valid {n : Nat} {gates : List finite_solver.Gate}
    (h : RowsValid n gates gates.length) : ∃ meanings, RowsAt n gates meanings := by
  induction gates using List.reverseRecOn with
  | nil => exact ⟨[], .nil⟩
  | append_singleton gates gate ih =>
    have hprevious : RowsValid n gates gates.length := by
      intro i hi g hg
      apply h i (by simp; omega) g
      rw [List.getElem?_append_left hi]
      exact hg
    obtain ⟨meanings, hm⟩ := ih hprevious
    have hgate : GateValid n meanings.length gate := by
      rw [hm.length_eq]
      exact h gates.length (by simp) gate (by simp)
    obtain ⟨c, hc⟩ := GateAt.of_valid hgate
    exact ⟨_, .snoc hm hc⟩

private theorem RowsAt.get_gate {n : Nat} {gates : List finite_solver.Gate} {meanings : List (Circuit n)}
    (h : RowsAt n gates meanings) {i : Nat} {gate : finite_solver.Gate} {c : Circuit n}
    (hg : gates[i]? = some gate) (hc : meanings[i]? = some c) : GateAt (meanings.take i) gate c := by
  induction h with
  | nil => simp at hg
  | @snoc gs cs newGate newCircuit hprev hgate ih =>
    by_cases hi : i < gs.length
    · have hi' : i < cs.length := hprev.length_eq ▸ hi
      rw [List.getElem?_append_left hi] at hg
      rw [List.getElem?_append_left hi'] at hc
      rw [List.take_append_of_le_length (Nat.le_of_lt hi')]
      exact ih hg hc
    · have hbound := (List.getElem?_eq_some_iff.mp hg).1
      have hi' : i = gs.length := by simp at hbound; omega
      subst i
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq] at hg
      rw [← hprev.length_eq] at hc ⊢
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq] at hc
      subst gate c
      simpa using hgate

/-- A table denotes the circuit named by its selected output. Shared row
references are interpreted by reusing their already defined source circuit. -/
def Interprets (rust : finite_solver.Circuit) (model : Circuit rust.inputs.val) : Prop :=
  ∃ meanings, RowsAt rust.inputs.val rust.gates.val meanings ∧ meanings[rust.output.val]? = some model

theorem Valid.exists_interpretation {rust : finite_solver.Circuit} (h : Valid rust) :
    ∃ model, Interprets rust model := by
  obtain ⟨meanings, hm⟩ := RowsAt.of_valid h.gates
  have hi : rust.output.val < meanings.length := hm.length_eq ▸ h.output
  exact ⟨meanings[rust.output.val]'hi, meanings, hm, List.getElem?_eq_getElem hi⟩

private def rowValue {n : Nat} (fixed : Slice Bool) (model : Circuit n) : Option Bool :=
  model.propagate (fun i => fixed.val[i.val]?)

private theorem previous_index_spec {n : Nat} (fixed : Slice Bool) (values : Slice (Option Bool))
    {previous : List (Circuit n)} {i : Usize} {model : Circuit n}
    (hvalues : values.val = previous.map (rowValue fixed)) (hi : previous[i.val]? = some model) :
    Slice.index_usize values i ⦃ out => out = rowValue fixed model ⦄ := by
  have he : values.val[i.val]? = some (rowValue fixed model) := by
    rw [hvalues, List.getElem?_map, hi]
    rfl
  have hb := (List.getElem?_eq_some_iff.mp he).1
  refine WP.spec_mono (Slice.index_usize_spec values i hb) ?_
  intro out ho
  rw [ho]
  exact (List.getElem?_eq_some_iff.mp he).2

private theorem gate_value_spec {n : Nat} (fixed : Slice Bool) (values : Slice (Option Bool))
    {previous : List (Circuit n)} {gate : finite_solver.Gate} {model : Circuit n}
    (hvalues : values.val = previous.map (rowValue fixed)) (hg : GateAt previous gate model) :
    finite_solver.gate_value gate fixed values ⦃ out => out = rowValue fixed model ⦄ := by
  cases hg with
  | const bit => rw [finite_solver.gate_value, WP.spec_ok]; rfl
  | input i hi =>
    rw [finite_solver.gate_value]
    split
    · have hb : i.val < fixed.val.length := by scalar_tac
      step with Slice.index_usize_spec fixed i hb as ⟨bit, he⟩
      simpa only [rowValue, Circuit.propagate, List.getElem?_eq_getElem hb, Option.some.injEq] using he
    · have hb : fixed.val.length ≤ i.val := by scalar_tac
      rw [WP.spec_ok]
      simp only [rowValue, Circuit.propagate, List.getElem?_eq_none hb]
  | neg ha =>
    rw [finite_solver.gate_value]
    step with previous_index_spec fixed values hvalues ha as ⟨a, he⟩
    have he' := he
    unfold rowValue at he' ⊢
    rw [Circuit.propagate, ← he']
    cases a <;> exact (WP.spec_ok _).mpr rfl
  | conj ha hb =>
    rw [finite_solver.gate_value]
    step with previous_index_spec fixed values hvalues ha as ⟨a, ha'⟩
    step with previous_index_spec fixed values hvalues hb as ⟨b, hb'⟩
    unfold rowValue at ha' hb' ⊢
    rw [Circuit.propagate, ← ha', ← hb']
    cases a with
    | none =>
      cases b with
      | none => exact (WP.spec_ok _).mpr rfl
      | some b => cases b <;> exact (WP.spec_ok _).mpr rfl
    | some a =>
      cases a <;> cases b with
      | none => exact (WP.spec_ok _).mpr rfl
      | some b => cases b <;> exact (WP.spec_ok _).mpr rfl
  | xor ha hb =>
    rw [finite_solver.gate_value]
    step with previous_index_spec fixed values hvalues ha as ⟨a, ha'⟩
    step with previous_index_spec fixed values hvalues hb as ⟨b, hb'⟩
    unfold rowValue at ha' hb' ⊢
    rw [Circuit.propagate, ← ha', ← hb']
    cases a <;> cases b <;> exact (WP.spec_ok _).mpr rfl

private theorem propagate_loop_spec {n : Nat} (gates : Slice finite_solver.Gate) (output : Usize)
    (fixed : Slice Bool) (values : Vec (Option Bool)) {meanings : List (Circuit n)}
    (hrows : RowsAt n gates.val meanings) (hout : output.val < gates.val.length)
    (hb : values.val.length ≤ output.val + 1)
    (hv : values.val = (meanings.take values.val.length).map (rowValue fixed)) :
    finite_solver.propagate_loop gates output fixed values ⦃ out =>
      out.val.length = output.val + 1 ∧ out.val = (meanings.take (output.val + 1)).map (rowValue fixed) ⦄ := by
  unfold finite_solver.propagate_loop
  apply loop.spec_decr_nat (fun v : Vec (Option Bool) => output.val + 1 - v.val.length)
    (fun v => v.val.length ≤ output.val + 1 ∧
      v.val = (meanings.take v.val.length).map (rowValue fixed))
  · intro visited ⟨hbound, hvalues⟩
    unfold finite_solver.propagate_loop.body
    dsimp only
    split
    · rename_i hle
      change visited.val.length ≤ output.val at hle
      have hidx : visited.val.length < gates.val.length := by omega
      step with Slice.index_usize_spec gates visited.len hidx as ⟨gate, hgate⟩
      have hi : visited.val.length < meanings.length := hrows.length_eq ▸ hidx
      have hsource := List.getElem?_eq_getElem hi
      have hraw : gates.val[visited.val.length]? = some gate := by
        rw [List.getElem?_eq_getElem hidx, Option.some.injEq]
        exact hgate.symm
      have hmodel := hrows.get_gate hraw hsource
      have hderef : visited.deref.val = (meanings.take visited.val.length).map (rowValue fixed) := by
        simpa only [Vec.deref, Slice.from_val] using hvalues
      step with gate_value_spec fixed visited.deref hderef hmodel as ⟨value, hcomputed⟩
      have hsize : visited.val.length < Usize.max := hidx.trans_le gates.length_ineq
      step with Vec.push_spec visited value hsize as ⟨next, hnext⟩
      have hlen : next.val.length = visited.val.length + 1 := by simp [hnext]
      refine ⟨by omega, ?_, by omega⟩
      rw [hlen, List.take_succ_eq_append_getElem hi, List.map_append, List.map_singleton, hnext, hcomputed]
      exact congrArg (· ++ [_]) hvalues
    · rename_i hge
      change ¬ visited.val.length ≤ output.val at hge
      have hstop : visited.val.length = output.val + 1 := by omega
      rw [WP.spec_ok]
      exact ⟨hstop, by simpa only [hstop] using hvalues⟩
  · exact ⟨hb, hv⟩

/-- The native propagation pass agrees exactly with partial evaluation of
the selected source circuit. -/
theorem propagate_spec (rust : finite_solver.Circuit) (fixed : Slice Bool)
    {model : Circuit rust.inputs.val} (hr : Valid rust) (hm : Interprets rust model) :
    finite_solver.propagate rust fixed ⦃ bit => bit = model.propagate (fun i => fixed.val[i.val]?) ⦄ := by
  obtain ⟨meanings, rows, hmodel⟩ := hm
  rw [finite_solver.propagate]
  step with propagate_loop_spec rust.gates rust.output fixed (Vec.new _) rows hr.output (by simp) (by simp)
    as ⟨out, houtlen, hout⟩
  have hlt : rust.output.val < out.val.length := by omega
  step with Vec.index_usize_spec out rust.output hlt as ⟨value, hvalue⟩
  have hm : (meanings.take (rust.output.val + 1))[rust.output.val]? = some model := by
    rwa [List.getElem?_take, ite_eq_left (Nat.lt_succ_self _)]
  have hp : out.val[rust.output.val]? = some (rowValue fixed model) := by
    rw [hout, List.getElem?_map, hm]
    rfl
  exact hvalue.trans (List.getElem?_eq_some_iff.mp hp).2

private theorem extend_false_loop_spec (fixed : Slice Bool) (current : Vec Bool)
    (hb : current.val.length ≤ fixed.val.length) (hp : current.val = fixed.val.take current.val.length) :
    finite_solver.extend_false_loop fixed current ⦃ out => out.val = fixed.val ⦄ := by
  unfold finite_solver.extend_false_loop
  apply loop.spec_decr_nat (fun v : Vec Bool => fixed.val.length - v.val.length)
    (fun v => v.val.length ≤ fixed.val.length ∧ v.val = fixed.val.take v.val.length)
  · intro copy ⟨hbound, hcopy⟩
    unfold finite_solver.extend_false_loop.body
    dsimp only
    split
    · rename_i hlt
      change copy.val.length < fixed.val.length at hlt
      step with Slice.index_usize_spec fixed copy.len hlt as ⟨bit, hbit⟩
      step with Vec.push_spec copy bit (hlt.trans_le fixed.length_ineq) as ⟨next, hnext⟩
      have hlen : next.val.length = copy.val.length + 1 := by simp [hnext]
      refine ⟨by omega, ?_, by omega⟩
      rw [hlen, List.take_succ_eq_append_getElem hlt, hnext, hbit]
      exact congrArg (· ++ [_]) hcopy
    · rename_i hge
      change ¬ copy.val.length < fixed.val.length at hge
      have hlen : copy.val.length = fixed.val.length := by omega
      rw [WP.spec_ok]
      simpa only [hlen, List.take_length] using hcopy
  · exact ⟨hb, hp⟩

private theorem extend_false_spec (fixed : Slice Bool) (hb : fixed.val.length < Usize.max) :
    finite_solver.extend_false fixed ⦃ out => out.val = fixed.val ++ [false] ⦄ := by
  rw [finite_solver.extend_false]
  step with extend_false_loop_spec fixed (Vec.new _) (by simp) (by simp) as ⟨copy, hc⟩
  step with Vec.push_spec copy false (hc.symm ▸ hb) as ⟨out, ho⟩
  rwa [hc] at ho

private theorem fill_false_loop_spec (inputs : Usize) (fixed : Vec Bool) (initial : List Bool)
    (hb : fixed.val.length ≤ inputs.val) (hstart : initial.length ≤ fixed.val.length)
    (hprefix : fixed.val = initial ++ List.replicate (fixed.val.length - initial.length) false) :
    finite_solver.fill_false_loop fixed inputs ⦃ out =>
      out.val = initial ++ List.replicate (inputs.val - initial.length) false ⦄ := by
  unfold finite_solver.fill_false_loop
  apply loop.spec_decr_nat (fun v : Vec Bool => inputs.val - v.val.length)
    (fun v => v.val.length ≤ inputs.val ∧ initial.length ≤ v.val.length ∧
      v.val = initial ++ List.replicate (v.val.length - initial.length) false)
  · intro copy ⟨hbound, hlen, hcopy⟩
    unfold finite_solver.fill_false_loop.body
    dsimp only
    split
    · rename_i hlt
      change copy.val.length < inputs.val at hlt
      have hsize : copy.val.length < Usize.max := by
        rw [Usize.max, Usize.numBits]
        have hu := inputs.hBounds
        omega
      step with Vec.push_spec copy false hsize as ⟨next, hnext⟩
      have hn : next.val.length = copy.val.length + 1 := by simp [hnext]
      have hdiff : next.val.length - initial.length = (copy.val.length - initial.length) + 1 := by omega
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [hdiff, List.replicate_add, ← List.append_assoc, ← hcopy, hnext]
      rfl
    · rename_i hge
      change ¬ copy.val.length < inputs.val at hge
      have heq : copy.val.length = inputs.val := by omega
      rw [WP.spec_ok]
      simpa only [heq] using hcopy
  · exact ⟨hb, hstart, hprefix⟩

private theorem fill_false_spec (fixed : Vec Bool) (inputs : Usize) (h : fixed.val.length ≤ inputs.val) :
    finite_solver.fill_false fixed inputs ⦃ out =>
      out.val = fixed.val ++ List.replicate (inputs.val - fixed.val.length) false ⦄ := by
  exact fill_false_loop_spec inputs fixed fixed.val h (Nat.le_refl _) (by simp)

private theorem nodeBound_fits (remaining : Nat) (h : remaining ≤ 63) : nodeBound remaining ≤ U64.max := by
  rw [nodeBound_eq, U64.max_eq]
  have hp : 2 ^ (remaining + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem search_spec (rust : finite_solver.Circuit) (fixed : Vec Bool) (remaining : Nat)
    {model : Circuit rust.inputs.val} (hr : Valid rust) (hm : Interprets rust model)
    (hlen : fixed.val.length + remaining = rust.inputs.val) :
    finite_solver.search rust fixed ⦃ witness visits =>
      witness.map (·.val) = (solveFrom model fixed.val remaining).1 ∧
      visits.val = (solveFrom model fixed.val remaining).2 ⦄ := by
  rw [finite_solver.search, solveFrom.eq_def]
  step with propagate_spec rust fixed.deref hr hm as ⟨bit, hbit⟩
  simp only [Vec.deref, Slice.from_val] at hbit
  rw [← hbit]
  cases bit with
  | some b =>
    cases b with
    | true =>
      simp only [ite_true]
      step with fill_false_spec fixed rust.inputs (by omega) as ⟨out, hout⟩
      have hdiff : rust.inputs.val - fixed.val.length = remaining := by omega
      exact ⟨by simp only [Option.map_some, hout, hdiff], rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
      exact ⟨rfl, rfl⟩
  | none =>
    cases remaining with
    | zero =>
      have hfull : fixed.len ≥ rust.inputs := by change rust.inputs.val ≤ fixed.val.length; omega
      rw [ite_eq_left hfull, WP.spec_ok]
      exact ⟨rfl, rfl⟩
    | succ r =>
      have hmore : ¬ fixed.len ≥ rust.inputs := by change ¬ rust.inputs.val ≤ fixed.val.length; omega
      rw [ite_eq_right hmore]
      have hsmall : fixed.val.length < Usize.max := by
        have hu := rust.inputs.hBounds
        rw [Usize.max, Usize.numBits]
        omega
      have hsized : fixed.deref.val.length < Usize.max := by
        simpa only [Vec.deref, Slice.from_val] using hsmall
      step with extend_false_spec fixed.deref hsized as ⟨left, hleft⟩
      simp only [Vec.deref, Slice.from_val] at hleft
      have hl : left.val.length + r = rust.inputs.val := by rw [hleft]; simp; omega
      step with search_spec rust left r hr hm hl as ⟨wleft, vl, hwl, hvl⟩
      rw [hleft] at hwl hvl
      have hlbound := solveFrom_visited_le model (fixed.val ++ [false]) r
      rw [← hvl] at hlbound
      have hfit := nodeBound_fits (r + 1) (by have := hr.width; omega)
      rw [nodeBound] at hfit
      have hone : (1#u64).val = 1 := by scalar_tac
      cases wleft with
      | some bits =>
        simp only [Option.map_some] at hwl
        simp only [← hwl]
        step with U64.add_spec (x := vl) (y := 1#u64) (by omega) as ⟨total, ht⟩
        exact ⟨rfl, by omega⟩
      | none =>
        simp only [Option.map_none] at hwl
        simp only [← hwl]
        step with Vec.push_spec fixed true hsmall as ⟨right, hright⟩
        have hn : right.val.length + r = rust.inputs.val := by rw [hright]; simp; omega
        step with search_spec rust right r hr hm hn as ⟨wright, vr, hwr, hvr⟩
        rw [hright] at hwr hvr
        have hrbound := solveFrom_visited_le model (fixed.val ++ [true]) r
        rw [← hvr] at hrbound
        step with U64.add_spec (x := vl) (y := vr) (by omega) as ⟨sum, hs⟩
        step with U64.add_spec (x := sum) (y := 1#u64) (by omega) as ⟨total, ht⟩
        exact ⟨hwr, by omega⟩
termination_by remaining

/-- Native search returns the same first witness and visit count as the
complete Lean circuit solver. The row table shares partial gate evaluations. -/
theorem solve_spec (rust : finite_solver.Circuit) {model : Circuit rust.inputs.val}
    (hr : Valid rust) (hm : Interprets rust model) :
    finite_solver.solve rust ⦃ witness visits =>
      witness.map (·.val) = (RwLog.Optimized.FiniteSolver.solveWithWork model).1 ∧
      visits.val = (RwLog.Optimized.FiniteSolver.solveWithWork model).2 ⦄ := by
  exact search_spec rust (Vec.new _) rust.inputs.val hr hm (by simp)

open RwLog.Optimized.FiniteSolver (Satisfies solve_some solve_isSome_iff solveWithWork_visited_le) in
/-- A validated native circuit decides satisfiability on its finite input
assignments, with the same visit bound as the reference. -/
theorem solve_decision_spec (rust : finite_solver.Circuit) {model : Circuit rust.inputs.val}
    (hr : Valid rust) (hm : Interprets rust model) :
    finite_solver.solve rust ⦃ witness visits =>
      visits.val ≤ 2 ^ (rust.inputs.val + 1) - 1 ∧
      match witness with
      | none => ¬ ∃ values, model.eval values = true
      | some bits => Satisfies model bits.val ⦄ := by
  refine WP.spec_mono (solve_spec rust hr hm) ?_
  rintro ⟨witness, visits⟩ ⟨hw, hv⟩
  refine ⟨hv.symm ▸ solveWithWork_visited_le model, ?_⟩
  cases witness with
  | some bits => exact solve_some hw.symm
  | none =>
    intro h
    have hs := (solve_isSome_iff model).mpr h
    have hnone : RwLog.Optimized.FiniteSolver.solve model = none := hw.symm
    simp only [hnone, Option.isSome_none, Bool.false_eq_true] at hs

open RwLog.Optimized.FiniteSolver (Encoding solveEncoded solve) in
/-- Decoding the native witness refines the checked source encoding. An
unrestricted negative observation additionally uses its domain coverage proof. -/
theorem solve_encoded_spec {α : Type} (rust : finite_solver.Circuit) {model : Circuit rust.inputs.val}
    {domain accepts : α → Prop} (hr : Valid rust) (hm : Interprets rust model)
    (encoding : Encoding model domain accepts) :
    finite_solver.solve rust ⦃ witness _ =>
      witness.map (fun bits => encoding.decode bits.val) = solveEncoded encoding ⦄ := by
  refine WP.spec_mono (solve_spec rust hr hm) ?_
  rintro ⟨witness, _⟩ ⟨hw, _⟩
  have h := congrArg (Option.map encoding.decode) hw
  change witness.map (fun bits => encoding.decode bits.val) = solveEncoded encoding
  simpa only [solveEncoded, solve, Option.map_map, Function.comp_def] using h

end RwLogVerified.FiniteSolver
