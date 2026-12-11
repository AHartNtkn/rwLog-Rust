import RwLogVerified.ContextIndex.Model
import RwLogVerified.Store

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog alloc.vec

namespace RwLogVerified.ContextIndex

open RwLogVerified.ContextGrammar (decodeRule Symbols)
open SynthesisIndex (maxCells max_cells_lt)

def RejectedRow (row : Rule) (lengths : List U64) : context_index.CompileError → Prop
  | .RecordLimit => False
  | .InvalidReference => ∃ left right, row = .Join left right ∧
      ¬(left.val < lengths.length ∧ right.val < lengths.length)
  | .LengthOverflow => ∃ left right l r, row = .Join left right ∧
      lengths[left.val]? = some l ∧ lengths[right.val]? = some r ∧ U64.max < l.val + r.val

def RowResult (names : Symbols) (row : Rule) (lengths : List U64) (words : List (List Sym)) :
    core.result.Result U64 context_index.CompileError → Prop
  | .Ok len => ∃ word, rowWord names row words = some word ∧ len.val = word.length
  | .Err err => RejectedRow row lengths err

theorem row_length_spec (names : Symbols) (row : Rule)
    (prior : Slice U64) (words : List (List Sym))
    (hsize : List.Forall₂ (fun encoded word => encoded.val = word.length) prior.val words) :
    context_index.row_length row prior ⦃ out => RowResult names row prior.val words out ⦄ := by
  unfold context_index.row_length
  cases row with
  | Hole =>
    apply (WP.spec_ok _).mpr
    exact ⟨[], rfl, rfl⟩
  | Literal phase symbols =>
    dsimp only
    have hb : symbols.len.val ≤ UScalar.max .U64 := by
      have := usize_le_u64
      scalar_tac
    step with UScalar.cast_inBounds_spec .U64 symbols.len hb as ⟨len, hlen⟩
    exact ⟨symbols.val.map (fun s => names s.val), rfl, by simp only [List.length_map]; exact hlen⟩
  | Join left right =>
    dsimp only
    split
    · have hn : ¬left.val < prior.val.length := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨left, right, rfl, fun h => hn h.1⟩
    · have hl : left.val < prior.val.length := by scalar_tac
      split
      · have hn : ¬right.val < prior.val.length := by scalar_tac
        rw [WP.spec_ok]
        exact ⟨left, right, rfl, fun h => hn h.2⟩
      · have hr : right.val < prior.val.length := by scalar_tac
        step with Slice.index_usize_spec prior left hl as ⟨l, hreadL⟩
        step with Slice.index_usize_spec prior right hr as ⟨r, hreadR⟩
        have hm : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.rMax, U64.max_eq]
        step with U64.sub_spec (x := core.num.U64.MAX) (y := r) (by scalar_tac) as ⟨available, hav, _⟩
        split
        · have hlarge : U64.max < l.val + r.val := by scalar_tac
          rw [WP.spec_ok]
          exact ⟨left, right, l, r, rfl, by rw [List.getElem?_eq_getElem hl, hreadL],
            by rw [List.getElem?_eq_getElem hr, hreadR], hlarge⟩
        · have hfit : l.val + r.val ≤ U64.max := by scalar_tac
          let hlw : left.val < words.length := hsize.length_eq ▸ hl
          let hrw : right.val < words.length := hsize.length_eq ▸ hr
          have hlenL : l.val = words[left.val].length := by
            simpa only [List.get_eq_getElem, hreadL] using hsize.get hl hlw
          have hlenR : r.val = words[right.val].length := by
            simpa only [List.get_eq_getElem, hreadR] using hsize.get hr hrw
          step with U64.add_spec (x := l) (y := r) hfit as ⟨len, hlen⟩
          refine ⟨words[left.val] ++ words[right.val], ?_, ?_⟩
          · simp only [rowWord, decodeRule, RwLog.Optimized.ContextGrammar.Rule.expand,
              List.getElem?_toArray, List.getElem?_eq_getElem hlw, List.getElem?_eq_getElem hrw]
            rfl
          · rw [List.length_append, hlen, hlenL, hlenR]

def FailedAt (names : Symbols) (rules : Vec Rule) (err : context_index.CompileError) : Prop :=
  ∃ i, ∃ hi : i < rules.val.length, ∃ lengths words,
    RowsAt names (rules.val.take i) lengths words ∧ RejectedRow rules.val[i] lengths err

def CompiledAt (names : Symbols) (rules : Vec Rule) (recordLimit : Usize) :
    core.result.Result Index context_index.CompileError → Prop
  | .Ok index => index.rules = rules ∧ ∃ words, At names index words
  | .Err .RecordLimit => ¬(rules.val.length ≤ recordLimit.val ∧ recordLimit.val ≤ maxCells)
  | .Err err => FailedAt names rules err

def BuiltAt (names : Symbols) (rules : Vec Rule) :
    core.result.Result Index context_index.CompileError → Prop
  | .Ok index => index.rules = rules ∧ ∃ words, At names index words
  | .Err err => FailedAt names rules err

structure Building (names : Symbols) (rules : Vec Rule) (state : Vec U64 × Usize) : Prop where
  bounded : state.2.val ≤ rules.val.length
  represented : ∃ words, RowsAt names (rules.val.take state.2.val) state.1.val words

private theorem compile_loop_spec (names : Symbols) (rules : Vec Rule) (hcap : rules.val.length ≤ maxCells) :
    context_index.compile_loop rules (Vec.new U64) 0#usize ⦃ out => BuiltAt names rules out ⦄ := by
  unfold context_index.compile_loop
  apply loop.spec_decr_nat (fun (state : Vec U64 × Usize) => rules.val.length - state.2.val) (Building names rules)
  · rintro ⟨lengths, cursor⟩ ⟨hbound, words, hrows⟩
    unfold context_index.compile_loop.body
    dsimp only at hbound hrows ⊢
    split
    · have hi : cursor.val < rules.val.length := by scalar_tac
      step with Vec.index_usize_spec rules cursor hi as ⟨row, hrow⟩
      have hsz : List.Forall₂ (fun encoded word => encoded.val = word.length) lengths.deref.val words := by
        simpa only [Vec.deref, Slice.from_val] using hrows.sizes
      step with row_length_spec names row lengths.deref words hsz as ⟨result, hresult⟩
      cases result with
      | Err err =>
        rw [WP.spec_ok]
        exact ⟨cursor.val, hi, lengths.val, words, hrows, by
          simpa only [RowResult, Vec.deref, Slice.from_val, hrow] using hresult⟩
      | Ok len =>
        obtain ⟨word, hw, hlen⟩ := hresult
        have hprocessed : lengths.val.length = cursor.val := by
          simpa only [List.length_take, Nat.min_eq_left hbound] using hrows.lengths_count
        have hmax : rules.val.length ≤ Usize.max := hcap.trans max_cells_lt.le
        have hpush : lengths.val.length < Usize.max := by omega
        step with Vec.push_spec lengths len hpush as ⟨buffer, hbuffer⟩
        step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
        have hnextBound : next.val ≤ rules.val.length := by omega
        refine ⟨⟨hnextBound, words ++ [word], ?_⟩, by omega⟩
        rw [hnext, List.take_succ_eq_append_getElem hi, ← hrow, hbuffer]
        exact hrows.push row len word hw hlen
    · have hf : cursor.val = rules.val.length := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨rfl, words, by simpa only [hf, List.take_length] using hrows⟩
  · exact ⟨Nat.zero_le _, [], RowsAt.empty names⟩

theorem max_records_spec : context_index.MAX_RECORDS ⦃ out => out.val = maxCells ⦄ := by
  simpa only [context_index.MAX_RECORDS, synthesis_index.MAX_CELLS] using SynthesisIndex.max_cells_spec

/-- Every source row retains its original index. A successful compilation
represents the exact unary context expansion while storing just one length
per rule. Invalid references and overflow identify a concrete failing row. -/
theorem compile_spec (names : Symbols) (rules : Vec Rule) (recordLimit : Usize) :
    context_index.compile rules recordLimit ⦃ out => CompiledAt names rules recordLimit out ⦄ := by
  unfold context_index.compile
  step with max_records_spec as ⟨max, hmax⟩
  split
  · have hh : maxCells < recordLimit.val := by scalar_tac
    rw [WP.spec_ok]
    exact fun h => (Nat.not_le_of_lt hh) h.2
  · have hc : recordLimit.val ≤ maxCells := by scalar_tac
    split
    · have hh : recordLimit.val < rules.val.length := by scalar_tac
      rw [WP.spec_ok]
      exact fun h => (Nat.not_le_of_lt hh) h.1
    · have hsize : rules.val.length ≤ recordLimit.val := by scalar_tac
      step with compile_loop_spec names rules (hsize.trans hc) as ⟨out, hout⟩
      cases out with
      | Ok _ => exact hout
      | Err err =>
        cases err with
        | RecordLimit =>
          obtain ⟨_, _, _, _, _, bad⟩ := hout
          exact False.elim bad
        | InvalidReference | LengthOverflow => exact hout

end RwLogVerified.ContextIndex
