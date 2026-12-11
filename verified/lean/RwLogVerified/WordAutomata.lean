import RwLog.Optimized.WordAutomata
import RwlogCore.Funs

/-!
# Rust binary word automata

A validated immutable Rust table denotes a deterministic automaton with
one Lean state per row. The classifiers traverse only the corresponding
binary word or synchronized product transitions.
-/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_core alloc.vec

namespace RwLogVerified.WordAutomata

open RwLog.Optimized.WordAutomata (DFA)

abbrev Row := word_automata.Row
abbrev RustDfa := word_automata.Dfa
abbrev Pair := Usize × Usize

/-- Each transition in an admissible row refers to a row of the same table. -/
def Admissible (rows : Slice Row) (row : Row) : Prop :=
  row.zero.val < rows.val.length ∧ row.one.val < rows.val.length

/-- The Rust constructor enforces these table and start-state bounds. -/
def Valid (dfa : RustDfa) : Prop :=
  dfa.start.val < dfa.rows.val.length ∧ ∀ row ∈ dfa.rows.val, Admissible dfa.rows row

abbrev States (dfa : RustDfa) := Fin dfa.rows.val.length

def rowAt (dfa : RustDfa) (state : States dfa) : Row := dfa.rows.val[state.val]'state.isLt

def model (dfa : RustDfa) (h : Valid dfa) : DFA (States dfa) where
  start := ⟨dfa.start.val, h.1⟩
  step state bit :=
    let row := rowAt dfa state
    let hrow := h.2 row (List.getElem_mem state.isLt)
    if bit then ⟨row.one.val, hrow.2⟩ else ⟨row.zero.val, hrow.1⟩
  accepting state := (rowAt dfa state).accepting

private theorem validate_loop_spec (rows : Slice Row) (index : Usize)
    (hb : index.val ≤ rows.val.length)
    (hp : ∀ row ∈ rows.val.take index.val, Admissible rows row) :
    word_automata.validate_loop rows index ⦃ out =>
      out.val ≤ rows.val.length ∧
      (∀ row ∈ rows.val.take out.val, Admissible rows row) ∧
      ∀ h : out.val < rows.val.length, ¬Admissible rows (rows.val[out.val]'h) ⦄ := by
  unfold word_automata.validate_loop
  apply loop.spec_decr_nat (fun i : Usize => rows.val.length - i.val)
    (fun i => i.val ≤ rows.val.length ∧ ∀ row ∈ rows.val.take i.val, Admissible rows row)
  · intro cursor ⟨hbound, hprefix⟩
    unfold word_automata.validate_loop.body
    dsimp only
    split
    · rename_i hlt
      have hi : cursor.val < rows.val.length := by scalar_tac
      step with Slice.index_usize_spec rows cursor hi as ⟨row, hrow⟩
      split
      · rename_i hzero
        rw [WP.spec_ok]
        exact ⟨hbound, hprefix, fun h bad => by
          rw [← hrow] at bad
          have hz := bad.1
          scalar_tac⟩
      · rename_i hzero
        split
        · rename_i hone
          rw [WP.spec_ok]
          exact ⟨hbound, hprefix, fun h bad => by
            rw [← hrow] at bad
            have ho := bad.2
            scalar_tac⟩
        · rename_i hone
          step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac)
            as ⟨next, hnext⟩
          have hn : next.val = cursor.val + 1 := by scalar_tac
          refine ⟨by omega, ?_, by omega⟩
          intro r hr
          rw [hn, List.take_succ_eq_append_getElem hi, List.mem_append, List.mem_singleton] at hr
          rcases hr with hr | rfl
          · exact hprefix r hr
          · rw [← hrow]
            exact ⟨by scalar_tac, by scalar_tac⟩
    · rename_i hge
      rw [WP.spec_ok]
      exact ⟨hbound, hprefix, fun h _ => by scalar_tac⟩
  · exact ⟨hb, hp⟩

/-- Success returns the same immutable table. Failure identifies its
invalid start or the first row and bit with an out-of-range transition. -/
theorem validate_spec (start : Usize) (rows : Slice Row) :
    word_automata.validate start rows ⦃ result =>
      match result with
      | .Ok dfa => dfa = ⟨rows, start⟩ ∧ Valid dfa
      | .Err .InvalidStart => rows.val.length ≤ start.val
      | .Err (.InvalidTransition state bit) =>
        start.val < rows.val.length ∧
          ∃ h : state.val < rows.val.length,
            (∀ row ∈ rows.val.take state.val, Admissible rows row) ∧
            let row := rows.val[state.val]'h
            if bit then row.zero.val < rows.val.length ∧ rows.val.length ≤ row.one.val
            else rows.val.length ≤ row.zero.val ⦄ := by
  unfold word_automata.validate
  dsimp only
  split
  · rename_i hinvalid
    rw [WP.spec_ok]
    scalar_tac
  · rename_i hstart
    step with validate_loop_spec rows 0#usize (by simp) (by simp) as ⟨stop, hb, hp, hbad⟩
    split
    · rename_i heq
      rw [WP.spec_ok]
      refine ⟨rfl, by scalar_tac, ?_⟩
      have hlen : stop.val = rows.val.length := by scalar_tac
      simpa [hlen] using hp
    · rename_i hne
      have hlt : stop.val < rows.val.length := by scalar_tac
      step with Slice.index_usize_spec rows stop hlt as ⟨row, hrow⟩
      refine ⟨by scalar_tac, hlt, hp, ?_⟩
      rw [← hrow]
      have hr := hbad hlt
      rw [← hrow] at hr
      unfold Admissible at hr
      split
      · rename_i he
        have hz : row.zero.val < rows.val.length := by scalar_tac
        exact ⟨hz, Nat.le_of_not_gt fun hn => hr ⟨hz, hn⟩⟩
      · rename_i he
        scalar_tac

theorem step_spec (dfa : RustDfa) (hv : Valid dfa) (state : Usize) (bit : Bool)
    (hs : state.val < dfa.rows.val.length) :
    word_automata.step dfa state bit ⦃ next =>
      next.val = ((model dfa hv).step ⟨state.val, hs⟩ bit).val ⦄ := by
  unfold word_automata.step
  cases bit with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    step with Slice.index_usize_spec dfa.rows state hs as ⟨row, hrow⟩
    simp only [model, rowAt, Bool.false_eq_true, ↓reduceIte, hrow]
  | true =>
    simp only [↓reduceIte]
    step with Slice.index_usize_spec dfa.rows state hs as ⟨row, hrow⟩
    simp only [model, rowAt, ↓reduceIte, hrow]

private theorem accepts_word_loop_spec (dfa : RustDfa) (hv : Valid dfa) (word : Slice Bool)
    (state index : Usize) (hindex : index.val ≤ word.val.length)
    (expected : States dfa)
    (hsuffix : ∃ hs : state.val < dfa.rows.val.length,
      (model dfa hv).runFrom ⟨state.val, hs⟩ (word.val.drop index.val) = expected) :
    word_automata.accepts_word_loop dfa.rows dfa.start word state index ⦃ out =>
      out.val = expected.val ⦄ := by
  unfold word_automata.accepts_word_loop
  apply loop.spec_decr_nat
    (fun Cursor : Usize × Usize => word.val.length - Cursor.2.val)
    (fun c => c.2.val ≤ word.val.length ∧ ∃ hs : c.1.val < dfa.rows.val.length,
      (model dfa hv).runFrom ⟨c.1.val, hs⟩ (word.val.drop c.2.val) = expected)
  · rintro ⟨state, cursor⟩ ⟨hc, hs, hrun⟩
    unfold word_automata.accepts_word_loop.body
    dsimp only at hc hs hrun ⊢
    split
    · rename_i hlt
      have hb : cursor.val < word.val.length := by scalar_tac
      step with Slice.index_usize_spec word cursor hb as ⟨bit, hbit⟩
      step with step_spec dfa hv state bit hs as ⟨out, hout⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
      have hn : next.val = cursor.val + 1 := by scalar_tac
      have houtBound : out.val < dfa.rows.val.length :=
        hout ▸ ((model dfa hv).step ⟨state.val, hs⟩ bit).isLt
      refine ⟨by omega, ⟨houtBound, ?_⟩, by omega⟩
      have hstate : (⟨out.val, houtBound⟩ : States dfa) = (model dfa hv).step ⟨state.val, hs⟩ bit :=
        Fin.ext hout
      rw [hstate, hn]
      rw [List.drop_eq_getElem_cons hb, ← hbit, DFA.runFrom_cons] at hrun
      exact hrun
    · rename_i hge
      rw [WP.spec_ok]
      have he : cursor.val = word.val.length := by scalar_tac
      rw [he, List.drop_length, DFA.runFrom_nil] at hrun
      exact congrArg Fin.val hrun
  · exact ⟨hindex, hsuffix⟩

/-- The native word scan implements the full finite-word language. -/
theorem accepts_word_spec (dfa : RustDfa) (hv : Valid dfa) (word : Slice Bool) :
    word_automata.accepts_word dfa word ⦃ out => out = (model dfa hv).accepts word.val ⦄ := by
  unfold word_automata.accepts_word
  let expected := (model dfa hv).runFrom (model dfa hv).start word.val
  step with accepts_word_loop_spec dfa hv word dfa.start 0#usize (by simp) expected
    ⟨hv.1, rfl⟩ as ⟨out, hout⟩
  have hb : out.val < dfa.rows.val.length := hout ▸ expected.isLt
  step with Slice.index_usize_spec dfa.rows out hb as ⟨row, hrow⟩
  simp only [DFA.accepts, model, rowAt, hrow]
  congr

/-- Both product coordinates belong to the corresponding state spaces. -/
def InBounds (left right : RustDfa) (pair : Pair) : Prop :=
  pair.1.val < left.rows.val.length ∧ pair.2.val < right.rows.val.length

def pairState (left right : RustDfa) (pair : Pair) (h : InBounds left right pair) :
    States left × States right := (⟨pair.1.val, h.1⟩, ⟨pair.2.val, h.2⟩)

def JointlyAccepting (left right : RustDfa) (pair : Pair) : Prop :=
  ∃ h : InBounds left right pair,
    (rowAt left (pairState left right pair h).1).accepting = true ∧
    (rowAt right (pairState left right pair h).2).accepting = true

private theorem scan_loop_spec (left right : RustDfa) (pairs : Slice Pair) (index : Usize)
    (hbounded : ∀ pair ∈ pairs.val, InBounds left right pair)
    (hi : index.val ≤ pairs.val.length)
    (hprefix : ∀ pair ∈ pairs.val.take index.val, ¬JointlyAccepting left right pair) :
    word_automata.scan_reached_view_loop left.rows right.rows pairs index ⦃ empty =>
      empty = true ↔ ∀ pair ∈ pairs.val, ¬JointlyAccepting left right pair ⦄ := by
  unfold word_automata.scan_reached_view_loop
  apply loop.spec_decr_nat (fun index : Usize => pairs.val.length - index.val)
    (fun index => index.val ≤ pairs.val.length ∧
      ∀ pair ∈ pairs.val.take index.val, ¬JointlyAccepting left right pair)
  · intro cursor ⟨hcursor, hp⟩
    unfold word_automata.scan_reached_view_loop.body
    dsimp only
    split
    · rename_i hlt
      have hb : cursor.val < pairs.val.length := by scalar_tac
      step with Slice.index_usize_spec pairs cursor hb as ⟨a, b, hpair⟩
      have hm : (a, b) ∈ pairs.val := hpair ▸ List.getElem_mem hb
      have hbounds := hbounded _ hm
      step with Slice.index_usize_spec left.rows a hbounds.1 as ⟨lrow, hl⟩
      have extendPrefix (h : ¬JointlyAccepting left right (a, b)) (next : Usize)
          (hn : next.val = cursor.val + 1) :
          ∀ pair ∈ pairs.val.take next.val, ¬JointlyAccepting left right pair := by
        intro pair hmem
        rw [hn, List.take_succ_eq_append_getElem hb, ← hpair, List.mem_append,
          List.mem_singleton] at hmem
        rcases hmem with hmem | rfl
        · exact hp _ hmem
        · exact h
      split
      · rename_i hla
        step with Slice.index_usize_spec right.rows b hbounds.2 as ⟨rrow, hr⟩
        split
        · rename_i hra
          rw [WP.spec_ok]
          refine ⟨by simp, fun h => ((h _ hm) ⟨hbounds, ?_⟩).elim⟩
          simpa [rowAt, pairState, ← hl, ← hr] using And.intro hla hra
        · rename_i hnr
          step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac)
            as ⟨next, hn⟩
          refine ⟨by omega, extendPrefix ?_ _ hn, by omega⟩
          rintro ⟨_, _, haccept⟩
          exact hnr (by simpa [rowAt, pairState, ← hr] using haccept)
      · rename_i hnl
        step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac)
          as ⟨next, hn⟩
        refine ⟨by omega, extendPrefix ?_ _ hn, by omega⟩
        rintro ⟨_, haccept, _⟩
        exact hnl (by simpa [rowAt, pairState, ← hl] using haccept)
    · rename_i hge
      rw [WP.spec_ok]
      have he : cursor.val = pairs.val.length := by scalar_tac
      simpa only [true_iff, he, List.take_length] using hp
  · exact ⟨hi, hprefix⟩

/-- The final scan is a total test of joint accepting rows in its carrier. -/
theorem scan_reached_view_spec (left right : RustDfa) (pairs : Slice Pair)
    (hbounded : ∀ pair ∈ pairs.val, InBounds left right pair) :
    word_automata.scan_reached_view left right pairs ⦃ empty =>
      empty = true ↔ ∀ pair ∈ pairs.val, ¬JointlyAccepting left right pair ⦄ := by
  unfold word_automata.scan_reached_view
  exact scan_loop_spec left right pairs 0#usize hbounded (by simp) (by simp)

theorem scan_spec (left right : RustDfa) (pairs : Vec Pair)
    (hbounded : ∀ pair ∈ pairs.val, InBounds left right pair) :
    word_automata.scan_reachable left right pairs ⦃ empty =>
      empty = true ↔ ∀ pair ∈ pairs.val, ¬JointlyAccepting left right pair ⦄ := by
  unfold word_automata.scan_reachable
  have hval : pairs.deref.val = pairs.val := by rw [Vec.deref, Slice.from_val]
  have hb : ∀ pair ∈ pairs.deref.val, InBounds left right pair := by rwa [hval]
  simpa only [hval] using scan_reached_view_spec left right pairs.deref hb

end RwLogVerified.WordAutomata
