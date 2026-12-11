import RwLog.Optimized.WordTransducer
import RwLogVerified.WordAutomata
import RwLogVerified.WordAutomataIndex

/-!
# Checked native lazy preimages

The two ordered tables are validated under a joint row cap. The Rust scan
then visits one product state per input prefix and spends a unit for each
input bit, each emitted bit, and the terminal test.
-/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_core alloc.vec RwLog

namespace RwLogVerified.WordTransducerNative

open RwLog.Optimized.WordAutomata (DFA encode)
open RwLog.Optimized.WordTransducer (Machine check compilePreimage)
open WordAutomata (RustDfa step_spec)

abbrev Row := word_transducer.Row
abbrev Product := word_transducer.Preimage

def Admissible (rows : Slice Row) (row : Row) : Prop :=
  row.zero.next.val < rows.val.length ∧ row.one.next.val < rows.val.length

def SourceValid (rows : Slice Row) (start : Usize) : Prop :=
  start.val < rows.val.length ∧ ∀ row ∈ rows.val, Admissible rows row

def Valid (product : Product) : Prop :=
  SourceValid product.rows product.start ∧ WordAutomata.Valid product.output

abbrev SourceState (product : Product) := Fin product.rows.val.length
abbrev TargetState (product : Product) := WordAutomata.States product.output
abbrev StatePair (product : Product) := SourceState product × TargetState product

private def rowAt (product : Product) (state : SourceState product) : Row :=
  product.rows.val[state.val]'state.isLt

private def edgeAt (row : Row) (input : Bool) : word_transducer.Edge :=
  if input then row.one else row.zero

/-- The native ordered row table, interpreted as the source transducer. -/
def sourceModel (product : Product) (h : Valid product) : Machine (SourceState product) where
  start := ⟨product.start.val, h.1.1⟩
  edge state bit :=
    let row := rowAt product state
    let edge := edgeAt row bit
    let bound : edge.next.val < product.rows.val.length := by
      have hr := h.1.2 row (List.getElem_mem state.isLt)
      cases bit
      · simpa [edge, edgeAt] using hr.1
      · simpa [edge, edgeAt] using hr.2
    ⟨⟨edge.next.val, bound⟩, edge.output.val⟩
  finish state := (rowAt product state).finish.map Vec.val

def outputModel (product : Product) (h : Valid product) : DFA (TargetState product) :=
  WordAutomata.model product.output h.2

def model (product : Product) (h : Valid product) : DFA (StatePair product) :=
  (sourceModel product h).preimage (outputModel product h)

/-- The complete result carries the original ordered tables. Each refusal
identifies a failed precondition of that immutable product. -/
def CompilationAt (start : Usize) (rows : Slice Row) (outputStart : Usize)
    (outputRows : Slice word_automata.Row) (limit : Nat) : word_transducer.Compilation → Prop
  | .Complete product =>
    rows.val.length + outputRows.val.length ≤ limit ∧ product.rows = rows ∧ product.start = start ∧
      product.output = ⟨outputRows, outputStart⟩ ∧ Valid product
  | .InvalidTransducer =>
    rows.val.length + outputRows.val.length ≤ limit ∧ ¬ SourceValid rows start
  | .InvalidOutput =>
    rows.val.length + outputRows.val.length ≤ limit ∧ SourceValid rows start ∧
      ¬ WordAutomata.Valid ⟨outputRows, outputStart⟩
  | .RowLimit => limit < rows.val.length + outputRows.val.length

private theorem valid_edges_spec (rows : Slice Row) :
    word_transducer.valid_edges rows ⦃ result =>
      result = true ↔ ∀ row ∈ rows.val, Admissible rows row ⦄ := by
  unfold word_transducer.valid_edges word_transducer.valid_edges_loop
  apply loop.spec_decr_nat (fun cursor : Usize => rows.val.length - cursor.val)
    (fun cursor => cursor.val ≤ rows.val.length ∧ ∀ row ∈ rows.val.take cursor.val, Admissible rows row)
  · intro cursor ⟨hbound, hprefix⟩
    unfold word_transducer.valid_edges_loop.body
    dsimp only
    split
    · rename_i hlt
      have hi : cursor.val < rows.val.length := by scalar_tac
      step with Slice.index_usize_spec rows cursor hi as ⟨row, hrow⟩
      split
      · rename_i hzero
        rw [WP.spec_ok]
        refine ⟨by simp, fun h => ?_⟩
        have hz := (h row (hrow ▸ List.getElem_mem hi)).1
        scalar_tac
      · rename_i hzero
        split
        · rename_i hone
          rw [WP.spec_ok]
          refine ⟨by simp, fun h => ?_⟩
          have ho := (h row (hrow ▸ List.getElem_mem hi)).2
          scalar_tac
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
      have he : cursor.val = rows.val.length := by scalar_tac
      rw [WP.spec_ok]
      simpa only [true_iff, he, List.take_length] using hprefix
  · exact ⟨by simp, by simp⟩

/-- Extraction checks all source successors and output automaton bounds
before issuing a lazy product, without allocating a Cartesian table. -/
theorem compile_spec (start : Usize) (rows : Slice Row) (outputStart : Usize)
    (outputRows : Slice word_automata.Row) (limit : Usize) :
    word_transducer.compile start rows outputStart outputRows limit ⦃ result =>
      CompilationAt start rows outputStart outputRows limit.val result ⦄ := by
  unfold word_transducer.compile
  dsimp only
  split
  · rename_i hlarge
    rw [WP.spec_ok]
    change limit.val < rows.val.length + outputRows.val.length
    scalar_tac
  · rename_i hsmall
    have hrowcap : rows.val.length ≤ limit.val := by scalar_tac
    step with Usize.sub_spec (x := limit) (y := rows.len) (by scalar_tac) as ⟨space, hspace⟩
    split
    · rename_i hlarge
      rw [WP.spec_ok]
      change limit.val < rows.val.length + outputRows.val.length
      scalar_tac
    · rename_i hsmall'
      have fits : rows.val.length + outputRows.val.length ≤ limit.val := by scalar_tac
      split
      · rename_i hbad
        rw [WP.spec_ok]
        exact ⟨fits, fun h => by
          have ht := h.1
          scalar_tac⟩
      · rename_i hstart
        have hbound : start.val < rows.val.length := by scalar_tac
        step with valid_edges_spec rows as ⟨wellformed, hvalid⟩
        split
        · rename_i hgood
          have hedges : SourceValid rows start := ⟨hbound, hvalid.mp hgood⟩
          step with WordAutomata.validate_spec outputStart outputRows as ⟨dfaResult, hdfa⟩
          cases dfaResult with
          | Ok dfa =>
            obtain ⟨rfl, hd⟩ := hdfa
            exact (WP.spec_ok _).mpr ⟨fits, rfl, rfl, rfl, hedges, hd⟩
          | Err error =>
            rw [WP.spec_ok]
            refine ⟨fits, hedges, fun h => ?_⟩
            cases error with
            | InvalidStart => exact (Nat.not_le_of_lt h.1) hdfa
            | InvalidTransition i bit =>
              obtain ⟨_, hi, _, bad⟩ := hdfa
              have hrow := h.2 _ (List.getElem_mem hi)
              cases bit <;> simp only [Bool.false_eq_true, ite_false, ite_true] at bad
              · exact (Nat.not_le_of_lt hrow.1) bad
              · exact (Nat.not_le_of_lt hrow.2) bad.2
        · rename_i hbad
          rw [WP.spec_ok]
          exact ⟨fits, fun h => hbad (hvalid.mpr h.2)⟩


private theorem advance_output_loop_spec (dfa : RustDfa) (hv : WordAutomata.Valid dfa)
    (output : Slice Bool) (state cursor : Usize) (hcursor : cursor.val ≤ output.val.length)
    (expected : WordAutomata.States dfa)
    (hsuffix : ∃ hs : state.val < dfa.rows.val.length,
      (WordAutomata.model dfa hv).runFrom ⟨state.val, hs⟩ (output.val.drop cursor.val) = expected) :
    word_transducer.advance_output_loop dfa.rows dfa.start state output cursor ⦃ next =>
      next.val = expected.val ⦄ := by
  unfold word_transducer.advance_output_loop
  apply loop.spec_decr_nat (fun cursor : Usize × Usize => output.val.length - cursor.2.val)
    (fun cursor => cursor.2.val ≤ output.val.length ∧ ∃ hs : cursor.1.val < dfa.rows.val.length,
      (WordAutomata.model dfa hv).runFrom ⟨cursor.1.val, hs⟩ (output.val.drop cursor.2.val) = expected)
  · rintro ⟨state, cursor⟩ ⟨hi, hs, hrun⟩
    unfold word_transducer.advance_output_loop.body
    dsimp only at hi hs hrun ⊢
    split
    · rename_i hlt
      have hindex : cursor.val < output.val.length := by scalar_tac
      step with Slice.index_usize_spec output cursor hindex as ⟨bit, hbit⟩
      step with step_spec dfa hv state bit hs as ⟨next, hnext⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨cursor', hc'⟩
      have hc : cursor'.val = cursor.val + 1 := by scalar_tac
      let expectedStep := (WordAutomata.model dfa hv).step ⟨state.val, hs⟩ bit
      have hb : next.val < dfa.rows.val.length := hnext ▸ expectedStep.isLt
      have hn : (⟨next.val, hb⟩ : WordAutomata.States dfa) = expectedStep := Fin.ext hnext
      refine ⟨by omega, ⟨hb, ?_⟩, by omega⟩
      rw [hn, hc]
      rw [List.drop_eq_getElem_cons hindex, ← hbit, DFA.runFrom_cons] at hrun
      exact hrun
    · rename_i hge
      rw [WP.spec_ok]
      have he : cursor.val = output.val.length := by scalar_tac
      rw [he, List.drop_length, DFA.runFrom_nil] at hrun
      exact congrArg Fin.val hrun
  · exact ⟨hcursor, hsuffix⟩

private theorem advance_output_spec (dfa : RustDfa) (hv : WordAutomata.Valid dfa)
    (state : Usize) (output : Slice Bool) (hs : state.val < dfa.rows.val.length) :
    word_transducer.advance_output dfa state output ⦃ next =>
      next.val = ((WordAutomata.model dfa hv).runFrom ⟨state.val, hs⟩ output.val).val ⦄ := by
  unfold word_transducer.advance_output
  exact advance_output_loop_spec dfa hv output state 0#usize (by simp) _ ⟨hs, rfl⟩

private theorem consume_output_spec (dfa : RustDfa) (hv : WordAutomata.Valid dfa)
    (state : Usize) (output : Slice Bool) (remaining : Usize) (hs : state.val < dfa.rows.val.length) :
    word_transducer.consume_output dfa state output remaining ⦃ result =>
      match result with
      | .none => remaining.val < output.val.length
      | .some (next, fuel) =>
        next.val = ((WordAutomata.model dfa hv).runFrom ⟨state.val, hs⟩ output.val).val ∧
        fuel.val + output.val.length = remaining.val ⦄ := by
  unfold word_transducer.consume_output
  dsimp only
  split
  · rw [WP.spec_ok]
    scalar_tac
  · rename_i hsmall
    step with advance_output_spec dfa hv state output hs as ⟨next, hn⟩
    step with Usize.sub_spec (x := remaining) (y := output.len) (by scalar_tac) as ⟨fuel, hf⟩
    exact ⟨hn, by scalar_tac⟩

/-- Cost of the input prefix and the outputs emitted while walking it. -/
def prefixCost {S : Type} (machine : Machine S) (state : S) : List Bool → Nat
  | [] => 0
  | bit :: tail =>
    let edge := machine.edge state bit
    1 + edge.output.length + prefixCost machine edge.next tail

def terminalCost {S : Type} (machine : Machine S) (state : S) : Nat :=
  1 + ((machine.finish state).map List.length).getD 0

/-- Exact successful work, including one terminal test whether or not
the current state emits a terminal suffix. -/
def needed (product : Product) (h : Valid product) (word : List Bool) : Nat :=
  let m := sourceModel product h
  prefixCost m m.start word + terminalCost m ((model product h).runFrom (model product h).start word).1

private def WalkAt (product : Product) (expected : StatePair product)
    (initialCost capacity : Nat) : word_transducer.Walk → Prop
  | .End source target remaining =>
    source.val = expected.1.val ∧ target.val = expected.2.val ∧ remaining.val + initialCost = capacity
  | .WorkLimit => capacity < initialCost

private theorem start_state_spec (dfa : RustDfa) :
    word_automata.start_state dfa ⦃ start => start = dfa.start ⦄ := by
  unfold word_automata.start_state
  exact (WP.spec_ok _).mpr rfl

private theorem accepting_state_spec (dfa : RustDfa) (hv : WordAutomata.Valid dfa)
    (state : Usize) (hs : state.val < dfa.rows.val.length) :
    word_automata.accepting_state dfa state ⦃ accepted =>
      accepted = (WordAutomata.model dfa hv).accepting ⟨state.val, hs⟩ ⦄ := by
  unfold word_automata.accepting_state
  step with Slice.index_usize_spec dfa.rows state hs as ⟨row, hr⟩
  simp only [WordAutomata.model, WordAutomata.rowAt, hr]

private theorem source_edge_at (product : Product) (hv : Valid product)
    (state : SourceState product) (bit : Bool) :
    ((sourceModel product hv).edge state bit).output = (edgeAt (rowAt product state) bit).output.val ∧
    ((sourceModel product hv).edge state bit).next.val = (edgeAt (rowAt product state) bit).next.val :=
  ⟨rfl, rfl⟩

private theorem prefixCost_positive {S : Type} (m : Machine S) (state : S) (bit : Bool) (tail : List Bool) :
    0 < prefixCost m state (bit :: tail) := by
  simp only [prefixCost]
  omega

private theorem terminalCost_positive {S : Type} (m : Machine S) (state : S) :
    0 < terminalCost m state := by
  simp only [terminalCost]
  omega

/-- Successful native membership is exact, and the stated cost of every
result is counted before accepting it. A refused run had insufficient
work for the uniquely determined transition path. -/
def DecisionAt (product : Product) (h : Valid product) (word : List Bool) (capacity : Nat) :
    word_transducer.Decision → Prop
  | .Decided accepted spent =>
    accepted = (model product h).accepts word ∧ spent.val = needed product h word ∧ spent.val ≤ capacity
  | .WorkLimit => capacity < needed product h word

private def FollowAt (dfa : RustDfa) (hv : WordAutomata.Valid dfa)
    (target : Usize) (ht : target.val < dfa.rows.val.length)
    (edge : word_transducer.Edge) (remaining : Usize) : Option (Usize × Usize × Usize) → Prop
  | .none => remaining.val < edge.output.val.length
  | .some (sourceNext, targetNext, fuel) =>
    sourceNext = edge.next ∧
    targetNext.val = ((WordAutomata.model dfa hv).runFrom ⟨target.val, ht⟩ edge.output.val).val ∧
    fuel.val + edge.output.val.length = remaining.val

private theorem follow_edge_spec (dfa : RustDfa) (hv : WordAutomata.Valid dfa)
    (edge : word_transducer.Edge) (target remaining : Usize) (ht : target.val < dfa.rows.val.length) :
    word_transducer.follow_edge dfa edge target remaining ⦃ result =>
      FollowAt dfa hv target ht edge remaining result ⦄ := by
  unfold word_transducer.follow_edge
  step with consume_output_spec dfa hv target edge.output.deref remaining ht as ⟨result, hr⟩
  cases result with
  | none =>
    rw [WP.spec_ok]
    simpa [FollowAt, Vec.deref] using hr
  | some pair =>
    obtain ⟨next, fuel⟩ := pair
    change WP.spec (ok (some (edge.next, next, fuel))) _
    rw [WP.spec_ok]
    simpa [FollowAt, Vec.deref] using hr

private theorem follow_spec (dfa : RustDfa) (hv : WordAutomata.Valid dfa) (row : Row) (input : Bool)
    (target remaining : Usize) (ht : target.val < dfa.rows.val.length) :
    word_transducer.follow dfa row input target remaining ⦃ result =>
      FollowAt dfa hv target ht (edgeAt row input) remaining result ⦄ := by
  unfold word_transducer.follow
  cases input
  · exact follow_edge_spec dfa hv row.zero target remaining ht
  · exact follow_edge_spec dfa hv row.one target remaining ht

private theorem walk_spec (product : Product) (hv : Valid product) (source target : Usize)
    (word : Slice Bool) (capacity : Usize)
    (hs : source.val < product.rows.val.length) (ht : target.val < product.output.rows.val.length) :
    word_transducer.walk product.rows product.output source target word capacity ⦃ result =>
      WalkAt product ((model product hv).runFrom (⟨source.val, hs⟩, ⟨target.val, ht⟩) word.val)
        (prefixCost (sourceModel product hv) ⟨source.val, hs⟩ word.val) capacity.val result ⦄ := by
  let machine := sourceModel product hv
  let preimage := model product hv
  let endPair := preimage.runFrom (⟨source.val, hs⟩, ⟨target.val, ht⟩) word.val
  let total := prefixCost machine ⟨source.val, hs⟩ word.val
  unfold word_transducer.walk word_transducer.walk_loop
  apply loop.spec_decr_nat
    (fun state : Usize × Usize × Usize × Usize => word.val.length - state.2.2.2.val)
    (fun state => state.2.2.2.val ≤ word.val.length ∧
      ∃ hs' : state.1.val < product.rows.val.length, ∃ ht' : state.2.1.val < product.output.rows.val.length,
        preimage.runFrom (⟨state.1.val, hs'⟩, ⟨state.2.1.val, ht'⟩)
          (word.val.drop state.2.2.2.val) = endPair ∧
        capacity.val + prefixCost machine ⟨state.1.val, hs'⟩ (word.val.drop state.2.2.2.val) =
          total + state.2.2.1.val)
  · rintro ⟨current, outState, remaining, cursor⟩ ⟨hi, hsource, htarget, hrun, hcost⟩
    unfold word_transducer.walk_loop.body
    dsimp only at hi hsource htarget hrun hcost ⊢
    split
    · rename_i hlt
      have hi' : cursor.val < word.val.length := by scalar_tac
      split
      · rename_i hz
        rw [WP.spec_ok]
        have hzero : remaining.val = 0 := by scalar_tac
        rw [List.drop_eq_getElem_cons hi'] at hcost
        have hpos := prefixCost_positive machine ⟨current.val, hsource⟩
          word.val[cursor.val] (word.val.drop (cursor.val + 1))
        change capacity.val < total
        omega
      · rename_i hnz
        step with Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac)
          as ⟨fuel, hfuel⟩
        have hspent : fuel.val + 1 = remaining.val := by scalar_tac
        step with Slice.index_usize_spec product.rows current hsource as ⟨row, hrow⟩
        step with Slice.index_usize_spec word cursor hi' as ⟨input, hinput⟩
        let edge := edgeAt row input
        let logical := machine.edge ⟨current.val, hsource⟩ input
        have parts : logical.output = edge.output.val ∧ logical.next.val = edge.next.val := by
          simpa only [logical, machine, edge, rowAt, ← hrow] using
            source_edge_at product hv ⟨current.val, hsource⟩ input
        have hbits : edge.output.val = logical.output := parts.1.symm
        have htail : word.val.drop cursor.val = input :: word.val.drop (cursor.val + 1) := by
          rw [List.drop_eq_getElem_cons hi', ← hinput]
        have hc : capacity.val + (1 + logical.output.length +
            prefixCost machine logical.next (word.val.drop (cursor.val + 1))) = total + remaining.val := by
          rwa [htail, prefixCost] at hcost
        rw [htail, DFA.runFrom_cons] at hrun
        step with follow_spec product.output hv.2 row input outState fuel htarget
          as ⟨output, houtput⟩
        cases output with
        | none =>
          rw [WP.spec_ok]
          change fuel.val < edge.output.val.length at houtput
          rw [hbits] at houtput
          change capacity.val < total
          omega
        | some output =>
          obtain ⟨source', target', fuel'⟩ := output
          obtain ⟨hsrc, hout, hcharge⟩ := houtput
          subst source'
          rw [hbits] at hout hcharge
          step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨cursor', hc'⟩
          have hcursor' : cursor'.val = cursor.val + 1 := by scalar_tac
          have hs' : edge.next.val < product.rows.val.length := parts.2 ▸ logical.next.isLt
          have ht' : target'.val < product.output.rows.val.length := hout ▸
            ((outputModel product hv).runFrom ⟨outState.val, htarget⟩ logical.output).isLt
          have hsource' : (⟨edge.next.val, hs'⟩ : SourceState product) = logical.next :=
            Fin.ext parts.2.symm
          have hpair : ((⟨edge.next.val, hs'⟩, ⟨target'.val, ht'⟩) : StatePair product) =
              preimage.step (⟨current.val, hsource⟩, ⟨outState.val, htarget⟩) input :=
            Prod.ext hsource' (Fin.ext hout)
          refine ⟨by omega, ⟨hs', ht', ?_, ?_⟩, by omega⟩
          · rw [hpair, hcursor']
            exact hrun
          · rw [hsource', hcursor']
            omega
    · rename_i hge
      have hdone : cursor.val = word.val.length := by scalar_tac
      rw [hdone, List.drop_length] at hrun hcost
      rw [DFA.runFrom_nil] at hrun
      simp only [prefixCost] at hcost
      rw [WP.spec_ok]
      change current.val = endPair.1.val ∧ outState.val = endPair.2.val ∧ remaining.val + total = capacity.val
      exact ⟨congrArg (fun p : StatePair product => p.1.val) hrun,
        congrArg (fun p : StatePair product => p.2.val) hrun, by omega⟩
  · refine ⟨by simp, hs, ht, rfl, ?_⟩
    exact Nat.add_comm _ _

/-- Native membership implements the mathematical preimage and the exact
transition charge. A work refusal makes no semantic decision. -/
theorem accepts_word_spec (product : Product) (hv : Valid product) (word : Slice Bool)
    (capacity : Usize) :
    word_transducer.Preimage.accepts_word product word capacity ⦃ result =>
      DecisionAt product hv word.val capacity.val result ⦄ := by
  let m := sourceModel product hv
  let image := model product hv
  let expected := image.runFrom image.start word.val
  let pre := prefixCost m m.start word.val
  have hneeded : needed product hv word.val = pre + terminalCost m expected.1 := rfl
  have haccepting : image.accepts word.val =
      (match m.finish expected.1 with
      | none => false
      | some suffix => (outputModel product hv).accepting
          ((outputModel product hv).runFrom expected.2 suffix)) := rfl
  unfold word_transducer.Preimage.accepts_word
  step with start_state_spec product.output as ⟨start, hstart⟩
  subst start
  step with walk_spec product hv product.start product.output.start word capacity hv.1.1 hv.2.1
    as ⟨walked, hwalk⟩
  change WalkAt product expected pre capacity.val walked at hwalk
  cases walked with
  | WorkLimit =>
    rw [WP.spec_ok]
    change capacity.val < needed product hv word.val
    rw [hneeded]
    exact Nat.lt_of_lt_of_le hwalk (Nat.le_add_right _ _)
  | End source target remaining =>
    dsimp only
    obtain ⟨hsrcValue, htgtValue, hremaining⟩ := hwalk
    have hs : source.val < product.rows.val.length := hsrcValue ▸ expected.1.isLt
    have ht : target.val < product.output.rows.val.length := htgtValue ▸ expected.2.isLt
    have hs' : (⟨source.val, hs⟩ : SourceState product) = expected.1 := Fin.ext hsrcValue
    have ht' : (⟨target.val, ht⟩ : TargetState product) = expected.2 := Fin.ext htgtValue
    split
    · rename_i hzero
      rw [WP.spec_ok]
      change capacity.val < needed product hv word.val
      rw [hneeded]
      have hp := terminalCost_positive m expected.1
      have hrem : remaining.val = 0 := by scalar_tac
      omega
    · rename_i hpos
      step with Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac) as ⟨fuel, hf⟩
      have hfuel : fuel.val + 1 = remaining.val := by scalar_tac
      step with Slice.index_usize_spec product.rows source hs as ⟨row, hrow⟩
      have hfinish : m.finish expected.1 = row.finish.map Vec.val := by
        rw [← hs']
        simp only [m, sourceModel, rowAt, ← hrow]
      cases last : row.finish with
      | none =>
        have hab : image.accepts word.val = false := by
          rw [haccepting, hfinish, last]
          rfl
        have hc : needed product hv word.val = pre + 1 := by
          rw [hneeded]
          simp [terminalCost, hfinish, last]
        step with Usize.sub_spec (x := capacity) (y := fuel) (by omega) as ⟨spent, hspent⟩
        have he : spent.val + fuel.val = capacity.val := by omega
        exact ⟨hab.symm, by omega, by omega⟩
      | some suffix =>
        have hcost : needed product hv word.val = pre + (1 + suffix.val.length) := by
          rw [hneeded]
          simp [terminalCost, hfinish, last]
        step with consume_output_spec product.output hv.2 target suffix.deref fuel ht as ⟨out, hout⟩
        have hbits : suffix.deref.val = suffix.val := by simp [Vec.deref]
        cases out with
        | none =>
          rw [WP.spec_ok]
          change fuel.val < suffix.deref.val.length at hout
          rw [hbits] at hout
          change capacity.val < needed product hv word.val
          omega
        | some next =>
          obtain ⟨finalState, finalFuel⟩ := next
          obtain ⟨hfinal, hcharge⟩ := hout
          rw [hbits, ht'] at hfinal
          rw [hbits] at hcharge
          have hfinalBound : finalState.val < product.output.rows.val.length := hfinal ▸
            ((outputModel product hv).runFrom expected.2 suffix.val).isLt
          step with accepting_state_spec product.output hv.2 finalState hfinalBound as ⟨accepts, ha⟩
          have hstate : (⟨finalState.val, hfinalBound⟩ : TargetState product) =
              (outputModel product hv).runFrom expected.2 suffix.val := Fin.ext hfinal
          have hab : accepts = image.accepts word.val := by
            rw [ha, haccepting, hfinish, last]
            exact congrArg (outputModel product hv).accepting hstate
          step with Usize.sub_spec (x := capacity) (y := finalFuel) (by omega) as ⟨spent, hspent⟩
          have he : spent.val + finalFuel.val = capacity.val := by omega
          exact ⟨hab, by omega, by omega⟩

/-- A native decision matches the transducer execution followed by the
regular restriction on the emitted word. -/
theorem accepts_preimage_spec (product : Product) (hv : Valid product) (word : Slice Bool)
    (capacity : Usize) :
    word_transducer.Preimage.accepts_word product word capacity ⦃ result =>
      match result with
      | .Decided accepted spent =>
        (accepted = true ↔
          ∃ output, (sourceModel product hv).run (sourceModel product hv).start word.val = some output ∧
            (outputModel product hv).accepts output = true) ∧
          spent.val = needed product hv word.val ∧ spent.val ≤ capacity.val
      | .WorkLimit => capacity.val < needed product hv word.val ⦄ := by
  refine WP.spec_mono (accepts_word_spec product hv word capacity) ?_
  intro result h
  cases result with
  | WorkLimit => exact h
  | Decided accepted spent =>
    obtain ⟨he, hcost, hbound⟩ := h
    exact ⟨by rw [he]; exact (sourceModel product hv).preimage_accepts (outputModel product hv) word.val,
      hcost, hbound⟩

/-- A checked binding of the ordered rows to the canonical source bodies
transports every native decision through the exact source preimage. -/
theorem accepts_source_spec (product : Product) (hv : Valid product) (P : Program)
    (names : SourceState product ↪ Name)
    (hsource : check P (sourceModel product hv) names = true)
    (word : Slice Bool) (capacity : Usize) :
    word_transducer.Preimage.accepts_word product word capacity ⦃ result =>
      match result with
      | .Decided accepted spent =>
        (accepted = true ↔ ∃ output,
          (encode word.val, encode output) ∈ P.pairs (.call (names (sourceModel product hv).start)) ∧
            (outputModel product hv).accepts output = true) ∧
          spent.val = needed product hv word.val ∧ spent.val ≤ capacity.val
      | .WorkLimit => capacity.val < needed product hv word.val ⦄ := by
  have hcompiled : compilePreimage P (sourceModel product hv) names (outputModel product hv) =
      some (model product hv) := by
    simp [compilePreimage, hsource, model]
  refine WP.spec_mono (accepts_word_spec product hv word capacity) ?_
  intro result h
  cases result with
  | WorkLimit => exact h
  | Decided accepted spent =>
    obtain ⟨he, hcost, hbound⟩ := h
    exact ⟨by rw [he]; exact RwLog.Optimized.WordTransducer.compilePreimage_exact hcompiled word.val,
      hcost, hbound⟩


section Emptiness

open WordAutomataIndex (Index Worklist Added)
abbrev Pair := Usize × Usize

private def finalBits (row : Row) : Nat := (row.finish.map fun suffix => suffix.val.length).getD 0

private def fullBits (row : Row) : Nat :=
  finalBits row + row.zero.output.val.length + row.one.output.val.length

private def finalAccepts (dfa : RustDfa) (hv : WordAutomata.Valid dfa)
    (row : Row) (target : WordAutomata.States dfa) : Bool :=
  match row.finish with
  | none => false
  | some suffix =>
    (WordAutomata.model dfa hv).accepting ((WordAutomata.model dfa hv).runFrom target suffix.val)

private def TerminalAt (dfa : RustDfa) (hv : WordAutomata.Valid dfa)
    (row : Row) (target : WordAutomata.States dfa) (remaining : Usize) :
    Option (Bool × Usize) → Prop
  | none => remaining.val < finalBits row
  | some (accepted, fuel) => accepted = finalAccepts dfa hv row target ∧
      fuel.val + finalBits row = remaining.val

private theorem terminal_spec (dfa : RustDfa) (hv : WordAutomata.Valid dfa)
    (row : Row) (target remaining : Usize) (ht : target.val < dfa.rows.val.length) :
    word_transducer.terminal dfa row target remaining ⦃ result =>
      TerminalAt dfa hv row ⟨target.val, ht⟩ remaining result ⦄ := by
  unfold word_transducer.terminal
  cases hfinish : row.finish with
  | none =>
    rw [WP.spec_ok]
    simp [TerminalAt, finalAccepts, finalBits, hfinish]
  | some suffix =>
    step with consume_output_spec dfa hv target suffix.deref remaining ht as ⟨out, hout⟩
    have hbits : suffix.deref.val = suffix.val := by simp [Vec.deref]
    cases out with
    | none =>
      rw [WP.spec_ok]
      change remaining.val < suffix.deref.val.length at hout
      simpa [TerminalAt, finalBits, hfinish, hbits] using hout
    | some pair =>
      obtain ⟨next, fuel⟩ := pair
      obtain ⟨hnext, hfuel⟩ := hout
      rw [hbits] at hnext hfuel
      have hnext' : next.val < dfa.rows.val.length := hnext ▸
        ((WordAutomata.model dfa hv).runFrom ⟨target.val, ht⟩ suffix.val).isLt
      step with accepting_state_spec dfa hv next hnext' as ⟨accepted, ha⟩
      have hn : (⟨next.val, hnext'⟩ : WordAutomata.States dfa) =
          (WordAutomata.model dfa hv).runFrom ⟨target.val, ht⟩ suffix.val := Fin.ext hnext
      exact ⟨by simpa [finalAccepts, hfinish, hn] using ha,
        by simpa [finalBits, hfinish] using hfuel⟩

variable (product : Product) (hv : Valid product)

private def Bounded (pair : Pair) : Prop :=
  pair.1.val < product.rows.val.length ∧ pair.2.val < product.output.rows.val.length

private def pairState (pair : Pair) (h : Bounded product pair) : StatePair product :=
  (⟨pair.1.val, h.1⟩, ⟨pair.2.val, h.2⟩)

private def Reached (pair : Pair) : Prop :=
  ∃ h : Bounded product pair, pairState product pair h ∈ (model product hv).reachable

private def Transition (pair : Pair) (bit : Bool) (next : Pair) : Prop :=
  ∃ hpair : Bounded product pair, ∃ hnext : Bounded product next,
    pairState product next hnext = (model product hv).step (pairState product pair hpair) bit

private def Rejects (pair : Pair) : Prop :=
  ∀ h : Bounded product pair, (model product hv).accepting (pairState product pair h) = false

private def Allows (pair : Pair) : Prop :=
  ∃ h : Bounded product pair, (model product hv).accepting (pairState product pair h) = true

private def terminalCharge (pair : Pair) : Nat :=
  (product.rows.val[pair.1.val]?.map finalBits).getD 0

private def expansionCharge (pair : Pair) : Nat :=
  (product.rows.val[pair.1.val]?.map fullBits).getD 0

private def charged (queue : List Pair) (cursor : Nat) : Nat :=
  ((queue.take cursor).map (expansionCharge product)).sum

private abbrev Work (limit : Usize) (index : Index) (queue : Vec Pair) : Prop :=
  Worklist product.rows.val.length product.output.rows.val.length limit.val index queue

private theorem transition_of_follow {pair : Pair} (hb : Bounded product pair)
    {row : Row} (hrow : row = rowAt product (pairState product pair hb).1) (bit : Bool)
    {source target : Usize}
    (hs : source = (edgeAt row bit).next)
    (ht : target.val = ((outputModel product hv).runFrom (pairState product pair hb).2
      (edgeAt row bit).output.val).val) :
    Transition product hv pair bit (source, target) := by
  let step := (model product hv).step (pairState product pair hb) bit
  have hs' : source.val = step.1.val := by
    rw [hs, hrow]
    rfl
  have ht' : target.val = step.2.val := by
    rw [ht, hrow]
    rfl
  have hn : Bounded product (source, target) := ⟨hs' ▸ step.1.isLt, ht' ▸ step.2.isLt⟩
  exact ⟨hb, hn, Prod.ext (Fin.ext hs') (Fin.ext ht')⟩

private theorem final_eq_accepting {pair : Pair} (hb : Bounded product pair)
    {row : Row} (hrow : row = rowAt product (pairState product pair hb).1) :
    finalAccepts product.output hv.2 row (pairState product pair hb).2 =
      (model product hv).accepting (pairState product pair hb) := by
  rw [hrow]
  let suffix := (rowAt product (pairState product pair hb).1).finish
  let state := (pairState product pair hb).2
  let output := outputModel product hv
  change (match suffix with
    | none => false
    | some bits => output.accepting (output.runFrom state bits.val)) =
      (match suffix.map Vec.val with
      | none => false
      | some bits => output.accepting (output.runFrom state bits))
  cases suffix <;> rfl

private theorem reached_next {pair next : Pair} {bit : Bool}
    (hr : Reached product hv pair) (ht : Transition product hv pair bit next) :
    Reached product hv next := by
  obtain ⟨_, hreach⟩ := hr
  obtain ⟨_, hb, he⟩ := ht
  obtain ⟨word, hw⟩ := ((model product hv).mem_reachable _).mp hreach
  refine ⟨hb, ((model product hv).mem_reachable _).mpr ⟨word ++ [bit], ?_⟩⟩
  rw [DFA.runFrom_append, hw, DFA.runFrom_cons, DFA.runFrom_nil, he]

private abbrev startPair : Pair := (product.start, product.output.start)

private theorem start_reached : Reached product hv (startPair product) :=
  ⟨⟨hv.1.1, hv.2.1⟩, ((model product hv).mem_reachable _).mpr ⟨[], rfl⟩⟩

private def VisitAt (limit : Usize) (pair : Pair) (before : Vec Pair) (remaining : Usize)
    (nextIndex : Index) (nextQueue : Vec Pair) : word_transducer.Visit → Prop
  | .Accepting fuel =>
    Allows product hv pair ∧ nextQueue = before ∧ fuel.val + terminalCharge product pair = remaining.val
  | .Expanded fuel =>
    Work product limit nextIndex nextQueue ∧ Rejects product hv pair ∧
      fuel.val + expansionCharge product pair = remaining.val ∧
      ∃ zero one, Transition product hv pair false zero ∧ Transition product hv pair true one ∧
        Added before.val (fun successor => successor = zero ∨ successor = one) nextQueue.val
  | .Capacity _ | .WorkLimit => True

private theorem visit_spec (limit : Usize) (pair : Pair) (index : Index)
    (queue : Vec Pair) (remaining : Usize) (hb : Bounded product pair)
    (hw : Work product limit index queue) :
    word_transducer.visit product.rows product.output pair index queue limit remaining ⦃ result nextIndex nextQueue =>
      VisitAt product hv limit pair queue remaining nextIndex nextQueue result ⦄ := by
  obtain ⟨source, target⟩ := pair
  unfold word_transducer.visit
  step with Slice.index_usize_spec product.rows source hb.1 as ⟨row, hrow⟩
  have hterminal : terminalCharge product (source, target) = finalBits row := by
    simp only [terminalCharge, List.getElem?_eq_getElem hb.1, Option.map_some, Option.getD_some, ← hrow]
  have hfull : expansionCharge product (source, target) = fullBits row := by
    simp only [expansionCharge, List.getElem?_eq_getElem hb.1, Option.map_some, Option.getD_some, ← hrow]
  have hf := final_eq_accepting product hv hb hrow
  step with terminal_spec product.output hv.2 row target remaining hb.2 as ⟨term, hterm⟩
  cases term with
  | none => exact (WP.spec_ok _).mpr trivial
  | some term =>
    obtain ⟨accepting, firstFuel⟩ := term
    obtain ⟨haccept, hcost⟩ := hterm
    have hcheck := haccept.trans hf
    change WP.spec (if accepting = true then ok (word_transducer.Visit.Accepting firstFuel, index, queue) else _) _
    split
    · rename_i htrue
      rw [WP.spec_ok]
      exact ⟨⟨hb, hcheck.symm.trans htrue⟩, rfl, by rw [hterminal]; exact hcost⟩
    · rename_i hfalse
      have reject : Rejects product hv (source, target) :=
        fun _ => hcheck.symm.trans (Bool.eq_false_of_not_eq_true hfalse)
      step with follow_edge_spec product.output hv.2 row.zero target firstFuel hb.2
        as ⟨first, hfirst⟩
      cases first with
      | none => exact (WP.spec_ok _).mpr trivial
      | some first =>
        obtain ⟨sourceZero, targetZero, secondFuel⟩ := first
        obtain ⟨hsz, htz, hcz⟩ := hfirst
        have hz := transition_of_follow product hv hb hrow false hsz htz
        have hz' : Bounded product (sourceZero, targetZero) := hz.choose_spec.choose
        dsimp only
        step with follow_edge_spec product.output hv.2 row.one target secondFuel hb.2
          as ⟨second, hsecond⟩
        cases second with
        | none => exact (WP.spec_ok _).mpr trivial
        | some second =>
          obtain ⟨sourceOne, targetOne, finalFuel⟩ := second
          obtain ⟨hso, hto, hco⟩ := hsecond
          have ho := transition_of_follow product hv hb hrow true hso hto
          have ho' : Bounded product (sourceOne, targetOne) := ho.choose_spec.choose
          dsimp only
          step with WordAutomataIndex.enqueue_spec _ _ index queue (sourceZero, targetZero)
            limit hw hz' as ⟨res0, index0, queue0, hqueued0⟩
          cases res0 with
          | Err _ => exact (WP.spec_ok _).mpr trivial
          | Ok success =>
            cases success
            obtain ⟨hw0, hadd0⟩ := hqueued0
            step with WordAutomataIndex.enqueue_spec _ _ index0 queue0 (sourceOne, targetOne)
              limit hw0 ho' as ⟨res1, index1, queue1, hqueued1⟩
            cases res1 with
            | Err _ => exact (WP.spec_ok _).mpr trivial
            | Ok success =>
              cases success
              obtain ⟨hw1, hadd1⟩ := hqueued1
              rw [WP.spec_ok]
              refine ⟨hw1, reject, ?_, (sourceZero, targetZero), (sourceOne, targetOne),
                hz, ho, hadd0.order.trans hadd1.order, ?_⟩
              · rw [hfull, fullBits]
                omega
              · intro p
                rw [hadd1.facts, hadd0.facts, or_assoc]

private abbrev Cursor := Index × Vec Pair × Usize × Usize

private structure Saturating (pairLimit workLimit : Usize) (state : Cursor) : Prop where
  work : Work product pairLimit state.1 state.2.1
  bound : state.2.2.1.val ≤ state.2.1.val.length
  seed : startPair product ∈ state.2.1.val
  sound : ∀ p ∈ state.2.1.val, Reached product hv p
  done : ∀ p ∈ state.2.1.val.take state.2.2.1.val, Rejects product hv p ∧
    ∀ bit : Bool, ∃ next ∈ state.2.1.val, Transition product hv p bit next
  charge : state.2.2.2.val + charged product state.2.1.val state.2.2.1.val = workLimit.val

/-- A decided result carries the exact language decision and the reached
carrier and emitted-bit charges. In the accepting case the last pair is
tested only for its terminal emission. -/
def EmptinessAt (pairLimit workLimit : Nat) : word_transducer.Emptiness → Prop
  | .Decided empty reached emitted =>
    empty = (model product hv).isEmpty ∧ reached.val ≤ pairLimit ∧ emitted.val ≤ workLimit ∧
      ∃ queue : List Pair, reached.val = queue.length ∧ queue.Nodup ∧
        (∀ pair ∈ queue, Reached product hv pair) ∧
        if empty then emitted.val = charged product queue queue.length
        else ∃ cursor, ∃ hi : cursor < queue.length, Allows product hv (queue[cursor]'hi) ∧
            emitted.val = charged product queue cursor + terminalCharge product (queue[cursor]'hi)
  | .Capacity _ | .WorkLimit => True

private theorem no_accepted_word (pairLimit workLimit : Usize) (state : Cursor)
    (h : Saturating product hv pairLimit workLimit state)
    (full : state.2.2.1.val = state.2.1.val.length) (word : List Bool) :
    (model product hv).accepts word = false := by
  let image := model product hv
  have all (word : List Bool) :
      ∃ p ∈ state.2.1.val, ∃ hb : Bounded product p, pairState product p hb = image.runFrom image.start word := by
    induction word using List.reverseRecOn with
    | nil => exact ⟨startPair product, h.seed, ⟨hv.1.1, hv.2.1⟩, rfl⟩
    | append_singleton rest bit ih =>
      obtain ⟨p, hp, hb, hrun⟩ := ih
      have hx : p ∈ state.2.1.val.take state.2.2.1.val := by rwa [full, List.take_length]
      obtain ⟨next, hnext, _, hbound, he⟩ := (h.done p hx).2 bit
      refine ⟨next, hnext, hbound, ?_⟩
      rw [DFA.runFrom_append, ← hrun, DFA.runFrom_cons, DFA.runFrom_nil]
      exact he
  obtain ⟨p, hp, hb, hrun⟩ := all word
  have hx : p ∈ state.2.1.val.take state.2.2.1.val := by rwa [full, List.take_length]
  exact (congrArg image.accepting hrun).symm.trans ((h.done p hx).1 hb)

private theorem nonempty_of_accepting (pair : Pair) (hreach : Reached product hv pair)
    (ha : Allows product hv pair) : (model product hv).isEmpty = false := by
  obtain ⟨_, h⟩ := hreach
  obtain ⟨_, haccept⟩ := ha
  obtain ⟨word, hw⟩ := ((model product hv).mem_reachable _).mp h
  apply Bool.eq_false_of_not_eq_true
  intro ht
  have hall := ((model product hv).isEmpty_iff.mp ht) word
  change (model product hv).accepting ((model product hv).runFrom (model product hv).start word) = false at hall
  rw [hw, haccept] at hall
  contradiction

private theorem explore_loop_spec (pairLimit workLimit : Usize)
    (index : Index) (queue : Vec Pair) (cursor remaining : Usize)
    (h : Saturating product hv pairLimit workLimit (index, queue, cursor, remaining)) :
    word_transducer.explore_loop product.rows product.output.rows product.output.start index queue
      pairLimit workLimit cursor remaining ⦃ result =>
        EmptinessAt product hv pairLimit.val workLimit.val result ⦄ := by
  unfold word_transducer.explore_loop
  apply loop.spec_decr_nat (fun state : Cursor => pairLimit.val - state.2.2.1.val)
    (Saturating product hv pairLimit workLimit)
  · rintro ⟨index, queue, cursor, remaining⟩ current
    unfold word_transducer.explore_loop.body
    dsimp only
    have hsize : queue.val.length ≤ pairLimit.val := current.work.pair_limit
    split
    · rename_i hlt
      have hi : cursor.val < queue.val.length := by scalar_tac
      step with Vec.index_usize_spec queue cursor hi as ⟨pair, hpair⟩
      have hm : pair ∈ queue.val := hpair ▸ List.getElem_mem hi
      have hb := current.work.bounded pair hm
      step with visit_spec product hv pairLimit pair index queue remaining hb current.work
        as ⟨result, visited, queue', hvisit⟩
      cases result with
      | WorkLimit | Capacity _ => exact (WP.spec_ok _).mpr trivial
      | Accepting fuel =>
        obtain ⟨ha, hqueue, hfuel⟩ := hvisit
        subst queue'
        have hspent := current.charge
        change remaining.val + charged product queue.val cursor.val = workLimit.val at hspent
        have hbudget : fuel.val ≤ workLimit.val := by omega
        step with Usize.sub_spec (x := workLimit) (y := fuel) hbudget as ⟨emitted, he⟩
        have he' : emitted.val + fuel.val = workLimit.val := by omega
        have hno := nonempty_of_accepting product hv pair (current.sound pair hm) ha
        refine ⟨hno.symm, by simpa using hsize, by omega, queue.val, by simp,
          current.work.unique, current.sound, cursor.val, hi, by simpa only [← hpair] using ha, ?_⟩
        rw [← hpair]
        omega
      | Expanded fuel =>
        obtain ⟨hwork, hreject, hfuel, zero, one, hz, ho, hadded⟩ := hvisit
        step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        have hn' : next.val = cursor.val + 1 := by scalar_tac
        have hl := hadded.order.length_le
        have hprefix : queue'.val.take next.val = queue.val.take cursor.val ++ [pair] := by
          obtain ⟨suffix, hsuffix⟩ := hadded.order
          rw [← hsuffix, List.take_append_of_le_length (by omega), hn',
            List.take_succ_eq_append_getElem hi, ← hpair]
        refine ⟨⟨hwork, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
        · change next.val ≤ queue'.val.length
          omega
        · exact (hadded.facts _).mpr (Or.inl current.seed)
        · intro p hp
          rcases (hadded.facts p).mp hp with hp | rfl | rfl
          · exact current.sound p hp
          · exact reached_next product hv (current.sound pair hm) hz
          · exact reached_next product hv (current.sound pair hm) ho
        · intro p hp
          change p ∈ queue'.val.take next.val at hp
          rw [hprefix, List.mem_append, List.mem_singleton] at hp
          rcases hp with hp | rfl
          · obtain ⟨hr, hold⟩ := current.done p hp
            refine ⟨hr, fun bit => ?_⟩
            obtain ⟨successor, hsucc, hstep⟩ := hold bit
            exact ⟨successor, (hadded.facts _).mpr (Or.inl hsucc), hstep⟩
          · refine ⟨hreject, fun bit => ?_⟩
            cases bit
            · exact ⟨zero, (hadded.facts _).mpr (Or.inr (Or.inl rfl)), hz⟩
            · exact ⟨one, (hadded.facts _).mpr (Or.inr (Or.inr rfl)), ho⟩
        · change fuel.val + charged product queue'.val next.val = workLimit.val
          have hsum : charged product queue'.val next.val =
              charged product queue.val cursor.val + expansionCharge product pair := by
            simp [charged, hprefix]
          have hspent := current.charge
          change remaining.val + charged product queue.val cursor.val = workLimit.val at hspent
          rw [hsum]
          omega
    · rename_i hge
      have hbound := current.bound
      have full : cursor.val = queue.val.length := by scalar_tac
      have hspent := current.charge
      change remaining.val + charged product queue.val cursor.val = workLimit.val at hspent
      have hbudget : remaining.val ≤ workLimit.val := by omega
      step with Usize.sub_spec (x := workLimit) (y := remaining) hbudget as ⟨emitted, he⟩
      have he' : emitted.val + remaining.val = workLimit.val := by omega
      have hz := (model product hv).isEmpty_iff.mpr (no_accepted_word product hv pairLimit workLimit
        (index, queue, cursor, remaining) current full)
      refine ⟨hz.symm, by simpa using hsize, by omega, queue.val, by simp,
        current.work.unique, current.sound, ?_⟩
      change emitted.val = charged product queue.val queue.val.length
      rw [full] at hspent
      omega
  · exact h

private theorem state_count_spec (dfa : RustDfa) :
    word_automata.state_count dfa ⦃ count => count.val = dfa.rows.val.length ⦄ := by
  unfold word_automata.state_count
  exact (WP.spec_ok _).mpr rfl

/-- Sparse native emptiness examines only reached pairs. Decided results
include both the exact Boolean and the actual charged emissions. -/
theorem is_empty_spec (pairLimit workLimit : Usize) :
    word_transducer.Preimage.is_empty product pairLimit workLimit ⦃ result =>
      EmptinessAt product hv pairLimit.val workLimit.val result ⦄ := by
  unfold word_transducer.Preimage.is_empty
  have hleft := hv.1.1
  have hright := hv.2.1
  step with Usize.sub_spec (x := product.rows.len) (y := 1#usize) (by scalar_tac)
    as ⟨leftMax, hlm⟩
  step with WordAutomataIndex.bit_width_spec leftMax as ⟨leftBits, hlb⟩
  step with state_count_spec product.output as ⟨rightCount, hrc⟩
  step with Usize.sub_spec (x := rightCount) (y := 1#usize) (by scalar_tac)
    as ⟨rightMax, hrm⟩
  step with WordAutomataIndex.bit_width_spec rightMax as ⟨rightBits, hrb⟩
  step with WordAutomataIndex.new_node_spec as ⟨root, hroot⟩
  have hroom : 0 < Usize.max := WordAutomataIndex.maxIndex_pos.trans WordAutomataIndex.maxIndex_lt
  step with Vec.push_spec (Vec.new word_automata.VisitNode) root (by simpa using hroom)
    as ⟨nodes, hnodes⟩
  step with start_state_spec product.output as ⟨start, hstart⟩
  subst start
  let index : Index := ⟨nodes, leftBits, rightBits⟩
  have hid : Work product pairLimit index (Vec.new Pair) := by
    apply WordAutomataIndex.init_worklist
    · change product.rows.val.length ≤ 2 ^ leftBits.val ∧ product.output.rows.val.length ≤ 2 ^ rightBits.val
      scalar_tac
    · simpa [index, hroot] using hnodes
  step with WordAutomataIndex.enqueue_spec _ _ index (Vec.new Pair) (startPair product) pairLimit
    hid ⟨hleft, hright⟩ as ⟨result, index', queue, hqueued⟩
  cases result with
  | Err _ => exact (WP.spec_ok _).mpr trivial
  | Ok success =>
    cases success
    obtain ⟨hw, hadded⟩ := hqueued
    have hs : Saturating product hv pairLimit workLimit (index', queue, 0#usize, workLimit) := by
      refine ⟨hw, by simp, (hadded.facts _).mpr (Or.inr rfl), ?_, by simp, by simp [charged]⟩
      intro p hp
      have he : p = startPair product := by simpa using (hadded.facts p).mp hp
      subst p
      exact start_reached product hv
    unfold word_transducer.explore
    exact explore_loop_spec product hv pairLimit workLimit index' queue 0#usize workLimit hs

/-- Both decided Boolean values refine the existence of a finite input
whose emitted output satisfies the restriction. -/
theorem is_empty_preimage_spec (pairLimit workLimit : Usize) :
    word_transducer.Preimage.is_empty product pairLimit workLimit ⦃ result =>
      match result with
      | .Decided empty reached emitted =>
        let accepted := ∃ input output,
          (sourceModel product hv).run (sourceModel product hv).start input = some output ∧
            (outputModel product hv).accepts output = true
        (empty = true ↔ ¬ accepted) ∧ (empty = false ↔ accepted) ∧
          reached.val ≤ pairLimit.val ∧ emitted.val ≤ workLimit.val
      | .Capacity _ | .WorkLimit => True ⦄ := by
  refine WP.spec_mono (is_empty_spec product hv pairLimit workLimit) ?_
  intro result h
  cases result with
  | Capacity _ | WorkLimit => trivial
  | Decided empty reached emitted =>
    have he := h.1
    have htrue := (sourceModel product hv).empty_preimage_iff (outputModel product hv)
    change empty = (model product hv).isEmpty at he
    subst empty
    refine ⟨htrue, ?_, h.2.1, h.2.2.1⟩
    constructor
    · intro hf
      by_contra ha
      have he : (model product hv).isEmpty = true := htrue.mpr ha
      rw [hf] at he
      contradiction
    · intro ha
      exact Bool.eq_false_of_not_eq_true fun ht => (htrue.mp ht) ha

/-- The two native answers remain exact when the ordered rows are bound
to checked canonical source definitions. -/
theorem is_empty_source_spec (P : Program) (names : SourceState product ↪ Name)
    (hsource : check P (sourceModel product hv) names = true)
    (pairLimit workLimit : Usize) :
    word_transducer.Preimage.is_empty product pairLimit workLimit ⦃ result =>
      match result with
      | .Decided empty reached emitted =>
        let accepted := ∃ input output,
          (encode input, encode output) ∈ P.pairs (.call (names (sourceModel product hv).start)) ∧
            (outputModel product hv).accepts output = true
        (empty = true ↔ ¬ accepted) ∧ (empty = false ↔ accepted) ∧
          reached.val ≤ pairLimit.val ∧ emitted.val ≤ workLimit.val
      | .Capacity _ | .WorkLimit => True ⦄ := by
  have hcompiled : compilePreimage P (sourceModel product hv) names (outputModel product hv) =
      some (model product hv) := by
    simp [compilePreimage, hsource, model]
  have hsourceEq :
      (∃ input output, (sourceModel product hv).run (sourceModel product hv).start input = some output ∧
        (outputModel product hv).accepts output = true) ↔ ∃ input output,
          (encode input, encode output) ∈ P.pairs (.call (names (sourceModel product hv).start)) ∧
            (outputModel product hv).accepts output = true := by
    constructor
    · rintro ⟨input, output, hr, ha⟩
      have hw := ((sourceModel product hv).preimage_accepts (outputModel product hv) input).mpr
        ⟨output, hr, ha⟩
      obtain ⟨word, hw, ha⟩ := (RwLog.Optimized.WordTransducer.compilePreimage_exact hcompiled input).mp hw
      exact ⟨input, word, hw, ha⟩
    · rintro ⟨input, output, hr, ha⟩
      have hw := (RwLog.Optimized.WordTransducer.compilePreimage_exact hcompiled input).mpr ⟨output, hr, ha⟩
      obtain ⟨word, hw, ha⟩ := ((sourceModel product hv).preimage_accepts (outputModel product hv) input).mp hw
      exact ⟨input, word, hw, ha⟩
  refine WP.spec_mono (is_empty_preimage_spec product hv pairLimit workLimit) ?_
  intro result h
  cases result with
  | Capacity _ | WorkLimit => trivial
  | Decided empty reached emitted =>
    exact ⟨h.1.trans (not_congr hsourceEq), h.2.1.trans hsourceEq, h.2.2⟩

end Emptiness

end RwLogVerified.WordTransducerNative
