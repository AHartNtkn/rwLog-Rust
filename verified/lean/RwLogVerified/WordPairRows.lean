import RwLogVerified.WordPair
import RwLogVerified.WordAutomataIntersection
import RwLogVerified.WordGrammarNative

/-! # Reindexing reached binary product states -/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_core alloc.vec RwLog

namespace RwLogVerified.WordPairRows

open RwLog.Optimized.WordAutomata (DFA)
open WordAutomata (RustDfa Valid States Pair InBounds pairState rowAt)
open WordAutomataProduct (Transition Complete product)
open WordAutomataIntersection (Checked)

private def PositionAt (queue : List Pair) (target : Pair) (index : Usize) : Prop :=
  (index.val < queue.length → queue[index.val]? = some target) ∧
  (target ∈ queue → index.val < queue.length)

private theorem position_spec (queue : Slice Pair) (target : Pair) :
    word_pair_source.position queue target ⦃ index => PositionAt queue.val target index ⦄ := by
  unfold word_pair_source.position word_pair_source.position_loop
  apply loop.spec_decr_nat (fun cursor : Usize => queue.val.length - cursor.val)
    (fun cursor => cursor.val ≤ queue.val.length ∧ ∀ i < cursor.val, queue.val[i]? ≠ some target)
  · intro cursor hc
    obtain ⟨hcursor, hp⟩ := hc
    unfold word_pair_source.position_loop.body
    dsimp only
    split
    · have hc : cursor.val < queue.val.length := by scalar_tac
      step with Slice.index_usize_spec queue cursor hc as ⟨found, hfound⟩
      have hget : queue.val[cursor.val]? = some found := by simp [List.getElem?_eq_getElem hc, ← hfound]
      have advance (next : Usize) (hn : next.val = cursor.val + 1) (hne : found ≠ target) :
          (next.val ≤ queue.val.length ∧ ∀ i < next.val, queue.val[i]? ≠ some target) ∧
            queue.val.length - next.val < queue.val.length - cursor.val := by
        refine ⟨⟨by omega, fun i hi => ?_⟩, by omega⟩
        by_cases h : i = cursor.val
        · subst i
          simpa only [hget, ne_eq, Option.some.injEq] using hne
        · exact hp i (by omega)
      obtain ⟨t₀, t₁⟩ := target
      obtain ⟨f₀, f₁⟩ := found
      change (@ite (Result (ControlFlow Usize Usize)) (t₀ = f₀)
        (instDecidableEqUScalar_1 .Usize t₀ f₀)
        (@ite (Result (ControlFlow Usize Usize)) (t₁ = f₁)
          (instDecidableEqUScalar_1 .Usize t₁ f₁) (ok (done cursor)) (do
            let next ← cursor + 1#usize
            ok (cont next)))
        (do
          let next ← cursor + 1#usize
          ok (cont next))) ⦃ _ ⦄
      split
      · rename_i hfst
        split
        · rename_i hsnd
          have he : (f₀, f₁) = (t₀, t₁) := Prod.ext hfst.symm hsnd.symm
          rw [WP.spec_ok]
          exact ⟨fun _ => he ▸ hget, fun _ => hc⟩
        · rename_i hne
          step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
          simpa only [and_assoc] using advance next (by scalar_tac) (fun h => hne (congrArg Prod.snd h.symm))
      · rename_i hne
        step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        simpa only [and_assoc] using advance next (by scalar_tac) (fun h => hne (congrArg Prod.fst h.symm))
    · have hc : cursor.val = queue.val.length := by scalar_tac
      rw [WP.spec_ok]
      refine ⟨fun h => by omega, fun h => ?_⟩
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
      have hi' : i < cursor.val := hc.symm ▸ hi
      exact (hp i hi' (by simp [List.getElem?_eq_getElem hi, he])).elim
  · simp

private theorem successor_spec (left right : RustDfa) (hl : Valid left) (hr : Valid right)
    (state : Pair) (bit : Bool) (h : InBounds left right state) :
    word_pair_source.successor left right state bit ⦃ next => Transition left right hl hr state bit next ⦄ := by
  obtain ⟨l, r⟩ := state
  unfold word_pair_source.successor
  step with WordAutomata.step_spec left hl l bit h.1 as ⟨a, ha⟩
  step with WordAutomata.step_spec right hr r bit h.2 as ⟨b, hb⟩
  have h' : InBounds left right (a, b) :=
    ⟨ha ▸ ((WordAutomata.model left hl).step ⟨l.val, h.1⟩ bit).isLt,
      hb ▸ ((WordAutomata.model right hr).step ⟨r.val, h.2⟩ bit).isLt⟩
  exact ⟨h, h', Prod.ext (Fin.ext ha) (Fin.ext hb)⟩

private theorem accepting_spec (dfa : RustDfa) (hv : Valid dfa) (state : Usize)
    (hi : state.val < dfa.rows.val.length) : word_automata.accepting_state dfa state ⦃ accepting =>
      accepting = (WordAutomata.model dfa hv).accepting ⟨state.val, hi⟩ ⦄ := by
  unfold word_automata.accepting_state
  step with Slice.index_usize_spec dfa.rows state hi as ⟨row, hrow⟩
  simp [hrow, WordAutomata.model, rowAt]

variable (left right : RustDfa) (hl : Valid left) (hr : Valid right)

private def RowAt (queue : List Pair) (index : Nat) (row : word_automata.Row) : Prop :=
  ∃ p, queue[index]? = some p ∧ ∃ hi : InBounds left right p,
    row.accepting = (product left right hl hr).accepting (pairState left right p hi) ∧
    (∃ zero, queue[row.zero.val]? = some zero ∧ Transition left right hl hr p false zero) ∧
    (∃ one, queue[row.one.val]? = some one ∧ Transition left right hl hr p true one)

/-- Every emitted row refers to the same original states, reindexed by
positions of the reached queue. -/
def RowsAt (queue : List Pair) (rows : Vec word_automata.Row) : Prop :=
  rows.val.length ≤ queue.length ∧ ∀ i row, rows.val[i]? = some row → RowAt left right hl hr queue i row

private theorem RowsAt.append {queue : List Pair} {rows next : Vec word_automata.Row}
    (h : RowsAt left right hl hr queue rows) {row : word_automata.Row}
    (hrow : RowAt left right hl hr queue rows.val.length row) (hspace : rows.val.length < queue.length)
    (he : next.val = rows.val ++ [row]) : RowsAt left right hl hr queue next := by
  have hlen : next.val.length = rows.val.length + 1 := by simp [he]
  refine ⟨by omega, fun i result hresult => ?_⟩
  by_cases hi : i < rows.val.length
  · rw [he, List.getElem?_append_left hi] at hresult
    exact h.2 i result hresult
  · have hi' := (List.getElem?_eq_some_iff.mp hresult).1
    have heq : i = rows.val.length := by omega
    subst i
    simp only [he, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
      Option.some.injEq] at hresult
    subst result
    exact hrow

private theorem read_rows_spec (queue : Slice Pair) (hqueue : ∀ p ∈ queue.val, InBounds left right p) :
    word_pair_source.read_rows left right queue ⦃ rows => RowsAt left right hl hr queue.val rows ⦄ := by
  unfold word_pair_source.read_rows word_pair_source.read_rows_loop
  apply loop.spec_decr_nat (fun rows : Vec word_automata.Row => queue.val.length - rows.val.length)
    (RowsAt left right hl hr queue.val)
  · intro rows hrows
    unfold word_pair_source.read_rows_loop.body
    dsimp only
    split
    · have hlt : rows.val.length < queue.val.length := by scalar_tac
      step with Slice.index_usize_spec queue rows.len hlt as ⟨state, hstate⟩
      have hstate' : state = queue.val[rows.val.length] := by simpa only [Vec.len_val] using hstate
      have hget : queue.val[rows.val.length]? = some state := by rw [List.getElem?_eq_getElem hlt, hstate'.symm]
      have hb := hqueue state (hstate'.symm ▸ List.getElem_mem hlt)
      step with successor_spec left right hl hr state false hb as ⟨zero, hz⟩
      step with position_spec queue zero as ⟨zeroIndex, hzi⟩
      step with successor_spec left right hl hr state true hb as ⟨one, ho⟩
      step with position_spec queue one as ⟨oneIndex, hoi⟩
      split
      · exact (WP.spec_ok _).mpr hrows
      · have hzero : zeroIndex.val < queue.val.length := by scalar_tac
        split
        · exact (WP.spec_ok _).mpr hrows
        · have hone : oneIndex.val < queue.val.length := by scalar_tac
          have hspace : rows.val.length < Usize.max := by scalar_tac
          have addRow (a : Bool) (ha : a = (product left right hl hr).accepting (pairState left right state hb))
              (out : Vec word_automata.Row)
              (he : out.val = rows.val ++ [⟨zeroIndex, oneIndex, a⟩]) :
              RowsAt left right hl hr queue.val out ∧ queue.val.length - out.val.length < queue.val.length - rows.val.length := by
            refine ⟨RowsAt.append left right hl hr hrows ?_ hlt he, ?_⟩
            · exact ⟨state, hget, hb, ha, ⟨zero, hzi.1 hzero, hz⟩, ⟨one, hoi.1 hone, ho⟩⟩
            · simp only [he, List.length_append, List.length_singleton]
              omega
          obtain ⟨l, r⟩ := state
          step with accepting_spec left hl l hb.1 as ⟨b, hleft⟩
          split
          · rename_i htrue
            step with accepting_spec right hr r hb.2 as ⟨a, hright⟩
            step with Vec.push_spec rows ⟨zeroIndex, oneIndex, a⟩ hspace as ⟨out, hout⟩
            apply addRow a _ out hout
            change a = ((WordAutomata.model left hl).accepting ⟨l.val, hb.1⟩ &&
              (WordAutomata.model right hr).accepting ⟨r.val, hb.2⟩)
            simp only [← hleft, htrue, Bool.true_and, hright]
          · rename_i hfalse
            step with Vec.push_spec rows ⟨zeroIndex, oneIndex, false⟩ hspace as ⟨out, hout⟩
            apply addRow false _ out hout
            change false = ((WordAutomata.model left hl).accepting ⟨l.val, hb.1⟩ &&
              (WordAutomata.model right hr).accepting ⟨r.val, hb.2⟩)
            rw [← hleft, Bool.eq_false_of_not_eq_true hfalse, Bool.false_and]
    · exact (WP.spec_ok _).mpr hrows
  · exact ⟨Nat.zero_le _, by simp⟩

private theorem decode_step {queue : List Pair} {out : word_automata.Intersection}
    (hv : Valid (WordAutomataIntersection.left out))
    (hlen : (WordAutomataIntersection.left out).rows.val.length = queue.length)
    (hbound : ∀ p ∈ queue, InBounds left right p)
    (hRows : RowsAt left right hl hr queue out.rows) :
    let native := WordAutomata.model (WordAutomataIntersection.left out) hv
    let decodeState : States (WordAutomataIntersection.left out) → States left × States right :=
      fun i => pairState left right (queue[i.val]'(hlen ▸ i.isLt)) (hbound _ (List.getElem_mem (hlen ▸ i.isLt)))
    (∀ i, native.accepting i = (product left right hl hr).accepting (decodeState i)) ∧
      ∀ i bit, decodeState (native.step i bit) = (product left right hl hr).step (decodeState i) bit := by
  dsimp only
  have rowIndex (i : States (WordAutomataIntersection.left out)) :
      out.rows.val[i.val]? = some (rowAt (WordAutomataIntersection.left out) i) := by
    have he : (WordAutomataIntersection.left out).rows.val = out.rows.val := by simp [Vec.deref]
    rw [← he]
    exact List.getElem?_eq_getElem i.isLt
  constructor
  · intro i
    obtain ⟨p, hp, hpb, ha, _⟩ := hRows.2 i.val _ (rowIndex i)
    have hEq := (List.getElem?_eq_getElem (hlen ▸ i.isLt)).symm.trans hp
    cases hEq
    exact ha
  · intro i bit
    obtain ⟨p, hp, hpb, _, hz, ho⟩ := hRows.2 i.val _ (rowIndex i)
    have hEq := (List.getElem?_eq_getElem (hlen ▸ i.isLt)).symm.trans hp
    cases hEq
    cases bit with
    | false =>
      obtain ⟨raw, hraw, hs, ht, he⟩ := hz
      have hi : (rowAt (WordAutomataIntersection.left out) i).zero.val < queue.length :=
        (List.getElem?_eq_some_iff.mp hraw).1
      have hEq := (List.getElem?_eq_getElem hi).symm.trans hraw
      cases hEq
      exact he
    | true =>
      obtain ⟨raw, hraw, hs, ht, he⟩ := ho
      have hi : (rowAt (WordAutomataIntersection.left out) i).one.val < queue.length :=
        (List.getElem?_eq_some_iff.mp hraw).1
      have hEq := (List.getElem?_eq_getElem hi).symm.trans hraw
      cases hEq
      exact he

private theorem mapped_accepts {queue : List Pair} {out : word_automata.Intersection}
    (hv : Valid (WordAutomataIntersection.left out))
    (hlen : (WordAutomataIntersection.left out).rows.val.length = queue.length)
    (hbound : ∀ p ∈ queue, InBounds left right p)
    (hRows : RowsAt left right hl hr queue out.rows)
    (hstart : queue[out.first.val]? = some (left.start, right.start)) :
    ∀ word, (WordAutomata.model (WordAutomataIntersection.left out) hv).accepts word =
      (product left right hl hr).accepts word := by
  let native := WordAutomata.model (WordAutomataIntersection.left out) hv
  let interpreted := product left right hl hr
  let decodeState : States (WordAutomataIntersection.left out) → States left × States right :=
    fun i => pairState left right (queue[i.val]'(hlen ▸ i.isLt)) (hbound _ (List.getElem_mem (hlen ▸ i.isLt)))
  have ⟨hfinal, hstep⟩ := decode_step left right hl hr hv hlen hbound hRows
  change ∀ i, native.accepting i = interpreted.accepting (decodeState i) at hfinal
  change ∀ i bit, decodeState (native.step i bit) = interpreted.step (decodeState i) bit at hstep
  have hinit : decodeState native.start = interpreted.start := by
    have hfirst : native.start.val < queue.length := hlen ▸ native.start.isLt
    have he : queue[native.start.val]'hfirst = (left.start,right.start) :=
      Option.some.inj ((List.getElem?_eq_getElem hfirst).symm.trans hstart)
    exact Prod.ext (Fin.ext (congrArg (fun p : Pair => p.1.val) he)) (Fin.ext (congrArg (fun p : Pair => p.2.val) he))
  have hrun (word : List Bool) (start : States (WordAutomataIntersection.left out)) :
      decodeState (native.runFrom start word) = interpreted.runFrom (decodeState start) word := by
    induction word generalizing start with
    | nil => rfl
    | cons bit rest ih =>
      simp only [DFA.runFrom_cons]
      rw [ih, hstep]
  intro word
  change native.accepting (native.runFrom native.start word) = interpreted.accepting (interpreted.runFrom interpreted.start word)
  rw [hfinal, hrun, hinit]

private theorem start_spec (dfa : RustDfa) : word_automata.start_state dfa ⦃ start => start = dfa.start ⦄ := by
  unfold word_automata.start_state
  exact (WP.spec_ok _).mpr rfl

/-- The owned table is checked and accepts exactly the synchronized input
language. Its second start is metadata for the shared-table owner. -/
structure MaterializedAt (out : word_automata.Intersection) : Prop where
  checked : Checked out
  accepts : ∀ word, (WordAutomata.model (WordAutomataIntersection.left out) checked.left_valid).accepts word =
    (product left right hl hr).accepts word
  rows_count : out.rows.val.length = (product left right hl hr).reachable.card

theorem materialize_reached_spec (queue : Vec Pair) (hqueue : Complete left right hl hr queue) :
    word_pair_source.materialize_reached left right queue ⦃ result =>
      match result with
      | .Ok out => MaterializedAt left right hl hr out
      | .Err _ => True ⦄ := by
  unfold word_pair_source.materialize_reached
  step with WordGrammarNative.max_rows_spec as ⟨limit, hlimit⟩
  split
  · simp [WP.spec_ok]
  · step with start_spec left as ⟨l, hleft⟩
    step with start_spec right as ⟨r, hright⟩
    subst l r
    step with position_spec (Vec.deref queue) (left.start, right.start) as ⟨start, hstart⟩
    have hbound (p : Pair) (hp : p ∈ (Vec.deref queue).val) : InBounds left right p :=
      hqueue.2.1 p (by simpa only [Vec.deref, Slice.from_val] using hp)
    step with read_rows_spec left right hl hr (Vec.deref queue) hbound as ⟨rows, hrows⟩
    split
    · simp [WP.spec_ok]
    · have hb : start.val < (Vec.deref queue).val.length := by
        simp only [Vec.deref, Slice.from_val]
        scalar_tac
      have hs : queue.val[start.val]? = some (left.start, right.start) := by
        simpa only [Vec.deref, Slice.from_val] using hstart.1 hb
      split
      · simp [WP.spec_ok]
      · have hlen : rows.val.length = queue.val.length := by scalar_tac
        step with WordAutomataIntersection.validate_spec rows start start as ⟨out, hout⟩
        cases out with
        | none => simp [WP.spec_ok]
        | some out =>
          rw [WP.spec_ok]
          obtain ⟨rfl, hv⟩ := hout out rfl
          have hrows' : RowsAt left right hl hr queue.val rows := by
            simpa only [Vec.deref, Slice.from_val] using hrows
          refine ⟨hv, mapped_accepts left right hl hr hv.left_valid ?_ hqueue.2.1 hrows' hs,
            hlen.trans (WordPair.complete_card left right hl hr queue hqueue)⟩
          simpa only [WordAutomataIntersection.left, Vec.deref, Slice.from_val] using hlen

/-- Materialized rows preserve the language and fit the reached-pair cap. -/
theorem materialize_bounded_spec (capacity : Usize) :
    word_pair_source.materialize left right capacity ⦃ result =>
      match result with
      | .Ok out => MaterializedAt left right hl hr out ∧ out.rows.val.length ≤ capacity.val
      | .Err _ => True ⦄ := by
  unfold word_pair_source.materialize
  step with WordAutomataProduct.intersection_reachable_bounded_spec left right hl hr capacity
    as ⟨result, hqueue⟩
  cases result with
  | Err error => simp [core.result.Result.Insts.CoreOpsTry.branch, WordAutomataIndex.residual_same]
  | Ok queue =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    refine WP.spec_mono (materialize_reached_spec left right hl hr queue hqueue.1) ?_
    intro result h
    cases result with
    | Err _ => exact h
    | Ok out =>
      refine ⟨h, ?_⟩
      rw [h.rows_count, ← WordPair.complete_card left right hl hr queue hqueue.1]
      exact hqueue.2

theorem materialize_spec (capacity : Usize) :
    word_pair_source.materialize left right capacity ⦃ result =>
      match result with
      | .Ok out => MaterializedAt left right hl hr out
      | .Err _ => True ⦄ := by
  refine WP.spec_mono (materialize_bounded_spec left right hl hr capacity) ?_
  intro output h
  cases output with
  | Ok out => exact h.1
  | Err error => exact h

end RwLogVerified.WordPairRows
