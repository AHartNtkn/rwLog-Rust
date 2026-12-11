import RwLogVerified.WordAutomata
import RwLogVerified.WordAutomataIndex

/-!
# Rust binary product reachability

Each successfully published pair represents a reachable product state.
The processing cursor guarantees that every outgoing pair of a processed
state is present. When no work remains, this is an exact certificate of
finite reachability over all binary words.
-/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_core alloc.vec

namespace RwLogVerified.WordAutomataProduct

open RwLog.Optimized.WordAutomata (DFA)
open RwLogVerified.WordAutomata
open RwLogVerified.WordAutomataIndex (Index Err WellSized Worklist Added Enqueued)

section Product

variable (left right : RustDfa) (hl : Valid left) (hr : Valid right)

abbrev product : DFA (States left × States right) := (model left hl).intersection (model right hr)

def Transition (state : Pair) (bit : Bool) (successor : Pair) : Prop :=
  ∃ hs : InBounds left right state, ∃ hn : InBounds left right successor,
    pairState left right successor hn = (product left right hl hr).step
      (pairState left right state hs) bit

private theorem transitionOf {state : Pair} (hs : InBounds left right state) {bit : Bool}
    {a b : Usize}
    (ha : a.val = ((model left hl).step ⟨state.1.val, hs.1⟩ bit).val)
    (hb : b.val = ((model right hr).step ⟨state.2.val, hs.2⟩ bit).val) :
    Transition left right hl hr state bit (a, b) := by
  refine ⟨hs, ⟨ha ▸ ((model left hl).step ⟨state.1.val, hs.1⟩ bit).isLt,
    hb ▸ ((model right hr).step ⟨state.2.val, hs.2⟩ bit).isLt⟩, ?_⟩
  exact Prod.ext (Fin.ext ha) (Fin.ext hb)

private def Work (budget : Usize) (index : Index) (queue : Vec Pair) : Prop :=
  Worklist left.rows.val.length right.rows.val.length budget.val index queue

private def Expanded (budget : Usize) (state : Pair) (old : Vec Pair)
    (res : core.result.Result Unit Err) (index : Index) (queue : Vec Pair) : Prop :=
  match res with
  | .Ok () => Work left right budget index queue ∧ ∃ zero one,
    Transition left right hl hr state false zero ∧ Transition left right hl hr state true one ∧
    Added old.val (fun pair => pair = zero ∨ pair = one) queue.val
  | .Err _ => True

private theorem expand_spec (budget : Usize) (index : Index) (queue : Vec Pair) (state : Pair)
    (h : Work left right budget index queue) (hs : InBounds left right state) :
    word_automata.expand left right index queue state budget ⦃ res index' queue' =>
      Expanded left right hl hr budget state queue res index' queue' ⦄ := by
  obtain ⟨a, b⟩ := state
  unfold word_automata.expand
  step with step_spec left hl a false hs.1 as ⟨a0, ha0⟩
  step with step_spec right hr b false hs.2 as ⟨b0, hb0⟩
  step with step_spec left hl a true hs.1 as ⟨a1, ha1⟩
  step with step_spec right hr b true hs.2 as ⟨b1, hb1⟩
  have hzero := transitionOf left right hl hr hs ha0 hb0
  have hone := transitionOf left right hl hr hs ha1 hb1
  have hz : InBounds left right (a0, b0) := by obtain ⟨_, hz, _⟩ := hzero; exact hz
  have ho : InBounds left right (a1, b1) := by obtain ⟨_, ho, _⟩ := hone; exact ho
  step with WordAutomataIndex.enqueue_spec _ _ index queue (a0, b0) budget h hz
    as ⟨first, index', queue', hfirst⟩
  cases first with
  | Err error => simp [core.result.Result.Insts.CoreOpsTry.branch, WordAutomataIndex.residual_same, Expanded]
  | Ok success =>
    cases success
    obtain ⟨hwork, hadded⟩ := hfirst
    simp only [core.result.Result.Insts.CoreOpsTry.branch]
    step with WordAutomataIndex.enqueue_spec _ _ index' queue' (a1, b1) budget hwork ho
      as ⟨second, outIndex, outQueue, hsecond⟩
    cases second with
    | Err error => trivial
    | Ok success =>
      cases success
      obtain ⟨hwork', hadded'⟩ := hsecond
      refine ⟨hwork', (a0, b0), (a1, b1), hzero, hone, hadded.order.trans hadded'.order, ?_⟩
      intro pair
      rw [hadded'.facts, hadded.facts, or_assoc]

/-- A reached raw pair has a bounded state representation and a word that
leads to it in the decoded product. -/
def Reaches (pair : Pair) : Prop :=
  ∃ h : InBounds left right pair,
    pairState left right pair h ∈ (product left right hl hr).reachable

private theorem reaches_step {state successor : Pair} {bit : Bool}
    (hs : Reaches left right hl hr state) (ht : Transition left right hl hr state bit successor) :
    Reaches left right hl hr successor := by
  obtain ⟨_, hreach⟩ := hs
  obtain ⟨hs, hn, he⟩ := ht
  have ⟨word, hw⟩ := ((product left right hl hr).mem_reachable _).mp hreach
  refine ⟨hn, ((product left right hl hr).mem_reachable _).mpr ⟨word ++ [bit], ?_⟩⟩
  rw [DFA.runFrom_append, hw, DFA.runFrom_cons, DFA.runFrom_nil, he]

private abbrev seed : Pair := (left.start, right.start)

private theorem reaches_seed : Reaches left right hl hr (seed left right) := by
  exact ⟨⟨hl.1, hr.1⟩, ((product left right hl hr).mem_reachable _).mpr ⟨[], rfl⟩⟩

def Complete (queue : Vec Pair) : Prop :=
  queue.val.Nodup ∧ (∀ pair ∈ queue.val, InBounds left right pair) ∧
    ∀ s, s ∈ (product left right hl hr).reachable ↔
      ∃ pair ∈ queue.val, ∃ h : InBounds left right pair, pairState left right pair h = s

private abbrev Cursor := Index × Vec Pair × Usize

private structure Saturating (budget : Usize) (state : Cursor) : Prop where
  work : Work left right budget state.1 state.2.1
  cursor_bound : state.2.2.val ≤ state.2.1.val.length
  sound : ∀ pair ∈ state.2.1.val, Reaches left right hl hr pair
  seeded : seed left right ∈ state.2.1.val
  processed : ∀ pair ∈ state.2.1.val.take state.2.2.val, ∀ bit : Bool,
      ∃ successor ∈ state.2.1.val, Transition left right hl hr pair bit successor

private theorem completed (budget : Usize) (index : Index) (queue : Vec Pair) (cursor : Usize)
    (h : Saturating left right hl hr budget (index, queue, cursor))
    (hdone : cursor.val = queue.val.length) : Complete left right hl hr queue := by
  refine ⟨h.work.unique, h.work.bounded, fun s => ⟨?_, ?_⟩⟩
  · intro hs
    obtain ⟨word, rfl⟩ := ((product left right hl hr).mem_reachable _).mp hs
    clear hs
    induction word using List.reverseRecOn with
    | nil => exact ⟨seed left right, h.seeded, ⟨hl.1, hr.1⟩, rfl⟩
    | append_singleton rest bit ih =>
      obtain ⟨p, hp, hb, hs⟩ := ih
      have hmem : p ∈ queue.val.take cursor.val := by simpa only [hdone, List.take_length] using hp
      obtain ⟨q, hq, _, hqb, heq⟩ := h.processed p hmem bit
      refine ⟨q, hq, hqb, ?_⟩
      rw [DFA.runFrom_append, ← hs]
      exact heq
  · rintro ⟨p, hp, _, rfl⟩
    exact (h.sound p hp).choose_spec

private theorem saturate_loop_spec (budget : Usize) (index : Index) (queue : Vec Pair)
    (cursor : Usize) (h : Saturating left right hl hr budget (index, queue, cursor)) :
    word_automata.intersection_reachable_loop left.rows left.start right.rows right.start
      budget index queue cursor ⦃ out failure =>
      match failure with
      | none => Complete left right hl hr out ∧ out.val.length ≤ budget.val
      | some _ => True ⦄ := by
  unfold word_automata.intersection_reachable_loop
  apply loop.spec_decr_nat (fun state : Cursor => budget.val - state.2.2.val)
    (Saturating left right hl hr budget)
  · rintro ⟨index, queue, cursor⟩ current
    unfold word_automata.intersection_reachable_loop.body
    dsimp only
    split
    · rename_i hlt
      have hi : cursor.val < queue.val.length := by scalar_tac
      step with Vec.index_usize_spec queue cursor hi as ⟨pair, hpair⟩
      have hm : pair ∈ queue.val := hpair ▸ List.getElem_mem hi
      have hb := current.work.bounded pair hm
      step with expand_spec left right hl hr budget index queue pair current.work hb
        as ⟨res, moreIndex, moreQueue, hmore⟩
      cases res with
      | Err error => simp
      | Ok success =>
        cases success
        obtain ⟨hwork, zero, one, hzero, hone, hadded⟩ := hmore
        step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac)
          as ⟨next, hnext⟩
        have hn : next.val = cursor.val + 1 := by scalar_tac
        have hsize : queue.val.length ≤ budget.val := current.work.pair_limit
        have hlen := hadded.order.length_le
        refine ⟨⟨hwork, ?_, ?_, ?_, ?_⟩, by omega⟩
        · change next.val ≤ moreQueue.val.length
          omega
        · intro p hp
          rcases (hadded.facts p).mp hp with hp | rfl | rfl
          · exact current.sound p hp
          · exact reaches_step left right hl hr (current.sound _ hm) hzero
          · exact reaches_step left right hl hr (current.sound _ hm) hone
        · exact (hadded.facts _).mpr (Or.inl current.seeded)
        · intro p hp bit
          have hfront : moreQueue.val.take next.val = queue.val.take next.val := by
            obtain ⟨suffix, heq⟩ := hadded.order
            rw [← heq, List.take_append_of_le_length (by omega)]
          change p ∈ moreQueue.val.take next.val at hp
          rw [hfront, hn, List.take_succ_eq_append_getElem hi, ← hpair,
            List.mem_append, List.mem_singleton] at hp
          rcases hp with hp | rfl
          · obtain ⟨successor, hmem, hstep⟩ := current.processed p hp bit
            exact ⟨successor, (hadded.facts _).mpr (Or.inl hmem), hstep⟩
          · cases bit
            · exact ⟨zero, (hadded.facts _).mpr (Or.inr (Or.inl rfl)), hzero⟩
            · exact ⟨one, (hadded.facts _).mpr (Or.inr (Or.inr rfl)), hone⟩
    · rename_i hge
      have hbound := current.cursor_bound
      have hdone : cursor.val = queue.val.length := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨completed left right hl hr budget index queue cursor current hdone, current.work.pair_limit⟩
  · exact h

/-- Reachability completes with the exact finite carrier or a resource
error. Both outcomes terminate for a validated transition table. -/
theorem intersection_reachable_bounded_spec (budget : Usize) :
    word_automata.intersection_reachable left right budget ⦃ res =>
      match res with
      | .Ok queue => Complete left right hl hr queue ∧ queue.val.length ≤ budget.val
      | .Err _ => True ⦄ := by
  unfold word_automata.intersection_reachable
  have hleft := hl.1
  have hright := hr.1
  step with Usize.sub_spec (x := left.rows.len) (y := 1#usize) (by scalar_tac)
    as ⟨leftMax, hLeftMax⟩
  step with WordAutomataIndex.bit_width_spec leftMax as ⟨wl, hwl⟩
  step with Usize.sub_spec (x := right.rows.len) (y := 1#usize) (by scalar_tac)
    as ⟨rightMax, hRightMax⟩
  step with WordAutomataIndex.bit_width_spec rightMax as ⟨wr, hwr⟩
  step with WordAutomataIndex.new_node_spec as ⟨root, hroot⟩
  have hroom : 0 < Usize.max := WordAutomataIndex.maxIndex_pos.trans WordAutomataIndex.maxIndex_lt
  step with Vec.push_spec (Vec.new word_automata.VisitNode) root (by simpa using hroom)
    as ⟨nodes, hnodes⟩
  let index : Index := ⟨nodes, wl, wr⟩
  have hinitial : Work left right budget index (Vec.new Pair) := by
    apply WordAutomataIndex.init_worklist
    · change left.rows.val.length ≤ 2 ^ wl.val ∧ right.rows.val.length ≤ 2 ^ wr.val
      scalar_tac
    · simpa [index, hroot] using hnodes
  step with WordAutomataIndex.enqueue_spec _ _ index (Vec.new Pair) (seed left right) budget
    hinitial ⟨hleft, hright⟩ as ⟨res, visited, queue, hseed⟩
  cases res with
  | Err error => simp [core.result.Result.Insts.CoreOpsTry.branch, WordAutomataIndex.residual_same]
  | Ok success =>
    cases success
    obtain ⟨hwork, hadded⟩ := hseed
    simp only [core.result.Result.Insts.CoreOpsTry.branch]
    have hs : Saturating left right hl hr budget (visited, queue, 0#usize) := by
      refine ⟨hwork, by simp, ?_, ?_, by simp⟩
      · intro p hp
        have heq : p = seed left right := by simpa using (hadded.facts p).mp hp
        subst p
        exact reaches_seed left right hl hr
      · exact (hadded.facts _).mpr (Or.inr rfl)
    step with saturate_loop_spec left right hl hr budget visited queue 0#usize hs
      as ⟨out, failure, hpost⟩
    cases failure <;> exact (WP.spec_ok _).mpr hpost

/-- The reachability certificate without its numerical capacity projection. -/
theorem intersection_reachable_spec (budget : Usize) :
    word_automata.intersection_reachable left right budget ⦃ res =>
      match res with
      | .Ok queue => Complete left right hl hr queue
      | .Err _ => True ⦄ := by
  refine WP.spec_mono (intersection_reachable_bounded_spec left right hl hr budget) ?_
  intro output h
  cases output with
  | Ok queue => exact h.1
  | Err error => exact h

theorem complete_rejected_iff (queue : Vec Pair) (h : Complete left right hl hr queue) :
    (∀ pair ∈ queue.val, ¬JointlyAccepting left right pair) ↔
      ∀ word, (product left right hl hr).accepts word = false := by
  let a := product left right hl hr
  constructor
  · intro hnone word
    let state := a.runFrom a.start word
    have hs : state ∈ a.reachable := (a.mem_reachable state).mpr ⟨word, rfl⟩
    obtain ⟨pair, hp, hb, he⟩ := (h.2.2 state).mp hs
    change a.accepting state = false
    rw [← he]
    change ((rowAt left (pairState left right pair hb).1).accepting &&
      (rowAt right (pairState left right pair hb).2).accepting) = false
    cases hL : (rowAt left (pairState left right pair hb).1).accepting
    · rfl
    · cases hR : (rowAt right (pairState left right pair hb).2).accepting
      · rfl
      · exact (hnone pair hp ⟨hb, hL, hR⟩).elim
  · intro hall pair hp haccept
    obtain ⟨hb, hL, hR⟩ := haccept
    have hs : pairState left right pair hb ∈ a.reachable := (h.2.2 _).mpr ⟨pair, hp, hb, rfl⟩
    obtain ⟨word, he⟩ := (a.mem_reachable _).mp hs
    have hfalse := hall word
    change a.accepting (a.runFrom a.start word) = false at hfalse
    rw [he] at hfalse
    have htrue : a.accepting (pairState left right pair hb) = true := by
      exact Bool.and_eq_true_iff.mpr ⟨hL, hR⟩
    rw [htrue] at hfalse
    contradiction

/-- A decided native result equals the Lean product's emptiness decision.
Capacity failures are separate outcomes with no Boolean claim about the language. -/
theorem intersection_is_empty_spec (budget : Usize) :
    word_automata.intersection_is_empty left right budget ⦃ res =>
      match res with
      | .Ok empty => empty = (product left right hl hr).isEmpty
      | .Err _ => True ⦄ := by
  unfold word_automata.intersection_is_empty
  step with intersection_reachable_spec left right hl hr budget as ⟨res, hreach⟩
  cases res with
  | Err error => simp [core.result.Result.Insts.CoreOpsTry.branch, WordAutomataIndex.residual_same]
  | Ok queue =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch]
    step with scan_spec left right queue hreach.2.1 as ⟨empty, hscan⟩
    apply Bool.eq_iff_iff.mpr
    rw [DFA.isEmpty_iff]
    exact hscan.trans (complete_rejected_iff left right hl hr queue hreach)

/-- A successful result decides whether there is a common accepted word of
any finite length. -/
theorem intersection_is_empty_language_spec (budget : Usize) :
    word_automata.intersection_is_empty left right budget ⦃ res =>
      match res with
      | .Ok empty => empty = true ↔
        ∀ word, ((model left hl).accepts word && (model right hr).accepts word) = false
      | .Err _ => True ⦄ := by
  refine WP.spec_mono (intersection_is_empty_spec left right hl hr budget) ?_
  intro out h
  cases out with
  | Err _ => trivial
  | Ok empty =>
    change empty = (product left right hl hr).isEmpty at h
    subst empty
    simpa only [DFA.intersection_accepts] using (product left right hl hr).isEmpty_iff

end Product

end RwLogVerified.WordAutomataProduct
