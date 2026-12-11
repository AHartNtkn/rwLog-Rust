import RwLogVerified.SourceFailures

/-!
# Semantics of a finite labeled conflict trail

A replayed coordinate is bound exactly when its last touch is a pin. The
retained support names that pin's actual 1-based position, atom, and
label. Positions below the support play no role in that retained binding.
-/

open Aeneas Aeneas.Std Result ControlFlow rwlog_core

set_option maxRecDepth 2048

namespace RwLogVerified.ConflictTrail

abbrev Coordinate := failure_conflict.Coordinate
abbrev Event := failure_conflict.Event
abbrev Action := failure_conflict.Action
abbrev Support := failure_conflict.Support
abbrev Active := failure_conflict.Active

def activeAt (state : Active) : Coordinate → Option Support
  | .Input => state.input
  | .Output => state.output

def pinAtom : Coordinate → Action → Option U32
  | .Input, .PinInput atom | .Output, .PinOutput atom => some atom
  | _, _ => none

def touches : Coordinate → Action → Bool
  | .Input, .PinInput _ | .Input, .ReleaseInput
  | .Output, .PinOutput _ | .Output, .ReleaseOutput => true
  | _, _ => false

/-- The named event pins this exact atom and every later event in the
selected prefix leaves that coordinate alone. -/
structure LastActive (trail : List Event) (count : Nat) (side : Coordinate) (support : Support) : Prop where
  positive : 0 < support.level.val
  within : support.level.val ≤ count
  event : ∃ e, trail[support.level.val - 1]? = some e ∧
    e.label = support.label ∧ pinAtom side e.action = some support.atom
  stable : ∀ i e, support.level.val ≤ i → i < count → trail[i]? = some e → touches side e.action = false

theorem LastActive.trim {trail : List Event} {count next : Nat} {side : Coordinate} {support : Support}
    (h : LastActive trail count side support) (hle : support.level.val ≤ next) (hnext : next ≤ count) :
    LastActive trail next side support :=
  ⟨h.positive, hle, h.event, fun i e hi hlt eAt => h.stable i e hi (hlt.trans_le hnext) eAt⟩

def StateAt (trail : List Event) (count : Nat) (state : Active) : Prop :=
  ∀ side support, activeAt state side = some support ↔ LastActive trail count side support

def picked (e : Event) (atom : U32) (level : Usize) : Support :=
  ⟨level, e.label, atom⟩

private def visitModel (state : Active) (e : Event) (level : Usize) : Option Active :=
  match e.action with
  | .PinInput atom => if state.input.isSome then none else some { state with input := some (picked e atom level) }
  | .PinOutput atom => if state.output.isSome then none else some { state with output := some (picked e atom level) }
  | .ReleaseInput => if state.input.isNone then none else some { state with input := none }
  | .ReleaseOutput => if state.output.isNone then none else some { state with output := none }
  | .Other => some state

private theorem visit_spec (state : Active) (e : Event) (level : Usize) :
    failure_conflict.visit state e level ⦃ next => next = visitModel state e level ⦄ := by
  cases hi : state.input <;> cases ho : state.output <;> cases he : e.action <;>
    simp [failure_conflict.visit, visitModel, failure_conflict.support, picked, he, hi, ho,
      core.option.Option.is_some, core.option.Option.is_none]

private theorem visit_effect {state next : Active} {event : Event} {level : Usize}
    (h : visitModel state event level = some next) (side : Coordinate) :
    activeAt next side =
      if touches side event.action then (pinAtom side event.action).map (fun atom => picked event atom level)
      else activeAt state side := by
  cases hi : state.input <;> cases ho : state.output <;> cases he : event.action <;> cases side <;>
    simp [visitModel, he, hi, ho] at h
  all_goals subst next; simp [activeAt, pinAtom, touches, hi, ho]

private theorem pin_touches {side : Coordinate} {action : Action} {atom : U32}
    (h : pinAtom side action = some atom) : touches side action = true := by
  cases side <;> cases action <;> simp_all [pinAtom, touches]

private theorem support_at_latest {trail : List Event} {count : Nat} {side : Coordinate}
    {support : Support} {e : Event} (h : LastActive trail (count + 1) side support)
    (hpos : trail[count]? = some e) (ht : touches side e.action = true) :
    support.level.val = count + 1 := by
  by_contra hn
  have hl : support.level.val ≤ count := by have := h.within; omega
  rw [h.stable count e hl (by omega) hpos] at ht
  contradiction

private theorem last_keep {trail : List Event} {count : Nat} {side : Coordinate} {support : Support}
    {e : Event} (hpos : trail[count]? = some e) (ht : touches side e.action = false) :
    LastActive trail count side support ↔ LastActive trail (count + 1) side support := by
  constructor
  · intro h
    refine ⟨h.positive, Nat.le_succ_of_le h.within, h.event, ?_⟩
    intro i later hi hlt hlater
    by_cases hn : i < count
    · exact h.stable i later hi hn hlater
    · obtain rfl : i = count := by omega
      cases Option.some.inj (hlater.symm.trans hpos)
      exact ht
  · intro h
    have hl : support.level.val ≤ count := by
      by_contra hn
      have hm : support.level.val - 1 = count := by have := h.within; omega
      obtain ⟨actual, he, _, hp⟩ := h.event
      rw [hm, hpos] at he
      cases Option.some.inj he
      have htouch := pin_touches hp
      rw [ht] at htouch
      contradiction
    exact h.trim hl (Nat.le_succ _)

private theorem last_replace {trail : List Event} {count : Nat} {side : Coordinate}
    {support : Support} {e : Event} {level : Usize} (hpos : trail[count]? = some e)
    (hlevel : level.val = count + 1) (ht : touches side e.action = true) :
    (pinAtom side e.action).map (fun atom => picked e atom level) = some support ↔
      LastActive trail (count + 1) side support := by
  constructor
  · intro hs
    cases ha : pinAtom side e.action with
    | none => simp [ha] at hs
    | some atom =>
      simp only [ha, Option.map_some, Option.some.injEq] at hs
      subst support
      refine ⟨by simp [picked, hlevel], by simp [picked, hlevel], ?_, ?_⟩
      · exact ⟨e, by simpa [picked, hlevel] using hpos, rfl, ha⟩
      · intro j later hle hj _
        simp only [picked, hlevel] at hle
        omega
  · intro h
    have hl := support_at_latest h hpos ht
    have heq : support.level = level := by scalar_tac
    have hj : support.level.val - 1 = count := by omega
    obtain ⟨actual, he, hlabel, hp⟩ := h.event
    rw [hj, hpos] at he
    cases Option.some.inj he
    rw [hp, Option.map_some]
    congr 1
    cases support
    simp_all [picked]

private theorem state_next {trail : List Event} {count : Nat} {state next : Active} {e : Event}
    {level : Usize} (hs : StateAt trail count state) (hpos : trail[count]? = some e)
    (hlevel : level.val = count + 1) (hv : visitModel state e level = some next) :
    StateAt trail (count + 1) next := by
  intro side support
  rw [visit_effect hv]
  cases ht : touches side e.action
  · simp only [Bool.false_eq_true, ite_false]
    exact (hs side support).trans (last_keep hpos ht)
  · simp only [ite_true]
    exact last_replace hpos hlevel ht

structure TraversalAt (trail : Slice Event) (fuel : Usize) (result : failure_conflict.Traversal) : Prop where
  paid : result.examined.val ≤ fuel.val
  within : result.examined.val ≤ trail.val.length
  route : match result.replay with
    | .Complete active =>
      result.examined.val = trail.val.length ∧ StateAt trail.val result.examined.val active
    | .WorkLimit => result.examined = fuel ∧ result.examined.val < trail.val.length
    | .Invalid label =>
      ∃ event state, 0 < result.examined.val ∧ trail.val[result.examined.val - 1]? = some event ∧
        event.label = label ∧ StateAt trail.val (result.examined.val - 1) state ∧
        visitModel state event result.examined = none

private theorem replay_loop_spec (trail : Slice Event) (fuel : Usize) :
    failure_conflict.replay_loop trail fuel ⟨none, none⟩ 0#usize ⦃ out examined =>
      TraversalAt trail fuel ⟨out, examined⟩ ⦄ := by
  unfold failure_conflict.replay_loop
  apply loop.spec_decr_nat (fun st : Active × Usize => trail.val.length - st.2.val)
    (fun st => st.2.val ≤ trail.val.length ∧ st.2.val ≤ fuel.val ∧ StateAt trail.val st.2.val st.1)
  · rintro ⟨state, offset⟩ ⟨hbound, hpaid, hs⟩
    unfold failure_conflict.replay_loop.body
    dsimp only at hbound hpaid hs ⊢
    split
    · rename_i hmore
      have hi : offset.val < trail.val.length := by scalar_tac
      split
      · rename_i hlimit
        exact (WP.spec_ok _).mpr ⟨hpaid, hbound, hlimit, hi⟩
      · rename_i hcredit
        step with Slice.index_usize_spec trail offset hi as ⟨event, he⟩
        have hpos : trail.val[offset.val]? = some event := by rw [he, List.getElem?_eq_getElem hi]
        step with Usize.add_spec (x := offset) (y := 1#usize) (by scalar_tac) as ⟨nextLevel, hl⟩
        have hn : nextLevel.val = offset.val + 1 := by scalar_tac
        have hp : nextLevel.val ≤ fuel.val := by scalar_tac
        have hb : nextLevel.val ≤ trail.val.length := by omega
        step with visit_spec state event nextLevel as ⟨out, ho⟩
        cases out with
        | none =>
          have hpositive : 0 < nextLevel.val := by omega
          refine (WP.spec_ok _).mpr ⟨hp, hb, event, state, hpositive, ?_, rfl, ?_, ho.symm⟩
          · simpa only [hn, Nat.add_sub_cancel] using hpos
          · simpa only [hn, Nat.add_sub_cancel] using hs
        | some next =>
          refine (WP.spec_ok _).mpr ⟨hb, hp, ?_, ?_⟩
          · exact hn.symm ▸ state_next hs hpos hn ho.symm
          · change trail.val.length - nextLevel.val < trail.val.length - offset.val
            omega
    · rename_i hdone
      exact (WP.spec_ok _).mpr ⟨hpaid, hbound, by scalar_tac, hs⟩
  · refine ⟨Nat.zero_le _, Nat.zero_le _, ?_⟩
    change StateAt trail.val 0 _
    intro side support
    constructor
    · cases side <;> simp [activeAt]
    · intro h
      have := h.positive
      have := h.within
      omega

/-- Every completed native replay returns exactly the active labeled
bindings of the captured prefix. A cap or invalid event produces no state. -/
theorem replay_spec (trail : Slice Event) (fuel : Usize) :
    failure_conflict.replay trail fuel ⦃ TraversalAt trail fuel ⦄ := by
  unfold failure_conflict.replay
  step with replay_loop_spec trail fuel as ⟨out, n, h⟩
  exact h

end RwLogVerified.ConflictTrail
