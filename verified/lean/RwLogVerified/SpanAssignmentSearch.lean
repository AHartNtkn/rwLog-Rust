import RwLogVerified.SpanAssignmentReads
import RwLogVerified.SpanGuardDomains

/-! Fuel bounds for the native hidden-variable assignment search. -/
namespace RwLogVerified.SpanAssignmentSearch

open Aeneas Aeneas.Std Result ControlFlow rwlog_certificate
open SourceCertificate (returnedBind)
open SpanGuards (spend_exact)
open alloc.vec (Vec)
open family_membership (Port)
open span_match (Binding PatternArena)

private def StepBudget {Cursor Output : Type} (budget : Cursor → Usize) (balance : Output → Usize)
    (valid : Cursor → Prop) (before : Cursor) : ControlFlow Cursor Output → Prop
  | .cont after => valid after ∧ (budget after).val < (budget before).val
  | .done result => (balance result).val ≤ (budget before).val

private theorem bounded_loop {Cursor Output : Type} {budget : Cursor → Usize} {balance : Output → Usize}
    {valid : Cursor → Prop} {body : Cursor → Result (ControlFlow Cursor Output)} {cursor : Cursor}
    {result : Output} (tick : ∀ {before step}, valid before → body before = .ok step →
      StepBudget budget balance valid before step) (initial : valid cursor)
    (ran : loop body cursor = .ok result) : (balance result).val ≤ (budget cursor).val := by
  refine SpanGuards.metered_loop (fuel := fun current => (budget current).val)
    (meaning := fun current answer => (balance answer).val ≤ (budget current).val) ?_ initial ran
  intro before ready step stepped
  have accounted := tick ready stepped
  cases step with
  | cont after => exact ⟨accounted.2, accounted.1, fun _ left => left.trans accounted.2.le⟩
  | done output => exact accounted

private theorem stopped {Cursor Output : Type} {budget : Cursor → Usize} {balance : Output → Usize}
    {valid : Cursor → Prop} {before : Cursor} {output : Output} {step : ControlFlow Cursor Output}
    (spent : (balance output).val ≤ (budget before).val) (ran : ok (.done output) = .ok step) :
    StepBudget budget balance valid before step := by
  obtain rfl := (Result.ok_injective ran).symm
  exact spent

private theorem continued {Cursor Output : Type} {budget : Cursor → Usize} {balance : Output → Usize}
    {valid : Cursor → Prop} {before after : Cursor} {step : ControlFlow Cursor Output}
    (ran : ok (.cont after) = .ok step) (known : valid after)
    (spent : (budget after).val < (budget before).val) : StepBudget budget balance valid before step := by
  obtain rfl := (Result.ok_injective ran).symm
  exact ⟨known, spent⟩

private def Trie (bindings : alloc.vec.Vec Binding) : Prop :=
  ∃ env, SpanBindings.At bindings env

private theorem writes_checked {before after : alloc.vec.Vec Binding} {slot fuel left : Usize}
    {value : Option Port} {out : Option (Option Port)} (known : Trie before)
    (ran : span_match.lookup_binding before slot value fuel = .ok (out, after, left)) :
    left.val ≤ fuel.val ∧ Trie after := by
  obtain ⟨env, typed⟩ := known
  obtain ⟨used, recorded⟩ := SpanBindings.lookup_exact typed ran
  cases out with
  | none => exact ⟨used, env, recorded⟩
  | some prior => exact ⟨used, _, recorded.2⟩

theorem collect_hidden_slots_budget {pattern : PatternArena} {guards : Slice Usize}
    {window : source.Window} {bindings : Slice Binding} {fuel left : Usize}
    {out : Option (Vec Binding × Vec Usize)}
    (ran : span_match.collect_hidden_slots pattern guards window bindings fuel = .ok (out, left)) :
    left.val ≤ fuel.val := by
  unfold span_match.collect_hidden_slots at ran
  split at ran
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective ran)
    exact le_rfl
  · dsimp only at ran
    split at ran
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective ran)
      exact le_rfl
    · obtain ⟨memo, created, scanning⟩ := returnedBind ran
      obtain ⟨⟨remaining, found, slots, complete⟩, scanned, returned⟩ := returnedBind scanning
      have initial : Trie memo := ⟨_, SpanBindings.memo_initial created⟩
      have used : remaining.val ≤ fuel.val := by
        unfold span_match.collect_hidden_slots_loop at scanned
        refine bounded_loop (budget := Prod.fst) (balance := Prod.fst)
          (valid := fun cursor => Trie cursor.2.1 ∧ Trie cursor.2.2.1) ?_ ⟨initial, initial⟩ scanned
        rintro ⟨start, indices, seen, slots, stack, guard⟩ event ⟨indexed, visited⟩ stepped
        simp only [span_match.collect_hidden_slots_loop.body] at stepped
        obtain ⟨⟨paid, available⟩, charged, work⟩ := returnedBind stepped
        have spent := spend_exact charged
        cases paid with
        | false => exact stopped spent.1 work
        | true =>
          obtain ⟨⟨handle, popped⟩, _, work⟩ := returnedBind work
          cases handle with
          | none =>
            split at work
            · exact stopped spent.1 work
            · obtain ⟨_, _, pushed⟩ := returnedBind work
              obtain ⟨_, _, moved⟩ := returnedBind pushed
              obtain ⟨_, _, again⟩ := returnedBind moved
              exact continued again ⟨indexed, visited⟩ (spent.2 rfl)
          | some handle =>
            obtain ⟨⟨previous, visitedAfter, remaining⟩, probe, work⟩ := returnedBind work
            obtain ⟨probeCost, visitedAfter⟩ := writes_checked visited probe
            have paidProbe := probeCost.trans_lt (spent.2 rfl)
            cases previous with
            | none => exact stopped paidProbe.le work
            | some previous =>
              cases previous with
              | some marker => exact continued work ⟨indexed, visitedAfter⟩ paidProbe
              | none =>
                obtain ⟨node, _, work⟩ := returnedBind work
                cases node with
                | none => exact stopped paidProbe.le work
                | some node =>
                  cases node with
                  | Sym code => exact continued work ⟨indexed, visitedAfter⟩ paidProbe
                  | App function argument =>
                    obtain ⟨_, _, pushed⟩ := returnedBind work
                    obtain ⟨_, _, again⟩ := returnedBind pushed
                    exact continued again ⟨indexed, visitedAfter⟩ paidProbe
                  | Var slot =>
                    obtain ⟨⟨bound, left⟩, read, work⟩ := returnedBind work
                    have paidRead := (SpanAssignmentReads.read_binding_fuel read).trans_lt paidProbe
                    cases bound with
                    | none => exact stopped paidRead.le work
                    | some bound =>
                      cases bound with
                      | some port => exact continued work ⟨indexed, visitedAfter⟩ paidRead
                      | none =>
                        obtain ⟨⟨previous, indicesAfter, balance⟩, insert, work⟩ := returnedBind work
                        obtain ⟨writeCost, indicesAfter⟩ := writes_checked indexed insert
                        have paidWrite := writeCost.trans_lt paidRead
                        cases previous with
                        | none => exact stopped paidWrite.le work
                        | some previous =>
                          cases previous with
                          | some port => exact continued work ⟨indicesAfter, visitedAfter⟩ paidWrite
                          | none =>
                            obtain ⟨_, _, again⟩ := returnedBind work
                            exact continued again ⟨indicesAfter, visitedAfter⟩ paidWrite
      cases complete <;> obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective returned) <;> exact used

theorem initial_states_budget {automaton : ground.Automaton} {pattern : PatternArena}
    {guards slots : Slice Usize} {window : source.Window} {fuel left : Usize} {out : Option (Vec Usize)}
    (ran : span_match.initial_states automaton pattern guards window slots fuel = .ok (out, left)) :
    left.val ≤ fuel.val := by
  unfold span_match.initial_states at ran
  obtain ⟨⟨remaining, states, completed⟩, scanned, returned⟩ := returnedBind ran
  unfold span_match.initial_states_loop at scanned
  have used : remaining.val ≤ fuel.val := by
    refine bounded_loop (budget := Prod.fst) (balance := Prod.fst)
      (valid := fun _ => True) ?_ trivial scanned
    rintro ⟨start, current⟩ event _ executed
    simp only [span_match.initial_states_loop.body] at executed
    split at executed
    · exact stopped le_rfl executed
    · obtain ⟨⟨paid, available⟩, charged, onward⟩ := returnedBind executed
      have spent := spend_exact charged
      cases paid with
      | false => exact stopped spent.1 onward
      | true =>
        obtain ⟨slot, _, lookup⟩ := returnedBind onward
        obtain ⟨⟨candidate, balance⟩, chosen, advancing⟩ := returnedBind lookup
        have bounded := (SpanGuardDomains.hidden_state_checked chosen).1
        cases candidate with
        | none => exact stopped (bounded.trans spent.1) advancing
        | some state =>
          obtain ⟨_, _, next⟩ := returnedBind advancing
          exact continued next trivial (bounded.trans_lt (spent.2 rfl))
  cases completed <;> obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective returned) <;> exact used

theorem advance_states_budget {automaton : ground.Automaton} {pattern : PatternArena}
    {guards slots : Slice Usize} {window : source.Window} {fuel left : Usize}
    {states after : Vec Usize} {advanced : Bool}
    (ran : span_match.advance_states automaton pattern guards window slots states fuel =
      .ok (advanced, after, left)) : left.val ≤ fuel.val := by
  unfold span_match.advance_states span_match.advance_states_loop at ran
  refine bounded_loop (budget := fun cursor => cursor.2.1) (balance := fun out => out.2.2)
    (valid := fun _ => True) ?_ trivial ran
  rintro ⟨current, start, index⟩ event _ executed
  simp only [span_match.advance_states_loop.body] at executed
  split at executed
  · exact stopped le_rfl executed
  · obtain ⟨⟨paid, available⟩, charged, onward⟩ := returnedBind executed
    have spent := spend_exact charged
    cases paid with
    | false => exact stopped spent.1 onward
    | true =>
      obtain ⟨selected, _, indexed⟩ := returnedBind onward
      obtain ⟨slot, _, read⟩ := returnedBind indexed
      cases slot with
      | none => exact stopped spent.1 read
      | some slot =>
        obtain ⟨previous, _, increment⟩ := returnedBind read
        obtain ⟨next, _, lookup⟩ := returnedBind increment
        cases next with
        | none => exact stopped spent.1 lookup
        | some next =>
          obtain ⟨⟨candidate, balance⟩, tried, decision⟩ := returnedBind lookup
          have searched := (SpanGuardDomains.hidden_state_from_checked tried).1
          cases candidate with
          | some state =>
            obtain ⟨⟨_, _⟩, _, finished⟩ := returnedBind decision
            exact stopped (searched.trans spent.1) finished
          | none =>
            obtain ⟨⟨candidate, rest⟩, reset, decision⟩ := returnedBind decision
            have recovered := (SpanGuardDomains.hidden_state_checked reset).1
            cases candidate with
            | none => exact stopped (recovered.trans (searched.trans spent.1)) decision
            | some state =>
              obtain ⟨⟨_, _⟩, _, again⟩ := returnedBind decision
              exact continued again trivial (recovered.trans_lt (searched.trans_lt (spent.2 rfl)))

end RwLogVerified.SpanAssignmentSearch
