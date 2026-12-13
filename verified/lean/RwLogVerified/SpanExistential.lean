import RwLogVerified.SpanAssignmentReads
import RwLogVerified.SpanGuardDomains
import RwLogVerified.SpanWitnessGuard

/-! Witnesses for guards over hidden row variables. -/
namespace RwLogVerified.SpanExistential

open Aeneas Aeneas.Std Result ControlFlow RwLog rwlog_certificate
open SourceCertificate (returnedBind)
open span_match (Binding HiddenSorts PatternArena)
open family_membership (Port)
open alloc.vec (Vec)
open SpanEndpoints (PatternAt)
open SpanGuards (Realizes WindowAt)
open SpanGuardDomains (Chosen)

private structure Selected (automaton : ground.Automaton) (pattern : PatternArena)
    (hidden : HiddenSorts) (slot state : Usize) : Prop where
  within : state.val < automaton.width.val
  read : match hidden.assignment with
    | none => Chosen automaton pattern hidden.guards hidden.window slot state
    | some assignment => ∃ (index fuel left : Usize),
        span_match.read_binding assignment.slots.deref slot fuel = .ok (some (some (.Term index)), left) ∧
        assignment.states.val[index.val]? = some state

private theorem selected_agrees {automaton pattern hidden slot a b}
    (first : Selected automaton pattern hidden slot a) (second : Selected automaton pattern hidden slot b) : a = b := by
  cases mode : hidden.assignment with
  | none => exact Chosen.unique (by simpa only [mode] using first.read) (by simpa only [mode] using second.read)
  | some assignment =>
    have left := first.read
    have right := second.read
    simp only [mode] at left right
    obtain ⟨indexLeft, _, _, readLeft, storedLeft⟩ := left
    obtain ⟨indexRight, _, _, readRight, storedRight⟩ := right
    have address := SpanAssignmentReads.read_binding_agrees readLeft readRight
    obtain rfl : indexLeft = indexRight := Port.Term.inj (Option.some.inj address)
    exact Option.some.inj (storedLeft.symm.trans storedRight)

private theorem selected_state_checked {automaton : ground.Automaton} {pattern : PatternArena}
    {hidden : HiddenSorts} {slot fuel left : Usize} {result : Option Usize}
    (ran : span_match.selected_state automaton pattern hidden slot fuel = .ok (result, left)) :
    left.val ≤ fuel.val ∧ (∀ state, result = some state → Selected automaton pattern hidden slot state) := by
  have absent {balance : Usize} (budget : balance.val ≤ fuel.val)
      (returned : Result.ok (none, balance) = .ok (result, left)) :
      left.val ≤ fuel.val ∧ (∀ state, result = some state → Selected automaton pattern hidden slot state) := by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned).symm
    exact ⟨budget, by simp⟩
  unfold span_match.selected_state at ran
  cases mode : hidden.assignment with
  | none =>
    simp only [mode] at ran
    obtain ⟨budget, checked⟩ := SpanGuardDomains.hidden_state_checked ran
    refine ⟨budget, fun state returned => ?_⟩
    have chosen := checked state returned
    exact ⟨chosen.1, by rwa [mode]⟩
  | some assignment =>
    simp only [mode] at ran
    obtain ⟨⟨out, balance⟩, read, ran⟩ := returnedBind ran
    have budget := SpanAssignmentReads.read_binding_fuel read
    cases out with
    | none => exact absent budget ran
    | some out =>
      cases out with
      | none => exact absent budget ran
      | some port =>
        cases port with
        | Key _ => exact absent budget ran
        | Term index =>
          change (do
            let stored ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Usize) assignment.states.deref index
            match stored with
            | none => ok (none, balance)
            | some state => if state < automaton.width then ok (stored, balance) else ok (none, balance)) =
            .ok (result, left) at ran
          simp only [TableScan.read_vec, bind_tc_eq, bind_ok] at ran
          cases stored : assignment.states.val[index.val]? with
          | none => exact absent budget (by simpa only [stored] using ran)
          | some state =>
            simp only [stored] at ran
            split at ran
            · rename_i within
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ran).symm
              refine ⟨budget, fun actual exactState => ?_⟩
              obtain rfl := (Option.some.inj exactState).symm
              exact ⟨within, by rw [mode]; exact ⟨index, fuel, _, read, stored⟩⟩
            · exact absent budget ran

private def ChosenValue (automaton : ground.Automaton) (pattern : PatternArena)
    (hidden : HiddenSorts) (stateAt : Usize → GTerm → Prop)
    (slot : Nat) (value : GTerm) : Prop :=
  ∃ (native state fuel left : Usize), native.val = slot ∧ stateAt state value ∧
    span_match.selected_state automaton pattern hidden native fuel = .ok (some state, left)

private noncomputable def fill (supported : Nat → GTerm → Prop) (env : Nat → Option Port)
    (seed : Nat → GTerm) (slot : Nat) : GTerm := by
  classical
  exact if env slot = none then
    if available : ∃ value, supported slot value then Classical.choose available else seed slot
  else seed slot

private theorem fill_realizes {scope nodes spell key env seed supported}
    (realizes : Realizes scope nodes spell key env seed) :
    Realizes scope nodes spell key env (fill supported env seed) := by
  intro slot port bound
  simpa [fill, bound] using realizes slot port bound

private theorem fill_supported {supported : Nat → GTerm → Prop} {env : Nat → Option Port}
    {seed : Nat → GTerm} {slot : Nat}
    (unbound : env slot = none) (available : ∃ value, supported slot value) :
    supported slot (fill supported env seed slot) := by
  classical
  simpa [fill, unbound, available] using Classical.choose_spec available

/-- Every successful lookup for a hidden slot agrees with its fixed valuation. -/
private theorem fill_state {tape automaton spell S stateAt pattern hidden}
    {env : Nat → Option Port} {seed : Nat → GTerm}
    {slot state fuel left : Usize} (model : GroundAutomaton.ModelAt tape automaton spell S stateAt)
    (unbound : env slot.val = none)
    (ran : span_match.selected_state automaton pattern hidden slot fuel = .ok (some state, left)) :
    stateAt state (fill (ChosenValue automaton pattern hidden stateAt) env seed slot.val) := by
  have chosen := (selected_state_checked ran).2 state rfl
  obtain ⟨value, actual⟩ := model.inhabited chosen.within
  have available : ∃ value, ChosenValue automaton pattern hidden stateAt slot.val value :=
    ⟨value, slot, state, fuel, left, rfl, actual, ran⟩
  obtain ⟨native, selected, _, _, same, realized, checked⟩ := fill_supported (seed := seed) unbound available
  obtain rfl : native = slot := UScalar.eq_of_val_eq same
  rw [selected_agrees chosen ((selected_state_checked checked).2 selected rfl)]
  exact realized

private def Suffix (guards : List Pat) (first last : Nat) (valuation : Nat → GTerm)
    (S : Sorts) (index : Usize) (result : Option Unit) : Prop :=
  result = some () → ∀ j, index.val ≤ j → j < last → ∀ pat, guards[j - first]? = some pat → pat.bind valuation ∈ S.interp

private theorem selected_guard {pattern tape spell handles window guards} {index handle : Usize}
    (typed : WindowAt pattern tape spell handles window guards)
    (lower : window.first.val ≤ index.val) (upper : index.val < window.end.val)
    (stored : handles.val[index.val]? = some handle) :
    ∃ pat, guards[index.val - window.first.val]? = some pat ∧ PatternAt tape spell pattern handle pat := by
  let offset := index.val - window.first.val
  have address : window.first.val + offset = index.val := by omega
  have count := typed.count
  have inside : offset < guards.length := by omega
  have read : guards[offset]? = some guards[offset] := List.getElem?_eq_getElem inside
  obtain ⟨_, found, shape⟩ := typed.read offset _ read
  rw [address, stored] at found
  obtain rfl := Option.some.inj found
  exact ⟨_, read, shape⟩

private abbrev Cursor := Vec Binding × Usize × Usize
private abbrev Answer := Option Unit × Vec Binding × Usize

private def GuardStep (valid : Cursor → Prop) (meaning : Cursor → Answer → Prop)
    (current : Cursor) : ControlFlow Cursor Answer → Prop
  | .done answer => meaning current answer
  | .cont next => next.2.1.val < current.2.1.val ∧ valid next ∧ ∀ answer, meaning next answer → meaning current answer

private theorem scan_exact {pattern tape scope nodes spell key S seed env stateAt} {hidden : HiddenSorts}
    {bindings after : Vec Binding} {fuel remaining index : Usize} {out : Option Unit}
    {guards : List Pat}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (model : GroundAutomaton.ModelAt tape scope.automaton spell S stateAt)
    (typed : WindowAt pattern tape spell hidden.guards hidden.window guards)
    (bound : SpanBindings.At bindings env)
    (realizes : Realizes scope nodes spell key env seed)
    (lower : hidden.window.first.val ≤ index.val) (upper : index.val ≤ hidden.window.end.val)
    (ran : span_match.existential_guards_loop scope.input scope.automaton nodes pattern hidden.guards
      hidden.window.first hidden.window.end hidden.assignment bindings fuel index = .ok (out, after, remaining)) :
    remaining.val ≤ fuel.val ∧ SpanBindings.At after env ∧
      Suffix guards hidden.window.first.val hidden.window.end.val
        (fill (ChosenValue scope.automaton pattern hidden stateAt) env seed) S index out := by
  let valuation := fill (ChosenValue scope.automaton pattern hidden stateAt) env seed
  have witnesses : Realizes scope nodes spell key env valuation := fill_realizes realizes
  have hiddenAt : SpanGuards.HiddenAt scope.automaton pattern (some hidden) env valuation stateAt := by
    intro slot fuel left result unbound selected
    exact ⟨(selected_state_checked selected).1, fun state found => by
      cases found
      exact fill_state model unbound selected⟩
  let valid (current : Cursor) := SpanBindings.At current.1 env ∧
    hidden.window.first.val ≤ current.2.2.val ∧ current.2.2.val ≤ hidden.window.end.val
  let meaning (current : Cursor) (answer : Answer) := answer.2.2.val ≤ current.2.1.val ∧ SpanBindings.At answer.2.1 env ∧
    Suffix guards hidden.window.first.val hidden.window.end.val valuation S current.2.2 answer.1
  unfold span_match.existential_guards_loop at ran
  suffices checked : meaning (bindings, fuel, index) (out, after, remaining) from checked
  refine SpanGuards.metered_loop (fuel := fun current : Cursor => current.2.1.val) (valid := valid)
    (meaning := meaning) ?_ ⟨bound, lower, upper⟩ ran
  rintro ⟨buffer, budget, position⟩ ⟨atBuffer, fromStart, atMostEnd⟩ event checked
  change hidden.window.first.val ≤ position.val at fromStart
  change position.val ≤ hidden.window.end.val at atMostEnd
  suffices progress : GuardStep valid meaning (buffer, budget, position) event by
    cases event <;> exact progress
  change span_match.existential_guards_loop.body scope.input scope.automaton nodes pattern hidden.guards
    hidden.window.first hidden.window.end hidden.assignment buffer budget position = .ok event at checked
  have stop {retained : Vec Binding} {left : Usize} (used : left.val ≤ budget.val)
      (kept : SpanBindings.At retained env)
      (ended : Result.ok (done (none, retained, left)) = .ok event) :
      GuardStep valid meaning (buffer, budget, position) event := by
    obtain rfl := (Result.ok_injective ended).symm
    exact ⟨used, kept, by simp [Suffix]⟩
  unfold span_match.existential_guards_loop.body at checked
  split at checked
  · rename_i atEnd
    obtain rfl := (Result.ok_injective checked).symm
    refine ⟨Nat.le_refl _, atBuffer, ?_⟩
    intro _ j after before
    change position.val ≤ j at after
    have endAt : position.val = hidden.window.end.val := congrArg UScalar.val atEnd
    omega
  · rename_i notEnd
    have upper : position.val < hidden.window.end.val :=
      Nat.lt_of_le_of_ne atMostEnd (fun equal => notEnd (UScalar.eq_of_val_eq equal))
    obtain ⟨⟨paid, balance⟩, spent, checked⟩ := returnedBind checked
    have use := SpanGuards.spend_exact spent
    cases paid with
    | false => exact stop use.1 atBuffer checked
    | true =>
      obtain ⟨handle, indexed, checked⟩ := returnedBind checked
      have stored := TableScan.row_read indexed
      obtain ⟨pat, read, shape⟩ := selected_guard typed fromStart upper stored
      obtain ⟨⟨verdict, memo, balanceAfter⟩, admitted, checked⟩ := returnedBind checked
      obtain ⟨used, atMemo, decided⟩ := SpanGuards.guard_exact known model witnesses atBuffer shape admitted
      have strict := used.trans_lt (use.2 rfl)
      have advance {retained : Vec Binding} {left : Usize} (used : left.val < budget.val)
          (atNext : SpanBindings.At retained env) (verified : pat.bind valuation ∈ S.interp)
          (advanced : (do
            let next ← position + 1#usize
            ok (cont (retained, left, next))) = .ok event) :
          GuardStep valid meaning (buffer, budget, position) event := by
        obtain ⟨next, added, moved⟩ := returnedBind advanced
        obtain rfl := (Result.ok_injective moved).symm
        have successor := UScalar.add_equiv position 1#usize
        rw [added] at successor
        have offset : next.val = position.val + 1 := successor.2.1
        have nextBounds : hidden.window.first.val ≤ next.val ∧ next.val ≤ hidden.window.end.val := by omega
        refine ⟨used, ⟨atNext, nextBounds.1, nextBounds.2⟩, ?_⟩
        rintro answer ⟨kept, framed, later⟩
        refine ⟨kept.trans used.le, framed, ?_⟩
        intro accepted j lower upper guard storedGuard
        change position.val ≤ j at lower
        by_cases first : j = position.val
        · subst j
          obtain rfl := Option.some.inj (read.symm.trans storedGuard)
          exact verified
        · have nextLower : next.val ≤ j := by omega
          exact later accepted j nextLower upper guard storedGuard
      cases verdict with
      | some verdict =>
        cases verdict with
        | false => exact stop strict.le atMemo checked
        | true => exact advance strict atMemo ((decided true rfl).mp rfl) checked
      | none =>
        obtain ⟨⟨retained, afterWitness, left⟩, witnessed, checked⟩ := returnedBind checked
        obtain ⟨metered, atWitness, sound⟩ := SpanWitnessGuard.checked known model shape witnesses atMemo hiddenAt witnessed
        have during := metered.trans_lt strict
        cases retained with
        | none => exact stop during.le atWitness (by simpa [core.option.Option.is_none] using checked)
        | some witness =>
          cases witness
          simp [core.option.Option.is_none] at checked
          with_unfolding_all exact advance during atWitness (sound rfl) checked


/-- A successful existential guard check supplies one valuation extending the matched endpoints. -/
theorem existential_guards_sound {pattern tape scope nodes spell key S σ env handles window assignment}
    {bindings after : Vec Binding} {fuel remaining : Usize} {result : Option Unit}
    {guards : List Pat}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (automaton : GroundAutomaton.AutomatonAt tape scope.automaton spell S)
    (typed : WindowAt pattern tape spell handles window guards)
    (bound : SpanBindings.At bindings env)
    (realizes : Realizes scope nodes spell key env σ)
    (ran : span_match.existential_guards scope nodes pattern handles window assignment bindings fuel =
      .ok (result, after, remaining)) :
    remaining.val ≤ fuel.val ∧ SpanBindings.At after env ∧
      (result = some () → ∃ valuation, Realizes scope nodes spell key env valuation ∧
        ∀ c ∈ guards, c.bind valuation ∈ S.interp) := by
  obtain ⟨stateAt, model⟩ := automaton
  have count := typed.count
  have ordered : window.first.val ≤ window.end.val := by omega
  unfold span_match.existential_guards at ran
  rw [ite_eq_right (show ¬ window.end < window.first from Nat.not_lt_of_ge ordered)] at ran
  rw [ite_eq_right (show ¬ handles.len < window.end from Nat.not_lt_of_ge typed.bound)] at ran
  let hidden : HiddenSorts := ⟨handles, window, assignment⟩
  obtain ⟨budget, frame, guarded⟩ := scan_exact (hidden := hidden) known model typed bound realizes (Nat.le_refl _) ordered ran
  let valuation := fill (ChosenValue scope.automaton pattern hidden stateAt) env σ
  change Suffix guards window.first.val window.end.val valuation S window.first result at guarded
  refine ⟨budget, frame, fun accepted => ⟨valuation, fill_realizes realizes, ?_⟩⟩
  intro guard belongs
  obtain ⟨j, stored⟩ := List.mem_iff_getElem?.mp belongs
  have inside := (List.getElem?_eq_some_iff.mp stored).1
  exact guarded accepted (window.first.val + j) (by omega) (by omega) guard
    (by simpa only [Nat.add_sub_cancel_left] using stored)

end RwLogVerified.SpanExistential
