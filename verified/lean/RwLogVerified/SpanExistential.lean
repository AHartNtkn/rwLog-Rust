import RwLogVerified.SpanGuardDomains
import RwLogVerified.SpanWitnessGuard

/-! Witnesses for guards over hidden row variables. -/
namespace RwLogVerified.SpanExistential

open Aeneas Aeneas.Std Result ControlFlow RwLog rwlog_certificate
open SourceCertificate (returnedBind)
open span_match (Binding PatternArena)
open family_membership (Port)
open alloc.vec (Vec)
open SpanEndpoints (PatternAt)
open SpanGuards (Realizes WindowAt)
open SpanGuardDomains (Chosen)

private def ChosenValue (automaton : ground.Automaton) (pattern : PatternArena)
    (handles : Slice Usize) (window : source.Window) (stateAt : Usize → GTerm → Prop)
    (slot : Nat) (value : GTerm) : Prop :=
  ∃ (native state : Usize), native.val = slot ∧ stateAt state value ∧
    Chosen automaton pattern handles window native state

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

/-- The least supporting state keeps every read of a hidden slot consistent. -/
private theorem fill_state {tape automaton spell S stateAt pattern handles window}
    {env : Nat → Option Port} {seed : Nat → GTerm}
    {slot state : Usize} (model : GroundAutomaton.ModelAt tape automaton spell S stateAt)
    (unbound : env slot.val = none) (chosen : Chosen automaton pattern handles window slot state) :
    stateAt state (fill (ChosenValue automaton pattern handles window stateAt) env seed slot.val) := by
  obtain ⟨value, actual⟩ := model.inhabited chosen.1
  have available : ∃ value, ChosenValue automaton pattern handles window stateAt slot.val value :=
    ⟨value, slot, state, rfl, actual, chosen⟩
  obtain ⟨native, selected, same, realized, checked⟩ := fill_supported (seed := seed) unbound available
  obtain rfl : native = slot := UScalar.eq_of_val_eq same
  rw [Chosen.unique chosen checked]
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

private theorem scan_exact {pattern tape scope nodes spell key S seed env stateAt handles}
    {bindings after : Vec Binding} {fuel remaining index : Usize} {out : Option Unit}
    {guards : List Pat} {window : source.Window}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (model : GroundAutomaton.ModelAt tape scope.automaton spell S stateAt)
    (typed : WindowAt pattern tape spell handles window guards)
    (bound : SpanBindings.At bindings env)
    (realizes : Realizes scope nodes spell key env seed)
    (lower : window.first.val ≤ index.val)
    (ran : span_match.existential_guards_loop scope.input scope.automaton nodes pattern handles
      window.first window.end bindings fuel index = .ok (out, after, remaining)) :
    remaining.val ≤ fuel.val ∧
      Suffix guards window.first.val window.end.val
        (fill (ChosenValue scope.automaton pattern handles window stateAt) env seed) S index out := by
  let valuation := fill (ChosenValue scope.automaton pattern handles window stateAt) env seed
  have witnesses : Realizes scope nodes spell key env valuation := fill_realizes realizes
  have hidden : SpanGuards.HiddenAt scope.automaton pattern (some { guards := handles, window }) env valuation stateAt := by
    intro slot fuel left result unbound selected
    obtain ⟨used, decided⟩ := SpanGuardDomains.hidden_state_checked selected
    exact ⟨used, fun state found => fill_state model unbound (decided state found)⟩
  let valid (current : Cursor) := SpanBindings.At current.1 env ∧ window.first.val ≤ current.2.2.val
  let meaning (current : Cursor) (answer : Answer) := answer.2.2.val ≤ current.2.1.val ∧
    Suffix guards window.first.val window.end.val valuation S current.2.2 answer.1
  unfold span_match.existential_guards_loop at ran
  suffices checked : meaning (bindings, fuel, index) (out, after, remaining) from checked
  refine SpanGuards.metered_loop (fuel := fun current : Cursor => current.2.1.val) (valid := valid)
    (meaning := meaning) ?_ ⟨bound, lower⟩ ran
  rintro ⟨buffer, budget, position⟩ ⟨atBuffer, fromStart⟩ event checked
  change window.first.val ≤ position.val at fromStart
  suffices progress : GuardStep valid meaning (buffer, budget, position) event by
    cases event <;> exact progress
  change span_match.existential_guards_loop.body scope.input scope.automaton nodes pattern handles
    window.first window.end buffer budget position = .ok event at checked
  have stop {retained : Vec Binding} {left : Usize} (used : left.val ≤ budget.val)
      (ended : Result.ok (done (none, retained, left)) = .ok event) :
      GuardStep valid meaning (buffer, budget, position) event := by
    obtain rfl := (Result.ok_injective ended).symm
    exact ⟨used, by simp [Suffix]⟩
  unfold span_match.existential_guards_loop.body at checked
  split at checked
  · rename_i beforeEnd
    have upper : position.val < window.end.val := beforeEnd
    obtain ⟨⟨paid, balance⟩, spent, checked⟩ := returnedBind checked
    have use := SpanGuards.spend_exact spent
    cases paid with
    | false => exact stop use.1 checked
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
        refine ⟨used, ⟨atNext, by change window.first.val ≤ next.val; omega⟩, ?_⟩
        rintro answer ⟨kept, later⟩
        refine ⟨kept.trans used.le, ?_⟩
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
        | false => exact stop strict.le checked
        | true => exact advance strict atMemo ((decided true rfl).mp rfl) checked
      | none =>
        obtain ⟨⟨retained, afterWitness, left⟩, witnessed, checked⟩ := returnedBind checked
        obtain ⟨metered, atWitness, sound⟩ := SpanWitnessGuard.checked known model shape witnesses atMemo hidden witnessed
        have during := metered.trans_lt strict
        cases retained with
        | none => exact stop during.le (by simpa [core.option.Option.is_none] using checked)
        | some witness =>
          cases witness
          simp [core.option.Option.is_none] at checked
          with_unfolding_all exact advance during atWitness (sound rfl) checked
  · rename_i exhausted
    obtain rfl := (Result.ok_injective checked).symm
    refine ⟨Nat.le_refl _, ?_⟩
    intro _ j after before
    change position.val ≤ j at after
    have notBefore : ¬ position.val < window.end.val := exhausted
    omega

/-- A successful existential guard check supplies one valuation extending the matched endpoints. -/
theorem existential_guards_sound {pattern tape scope nodes spell key S σ env handles}
    {bindings after : Vec Binding} {fuel remaining : Usize} {result : Option Unit}
    {guards : List Pat} {window : source.Window}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (automaton : GroundAutomaton.AutomatonAt tape scope.automaton spell S)
    (typed : WindowAt pattern tape spell handles window guards)
    (bound : SpanBindings.At bindings env)
    (realizes : Realizes scope nodes spell key env σ)
    (ran : span_match.existential_guards scope nodes pattern handles window bindings fuel =
      .ok (result, after, remaining)) :
    remaining.val ≤ fuel.val ∧
      (result = some () → ∃ valuation, Realizes scope nodes spell key env valuation ∧
        ∀ c ∈ guards, c.bind valuation ∈ S.interp) := by
  obtain ⟨stateAt, model⟩ := automaton
  have count := typed.count
  have ordered : window.first.val ≤ window.end.val := by omega
  unfold span_match.existential_guards at ran
  rw [ite_eq_right (show ¬ window.end < window.first from Nat.not_lt_of_ge ordered)] at ran
  rw [ite_eq_right (show ¬ handles.len < window.end from Nat.not_lt_of_ge typed.bound)] at ran
  obtain ⟨budget, guarded⟩ := scan_exact known model typed bound realizes (Nat.le_refl _) ran
  let valuation := fill (ChosenValue scope.automaton pattern handles window stateAt) env σ
  refine ⟨budget, fun accepted => ⟨valuation, fill_realizes realizes, ?_⟩⟩
  intro guard belongs
  obtain ⟨j, stored⟩ := List.mem_iff_getElem?.mp belongs
  have inside := (List.getElem?_eq_some_iff.mp stored).1
  exact guarded accepted (window.first.val + j) (by omega) (by omega) guard
    (by simpa only [Nat.add_sub_cancel_left] using stored)

end RwLogVerified.SpanExistential
