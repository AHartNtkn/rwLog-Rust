import RwLogVerified.FamilyGuards

/-! Retention of residual guards by the extracted scoped product. -/

namespace RwLogVerified.FamilyGuardStep

open Aeneas Aeneas.Std Result RwLog rwlog_certificate rwlog_family
open FamilyPorts (Joint arena radix sorts)
open SourceCertificate (RawTerm TermAt TermRecord rawPattern returnedBind)
open alloc.vec (Vec)

/-- The current guard root has already been reified into the output arena. -/
structure Ready (state : Joint) (interface : Slice Usize) (root id : Usize) : Prop where
  solved : state.solved = true
  idle : state.walk.stack.val = []
  afterPorts : interface.val.length ≤ state.cursor.val
  current : state.guards.val[state.cursor.val - interface.val.length]? = some root
  projected : state.walk.memo.get_value root = .ok (some id)

/-- The conjunction represented by the retained output handles in a valuation. -/
def Holds (symbols : Slice String) (terms : Slice TermRecord) (guards : List Usize)
    (M : Interp) (valuation : Nat → GTerm) : Prop :=
  ∀ id ∈ guards, ∃ raw, TermAt symbols terms id raw ∧ (rawPattern raw).bind valuation ∈ M

private theorem holds_append {symbols : Slice String} {terms : Slice TermRecord}
    {guards : List Usize} {M : Interp} {valuation : Nat → GTerm} {id : Usize} {raw : RawTerm}
    (typed : TermAt symbols terms id raw) :
    Holds symbols terms (guards ++ [id]) M valuation ↔
      Holds symbols terms guards M valuation ∧ (rawPattern raw).bind valuation ∈ M := by
  constructor
  · intro holds
    use fun guard member => holds guard (List.mem_append_left _ member)
    obtain ⟨parsed, parsedAt, actual⟩ := holds id (List.mem_append_right _ (by simp))
    rwa [DirectReference.source_unique parsedAt typed] at actual
  · rintro ⟨earlier, latest⟩ guard member
    rcases List.mem_append.mp member with old | added
    · exact earlier guard old
    · obtain rfl := List.mem_singleton.mp added
      exact ⟨raw, typed, latest⟩

private theorem guard_path {state : Joint} {interface : Slice Usize} {root id : Usize}
    (ready : Ready state interface root id) (admitted : gate.AdmittedSource) :
    Product.step arena radix sorts state admitted interface =
      (do
        let decision ← Output.decide radix sorts state.output admitted id
        match decision with
        | none =>
          let guards ← state.output.guards.push id
          let next ← state.cursor + 1#usize
          ok (0#u8, { state with cursor := next, output := { state.output with guards } })
        | some holds =>
          if holds then
            let next ← state.cursor + 1#usize
            ok (0#u8, { state with cursor := next })
          else
            ok (2#u8, state)) := by
  have stack : state.walk.stack.is_empty = .ok true := by simp [Vec.is_empty, ready.idle]
  have later : ¬ state.cursor < interface.len := by have := ready.afterPorts; scalar_tac
  obtain ⟨offset, subtracted, offsetAt, _⟩ := Gate.result_witness
    (Usize.sub_spec (x := state.cursor) (y := interface.len) (by have := ready.afterPorts; scalar_tac))
  have selected : state.guards.val[offset.val]? = some root := by
    simpa only [offsetAt, Slice.len_val] using ready.current
  have inside := (List.getElem?_eq_some_iff.mp selected).1
  have more : offset ≠ state.guards.len := fun endAt =>
    (Nat.ne_of_lt inside) ((congrArg UScalar.val endAt).trans (Vec.len_val _))
  have read : state.guards.index_usize offset = .ok root := by simp [Vec.index_usize, selected]
  have memo : radix.get state.walk.memo root = .ok (some id) := ready.projected
  simp [Product.step, ready.solved, stack, later, subtracted, more, read, memo]
  rfl

private theorem appended_guards {before after : Vec Usize} {id : Usize}
    (returned : before.push id = .ok after) : after.val = before.val ++ [id] := by
  simp (config := { zetaHave := true }) only [Vec.push] at returned
  split at returned
  · obtain rfl := (Result.ok_injective returned).symm
    simp
  · simp at returned

private theorem advanced_cursor {before after : Usize}
    (returned : (before + 1#usize : Result Usize) = .ok after) :
    after.val = before.val + 1 := by
  have exactStep := UScalar.add_equiv before 1#usize
  rw [returned] at exactStep
  exact exactStep.2.1

/-- A false guard refutes every valuation. A true guard leaves the retained
handles unchanged, and an undecided guard is appended. In both progressing
cases the new conjunction is exactly the old conjunction and this guard. -/
theorem step_guard {before after : Joint} {interface : Slice Usize} {root id : Usize}
    {status : U8} {tape : source.SourceTape} {admitted : gate.AdmittedSource} {spell : Nat → Sym}
    {S : Sorts} {stateAt : Usize → GTerm → Prop} {raw : RawTerm}
    (ready : Ready before interface root id)
    (out : FamilyGuards.OutputAt tape admitted.automaton before.output)
    (model : GroundAutomaton.ModelAt tape admitted.automaton spell S stateAt)
    (spelling : Function.Injective spell)
    (spelled : ∀ (address : Usize) label, tape.symbols.val[address.val]? = some label → spell address.val = label)
    (marked : ∀ code, admitted.protected.reference.input.disequality = some code →
      tape.symbols.val[code.val]? = some neSym)
    (typed : TermAt tape.symbols before.output.terms.deref id raw)
    (executed : Product.step arena radix sorts before admitted interface = .ok (status, after)) :
    (status = 2#u8 ∧ after = before ∧
      ∀ valuation : Nat → GTerm, (rawPattern raw).bind valuation ∉ S.interp) ∨
    (status = 0#u8 ∧ after.cursor.val = before.cursor.val + 1 ∧
      after = { before with cursor := after.cursor, output := { before.output with guards := after.output.guards } } ∧
      (after.output.guards.val = before.output.guards.val ∨ after.output.guards.val = before.output.guards.val ++ [id]) ∧
      ∀ valuation : Nat → GTerm,
        Holds tape.symbols after.output.terms.deref after.output.guards.val S.interp valuation ↔
          Holds tape.symbols before.output.terms.deref before.output.guards.val S.interp valuation ∧
          (rawPattern raw).bind valuation ∈ S.interp) := by
  rw [guard_path ready admitted] at executed
  obtain ⟨decision, evaluated, result⟩ := returnedBind executed
  cases decision with
  | none =>
    obtain ⟨guards, stored, result⟩ := returnedBind result
    obtain ⟨next, moved, result⟩ := returnedBind result
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective result)
    have appended := appended_guards stored
    refine .inr ⟨rfl, advanced_cursor moved, rfl, .inr appended, fun valuation => ?_⟩
    change Holds tape.symbols before.output.terms.deref guards.val S.interp valuation ↔ _
    rw [appended]
    exact holds_append typed
  | some decision =>
    have sound := FamilyGuards.decide_sound out model spelling spelled marked typed evaluated
    cases decision with
    | false =>
      have final : ok (2#u8, before) = .ok (status, after) := result
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective final)
      exact .inl ⟨rfl, rfl, fun valuation holds => Bool.false_ne_true ((sound valuation).mpr holds)⟩
    | true =>
      obtain ⟨next, moved, result⟩ := returnedBind result
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective result)
      exact .inr ⟨rfl, advanced_cursor moved, rfl, .inl rfl, fun valuation =>
        ⟨fun holds => ⟨holds, (sound valuation).mp rfl⟩, And.left⟩⟩

end RwLogVerified.FamilyGuardStep
