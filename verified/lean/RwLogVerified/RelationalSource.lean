import RwlogCertificate.Funs
import RwLogVerified.StorageRead
import RwlogRelational.Funs

/-! The numeric boundary between the checked source and the extracted planner. -/

namespace RwLogVerified.RelationalSource

open Aeneas Aeneas.Std Result rwlog_certificate rwlog_relational
open StorageRead (read_vec)

abbrev Record := U8 × Usize × Usize × Usize × Usize

def encode (bodies : List Usize) : source.Instruction → Option Record
  | .Zero => some (0#u8, 0#usize, 0#usize, 0#usize, 0#usize)
  | .Span left right guards => some (1#u8, left, right, guards.first, guards.end)
  | .Or left right => some (2#u8, left, right, 0#usize, 0#usize)
  | .And left right => some (3#u8, left, right, 0#usize, 0#usize)
  | .Seq left right => some (4#u8, left, right, 0#usize, 0#usize)
  | .Conv body => some (5#u8, body, 0#usize, 0#usize, 0#usize)
  | .Call definition => bodies[definition.val]?.map (fun body =>
      (6#u8, body, 0#usize, 0#usize, 0#usize))

theorem plan_record_exact (state : gate.Query) (position : Usize) :
    state.plan_record position = .ok
      (state.reference.input.instructions.val[position.val]?.bind
        (encode state.reference.input.bodies.val)) := by
  simp only [gate.Query.plan_record, gate.Query.input, machine.Reference.impl.input, read_vec, bind_ok]
  cases state.reference.input.instructions.val[position.val]? with
  | none => rfl
  | some instruction =>
    cases instruction <;> try rfl
    rename_i definition
    cases body : state.reference.input.bodies.val[definition.val]? <;> simp [encode, body]

/-- The public facade supplies the planner directly from the extracted gate. -/
def sourceReader : planner.Source gate.Query := ⟨gate.Query.plan_record⟩

theorem sourceReader_exact (state : gate.Query) (position : Usize) :
    sourceReader.record state position = .ok
      (state.reference.input.instructions.val[position.val]?.bind
        (encode state.reference.input.bodies.val)) :=
  plan_record_exact state position

def admittedReader : planner.Source gate.AdmittedSource :=
  ⟨fun admitted => sourceReader.record admitted.protected⟩

def scope (admitted : gate.AdmittedSource) : ground.Scope :=
  ⟨admitted.protected.reference.input, admitted.automaton⟩

/-- The native adapter forwards the extracted seed decision. The planner
already retains the checked pattern's term handles and origin. -/
def patternReader : demand.Patterns gate.AdmittedSource :=
  ⟨(fun admitted origin => do
    let seed ← ground.seed (scope admitted) origin
    match seed with
    | .Unsupported => ok none
    | .Empty => ok (some false)
    | .Pair _ _ => ok (some true)),
    (fun admitted => ok (scope admitted).input.terms.deref),
    (fun admitted => ok (scope admitted).input.guards.deref)⟩

end RwLogVerified.RelationalSource
