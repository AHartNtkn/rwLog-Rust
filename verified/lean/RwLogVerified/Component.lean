import RwLogVerified.ClosureStep
import RwLogVerified.ClosureInvariant
import RwLogVerified.ClosureBound
import RwLogVerified.FactorProgress
import RwLogVerified.GateSlot

namespace RwLogVerified.Component
open Aeneas Aeneas.Std RwLog rwlog_certificate rwlog_driver
open CombinedService (PlanTape protectedPort relationalPort)
open Factor (Context InputAt reader counters)
open SourceCertificate (RawProgram RawExpr sourceRel)
open DirectReference (sourceProgram publishedPairs)
open Closure

def extent : closure.Extent PlanTape where
  nodes s := .ok s.admitted.protected.reference.input.instructions.len

abbrev State := runtime.Component PlanTape
abbrev Driver := runtime.Runtime PlanTape RelationalAdvance.State
abbrev Report := Receipt gate.Advance
abbrev start := runtime.Runtime.start protectedPort reader extent counters relationalPort
abbrev advance := runtime.Runtime.advance protectedPort reader extent counters relationalPort
abbrev step := runtime.Component.advance protectedPort reader extent counters
abbrev entry := runtime.Runtime.entry protectedPort reader extent counters relationalPort
def gateOf (s : State) := s.gate.admitted.protected
def inputOf (s : State) := (gateOf s).reference.input

def BackEdge (input : machine.Input) :=
  ∃ (i : Usize) (r : RelationalSource.Record), i.val < nodes input ∧ recordAt input i = some r ∧
    r.1 = 6#u8 ∧ i ≤ r.2.1

def Selected (input : machine.Input) := Fits input ∧ Eligible input ∧ BackEdge input

def Complete (s : State) := s.tables.closed = true ∨ (gateOf s).status = .Complete

def pairs (ctx : Context) (raw : RawProgram) (s : State) : PRel :=
  publishedPairs ctx.spell (gateOf s) (sourceProgram raw).sorts.interp ∪
    {pair | s.tables.closed = true ∧
      pair ∈ relation ctx (present (width (inputOf s)) s.tables.store) (inputOf s).root}

structure Started (ctx : Context) (raw : RawProgram) (query : RawExpr)
    (tape : source.SourceTape) (s : State) : Prop where
  valid : InputAt ctx raw query tape (inputOf s)
  checked : DirectReference.CheckedGate raw query tape ctx.spell (gateOf s)
  selected : Selected (inputOf s)
  empty : closure.Tables.new = .ok s.tables
  formed : (sourceProgram raw).WellFormed (sourceRel query)

/-- Space for the protected rounds and row slots through this component's deadline. -/
def Room (s : State) : Prop :=
  DirectReference.RoomForSteps (gateOf s).reference (limit (inputOf s)) ∧ limit (inputOf s) ≤ Usize.max

structure Transition (s t : State) (work : Usize) (out : Report) : Prop where
  served : ∃ grant : Usize, (gateOf s).advance grant true = .ok (out.reference, gateOf t)
  stable : inputOf t = inputOf s
  budget : out.reference.spent.val ≤ work.val ∧ out.reference.spent.val ≤ 1
  progress : out.reference.spent.val ≠ 0 → s.tables.closed = false ∧
    s.tables.step reader extent t.gate = .ok t.tables
  idle : out.reference.spent.val = 0 → t.tables = s.tables
  paid : work.val ≠ 0 → s.tables.closed = false →
    out.reference.spent.val = 1 ∨ (gateOf t).status ≠ .Pending
  observation : out.exact = t.tables.closed ∧ out.reference.status = (gateOf t).status ∧
    out.first.val = (gateOf s).published.val.length + s.tables.closed.toNat ∧
    out.end.val = (gateOf t).published.val.length + t.tables.closed.toNat

inductive Run : State → Nat → State → Prop where
  | stop (s : State) : Run s 0 s
  | more {s m t : State} {work : Usize} {out : Report} {spent : Nat}
      (call : step s work = .ok (out,m)) (rest : Run m spent t) :
      Run s (out.reference.spent.val + spent) t

end RwLogVerified.Component
