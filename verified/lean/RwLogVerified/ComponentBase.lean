import RwLogVerified.DemandSelectModel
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

end RwLogVerified.Component
