import RwlogFamily.Funs
import RwlogCertificate.Funs
import RwlogRelational.Funs

/-! Concrete implementations of the numeric ports of the scoped product.
The engine newtypes each contain one field, with no additional state. -/
namespace RwLogVerified.FamilyPorts

open Aeneas Aeneas.Std Result rwlog_certificate rwlog_relational rwlog_family
open rwlog_certificate.rwlog_term

def arena : Arena direct.System where
  new := direct.System.new
  fresh := direct.System.fresh
  symbol := direct.System.symbol
  apply := direct.System.apply
  equate := direct.System.equate
  solve := direct.System.solve
  inspect := direct.System.inspect

/-- Each gate-local entry extracts to its forwarded term operation. -/
theorem numeric_binding :
    arena = (⟨system.new, system.fresh, system.symbol, system.apply,
      system.equate, system.solve, system.inspect⟩ : Arena direct.System) := rfl

def radix : rwlog_family.Index index.Radix where
  new := index.Radix.new
  get := index.Radix.get_value
  set before key value := do
    let (_, after) ← before.insert_value key value
    ok after

def sorts : rwlog_family.Sorts gate.AdmittedSource where
  atom source := ground.atom_state source.automaton
  apply source := ground.application_state source.automaton
  column source := ground.sort_column source.automaton
  member source := ground.column_member source.automaton
  disequality source := ok source.protected.reference.input.disequality

abbrev Joint := rwlog_family.Product direct.System index.Radix

def jointProduct : product.Product Joint gate.AdmittedSource where
  new := Product.new arena radix
  allocate := Product.allocate arena radix
  «include» := Product.include arena radix
  step := Product.step arena radix sorts
  finish := Product.finish arena radix

end RwLogVerified.FamilyPorts
