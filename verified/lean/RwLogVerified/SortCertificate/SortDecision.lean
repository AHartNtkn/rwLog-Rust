import RwLog.Trusted.Semantics
import RwlogCertificate.Funs

/-!
# Decoding Rust sort declarations

The checked table retains the source order and canonical symbol IDs.
-/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_certificate.rwlog_sorts RwLog

namespace RwLogVerified.Runtime.Sorts.SortDecision

variable {nm : Option Nat → Sym}

def symbol (nm : Option Nat → Sym) (word : U32) : Sym :=
  nm (some word.val)

theorem symbol_inj (hnm : Function.Injective nm) :
    Function.Injective (symbol nm) := by
  intro x y h
  have he := Option.some.inj (hnm h)
  scalar_tac

def decodeCase (nm : Option Nat → Sym) (c : sort_decision.Case) :
    Sym × List (Option Name) :=
  (symbol nm c.constructor, c.children.val.map (Option.map (symbol nm)))

def decodeExcluded (nm : Option Nat → Sym) (entry : U32 × Usize) : Sym × Nat :=
  (symbol nm entry.1, entry.2.val)

def decodeDefault (nm : Option Nat → Sym) (d : sort_decision.DefaultCase) :
    List (Sym × Nat) × Option Name :=
  (d.excluded.val.map (decodeExcluded nm), d.child_sort.map (symbol nm))

def decodeDeclaration (nm : Option Nat → Sym) (decl : sort_decision.Declaration) :
    Name × SortDef :=
  (symbol nm decl.name, ⟨decl.cases.val.map (decodeCase nm), decl.default.map (decodeDefault nm)⟩)

/-- The native table encodes every source declaration in its original order. -/
def SortsAt (nm : Option Nat → Sym) (sorts : Slice sort_decision.Declaration) (S : Sorts) : Prop :=
  sorts.val.map (decodeDeclaration nm) = S

end RwLogVerified.Runtime.Sorts.SortDecision
