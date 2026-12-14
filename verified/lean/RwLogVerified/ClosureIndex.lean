import RwLogVerified.ClosureModel

namespace RwLogVerified.Closure
open Aeneas Aeneas.Std rwlog_certificate rwlog_driver

def width (input : machine.Input) := input.terms.val.length + 1
def nodes (input : machine.Input) := input.instructions.val.length
def capacity (input : machine.Input) := nodes input * width input * width input
def period (input : machine.Input) := capacity input * width input
def key (w : Nat) (i x y : Usize) := (i.val * w + x.val) * w + y.val
def present (w : Nat) (store : closure.Store) : Facts :=
  fun i x y => x.val < w ∧ y.val < w ∧ store.bits.val[key w i x y]? = some true

def position (w : Nat) (i x y m : Usize) := key w i x y * w + m.val

end RwLogVerified.Closure
