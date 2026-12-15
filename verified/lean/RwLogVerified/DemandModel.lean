import RwLogVerified.DemandSelectModel

namespace RwLogVerified.Closure
open Aeneas Aeneas.Std rwlog_certificate rwlog_driver

def trigger (input : machine.Input) (f : Facts) (r : RelationalSource.Record) (x y m : Usize) : Prop :=
  if r.1 = 1#u8 then
    leaf.accepts input.terms.deref input.term_ground.deref r.2.1 r.2.2.1 x y = .ok true
  else fires f r x y m

def rightFirst (input : machine.Input) (b : Usize) : Bool :=
  match recordAt input b with
  | some r => decide (r.1 = 1#u8)
  | none => false

def needs (input : machine.Input) (asked f : Facts) (r : RelationalSource.Record) (x y m : Usize) : Prop :=
  let (op,a,b,_,_) := r
  if op = 2#u8 then asked a x y ∧ asked b x y else
  if op = 3#u8 then
    (if rightFirst input b then asked b x y ∧ (f b x y → asked a x y)
     else asked a x y ∧ (f a x y → asked b x y)) else
  if op = 4#u8 then
    (if rightFirst input b then asked b m y ∧ (f b m y → asked a x m)
     else asked a x m ∧ (f a x m → asked b m y)) else
  if op = 5#u8 then asked a y x else
  if op = 6#u8 then asked a x y else True

def DemandClosed (input : machine.Input) (asked f : Facts) :=
  ∀ (i x y : Usize) (r : RelationalSource.Record), asked i x y → recordAt input i = some r →
    ∀ m : Usize, m.val < width input →
      needs input asked f r x y m ∧ (trigger input f r x y m → f i x y)

end RwLogVerified.Closure
