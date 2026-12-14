import RwLogVerified.ClosureIndex

namespace RwLogVerified.Closure
open Aeneas Aeneas.Std rwlog_certificate rwlog_driver closure

def Fits (input : machine.Input) :=
  0 < nodes input ∧ period input ≤ Usize.max

def Eligible (input : machine.Input) :=
  ∀ i : Usize, i.val < nodes input → ∃ r, recordAt input i = some r ∧ Closure.admissible input r

structure Bounds (input : machine.Input) (s : Tables) : Prop where
  size : s.store.bits.val.length ≤ capacity input
  filling : s.store.bits.val.length < capacity input →
    s.next.val = 0 ∧ s.changed = false ∧ s.store.bits.val.count true = 0
  cursor : Fits input → s.next.val < period input

structure At (input : machine.Input) (s : Tables) (i x y m : Usize) : Prop where
  node : i.val < nodes input
  left : x.val < width input
  right : y.val < width input
  middle : m.val < width input
  pos : s.next.val = position (width input) i x y m

def Update (w : Nat) (before after : Store) (i x y : Usize) (new : Bool) (hit : Prop) :=
  (new = false ∧ after = before ∧ (hit → present w before i x y)) ∨
  (new = true ∧ hit ∧ after.bits.val.length = before.bits.val.length ∧
    after.bits.val.count true = before.bits.val.count true + 1 ∧
    ∀ p a c, present w after p a c ↔ present w before p a c ∨ (p = i ∧ a = x ∧ c = y))

inductive Tick (input : machine.Input) (s : Tables) : Tables → Prop where
  | idle (done : s.closed = true ∨ s.declined = true) : Tick input s s
  | reject (bad : ¬ (Fits input ∧ Eligible input)) : Tick input s {s with declined := true}
  | grow (fits : Fits input) (small : s.store.bits.val.length < capacity input)
      (active : s.closed = false ∧ s.declined = false)
      {store : Store} (pushed : store.bits.val = s.store.bits.val ++ [false]) :
      Tick input s {s with store}
  | visit {i x y m : Usize} {r : RelationalSource.Record} {store : Store} {new : Bool} {t : Tables}
      (fits : Fits input) (full : s.store.bits.val.length = capacity input)
      (active : s.closed = false ∧ s.declined = false)
      (whereAt : At input s i x y m) (read : recordAt input i = some r)
      (valid : Closure.admissible input r)
      (effect : Update (width input) s.store store i x y new (fires (present (width input) s.store) r x y m))
      (saved : t.store = store) (on : t.declined = false)
      (advance : (s.next.val + 1 < period input ∧ t.next.val = s.next.val + 1 ∧
          t.changed = (s.changed || new) ∧ t.closed = false) ∨
        (s.next.val + 1 = period input ∧ t.next.val = 0 ∧ t.changed = false ∧
          t.closed = (!(s.changed || new)))) : Tick input s t

end RwLogVerified.Closure
