import RwLogVerified.DemandEvents

namespace RwLogVerified.Closure
open Aeneas Aeneas.Std rwlog_certificate rwlog_driver closure

structure Ready (input : machine.Input) (s : Tables) : Prop where
  size : s.store.bits.val.length ≤ capacity input
  aligned : s.slots.val.length = s.store.bits.val.length
  room : s.jobs.val.length + 2 ≤ Usize.max
  cursor : s.closed = false → s.next.val < s.jobs.val.length
  listeners : ∀ slot ∈ s.slots.val, slot.listeners.val.length < Usize.max
  task : ∀ j ∈ pending s, inside input (focus input j) ∧
    ∀ k m, j = .Expand k m → m.val < width input

end RwLogVerified.Closure
