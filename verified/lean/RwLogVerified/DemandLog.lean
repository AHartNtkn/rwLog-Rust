import RwLogVerified.DemandKeys

namespace RwLogVerified.Closure
open Aeneas Aeneas.Std rwlog_certificate rwlog_driver demand closure

def posted (s : Tables) (j : Job) := j ∈ s.jobs.val
def requested (s : Tables) : Facts := fun i x y => posted s (.Expand (i,x,y) 0#usize)
def known (input : machine.Input) (s : Tables) (k : Key) :=
  present (width input) s.store k.1 k.2.1 k.2.2
def waiting (input : machine.Input) (s : Tables) (k : Key) (i : Nat) (r : Resume) :=
  ∃ slot, s.slots.val[address input k]? = some slot ∧ slot.listeners.val[i]? = some r

def Outcome (input : machine.Input) (s : Tables) : Job → Prop
  | .Roots x y => posted s (.Need (input.root,x,y) none) ∧
      (x.val * width input + y.val + 1 < width input * width input →
        ∃ a b : Usize, a.val < width input ∧ b.val < width input ∧
          a.val * width input + b.val = x.val * width input + y.val + 1 ∧ posted s (.Roots a b))
  | .Expand k m => ∃ r more leafHit, recordAt input k.1 = some r ∧ Digit (width input) m more ∧
      (r.1 = 1#u8 → leaf.accepts input.terms.deref input.term_ground.deref
        r.2.1 r.2.2.1 k.2.1 k.2.2 = .ok leafHit) ∧
      ∀ j ∈ added (expansion input k m more r leafHit), posted s j
  | .Need k c => posted s (.Expand k 0#usize) ∧
      ∀ r, c = some r → posted s (resume r) ∨ ∃ i, waiting input s k i r
  | .Emit k => known input s k
  | .Wake k i => known input s k ∧ ∀ r, waiting input s k i.val r →
      posted s (resume r) ∧ ∃ n : Usize, n.val = i.val + 1 ∧ posted s (.Wake k n)

structure Exhausted (input : machine.Input) (s : Tables) : Prop where
  root : posted s (.Roots 0#usize 0#usize)
  done : ∀ j, posted s j → Outcome input s j
  wake : ∀ k, known input s k → inside input k → posted s (.Wake k 0#usize)
  valid : ∀ j, posted s j → inside input (focus input j)
end RwLogVerified.Closure
