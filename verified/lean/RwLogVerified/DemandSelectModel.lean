import RwLogVerified.ClosureIndex

/-! Semantic side conditions for finite recursive demands. -/
namespace RwLogVerified.Closure
open Aeneas Aeneas.Std rwlog_certificate rwlog_driver

def Fits (input : machine.Input) :=
  0 < nodes input ∧ 32 * period input ≤ Usize.max

def BackEdge (input : machine.Input) :=
  ∃ (i : Usize) (r : RelationalSource.Record), i.val < nodes input ∧ recordAt input i = some r ∧
    r.1 = 6#u8 ∧ i ≤ r.2.1

def Supported (input : machine.Input) (r : RelationalSource.Record) :=
  r.1 = 1#u8 → r.2.2.2.1 = r.2.2.2.2 ∧
    ∃ c, family.leaf input.terms.deref input.term_ground.deref r.2.1 r.2.2.1 = .ok c ∧ c ≠ .Open

def RightLeaf (input : machine.Input) (r : RelationalSource.Record) :=
  r.1 = 4#u8 → ∃ child, recordAt input r.2.2.1 = some child ∧ child.1 = 1#u8

def Eligible (input : machine.Input) :=
  ∀ i : Usize, i.val < nodes input → ∃ r, recordAt input i = some r ∧ Supported input r

def AllGround (input : machine.Input) :=
  ∀ i : Usize, i.val < nodes input → ∃ r, recordAt input i = some r ∧ admissible input r

def RightLeaves (input : machine.Input) :=
  ∀ i : Usize, i.val < nodes input → ∃ r, recordAt input i = some r ∧ RightLeaf input r

def Rule (input : machine.Input) (r : RelationalSource.Record) (child : Usize → Prop) : Prop :=
  let (op, x, y, _, _) := r
  if op = 0#u8 then True else
  if op = 1#u8 then admissible input r else
  if op = 2#u8 then child x ∧ child y else
  if op = 3#u8 then child x ∨ child y else
  if op = 4#u8 then child x ∧ child y else
  if op = 5#u8 then child x else
  if op = 6#u8 then child x else False

/-- Only earlier instructions can supply a bound. -/
def Bounded (input : machine.Input) (i : Usize) : Prop :=
  i.val < nodes input ∧ ∃ r, recordAt input i = some r ∧
    Rule input r (fun j => ∃ _ : j.val < i.val, Bounded input j)
termination_by i.val

theorem Bounded.unfold {input : machine.Input} {i : Usize} {r : RelationalSource.Record}
    (h : Bounded input i) (read : recordAt input i = some r) :
    Rule input r (fun j => j.val < i.val ∧ Bounded input j) := by
  rw [Bounded] at h
  obtain ⟨_, _, stored, ok⟩ := h
  cases Option.some.inj (stored.symm.trans read)
  simpa only [exists_prop] using ok

def Selected (input : machine.Input) :=
  Fits input ∧ Eligible input ∧ BackEdge input ∧
    (AllGround input ∨ (RightLeaves input ∧ Bounded input input.root))

end RwLogVerified.Closure
