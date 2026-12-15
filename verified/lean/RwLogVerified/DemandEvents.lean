import RwLogVerified.DemandModel

namespace RwLogVerified.Closure
open Aeneas Aeneas.Std rwlog_certificate rwlog_driver demand closure

abbrev Key := Usize × Usize × Usize
abbrev Resume := Key × Option Key

def address (input : machine.Input) (k : Key) := key (width input) k.1 k.2.1 k.2.2
def inside (input : machine.Input) (k : Key) :=
  k.1.val < nodes input ∧ k.2.1.val < width input ∧ k.2.2.val < width input

def focus (input : machine.Input) : Job → Key
  | .Roots x y => (input.root,x,y)
  | .Expand k _ | .Emit k | .Need k _ | .Wake k _ => k

def index (input : machine.Input) (j : Job) := address input (focus input j)

def resume : Resume → Job
  | (h,none) => .Emit h
  | (h,some b) => .Need b (some (h,none))

def spawn (a b : Option Job) : Effect := ⟨false,false,none,a,b⟩

def demandRule (h k : Key) (b : Option Key) : Job := .Need k (some (h,b))

def expansion (input : machine.Input) (k : Key) (m : Usize) (more : Option Usize)
    (r : RelationalSource.Record) (leafHit : Bool) : Effect :=
  let (_,x,y) := k
  let (op,a,b,_,_) := r
  if op = 1#u8 then spawn (if leafHit then some (.Emit k) else none) none else
  if op = 2#u8 then spawn (some (demandRule k (a,x,y) none)) (some (demandRule k (b,x,y) none)) else
  if op = 3#u8 then spawn (some (if rightFirst input b then demandRule k (b,x,y) (some (a,x,y)) else demandRule k (a,x,y) (some (b,x,y)))) none else
  if op = 4#u8 then spawn (some (if rightFirst input b then demandRule k (b,m,y) (some (a,x,m)) else demandRule k (a,x,m) (some (b,m,y)))) (more.map (.Expand k)) else
  if op = 5#u8 then spawn (some (demandRule k (a,y,x) none)) none else
  if op = 6#u8 then spawn (some (demandRule k (a,x,y) none)) none else spawn none none

def Digit (w : Nat) (i : Usize) (next : Option Usize) :=
  match next with
  | none => i.val + 1 = w
  | some n => n.val = i.val + 1 ∧ n.val < w

inductive Event (input : machine.Input) (s : Slot) (hit : Bool) : Job → Effect → Prop where
  | roots {x y : Usize} {more : Option Job}
      (next : match more with
        | none => x.val + 1 = width input ∧ y.val + 1 = width input
        | some (.Roots a b) => a.val < width input ∧ b.val < width input ∧
            a.val * width input + b.val = x.val * width input + y.val + 1
        | _ => False) :
      Event input s hit (.Roots x y) (spawn (some (.Need (input.root,x,y) none)) more)
  | expand {k : Key} {m : Usize} {more : Option Usize} {r : RelationalSource.Record} {leafHit : Bool}
      (read : recordAt input k.1 = some r)
      (next : Digit (width input) m more)
      (leafAt : r.1 = 1#u8 → leaf.accepts input.terms.deref input.term_ground.deref
        r.2.1 r.2.2.1 k.2.1 k.2.2 = .ok leafHit) :
      Event input s hit (.Expand k m) (expansion input k m more r leafHit)
  | need (k : Key) (c : Option Resume) :
      Event input s hit (.Need k c) ⟨true,false,if hit then none else c,
        if s.asked then none else some (.Expand k 0#usize), if hit then c.map resume else none⟩
  | emit (k : Key) :
      Event input s hit (.Emit k) (if hit then spawn none none else
        ⟨false,true,none,some (.Wake k 0#usize),none⟩)
  | wake {k : Key} {i n : Usize} {r : Resume}
      (found : s.listeners.val[i.val]? = some r) (succ : n.val = i.val + 1) :
      Event input s hit (.Wake k i) (spawn (some (resume r)) (some (.Wake k n)))
  | endWake {k : Key} {i : Usize} (missing : s.listeners.val[i.val]? = none) :
      Event input s hit (.Wake k i) (spawn none none)

def added (e : Effect) := e.first.toList ++ e.second.toList
def pending (s : Tables) := s.jobs.val.drop s.next.val

structure Applied (s t : Tables) (a : Nat) (slot : Slot) (known : Bool) (e : Effect) : Prop where
  slotAt : s.slots.val[a]? = some slot
  knownAt : s.store.bits.val[a]? = some known
  write : ∃ updated : Slot, updated.asked = (slot.asked || e.ask) ∧
    updated.listeners.val = slot.listeners.val ++ e.listen.toList ∧
    t.slots.val = s.slots.val.set a updated
  bits : t.store.bits.val = s.store.bits.val.set a (known || e.emit)
  jobs : t.jobs.val = s.jobs.val ++ added e
  count : t.next.val = s.next.val + 1
  closed : t.closed = true ↔ t.next.val = t.jobs.val.length

def blank : Slot := ⟨false,alloc.vec.Vec.new _⟩

inductive Tick (input : machine.Input) (s : Tables) : Tables → Prop where
  | idle (done : s.closed = true) : Tick input s s
  | grow {t : Tables} (active : s.closed = false) (small : s.store.bits.val.length < capacity input)
      (bits : t.store.bits.val = s.store.bits.val ++ [false])
      (slots : t.slots.val = s.slots.val ++ [blank]) (jobs : t.jobs = s.jobs)
      (pos : t.next = s.next) (openNext : t.closed = false) : Tick input s t
  | work {t : Tables} {j : Job} {slot : Slot} {known : Bool} {e : Effect}
      (active : s.closed = false) (full : s.store.bits.val.length = capacity input)
      (read : s.jobs.val[s.next.val]? = some j)
      (valid : inside input (focus input j))
      (digit : ∀ k m, j = .Expand k m → m.val < width input)
      (update : Applied s t (index input j) slot known e)
      (action : Event input slot known j e) : Tick input s t

structure Fresh (s : Tables) : Prop where
  bits : s.store.bits.val = []
  slots : s.slots.val = []
  jobs : s.jobs.val = [.Roots 0#usize 0#usize]
  pos : s.next.val = 0
  active : s.closed = false

end RwLogVerified.Closure
