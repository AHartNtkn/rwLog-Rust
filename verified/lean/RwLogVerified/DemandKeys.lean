import RwLogVerified.DemandEvents
import RwLogVerified.ClosureInsert

namespace RwLogVerified.Closure
open Aeneas Aeneas.Std rwlog_certificate rwlog_driver demand closure

theorem address_inj {input : machine.Input} {k l : Key}
    (hk : inside input k) (hl : inside input l) (h : address input k = address input l) : k = l := by
  obtain ⟨i,x,y⟩ := k
  obtain ⟨p,a,b⟩ := l
  obtain ⟨rfl,rfl,rfl⟩ := key_injective (i:=i) (p:=p) (x:=x) (y:=y) (a:=a) (c:=b)
    hk.2.1 hk.2.2 hl.2.1 hl.2.2 h
  rfl

theorem Applied.pending_eq {s t : Tables} {a : Nat} {slot : Slot} {known : Bool} {e : Effect} {j : Job}
    (act : Applied s t a slot known e) (read : s.jobs.val[s.next.val]? = some j) :
    pending s = j :: s.jobs.val.drop (s.next.val + 1) ∧
    pending t = s.jobs.val.drop (s.next.val + 1) ++ added e := by
  obtain ⟨bound, rfl⟩ := List.getElem?_eq_some_iff.mp read
  unfold pending
  rw [act.count, act.jobs, List.drop_append_of_le_length bound]
  exact ⟨List.drop_eq_getElem_cons bound, rfl⟩

end RwLogVerified.Closure
