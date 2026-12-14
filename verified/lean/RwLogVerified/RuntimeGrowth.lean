import RwLogVerified.RuntimeContract

/-! The protected work in a component is charged to the same slots as
table service. Carry single-step vector bounds over the actual gate loop. -/
namespace RwLogVerified.Gate

open Aeneas Aeneas.Std rwlog_certificate

variable {measure : machine.Reference → Nat} {cost : Nat}

private theorem service_growth {work : Usize} {available : Bool} {a b : State}
    {events : List (Option machine.Step)}
    (growth : ∀ {r r' : machine.Reference} {e : machine.Step},
      r.step = .ok (e,r') → measure r' ≤ measure r + cost)
    (trace : Service work available a events b) :
    measure (stateQuery b).reference ≤ measure (stateQuery a).reference + cost * events.length := by
  induction trace with
  | stop => simp
  | @more first middle last event events _ served _ _ _ ih =>
    have bound : measure (stateQuery middle).reference ≤ measure (stateQuery first).reference + cost := by
      cases served with
      | tick _ _ taken _ _ =>
        cases event with
        | none => exact (congrArg measure taken).le.trans (Nat.le_add_right _ _)
        | some e => exact growth taken
    rw [List.length_cons, Nat.mul_succ]
    omega

theorem BudgetRun.growth {start next : gate.Query} {used : Nat}
    (run : BudgetRun start used next)
    (growth : ∀ {r r' : machine.Reference} {e : machine.Step},
      r.step = .ok (e,r') → measure r' ≤ measure r + cost) :
    measure next.reference ≤ measure start.reference + cost * used := by
  induction run with
  | stop => simp
  | @more first middle last work available out spent call _ ih =>
    obtain ⟨events, service, _⟩ := advance_trace call
    have enough : measure middle.reference ≤ measure first.reference + cost * events.length :=
      service_growth growth service
    have clock : out.spent.val = events.length := by
      simpa [Gate.state, Gate.spent] using service.summary.1
    rw [Nat.mul_add, clock]
    omega

end RwLogVerified.Gate
