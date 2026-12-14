import RwLogVerified.Component
import RwLogVerified.ComponentTransition

/-! The public driver preserves its selected executor and the spend of
every call, including zero-work polls and calls after completion. -/
namespace RwLogVerified.Live

open Aeneas Aeneas.Std RwLog rwlog_certificate rwlog_driver Component
open SourceCertificate (RawProgram returnedBind)

def pairs (ctx : Factor.Context) (raw : RawProgram) (s : Driver) : PRel :=
  match s with
  | .Component c => Component.pairs ctx raw c
  | .General q => Factor.pairs ctx raw q

def Complete (s : Driver) : Prop :=
  match s with
  | .Component c => Component.Complete c
  | .General q => Factor.Complete q

inductive Run : Driver → Nat → Driver → Prop where
  | stop (s : Driver) : Run s 0 s
  | more {s m t : Driver} {work : Usize} {out : Report} {spent : Nat}
      (call : advance s work = .ok (out,m)) (rest : Run m spent t) :
      Run s (out.reference.spent.val + spent) t

theorem component_call {s : State} {d : Driver} {work : Usize} {out : Report}
    (call : advance (.Component s) work = .ok (out,d)) :
    ∃ t, d = .Component t ∧ Component.step s work = .ok (out,t) := by
  simp only [advance, runtime.Runtime.advance] at call
  obtain ⟨⟨_, t⟩, taken, finished⟩ := returnedBind call
  cases Result.ok_injective finished
  exact ⟨t, rfl, taken⟩

theorem general_call {s : Factor.State} {d : Driver} {work : Usize} {out : Report}
    (call : advance (.General s) work = .ok (out,d)) :
    ∃ t, d = .General t ∧ Factor.advance s work = .ok (out,t) := by
  simp only [advance, runtime.Runtime.advance] at call
  obtain ⟨⟨_, t⟩, taken, finished⟩ := returnedBind call
  cases Result.ok_injective finished
  exact ⟨t, rfl, taken⟩

theorem Run.component {s : State} {d : Driver} {spent : Nat}
    (run : Run (.Component s) spent d) : ∃ t, d = .Component t ∧ Component.Run s spent t := by
  generalize atStart : runtime.Runtime.Component s = initial at run
  induction run generalizing s with
  | stop => exact ⟨s, atStart.symm, .stop _⟩
  | more call _ ih =>
    rw [← atStart] at call
    obtain ⟨middle, atMiddle, taken⟩ := component_call call
    obtain ⟨t, final, remaining⟩ := ih atMiddle.symm
    exact ⟨t, final, .more taken remaining⟩

theorem Run.general {s : Factor.State} {d : Driver} {spent : Nat}
    (run : Run (.General s) spent d) : ∃ t, d = .General t ∧ Factor.Run s spent t := by
  generalize atStart : runtime.Runtime.General s = initial at run
  induction run generalizing s with
  | stop => exact ⟨s, atStart.symm, .stop _⟩
  | more call _ ih =>
    rw [← atStart] at call
    obtain ⟨middle, atMiddle, taken⟩ := general_call call
    obtain ⟨t, final, remaining⟩ := ih atMiddle.symm
    exact ⟨t, final, .more taken remaining⟩

theorem component_run {s t : State} {spent : Nat} (run : Component.Run s spent t) :
    Run (.Component s) spent (.Component t) := by
  induction run with
  | stop => exact .stop _
  | @more s m t work out spent call _ ih =>
    refine .more (work := work) (out := out) ?_ ih
    unfold Component.step at call
    simp only [advance, runtime.Runtime.advance, call, bind_ok]
    rfl

theorem general_run {s t : Factor.State} {spent : Nat} (run : Factor.Run s spent t) :
    Run (.General s) spent (.General t) := by
  induction run with
  | stop => exact .stop _
  | @more s m t work out spent call _ ih =>
    refine .more (work := work) (out := out) ?_ ih
    unfold Factor.advance at call
    simp only [advance, runtime.Runtime.advance, call, bind_ok]
    rfl

theorem receipt {s t : Driver} {out : Report} {work : Usize}
    (call : advance s work = .ok (out,t)) :
    out.exact = true ∨ out.reference.status = .Complete ↔ Complete t := by
  cases s with
  | Component c =>
    obtain ⟨next, rfl, taken⟩ := component_call call
    obtain ⟨closed, status, _⟩ := (step_transition taken).observation
    rw [closed, status]
    rfl
  | General q =>
    obtain ⟨next, rfl, taken⟩ := general_call call
    exact (Factor.receipt taken).1

theorem reported_complete {s t : Driver} {out : Report} {work : Usize}
    (call : advance s work = .ok (out,t)) :
    rwlog_driver.status out.exact out.reference.status .Complete = .ok .Complete ↔ Complete t := by
  rw [← receipt call]
  cases out.exact <;> simp [rwlog_driver.status]

end RwLogVerified.Live
