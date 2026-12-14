import RwLogVerified.RuntimeContract

/-! Execution exists for every list of public budgets. -/
namespace RwLogVerified.Live

open Aeneas Aeneas.Std Result RwLog rwlog_certificate rwlog_driver Component
open CombinedService (protectedPort)
open SourceCertificate (RawProgram RawExpr sourceRel)
open DirectReference (sourceProgram)
open Factor (Context)

variable {ctx : Context} {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {s t : State} {d : Driver} {spent : Nat}

private theorem no_service (q : gate.Query) (grant : Usize)
    (stopped : grant = 0#usize ∨ q.status = .Complete) :
    q.advance grant true = .ok (⟨q.status, 0#usize, q.published.len, q.published.len, 0#usize⟩, q) := by
  unfold gate.Query.advance gate.Query.advance_loop
  rw [loop.eq_1]
  rcases stopped with rfl | done
  · simp [gate.Query.advance_loop.body]
  · by_cases pos : 0#usize < grant <;> simp [gate.Query.advance_loop.body, pos, done] <;> rw [← done]

private theorem idle_step (t : State) (work : Usize)
    (stopped : work = 0#usize ∨ Component.Complete t) :
    ∃ out, Component.step t work = .ok (out, t) := by
  let grant := if t.tables.closed then 0#usize else if work = 0#usize then 0#usize else 1#usize
  have stop : grant = 0#usize ∨ (gateOf t).status = .Complete := by
    rcases stopped with idle | closed | done
    · simp [grant, idle]
    · simp [grant, closed]
    · exact .inr done
  let q := gateOf t
  let report : gate.Advance := ⟨q.status, 0#usize, q.published.len, q.published.len, 0#usize⟩
  have ready : protectedPort.advance t.gate grant true = .ok (report,t.gate) := by
    have done := no_service q grant stop
    unfold q gateOf at done
    simp only [protectedPort, done, bind_ok]
    rfl
  obtain ⟨count, read, _⟩ := Gate.result_witness (count_exact q.published.len t.tables.closed)
  refine ⟨⟨report, 0#usize, 0#usize, t.tables.closed, count, count⟩, ?_⟩
  have chosen : (if t.tables.closed then ok 0#usize else if work = 0#usize then ok 0#usize
      else ok 1#usize) = ok grant := by simp only [grant]; split_ifs <;> rfl
  simp only [Component.step, runtime.Component.advance, chosen, bind_ok, ready, Factor.counters,
    report]
  change Aeneas.Std.bind _ _ = _
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, read, bind_ok]

theorem finite_service (init : Component.Started ctx raw query tape s) (room : Room s)
    (run : Run (.Component s) spent d) (work : Usize) :
    ∃ out next, advance d work = .ok (out, next) := by
  obtain ⟨t, rfl, actual⟩ := run.component
  by_cases stopped : work = 0#usize ∨ Component.Complete t
  · obtain ⟨out, taken⟩ := idle_step t work stopped
    unfold Component.step at taken
    simp [advance, runtime.Runtime.advance, taken]
  obtain ⟨out, next, taken⟩ := init.executable room actual (fun h => stopped (.inr h))
  have positive : work ≠ 0#usize := fun h => stopped (.inl h)
  have same : Component.step t work = Component.step t 1#usize := by
    simp only [Component.step, runtime.Component.advance, positive,
      show 1#usize ≠ 0#usize by decide, ↓reduceIte]
  rw [← same] at taken
  unfold Component.step at taken
  simp [advance, runtime.Runtime.advance, taken]

inductive Schedule : Driver → List Usize → Driver → Prop where
  | stop (state : Driver) : Schedule state [] state
  | more {a b c : Driver} {work : Usize} {out : Report} {rest : List Usize}
      (call : advance a work = .ok (out,b)) (tail : Schedule b rest c) : Schedule a (work::rest) c

def requests (work : List Usize) : Nat := (work.filter (fun x => x.val != 0)).length

theorem Schedule.grants {a b : Driver} {work : List Usize} (ran : Schedule a work b) :
    Grants a (requests work) b := by
  induction ran with
  | stop => exact .stop _
  | @more a b c work out rest call _ ih =>
    have cost : requests (work :: rest) = (if work.val = 0 then 0 else 1) + requests rest := by
      by_cases z : work.val = 0 <;> simp [requests, z, Nat.add_comm]
    rw [cost]
    exact .more call ih

theorem finite_schedule (init : Component.Started ctx raw query tape s) (room : Room s)
    (work : List Usize) : ∃ d, Schedule (.Component s) work d := by
  suffices ∀ t k, Component.Run s k t → ∃ d, Schedule (.Component t) work d by
    exact this s 0 (.stop s)
  induction work with
  | nil => exact fun t _ _ => ⟨_, .stop _⟩
  | cons grant rest ih =>
    intro t k ran
    obtain ⟨out, d, call⟩ := finite_service init room (component_run ran) grant
    obtain ⟨u, rfl, inner⟩ := component_call call
    obtain ⟨last, trace⟩ := ih u _ (ran.append (.more inner (.stop _)))
    exact ⟨last, .more call trace⟩

theorem finite_termination (init : Component.Started ctx raw query tape s) (room : Room s)
    (work : List Usize) (enough : Closure.limit (inputOf s) ≤ requests work) :
    (∃ d, Schedule (.Component s) work d) ∧
    ∀ d, Schedule (.Component s) work d →
      Complete d ∧ pairs ctx raw d = (sourceProgram raw).pairs (sourceRel query) :=
  ⟨finite_schedule init room work, fun _ ran => finite_deadline init room ran.grants enough⟩

end RwLogVerified.Live
