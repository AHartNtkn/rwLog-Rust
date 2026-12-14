import RwLogVerified.RuntimeTrace
import RwLogVerified.RuntimeStart
import RwLogVerified.ComponentContract

/-! Driver-level contracts for the actual extracted dispatch and advance. -/
namespace RwLogVerified.Live

open Aeneas Aeneas.Std RwLog rwlog_certificate rwlog_driver Component
open SourceCertificate (RawProgram RawExpr sourceRel)
open DirectReference (sourceProgram PublicContract)
open Factor (Context)
open Closure (capacity limit)

variable {ctx : Context} {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {s : State} {d : Driver} {spent : Nat}

def Resources : Driver → Prop
  | .Component state => Room state
  | .General q => DirectReference.GateRoom (Factor.gateState q)

theorem Started.public_contract (init : Started ctx raw query tape d) (room : Resources d)
    (general : ∀ q, d = .General q → Factor.CursorTotal q) :
    PublicContract (sourceProgram raw) (sourceRel query) Run (pairs ctx raw) Complete d := by
  cases d with
  | Component q =>
    have contract := Component.Started.public_contract init room
    refine ⟨contract.wellFormed, ?_, ?_, ?_, ?_, ?_⟩
    · intro after credits run
      obtain ⟨_, rfl, actual⟩ := run.component
      exact contract.sound actual
    · intro n
      obtain ⟨threshold, covers⟩ := contract.symbolic n
      refine ⟨threshold, ?_⟩
      intro after credits run enough
      obtain ⟨_, rfl, actual⟩ := run.component
      exact covers actual enough
    · intro after credits run done
      obtain ⟨_, rfl, actual⟩ := run.component
      exact contract.completeReport actual done
    · intro terminates
      obtain ⟨threshold, finishes⟩ := contract.preservesTermination terminates
      refine ⟨threshold, ?_⟩
      intro after credits run enough
      obtain ⟨_, rfl, actual⟩ := run.component
      exact finishes actual enough
    · rw [← contract.equivalent]
      ext point
      constructor
      · rintro ⟨t, k, run, member⟩
        obtain ⟨_, rfl, actual⟩ := run.component
        exact ⟨_, _, actual, member⟩
      · rintro ⟨t, k, run, member⟩
        exact ⟨_, _, component_run run, member⟩
  | General q =>
    have contract := Factor.Started.public_contract init room (general q rfl)
    refine ⟨contract.wellFormed, ?_, ?_, ?_, ?_, ?_⟩
    · intro after credits run
      obtain ⟨_, rfl, actual⟩ := run.general
      exact contract.sound actual
    · intro n
      obtain ⟨threshold, covers⟩ := contract.symbolic n
      refine ⟨threshold, ?_⟩
      intro after credits run enough
      obtain ⟨_, rfl, actual⟩ := run.general
      exact covers actual enough
    · intro after credits run done
      obtain ⟨_, rfl, actual⟩ := run.general
      exact contract.completeReport actual done
    · intro terminates
      obtain ⟨threshold, finishes⟩ := contract.preservesTermination terminates
      refine ⟨threshold, ?_⟩
      intro after credits run enough
      obtain ⟨_, rfl, actual⟩ := run.general
      exact finishes actual enough
    · rw [← contract.equivalent]
      ext point
      constructor
      · rintro ⟨t, k, run, member⟩
        obtain ⟨_, rfl, actual⟩ := run.general
        exact ⟨_, _, actual, member⟩
      · rintro ⟨t, k, run, member⟩
        exact ⟨_, _, general_run run, member⟩

theorem finite_contract (init : Component.Started ctx raw query tape s) (room : Room s) :
    PublicContract (sourceProgram raw) (sourceRel query) Run (pairs ctx raw) Complete (.Component s) :=
  Started.public_contract init room (by intro q h; cases h)

theorem finite_progress (init : Component.Started ctx raw query tape s) (room : Room s)
    (run : Run (.Component s) spent d) (openRoot : ¬ Complete d) :
    ∃ out next, advance d 1#usize = .ok (out, next) := by
  obtain ⟨t, rfl, actual⟩ := run.component
  obtain ⟨out, next, stepAt⟩ := init.executable room actual openRoot
  unfold Component.step at stepAt
  simp [advance, runtime.Runtime.advance, stepAt]

theorem finite_bounds (init : Component.Started ctx raw query tape s)
    (run : Run (.Component s) spent d) :
    ∃ t, d = .Component t ∧ spent ≤ limit (inputOf s) ∧
      t.tables.store.bits.val.length ≤ capacity (inputOf s) ∧
      (gateOf t).published.val.length ≤ spent ∧
      (limit (inputOf s) ≤ spent → t.tables.closed = true ∧
        Closure.relation ctx (Closure.present (Closure.width (inputOf t)) t.tables.store)
          (inputOf t).root = (sourceProgram raw).pairs (sourceRel query)) := by
  obtain ⟨t, rfl, actual⟩ := run.component
  obtain ⟨cost, cells, done⟩ := init.resources actual
  have rows := actual.row_bound
  rw [init.checked.empty, List.length_nil, Nat.zero_add] at rows
  exact ⟨_, rfl, cost, cells, rows, fun enough => ⟨done enough, init.exact actual (done enough)⟩⟩

/-- Positive requests with arbitrary budgets, including trailing and interleaved polls. -/
inductive Grants : Driver → Nat → Driver → Prop where
  | stop (s : Driver) : Grants s 0 s
  | more {s m t : Driver} {work : Usize} {out : Report} {count : Nat}
      (call : advance s work = .ok (out, m)) (rest : Grants m count t) :
      Grants s ((if work.val = 0 then 0 else 1) + count) t

theorem Grants.component (run : Grants (.Component s) spent d) :
    ∃ t, d = .Component t ∧ Component.Grants s spent t := by
  generalize atStart : runtime.Runtime.Component s = initial at run
  induction run generalizing s with
  | stop => exact ⟨s, atStart.symm, .stop _⟩
  | more call _ ih =>
    rw [← atStart] at call
    obtain ⟨middle, atMiddle, taken⟩ := component_call call
    obtain ⟨t, final, remaining⟩ := ih atMiddle.symm
    exact ⟨t, final, .more taken remaining⟩

theorem finite_deadline (init : Component.Started ctx raw query tape s) (room : Room s)
    (calls : Grants (.Component s) spent d) (enough : limit (inputOf s) ≤ spent) :
    Complete d ∧ pairs ctx raw d = (sourceProgram raw).pairs (sourceRel query) := by
  obtain ⟨t, rfl, actual⟩ := calls.component
  exact init.deadline room actual enough

end RwLogVerified.Live
