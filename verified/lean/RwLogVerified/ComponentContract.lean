import RwLogVerified.ComponentResources
import RwLogVerified.ComponentRead
import RwLogVerified.ComponentGrants
import RwLogVerified.GateFinite

/-! Execution and exact public denotation of the recursive component.
No progress premise on a second evaluator is needed. -/
namespace RwLogVerified.Component

open Aeneas Aeneas.Std Result RwLog rwlog_certificate rwlog_driver
open SourceCertificate (RawProgram RawExpr sourceRel)
open DirectReference (sourceProgram PublicContract GateRoom)
open Factor (Context InputAt)
open Closure

variable {ctx : Context} {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {s t : State} {spent : Nat}

theorem Run.budget (run : Run s spent t) : Gate.BudgetRun (gateOf s) spent (gateOf t) := by
  induction run with
  | stop => exact .stop _
  | more call _ ih =>
    obtain ⟨_, served⟩ := (step_transition call).served
    exact .more served ih

theorem Run.append {u : State} {extra : Nat} (first : Run s spent t) (next : Run t extra u) :
    Run s (spent + extra) u := by
  induction first with
  | stop => simpa using next
  | more call _ ih => rw [Nat.add_assoc]; exact .more call (ih next)

theorem Run.keeps (run : Run s spent t) (valid : InputAt ctx raw query tape (inputOf s))
    (bounds : Bounds (inputOf s) s.tables) (ok : Good ctx raw tape (inputOf s) s.tables) :
    InputAt ctx raw query tape (inputOf t) ∧ Bounds (inputOf t) t.tables ∧
      Good ctx raw tape (inputOf t) t.tables := by
  induction run with
  | stop => exact ⟨valid, bounds, ok⟩
  | @more s m t work out _ call _ ih =>
    have a := step_transition call
    rw [← a.stable] at valid bounds ok
    by_cases idle : out.reference.spent.val = 0
    · rw [← a.idle idle] at bounds ok
      exact ih valid bounds ok
    obtain ⟨tables, ran, tick⟩ := Closure.step_total (reader := Factor.reader) (extent := extent)
      (source := m.gate) bounds (RelationalSource.plan_record_exact (gateOf m)) rfl rfl rfl
    cases Result.ok_injective (ran.symm.trans (a.progress idle).2)
    exact ih valid (tick_bounds bounds tick) (tick_good valid ok bounds tick)

theorem Started.exact (init : Started ctx raw query tape s) (run : Run s spent t)
    (done : t.tables.closed = true) :
    relation ctx (present (width (inputOf t)) t.tables.store) (inputOf t).root =
      (sourceProgram raw).pairs (sourceRel query) := by
  obtain ⟨valid, _, good⟩ := run.keeps init.valid (init_bounds init.empty) (init_good init.empty)
  exact good_exact valid good done

theorem Started.native (init : Started ctx raw query tape s) (room : Room s)
    (run : Run s spent t) : DirectReference.RoomForSteps (gateOf s).reference spent := by
  intro _ _ _ ran ready used
  exact room.1 ran ready (used.trans (init.resources run).1)

theorem valid_status (init : Started ctx raw query tape s) (room : Room s)
    (run : Run s spent t) :
    (gateOf t).status = .Pending ∨ (gateOf t).status = .Complete :=
  (Gate.finite_read init.checked init.formed run.budget (init.native room run)).2.1

theorem Started.sound (init : Started ctx raw query tape s) (room : Room s)
    (run : Run s spent t) : pairs ctx raw t ⊆ (sourceProgram raw).pairs (sourceRel query) := by
  rintro point (prior | ⟨done, member⟩)
  · exact (Gate.finite_read init.checked init.formed run.budget (init.native room run)).1 prior
  · exact init.exact run done ▸ member

theorem Started.completeReport (init : Started ctx raw query tape s) (room : Room s)
    (run : Run s spent t) (done : Complete t) :
    pairs ctx raw t = (sourceProgram raw).pairs (sourceRel query) := by
  apply Set.Subset.antisymm (init.sound room run)
  intro point member
  rcases done with closed | gateDone
  · exact .inr ⟨closed, (init.exact run closed).symm ▸ member⟩
  · have obs := Gate.finite_read init.checked init.formed run.budget (init.native room run)
    exact .inl ((obs.2.2 gateDone).1.symm ▸ member)

theorem Started.executable (init : Started ctx raw query tape s) (room : Room s)
    (run : Run s spent t) (openRoot : ¬ Complete t) :
    ∃ out u, step t 1#usize = .ok (out, u) := by
  have live := (valid_status init room run).resolve_right (fun h => openRoot (.inr h))
  have bounds := (run.keeps init.valid (init_bounds init.empty) (init_good init.empty)).2.1
  have space : (gateOf t).published.val.length < Usize.max := by
    have available := run.row_bound
    rw [init.checked.empty, List.length_nil, Nat.zero_add] at available
    have fewer : spent < limit (inputOf s) := by
      exact Nat.lt_of_not_ge (fun enough => openRoot (.inl ((init.resources run).2.2 enough)))
    exact lt_of_le_of_lt available (lt_of_lt_of_le fewer room.2)
  exact unit_total bounds (Bool.eq_false_iff.mpr (fun h => openRoot (.inl h)))
    (Gate.unit_total init.checked (init.native room run) space run.budget live true)

theorem Started.reach (init : Started ctx raw query tape s) (room : Room s)
    (required : Nat) : ∃ t credits, Run s credits t ∧ (Complete t ∨ required ≤ credits) := by
  induction required with
  | zero => exact ⟨_, _, .stop _, .inr le_rfl⟩
  | succ n ih =>
    obtain ⟨t, used, ran, reached⟩ := ih
    by_cases done : Complete t
    · exact ⟨_, _, ran, .inl done⟩
    obtain ⟨out, u, call⟩ := init.executable room ran done
    have trace := ran.append (.more call (.stop u))
    refine ⟨_, _, trace, ?_⟩
    rcases (step_transition call).paid (by decide)
        (Bool.eq_false_iff.mpr (fun h => done (.inl h))) with paid | terminal
    · have enough := reached.resolve_left done
      exact .inr (by omega)
    · exact .inl (.inr ((valid_status init room trace).resolve_left terminal))

theorem Started.finish (init : Started ctx raw query tape s) (room : Room s) :
    ∃ t credits, Run s credits t ∧ Complete t ∧ credits ≤ limit (inputOf s) ∧
      t.tables.store.bits.val.length ≤ capacity (inputOf s) ∧
      pairs ctx raw t = (sourceProgram raw).pairs (sourceRel query) := by
  obtain ⟨t, n, ran, done⟩ := init.reach room (limit (inputOf s))
  obtain ⟨bound, size, exactAt⟩ := init.resources ran
  have finished : Complete t := done.elim id (fun enough => .inl (exactAt enough))
  exact ⟨_, _, ran, finished, bound, size, init.completeReport room ran finished⟩

theorem Started.public_contract (init : Started ctx raw query tape s) (room : Room s) :
    PublicContract (sourceProgram raw) (sourceRel query) Run (pairs ctx raw) Complete s := by
  have wf := init.formed
  refine ⟨wf, fun run => init.sound room run, ?_, fun run => init.completeReport room run,
    fun _ => ⟨limit (inputOf s), fun run enough => .inl ((init.resources run).2.2 enough)⟩, ?_⟩
  · intro n
    refine ⟨limit (inputOf s), ?_⟩
    intro t k ran enough
    rw [init.completeReport room ran (.inl ((init.resources ran).2.2 enough))]
    exact Optimized.EpochTrace.runtime.emittedPairs_subset Optimized.EpochTrace.sound wf n
  rw [Optimized.EpochTrace.allEmittedPairs_eq_pairs wf]
  ext point
  constructor
  · rintro ⟨t, n, run, member⟩
    exact init.sound room run member
  · intro member
    obtain ⟨t, n, ran, _, _, _, exactAt⟩ := init.finish room
    exact ⟨_, _, ran, exactAt.symm ▸ member⟩

theorem Started.deadline (init : Started ctx raw query tape s) (room : Room s)
    (calls : Grants s spent t) (enough : limit (inputOf s) ≤ spent) :
    Complete t ∧ pairs ctx raw t = (sourceProgram raw).pairs (sourceRel query) := by
  obtain ⟨_, run, paid⟩ := calls.accounted
  have done : Complete t := by
    by_contra active
    have live := (valid_status init room run).resolve_right (fun h => active (.inr h))
    have cost := paid (Bool.eq_false_iff.mpr (fun h => active (.inl h))) live
    exact active (.inl ((init.resources run).2.2 (enough.trans cost)))
  exact ⟨done, init.completeReport room run done⟩

end RwLogVerified.Component
