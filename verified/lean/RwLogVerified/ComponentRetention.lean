import RwLogVerified.ComponentContract

/-! A read of the final component observes exactly the accumulated answers of its
producers. Each premise of a join may have arrived on a different prefix. -/
namespace RwLogVerified.Component

open Aeneas Aeneas.Std rwlog_certificate rwlog_driver
open SourceCertificate (RawExpr RawProgram)
open Factor (Context reader)
open Closure

variable {ctx : Context} {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {s a t : State} {spent extra : Nat} {i x y m : Usize}

def facts (s : State) : Facts := present (width (inputOf s)) s.tables.store

private theorem tick_retains {input : machine.Input} {u v : closure.Tables}
    (tick : Tick input u v) (hit : present (width input) u.store i x y) :
    present (width input) v.store i x y := by
  cases tick with
  | idle | reject => exact hit
  | grow _ _ _ pushed =>
    obtain ⟨left, right, found⟩ := hit
    refine ⟨left, right, ?_⟩
    dsimp only
    rw [pushed, List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).choose]
    exact found
  | visit _ _ _ _ _ _ effect saved _ _ =>
    rw [saved]
    rcases effect with ⟨_, same, _⟩ | ⟨_, _, _, _, added⟩
    · exact same.symm ▸ hit
    · exact (added i x y).mpr (.inl hit)

private theorem suffix_retains (run : Run a extra t) (bounds : Bounds (inputOf a) a.tables)
    (hit : facts a i x y) : facts t i x y := by
  induction run with
  | stop => exact hit
  | @more a b t work out _ call _ ih =>
    have tr := step_transition call
    unfold facts at hit
    rw [← tr.stable] at hit bounds
    by_cases idle : out.reference.spent.val = 0
    · rw [← tr.idle idle] at bounds hit
      exact ih bounds hit
    obtain ⟨tables, ran, tick⟩ := Closure.step_total (reader := reader) (extent := extent)
      (source := b.gate) bounds (RelationalSource.plan_record_exact (gateOf b)) rfl rfl rfl
    cases Result.ok_injective (ran.symm.trans (tr.progress idle).2)
    exact ih (tick_bounds bounds tick) (tick_retains tick hit)

theorem Started.retains (init : Started ctx raw query tape s)
    (before : Run s spent a) (after : Run a extra t) (hit : facts a i x y) : facts t i x y :=
  suffix_retains after (before.keeps init.valid (init_bounds init.empty)
    (init_good init.empty)).2.1 hit

/-- All facts available to a consumer that reads each producer as it advances. -/
def replay (s t : State) : Facts :=
  fun i x y => ∃ a spent extra, Run s spent a ∧ Run a extra t ∧ facts a i x y

theorem Started.replay_eq (init : Started ctx raw query tape s) (run : Run s spent t) :
    replay s t = facts t := by
  funext i x y
  apply propext
  constructor
  · rintro ⟨_, _, _, before, after, hit⟩
    exact init.retains before after hit
  · exact fun hit => ⟨t, spent, 0, run, .stop t, hit⟩

/-- A closed table has already applied every rule justified by earlier reads,
including both inputs of a composition and the body of a named call. -/
theorem Started.late_read (init : Started ctx raw query tape s) (run : Run s spent t)
    (done : t.tables.closed = true) {r : RelationalSource.Record}
    (read : recordAt (inputOf t) i = some r)
    (left : x.val < width (inputOf t)) (right : y.val < width (inputOf t))
    (middle : m.val < width (inputOf t)) (hit : fires (replay s t) r x y m) :
    facts t i x y := by
  have place : i.val < (inputOf t).instructions.val.length := by
    by_contra bad
    simp [recordAt, List.getElem?_eq_none (Nat.le_of_not_gt bad)] at read
  have ok := (run.keeps init.valid (init_bounds init.empty) (init_good init.empty)).2.2
  obtain ⟨_, got, _, applyRule⟩ := (ok.completed done).2.2.2 i place
  cases Option.some.inj (got.symm.trans read)
  rw [init.replay_eq run] at hit
  exact applyRule x y m (Nat.le_of_lt_succ left) (Nat.le_of_lt_succ right)
    (Nat.le_of_lt_succ middle) hit

end RwLogVerified.Component
