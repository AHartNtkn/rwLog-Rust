import RwLogVerified.ComponentResources
import RwLogVerified.DemandExhausted

/-! Consumer-specific replay through arbitrary component call boundaries.
A request and its premise can be observed on independent prefixes. -/
namespace RwLogVerified.Component

open Aeneas Aeneas.Std rwlog_certificate rwlog_driver
open SourceCertificate (RawExpr RawProgram)
open Factor (Context InputAt reader)
open Closure
open rwlog_driver.demand (Job)

variable {ctx : Context} {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {s a t : State} {spent extra : Nat} {i x y m : Usize} {k : Key} {r : Resume}

def facts (s : State) : Facts := present (width (inputOf s)) s.tables.store

/-- Existing listeners keep their slots. Once a key is known, new readers
resume directly and the listener list for that key can no longer change. -/
structure Live (a t : State) : Prop where
  jobs : ∀ {j}, posted a.tables j → posted t.tables j
  answers : ∀ {k}, known (inputOf a) a.tables k → known (inputOf t) t.tables k
  listeners : ∀ {k n r}, waiting (inputOf a) a.tables k n r → waiting (inputOf t) t.tables k n r
  fixed : ∀ {k n r}, known (inputOf a) a.tables k →
    waiting (inputOf t) t.tables k n r → waiting (inputOf a) a.tables k n r

private theorem live_step {b : State} {work : Usize} {out : Report}
    (call : step a work = .ok (out,b)) (good : Good ctx raw tape (inputOf a) a.tables) :
    Live a b := by
  have tr := step_transition call
  rw [← tr.stable] at good
  by_cases idle : out.reference.spent.val = 0
  · constructor <;> rw [tr.idle idle] <;> try rw [tr.stable]
    all_goals intros; assumption
  obtain ⟨_, ran, tick⟩ := Closure.step_total (reader := reader) (extent := extent)
    (source := b.gate) good.selected good.ready (RelationalSource.plan_record_exact (gateOf b)) rfl rfl rfl
  cases Result.ok_injective (ran.symm.trans (tr.progress idle).2)
  refine ⟨tick.posted, ?_, ?_, ?_⟩
  · rw [← tr.stable]
    exact tick.known
  · rw [← tr.stable]
    exact tick.waiting
  · rw [← tr.stable]
    exact fun hit => (tick.waiting_iff hit).mp

private theorem suffix_live (run : Run a extra t) (valid : InputAt ctx raw query tape (inputOf a))
    (good : Good ctx raw tape (inputOf a) a.tables) : Live a t := by
  induction run with
  | stop => constructor <;> intros <;> assumption
  | @more a b t work out _ call _ ih =>
    have first := live_step call good
    obtain ⟨valid', good', _⟩ := (Run.more call (.stop b)).keeps valid good
    have later := ih valid' good'
    exact ⟨fun h => later.jobs (first.jobs h), fun h => later.answers (first.answers h),
      fun h => later.listeners (first.listeners h),
      fun hit h => first.fixed hit (later.fixed (first.answers hit) h)⟩

theorem Started.live (init : Started ctx raw query tape s)
    (before : Run s spent a) (after : Run a extra t) : Live a t := by
  obtain ⟨valid, good, _⟩ := init.keeps before
  exact suffix_live after valid good

theorem Started.retains (init : Started ctx raw query tape s)
    (before : Run s spent a) (after : Run a extra t) (hit : facts a i x y) : facts t i x y :=
  (init.live before after).answers (k := (i,x,y)) hit

theorem Started.retains_job (init : Started ctx raw query tape s)
    (before : Run s spent a) (after : Run a extra t) {j : Job} (ask : posted a.tables j) :
    posted t.tables j := (init.live before after).jobs ask

/-- A prefix of the actual run from the admitted state to the final state. -/
def Seen (s t : State) (P : State → Prop) :=
  ∃ a spent extra, Run s spent a ∧ Run a extra t ∧ P a

def replay (s t : State) : Facts := fun i x y => Seen s t (fun a => facts a i x y)

theorem Started.replay_eq (init : Started ctx raw query tape s) (run : Run s spent t) :
    replay s t = facts t := by
  funext i x y
  apply propext
  constructor
  · rintro ⟨_, _, _, before, after, hit⟩
    exact init.retains before after hit
  · exact fun hit => ⟨t, spent, 0, run, .stop t, hit⟩

private theorem exhausted (init : Started ctx raw query tape s) (run : Run s spent t)
    (done : t.tables.closed = true) : Exhausted (inputOf t) t.tables := by
  have good := (init.keeps run).2.1
  exact good.history.exhausted (good.cost.closed.mp done)

/-- Every posted continuation for a known premise runs by exhaustion,
whether the fact arrived before the subscription or after it. -/
theorem Started.subscription_replay (init : Started ctx raw query tape s) (run : Run s spent t)
    (done : t.tables.closed = true)
    (ask : Seen s t fun a => posted a.tables (.Need k (some r)))
    (hit : Seen s t fun a => known (inputOf a) a.tables k) :
    posted t.tables (resume r) ∧ Outcome (inputOf t) t.tables (resume r) := by
  obtain ⟨_, _, _, a₁, a₂, sub⟩ := ask
  obtain ⟨_, _, _, b₁, b₂, yes⟩ := hit
  have ex := exhausted init run done
  have dispatched := ex.resume (init.retains_job a₁ a₂ sub) ((init.live b₁ b₂).answers yes)
  exact ⟨dispatched, ex.done _ dispatched⟩

/-- Distinct continuation identities can share a premise. Each retains its own
head and optional second premise, with independent observation times. -/
theorem Started.subscription_family {ι : Type*} (init : Started ctx raw query tape s)
    (run : Run s spent t) (done : t.tables.closed = true) (key : ι → Key) (consumer : ι → Resume)
    (asks : ∀ i, Seen s t fun a => posted a.tables (.Need (key i) (some (consumer i)))) :
    ∀ i, Seen s t (fun a => known (inputOf a) a.tables (key i)) →
      posted t.tables (resume (consumer i)) ∧ Outcome (inputOf t) t.tables (resume (consumer i)) :=
  fun i => init.subscription_replay run done (asks i)

/-- The first delivery registers the other premise. Even if that other fact
was already present, the continuation emits the original head. -/
theorem Started.join_replay {head left right : Key} (init : Started ctx raw query tape s)
    (run : Run s spent t) (done : t.tables.closed = true)
    (ask : Seen s t fun a => posted a.tables (demandRule head left (some right)))
    (first : Seen s t fun a => known (inputOf a) a.tables left)
    (second : Seen s t fun a => known (inputOf a) a.tables right) :
    posted t.tables (demandRule head right none) ∧ posted t.tables (.Emit head) ∧
      known (inputOf t) t.tables head := by
  have next : posted t.tables (demandRule head right none) :=
    (init.subscription_replay (r := (head, some right)) run done ask first).1
  exact ⟨next, init.subscription_replay (r := (head, none)) run done
    ⟨t, spent, 0, run, .stop t, next⟩ second⟩

/-- Every enabled rule of a requested demand is reflected in the closed table. -/
theorem Started.late_read (init : Started ctx raw query tape s) (run : Run s spent t)
    (done : t.tables.closed = true) {rec : RelationalSource.Record}
    (demand : Seen s t fun a => requested a.tables i x y)
    (read : recordAt (inputOf t) i = some rec) (middle : m.val < width (inputOf t))
    (hit : trigger (inputOf t) (replay s t) rec x y m) : facts t i x y := by
  obtain ⟨_, _, _, before, after, ask⟩ := demand
  have requestedNow : requested t.tables i x y := init.retains_job before after ask
  rw [init.replay_eq run] at hit
  exact ((exhausted init run done).closed i x y rec requestedNow read m middle).2 hit

end RwLogVerified.Component
