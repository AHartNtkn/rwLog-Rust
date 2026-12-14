import RwLogVerified.RuntimeContract
import RwLogVerified.ComponentExample

/-! A grounded source layout selects the terminating implementation even
when every pinned round leaves a recursive obligation. -/
namespace RwLogVerified.Live

open Aeneas Aeneas.Std RwLog rwlog_certificate rwlog_driver Component
open SourceCertificate (RawProgram RawExpr sourceRel)
open DirectReference (sourceProgram)
open Factor (Context InputAt)
open Closure (capacity limit nodes width)
open RecursiveExample (unseeded seeded query)

variable {ctx : Context} {raw : RawProgram} {tape : source.SourceTape}
    {s : State} {input : machine.Input}

theorem finite_nodes {q : RawExpr} {d : Driver} {spent : Nat}
    (init : Component.Started ctx raw q tape s)
    (run : Run (.Component s) spent d) :
    ∃ t, d = .Component t ∧ (t.tables.closed = true →
      ∀ {i e}, SourceCertificate.ExprAt tape i e →
        Closure.relation ctx (Closure.present (width (inputOf t)) t.tables.store) i =
          (sourceProgram raw).pairs (sourceRel e)) := by
  obtain ⟨t, rfl, ran⟩ := run.component
  obtain ⟨valid, _, good⟩ := ran.keeps init.valid
    (Closure.init_bounds init.empty) (Closure.init_good init.empty)
  exact ⟨t, rfl, fun done _ _ atNode =>
    Closure.closed_at valid good.sound (good.completed done).2.2.2 atNode⟩

/-- At the published index, lookup decides semantic membership without
materializing the relation. The handles refer to the startup term DAG. -/
theorem finite_membership {q : RawExpr} {t : State} {spent : Nat}
    {x y : Usize} {left right : GTerm}
    (init : Component.Started ctx raw q tape s)
    (run : Run (.Component s) spent (.Component t))
    (done : t.tables.closed = true)
    (lhs : Factor.Ground ctx x left) (rhs : Factor.Ground ctx y right) :
    entry (.Component t) (gateOf t).published.len (gateOf t).published.len = .ok .Relation ∧
    ∃ (w : Usize) (hit : Bool), (inputOf t).terms.len + 1#usize = Result.ok w ∧
      w.val = width (inputOf t) ∧ t.tables.store.has w (inputOf t).root x y = .ok hit ∧
      (hit = true ↔ (left, right) ∈ (sourceProgram raw).pairs (sourceRel q)) := by
  obtain ⟨u, same, actual⟩ := run.component
  cases same
  have stable : inputOf t = inputOf s := by
    clear run done init
    induction actual with
    | stop => rfl
    | more call _ ih => exact ih.trans (step_transition call).stable
  have good := (actual.keeps init.valid (Closure.init_bounds init.empty)
    (Closure.init_good init.empty)).2.2
  exact ⟨by simp [Component.entry_exact, done], has_exact init stable good done lhs rhs⟩

def Outruns (ctx : Context) (raw : RawProgram) (s : State) (answer : PRel)
    (credits cells : Nat) : Prop :=
  ¬Epoch1.Reference.Terminates (Epoch1.ofProgram (sourceProgram raw)) (Epoch1.ofRel (sourceRel query)) ∧
  (Room s → ∃ t n, Run (.Component s) n (.Component t) ∧ n ≤ credits ∧
    (gateOf t).status = .Pending ∧ t.tables.closed = true ∧
    t.tables.store.bits.val.length ≤ cells ∧
    entry (.Component t) (gateOf t).published.len (gateOf t).published.len = .ok .Relation ∧
    pairs ctx raw (.Component t) = answer ∧
    Closure.relation ctx (Closure.present (width (inputOf t)) t.tables.store) (inputOf t).root = answer)

theorem outruns (init : Component.Started ctx raw query tape s)
    (diverges : ¬Epoch1.Reference.Terminates (Epoch1.ofProgram (sourceProgram raw))
      (Epoch1.ofRel (sourceRel query))) :
    Outruns ctx raw s ((sourceProgram raw).pairs (sourceRel query))
      (limit (inputOf s)) (capacity (inputOf s)) := by
  refine ⟨diverges, fun room => ?_⟩
  obtain ⟨t, n, actual, finished, work, size, den⟩ := init.finish room
  have obs := Gate.finite_read init.checked init.formed actual.budget (init.native room actual)
  have pending := obs.2.1.resolve_right (fun done => diverges (obs.2.2 done).2)
  have done := finished.resolve_right (fun h => by rw [pending] at h; cases h)
  refine ⟨t, n, component_run actual, work, pending, done, size, ?_, den, init.exact actual done⟩
  simp [Component.entry_exact, done]

variable {Reader : Type} {view : source.NameBytes Reader} {reader' : Reader}
    {Names : Type} {index : rwlog_graph.source_structure.DefinitionNames Names} {before after : Names}
    {claims : gate.SourceClaims} {admitted : gate.AdmittedSource} {structureAt : gate.CheckedStructure}
    {pending : gate.PendingStartup} {work left : Usize}
    {witness : Option (rwlog_certificate.rwlog_sorts.sort_wellformed.OwnedCertificate ×
      rwlog_certificate.rwlog_sorts.sort_wellformed.Limits)}

theorem finite_start {q : RawExpr}
    (bytesAt : SourceCertificate.NameBytesAt view reader')
    (structureRun : gate.check_structure index raw q before = .ok (.Ok structureAt, after))
    (pendingRun : gate.Query.start_with_names view reader' structureAt input claims work =
      .ok (.Ok (some pending), left))
    (finished : pending.finish witness = .ok (.Ok admitted))
    (selection : ∀ ctx, InputAt ctx raw q (Gate.inputTape input claims) input → Selected input) :
    ∃ ctx s, start ⟨admitted⟩ = .ok (.Component s) ∧
      Component.Started ctx raw q (Gate.inputTape input claims) s ∧ inputOf s = input := by
  obtain ⟨formed, sourceRun⟩ := Gate.startup_checked_well_formed bytesAt structureRun pendingRun finished
  obtain ⟨_, _, _, same, _⟩ := Gate.start_source bytesAt sourceRun
  obtain ⟨spell, checked⟩ := DirectReference.checked_gate_start bytesAt sourceRun
  obtain ⟨ctx, rfl, valid⟩ := Factor.start_input bytesAt structureRun pendingRun finished checked
  have selected : Selected admitted.protected.reference.input := by
    rw [same] at valid ⊢
    exact selection ctx valid
  obtain ⟨flag, chosen, criterion⟩ := dispatch ⟨admitted⟩
  obtain rfl := criterion.mpr selected
  obtain ⟨tables, empty⟩ : ∃ tables, closure.Tables.new = .ok tables := by
    simp [closure.Tables.new, closure.Store.new]
  refine ⟨ctx, ⟨⟨admitted⟩,tables⟩, ?_, ⟨valid, checked, selected, empty, formed⟩, same⟩
  simp [start, runtime.Runtime.start, chosen, empty]

theorem unseeded_public
    (bytesAt : SourceCertificate.NameBytesAt view reader')
    (structureRun : gate.check_structure index unseeded query before = .ok (.Ok structureAt, after))
    (pendingRun : gate.Query.start_with_names view reader' structureAt input claims work =
      .ok (.Ok (some pending), left))
    (finished : pending.finish witness = .ok (.Ok admitted))
    (size : nodes input = 3) (terms : width input = 1)
    (bodies : input.bodies.val = [0#usize, 1#usize]) (root : input.root = 2#usize) :
    ∃ ctx s, start ⟨admitted⟩ = .ok (.Component s) ∧
      Outruns ctx unseeded s ∅ 15 3 := by
  obtain ⟨ctx, s, ran, init, same⟩ := finite_start bytesAt structureRun pendingRun finished
    (fun _ valid => Component.unseeded_selected valid size terms bodies root)
  have result := outruns init RecursiveExample.unseeded_diverges
  rw [RecursiveExample.unseeded_exact, same, limit, Closure.period, capacity, size, terms] at result
  exact ⟨ctx, s, ran, result⟩

theorem seeded_public
    (bytesAt : SourceCertificate.NameBytesAt view reader')
    (structureRun : gate.check_structure index seeded query before = .ok (.Ok structureAt, after))
    (pendingRun : gate.Query.start_with_names view reader' structureAt input claims work =
      .ok (.Ok (some pending), left))
    (finished : pending.finish witness = .ok (.Ok admitted))
    (size : nodes input = 4) (terms : width input = 3)
    (bodies : input.bodies.val = [2#usize]) (root : input.root = 3#usize) :
    ∃ ctx s, start ⟨admitted⟩ = .ok (.Component s) ∧
      Outruns ctx seeded s {(.sym "a", .sym "b")} 4032 36 := by
  obtain ⟨ctx, s, ran, init, same⟩ := finite_start bytesAt structureRun pendingRun finished
    (fun _ valid => Component.seeded_selected valid size terms bodies root)
  have result := outruns init RecursiveExample.seeded_diverges
  rw [RecursiveExample.seeded_exact, same, limit, Closure.period, capacity, size, terms] at result
  exact ⟨ctx, s, ran, result⟩

end RwLogVerified.Live
