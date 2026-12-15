import RwLogVerified.LiveReplay
import RwLogVerified.RuntimeExamples

/-! Public schedules for restricted and unrestricted calls to the same recursive producer. -/
namespace RwLogVerified.Live

open Aeneas Aeneas.Std RwLog rwlog_certificate rwlog_driver Component
open DemandExample (program producer query z tower Layout)

variable {Reader : Type} {view : source.NameBytes Reader} {reader' : Reader}
    {Names : Type} {index : rwlog_graph.source_structure.DefinitionNames Names} {before after : Names}
    {input : machine.Input} {claims : gate.SourceClaims} {admitted : gate.AdmittedSource}
    {structureAt : gate.CheckedStructure} {pending : gate.PendingStartup} {work left : Usize}
    {witness : Option (rwlog_certificate.rwlog_sorts.sort_wellformed.OwnedCertificate ×
      rwlog_certificate.rwlog_sorts.sort_wellformed.Limits)}

/-- Every budget list executes. With enough positive requests, the consumer
has its own complete answer even though the unrestricted producer is infinite. -/
theorem demand_public {sat : Bool} {depth : Nat} {target : Usize}
    (bytesAt : SourceCertificate.NameBytesAt view reader')
    (structureRun : gate.check_structure index program (query sat depth) before = .ok (.Ok structureAt, after))
    (pendingRun : gate.Query.start_with_names view reader' structureAt input claims work =
      .ok (.Ok (some pending), left))
    (finished : pending.finish witness = .ok (.Ok admitted))
    (shape : Layout input target) (fits : 32 * Closure.period input ≤ Usize.max) :
    ∃ ctx s, start ⟨admitted⟩ = .ok (.Component s) ∧
      (Room s → ∀ budgets, (∃ d, Schedule (.Component s) budgets d) ∧
        ∀ d, Schedule (.Component s) budgets d → Closure.limit input ≤ requests budgets →
          Complete d ∧ (pairs ctx program d = if sat then {(z, tower (depth + 1))} else ∅) ∧
          ∃ t, d = .Component t ∧ (gateOf t).status = .Pending ∧ t.tables.closed = true ∧
            ∀ k r, Seen s t (fun a => Closure.posted a.tables (.Need k (some r))) →
              Seen s t (fun a => Closure.known (inputOf a) a.tables k) →
                Closure.posted t.tables (Closure.resume r) ∧
                  Closure.Outcome (inputOf t) t.tables (Closure.resume r)) := by
  obtain ⟨ctx, s, ran, init, same⟩ := finite_start bytesAt structureRun pendingRun finished
    (fun _ valid => DemandExample.selected valid shape fits)
  refine ⟨ctx, s, ran, fun room budgets => ⟨finite_schedule init room budgets, ?_⟩⟩
  intro d schedule enough
  rw [← same] at enough
  obtain ⟨t, rfl, pending, closed, result, replay⟩ :=
    replay_deadline init room (DemandExample.restricted_diverges sat depth) schedule enough
  exact ⟨Or.inl closed, result.trans (DemandExample.restricted_exact sat depth), t, rfl, pending, closed, replay⟩

private theorem general_grants {s : Factor.State} {d : Driver} {used : Nat}
    (run : Grants (.General s) used d) :
    ∃ t, d = .General t ∧ Factor.Grants s used t := by
  generalize atStart : runtime.Runtime.General s = initial at run
  induction run generalizing s with
  | stop => exact ⟨s, atStart.symm, .stop _⟩
  | more call _ ih =>
    rw [← atStart] at call
    obtain ⟨middle, atMiddle, taken⟩ := general_call call
    obtain ⟨t, final, remaining⟩ := ih atMiddle.symm
    exact ⟨t, final, .more taken remaining⟩

/-- For each depth, every successful public schedule with sufficiently many
positive requests represents the corresponding pair. This requires no
assumption of totality of the relational cursor. -/
theorem producer_public
    (bytesAt : SourceCertificate.NameBytesAt view reader')
    (structureRun : gate.check_structure index program producer before = .ok (.Ok structureAt, after))
    (pendingRun : gate.Query.start_with_names view reader' structureAt input claims work =
      .ok (.Ok (some pending), left))
    (finished : pending.finish witness = .ok (.Ok admitted)) :
    ∃ ctx d, start ⟨admitted⟩ = .ok d ∧ (Resources d → ∀ n, ∃ threshold : Nat,
      ∀ {budgets t}, Schedule d budgets t → threshold ≤ requests budgets →
        (z, tower n) ∈ pairs ctx program t) := by
  obtain ⟨d, ran⟩ := start_total admitted
  obtain ⟨ctx, init, _⟩ := checked_start bytesAt structureRun pendingRun finished ran
  refine ⟨ctx, d, ran, ?_⟩
  intro room n
  have member := DemandExample.generated n
  cases d with
  | Component s =>
    refine ⟨Closure.limit (inputOf s), ?_⟩
    intro budgets t schedule enough
    rw [(finite_deadline init room schedule.grants enough).2]
    exact member
  | General s =>
    obtain ⟨threshold, covers⟩ := Factor.Started.complete init room _ member
    refine ⟨threshold, ?_⟩
    intro budgets t schedule enough
    obtain ⟨u, rfl, calls⟩ := general_grants schedule.grants
    obtain ⟨_, run, charged⟩ := calls.accounted
    change (z, tower n) ∈ Factor.pairs ctx program u
    by_cases done : Factor.Complete u
    · exact (Factor.Started.completeReport init room run done).symm ▸ member
    have openRoot := Factor.not_sealed (fun h => done (.inr h))
    have pending := (Factor.valid_status init room run.protected).resolve_right (fun h => done (.inl h))
    exact covers run (enough.trans (charged ⟨openRoot, pending⟩).2)

open DirectReference (sourceProgram CheckedGate publishedPairs RoomThrough RoomForSteps ObservedPrefix)

def protectedGate : Driver → gate.Query
  | .Component s => gateOf s
  | .General s => Factor.gateState s

theorem Run.projection {s t : Driver} {spent : Nat} (run : Run s spent t) :
    Gate.BudgetRun (protectedGate s) spent (protectedGate t) := by
  cases s with
  | Component s =>
    obtain ⟨_, rfl, trace⟩ := run.component
    exact trace.budget
  | General s =>
    obtain ⟨_, rfl, trace⟩ := run.general
    exact trace.protected

/-- Space for the native computation and the handles for a single prefix.
No requirement is imposed on publication in any future round. -/
def PrefixRoom (ctx : Factor.Context) (q : gate.Query) (fuel : Nat) : Prop :=
  RoomThrough q.reference (q.reference.depth.val + fuel) ∧
  ∀ {steps rows status target}, Gate.ReferenceRun q.reference steps rows status target →
    ∀ {last}, ObservedPrefix program producer ctx.spell q.reference target status rows fuel last steps →
      q.published.val.length + rows.length + 1 ≤ Usize.max

/-- Each tower has a finite witnessing prefix. Once that prefix fits, it is
covered by every sufficiently charged successful trace with space through
its own spent budget. The bound is on spent slots, including graph slots. -/
theorem producer_prefix
    (bytesAt : SourceCertificate.NameBytesAt view reader')
    (structureRun : gate.check_structure index program producer before = .ok (.Ok structureAt, after))
    (pendingRun : gate.Query.start_with_names view reader' structureAt input claims work =
      .ok (.Ok (some pending), left))
    (finished : pending.finish witness = .ok (.Ok admitted)) :
    ∃ ctx d, start ⟨admitted⟩ = .ok d ∧ ∀ n, ∃ fuel, PrefixRoom ctx (protectedGate d) fuel →
      ∃ threshold : Nat, ∀ {spent t}, Run d spent t → threshold ≤ spent →
        RoomForSteps (protectedGate d).reference spent → (z, tower n) ∈ pairs ctx program t := by
  obtain ⟨d, ran⟩ := start_total admitted
  obtain ⟨ctx, init, _⟩ := checked_start bytesAt structureRun pendingRun finished ran
  have checked : CheckedGate program producer (Gate.inputTape input claims) ctx.spell (protectedGate d) := by
    cases d with
    | General s => exact Factor.Started.checked init
    | Component s => exact Component.Started.checked init
  refine ⟨ctx, d, ran, ?_⟩
  intro n
  obtain ⟨fuel, member⟩ := Set.mem_iUnion.mp (DemandExample.pinned_generated n)
  refine ⟨fuel, ?_⟩
  rintro ⟨native, publish⟩
  obtain ⟨first, needed, initial, covered⟩ :=
    DirectReference.reference_coverage_through checked fuel native publish
  refine ⟨2 * needed, ?_⟩
  intro spent t run enough room
  obtain ⟨credits, actual, within, charged⟩ := run.projection.to_public
  have debt := Gate.reservationDebt_le_one (protectedGate t).reservation
  have reached : needed ≤ credits := by omega
  obtain ⟨_, steps, _, status, _, _, plan, _, _, bound⟩ :=
    DirectReference.finish_protected_slots checked.accepted checked.input checked.bodies checked.root
      checked.distinct checked.initial checked.arena spent room
  obtain ⟨kept, observation⟩ := initial.compare_observations actual checked.pending plan
    (bound.imp_left (by omega)) reached
  have heap : DirectReference.LeafHeapExtends first.reference (protectedGate t).reference := by
    rcases observation with same | ⟨_, _, _, suffix, _⟩
    · rw [same.2.2]
      exact .refl _
    · exact suffix.heap_extends.2
  have present := DirectReference.publishedPairs_kept (before := first) (after := protectedGate t)
    kept heap (covered member)
  cases t <;> exact .inl present

end RwLogVerified.Live
