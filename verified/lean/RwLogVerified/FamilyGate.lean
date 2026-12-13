import RwLogVerified.DirectReference.Readout
import RwLogVerified.DirectReference.PublicContract
import RwLogVerified.FamilyCertificate
import RwLogVerified.DirectReference.ReferenceHeap
import RwLogVerified.PartialAdmission

/-! Observable events of the extracted public family gate. -/
namespace RwLogVerified.FamilyGate

open Aeneas Aeneas.Std Result rwlog_certificate
open SourceCertificate (returnedBind)

inductive Observation (before : query.Query) (work : Usize) (available : Bool) (out : gate.Advance)
    (after : query.Query) : Prop where
  | delegated {next : gate.Query} (waiting : before.exact = none)
      (executed : before.protected.advance work available = .ok (out, next))
      (kept : after = {before with «protected» := next, exact := none})
  | published {claim : family.FamilyClaim} {exact : query.PublishedFamily} {size : Usize}
      (waiting : before.exact = none) (active : 0 < work.val) (offered : before.family = some claim)
      (root : exact.root.val + 1 = claim.entries.val.length)
      (index : exact.index = before.protected.published.len)
      (emits : family.publication_size claim exact.root = .ok size)
      (endAt : exact.end.val = exact.index.val + size.val)
      (kept : after = {before with exact := some exact})
      (report : out = ⟨.Complete, 1#usize, exact.index, exact.end, 1#usize⟩)
  | settled {exact : query.PublishedFamily}
      (previous : before.exact = some exact) (kept : after = before)
      (report : out = ⟨.Complete, 0#usize, exact.end, exact.end, 0#usize⟩)

private theorem delegated {before after : query.Query} {work : Usize} {available : Bool} {out : gate.Advance}
    {finish : gate.Advance × gate.Query → Result (gate.Advance × query.Query)}
    (waiting : before.exact = none)
    (executed : Std.bind (before.protected.advance work available) finish = .ok (out, after))
    (keeps : ∀ report next, finish (report, next) =
      .ok (report, {before with «protected» := next, exact := none})) :
    Observation before work available out after := by
  obtain ⟨⟨report, next⟩, ran, returned⟩ := returnedBind executed
  rw [keeps] at returned
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
  exact .delegated waiting ran rfl

/-- The only source of an exact family publication is a stored checked family.
Otherwise the call runs the actual protected cursor or observes completion. -/
theorem observation {before after : query.Query} {work : Usize} {available : Bool} {out : gate.Advance}
    (executed : before.service work available = .ok (out, after)) : Observation before work available out after := by
  unfold query.Query.service at executed
  cases had : before.exact with
  | some exact =>
    simp only [had] at executed
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective executed)
    exact .settled had rfl rfl
  | none =>
    simp only [had] at executed
    by_cases active : 0#usize < work
    · simp only [active, ite_true, gate.Query.impl.status, bind_ok] at executed
      cases status : before.protected.status with
      | Complete =>
        simp only [status, bind_ok, Bool.false_eq_true, ite_false] at executed
        exact delegated had executed (by intro _ _; rfl)
      | Malformed =>
        simp only [status, bind_ok, Bool.false_eq_true, ite_false] at executed
        exact delegated had executed (by intro _ _; rfl)
      | Pending =>
        simp only [status, bind_ok, ite_true] at executed
        cases offered : before.family with
        | none =>
          simp only [offered] at executed
          exact delegated had executed (by intro _ _; simp [offered])
        | some claim =>
          simp only [offered, gate.Query.published_len, bind_ok, lift] at executed
          cases start : Usize.checked_sub claim.entries.len 1#usize with
          | none =>
            rw [start] at executed
            exact delegated had executed (by intro _ _; simp [offered])
          | some root =>
            simp only [start] at executed
            obtain ⟨size, emits, returned⟩ := returnedBind executed
            cases endAt : Usize.checked_add before.protected.published.len size with
            | none =>
              simp only [endAt] at returned
              exact delegated had returned (by intro _ _; simp [offered])
            | some stop =>
              simp only [endAt] at returned
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
              have fromLast := Usize.checked_sub_bv_spec claim.entries.len 1#usize
              have next := Usize.checked_add_bv_spec before.protected.published.len size
              rw [start] at fromLast
              rw [endAt] at next
              have last : root.val + 1 = claim.entries.val.length := by
                have lengthAt : claim.entries.len.val = claim.entries.val.length := rfl
                change 1 ≤ claim.entries.len.val ∧ _ at fromLast
                have exactRoot : root.val = claim.entries.len.val - 1 := fromLast.2.1
                omega
              exact .published (exact := ⟨root, before.protected.published.len, stop⟩)
                had (by scalar_tac) offered last rfl emits next.2.1 (by simp [offered]) rfl
    · simp only [active, ite_false] at executed
      exact delegated had executed (by intro _ _; rfl)

def scopeOf (state : query.Query) : ground.Scope :=
  ⟨state.protected.reference.input, state.automaton⟩

theorem created_family {base : gate.AdmittedSource} {started : query.Query}
    (created : query.Query.new base = .ok started) :
    started = ⟨base.protected, base.automaton, alloc.vec.Vec.new family.FamilyClaim,
      none, none, none, ⟨alloc.vec.Vec.new publication.Segment, 0#u128⟩⟩ := by
  simp only [query.Query.new, publication.Ledger.new, bind_ok] at created
  exact (Result.ok_injective created).symm

/-- The compiler history contains exactly the successful native batches
granted to one checked circuit. Only an unfinished history can advance. -/
inductive CompilerRun (input : machine.Input) (entries : Slice family.ClaimEntry) :
    Bool → family_spans.SpanCompiler → Prop where
  | start {compiler} (made : family_spans.SpanCompiler.new = .ok compiler) :
      CompilerRun input entries false compiler
  | advance {before after done slots} (previous : CompilerRun input entries false before)
      (executed : before.advance input entries slots = .ok (done, after)) :
      CompilerRun input entries done after

/-- Individual steps of the compiler, including all steps inside a granted
batch. This trace lets the arena proof check one operational rule at a time. -/
inductive CompilerTicks (input : machine.Input) (entries : Slice family.ClaimEntry) :
    Bool → family_spans.SpanCompiler → Prop where
  | start {compiler} (made : family_spans.SpanCompiler.new = .ok compiler) :
      CompilerTicks input entries false compiler
  | step {before after done} (previous : CompilerTicks input entries false before)
      (executed : before.step input entries = .ok (done, after)) :
      CompilerTicks input entries done after

private theorem advance_ticks {input : machine.Input} {entries : Slice family.ClaimEntry}
    {before after : family_spans.SpanCompiler} {done : Bool} {slots : Usize}
    (previous : CompilerTicks input entries false before)
    (executed : before.advance input entries slots = .ok (done, after)) :
    CompilerTicks input entries done after := by
  generalize budgetAt : slots.val = budget
  induction budget using Nat.strong_induction_on generalizing before slots with
  | h budget ih =>
    unfold family_spans.SpanCompiler.advance family_spans.SpanCompiler.advance_loop at executed
    rw [loop.eq_1] at executed
    obtain ⟨event, called, tail⟩ := returnedBind executed
    unfold family_spans.SpanCompiler.advance_loop.body at called
    dsimp only at called
    by_cases available : slots > 0#usize
    · simp only [available, ite_true] at called
      obtain ⟨remaining, charged, afterCharge⟩ := returnedBind called
      have decrement := UScalar.sub_equiv slots 1#usize
      rw [charged] at decrement
      have positive : slots.val = remaining.val + 1 := decrement.2.1
      obtain ⟨⟨finished, next⟩, serviced, continued⟩ := returnedBind afterCharge
      cases finished with
      | false =>
        obtain rfl := (Result.ok_injective continued).symm
        exact ih remaining.val (by omega) (.step previous serviced) tail rfl
      | true =>
        obtain rfl := (Result.ok_injective continued).symm
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective tail)
        exact .step previous serviced
    · simp only [available, ite_false] at called
      obtain rfl := (Result.ok_injective called).symm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective tail)
      exact previous

theorem CompilerRun.ticks {input : machine.Input} {entries : Slice family.ClaimEntry}
    {done : Bool} {compiler : family_spans.SpanCompiler}
    (run : CompilerRun input entries done compiler) : CompilerTicks input entries done compiler := by
  induction run with
  | start made => exact .start made
  | advance _ executed ih => exact advance_ticks ih executed

private def CompiledFamily (scope : ground.Scope) (claim : family.FamilyClaim) : Prop :=
  ∃ compiler, claim.arena = some compiler.arena ∧
    CompilerRun scope.input claim.entries.deref true compiler

private def AdmissionAt (scope : ground.Scope) : query.Admission → Prop
  | .Exact claim progress => FamilyCertificate.CheckedPrefix scope claim progress
  | .Compile claim compiler => FamilyCertificate.CheckedPrefix scope claim .Accepted ∧
      CompilerRun scope.input claim.entries.deref false compiler
  | .Partial snapshot progress => TableCheck.At scope snapshot progress

def Pipeline (scope : ground.Scope) (state : query.Query) : Prop :=
  (∀ claim, state.family = some claim →
    FamilyCertificate.CheckedPrefix scope claim .Accepted ∧ CompiledFamily scope claim) ∧
  (∀ offer, state.admission = some offer →
    state.family = none ∧ AdmissionAt scope offer) ∧
  (∀ claim ∈ state.partial.val, PartialAdmission.PartialAt scope claim)

theorem staged {before after : query.Query} {work : Usize} {proposal : Option query.Offer}
    (ran : before.stage work proposal = .ok after) :
    after = before ∨ ∃ offer, before.family = none ∧ AdmissionAt (scopeOf before) offer ∧
      after = {before with admission := some offer} := by
  unfold query.Query.stage at ran
  split at ran
  · cases familyAt : before.family with
    | some _ =>
      exact .inl (by simpa [familyAt, core.option.Option.is_none] using ran.symm)
    | none =>
      cases pending : before.admission with
      | some _ =>
        exact .inl (by simpa [familyAt, pending, core.option.Option.is_none] using ran.symm)
      | none =>
        simp only [familyAt, pending, core.option.Option.is_none] at ran
        cases proposal with
        | none => exact .inl (Result.ok_injective ran).symm
        | some claim =>
          cases claim with
          | Exact claim => exact .inr ⟨.Exact claim .Table, rfl, trivial, (Result.ok_injective ran).symm⟩
          | Partial snapshot =>
            obtain ⟨initial, created, installed⟩ := returnedBind ran
            exact .inr ⟨.Partial snapshot initial, rfl, TableCheck.initial created,
              (Result.ok_injective installed).symm⟩
  · exact .inl (Result.ok_injective ran).symm

inductive Finish (before : query.Query) (out : query.Advance) (after : query.Query) : Prop where
  | abandon (kept : after = {before with admission := none}) (slots : out.optimizer_slots = 0#usize)
  | check (ran : before.check_offer out.report.graph_slots = .ok after)
      (slots : out.optimizer_slots = 0#usize) (pending : out.report.status = .Pending)
  | idle (kept : after = before) (slots : out.optimizer_slots = out.report.graph_slots)

theorem recorded_frame {before after : query.Query} {active : Bool} {report : gate.Advance}
    (ran : before.record_public active report = .ok after) :
    after = {before with ledger := after.ledger} := by
  unfold query.Query.record_public at ran
  cases active
  · obtain rfl := (Result.ok_injective ran).symm
    rfl
  · cases exposed : before.exact with
    | none =>
      simp only [ite_true, exposed] at ran
      obtain ⟨_, _, finish⟩ := returnedBind ran
      obtain rfl := (Result.ok_injective finish).symm
      rfl
    | some exact =>
      simp only [ite_true, exposed] at ran
      split at ran
      · obtain ⟨_, _, finish⟩ := returnedBind ran
        obtain rfl := (Result.ok_injective finish).symm
        rfl
      · obtain rfl := (Result.ok_injective ran).symm
        rw [← exposed]

theorem advance_parts {before after : query.Query} {work : Usize} {available : Bool}
    {proposal : Option query.Offer} {out : query.Advance}
    (ran : before.advance work available proposal = .ok (out, after)) :
    ∃ prepared serviced recorded,
      before.stage work proposal = .ok prepared ∧
      Observation prepared work (available || core.option.Option.is_some prepared.admission) out.report serviced ∧
      serviced.record_public (core.option.Option.is_none before.exact) out.report = .ok recorded ∧
      Finish recorded out after ∧ out.first = before.ledger.length ∧ out.end = after.ledger.length := by
  simp only [query.Query.advance, publication.Ledger.len, bind_ok] at ran
  obtain ⟨prepared, staged, service⟩ := returnedBind ran
  cases available
  all_goals simp only [Bool.false_eq_true, ite_false, ite_true, Bool.false_or, Bool.true_or] at service ⊢
  all_goals
    obtain ⟨⟨⟨status, spent, first, endAt, graphSlots⟩, serviced⟩, ranService, finished⟩ :=
      returnedBind service
    obtain ⟨recorded, recordedAt, finished⟩ := returnedBind finished
    cases status
    case Pending =>
      cases checking : prepared.admission.isSome with
      | false =>
        have returned : (ok (⟨⟨.Pending, spent, first, endAt, graphSlots⟩, graphSlots, before.ledger.length, recorded.ledger.length⟩, recorded) :
            Result (query.Advance × query.Query)) = .ok (out, after) := by
          simpa [checking] using finished
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
        exact ⟨prepared, serviced, recorded, staged, observation ranService, recordedAt, .idle rfl rfl, rfl, rfl⟩
      | true =>
        have checked : Std.bind (recorded.check_offer graphSlots)
            (fun next => ok (⟨⟨.Pending, spent, first, endAt, graphSlots⟩, 0#usize, before.ledger.length, next.ledger.length⟩, next)) = .ok (out, after) := by
          simpa [checking] using finished
        obtain ⟨next, accepted, returned⟩ := returnedBind checked
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
        exact ⟨prepared, serviced, recorded, staged, observation ranService, recordedAt, .check accepted rfl rfl, rfl, rfl⟩
    all_goals
      first
      | have returned : (ok (⟨⟨.Complete, spent, first, endAt, graphSlots⟩, 0#usize, before.ledger.length, recorded.ledger.length⟩,
            {recorded with admission := none}) : Result (query.Advance × query.Query)) = .ok (out, after) := by
          simpa using finished
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
        exact ⟨prepared, serviced, recorded, staged, observation ranService, recordedAt, .abandon rfl rfl, rfl, rfl⟩
      | have returned : (ok (⟨⟨.Malformed, spent, first, endAt, graphSlots⟩, 0#usize, before.ledger.length, recorded.ledger.length⟩,
            {recorded with admission := none}) : Result (query.Advance × query.Query)) = .ok (out, after) := by
          simpa using finished
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
        exact ⟨prepared, serviced, recorded, staged, observation ranService, recordedAt, .abandon rfl rfl, rfl, rfl⟩

/-- Checker and optimizer service share the caller's graph slots. The native
optimizer receives no grant while the extracted checker is using them. -/
theorem advance_budget {before after : query.Query} {work : Usize} {available : Bool}
    {proposal : Option query.Offer} {out : query.Advance}
    (run : before.advance work available proposal = .ok (out, after)) :
    out.optimizer_slots.val ≤ out.report.graph_slots.val ∧
      out.report.graph_slots.val ≤ out.report.spent.val ∧ out.report.spent.val ≤ work.val := by
  obtain ⟨_, _, _, _, observed, _, finish, _, _⟩ := advance_parts run
  have slots : out.optimizer_slots.val ≤ out.report.graph_slots.val := by
    cases finish <;> simp_all
  refine ⟨slots, ?_⟩
  cases observed with
  | delegated _ ran _ =>
    have bound := Gate.advance_portfolio_credits ran
    exact ⟨bound.1, bound.2.1⟩
  | published _ active _ _ _ _ _ _ report =>
    rw [report]
    exact ⟨le_rfl, active⟩
  | settled _ _ report => simp [report]

inductive LowerSlot (before after : query.Query) : Prop where
  | unchanged (catalogue : after.partial.val = before.partial.val) (ledger : after.ledger = before.ledger)
  | appended {claim : family.FamilyClaim} {id : family.FamilyId}
      (catalogue : after.partial.val = before.partial.val ++ [claim])
      (address : id.val = (before.partial.val.length + 1) * (scopeOf before).input.instructions.val.length)
      (slot : before.ledger.record_family id = .ok (some (), after.ledger))

theorem Finish.preserves {before after : query.Query} {out : query.Advance} {scope : ground.Scope}
    (finish : Finish before out after) (atScope : scopeOf before = scope) (certified : Pipeline scope before) :
    after.protected = before.protected ∧ after.automaton = before.automaton ∧ after.exact = before.exact ∧
      Pipeline scope after ∧ (∀ claim, before.family = some claim → after.family = some claim) ∧
      LowerSlot before after := by
  have cleared : Pipeline scope {before with admission := none} :=
    ⟨certified.1, by simp, certified.2.2⟩
  cases finish with
  | abandon kept _ =>
    subst after
    exact ⟨rfl, rfl, rfl, cleared, fun _ same => same, .unchanged rfl rfl⟩
  | idle kept _ =>
    subst after
    exact ⟨rfl, rfl, rfl, certified, fun _ same => same, .unchanged rfl rfl⟩
  | check ran _ _ =>
    unfold query.Query.check_offer at ran
    split at ran
    · obtain rfl := (Result.ok_injective ran).symm
      exact ⟨rfl, rfl, rfl, certified, fun _ same => same, .unchanged rfl rfl⟩
    · cases pending : before.admission with
      | none =>
        simp only [core.option.Option.take, pending] at ran
        obtain rfl := (Result.ok_injective ran).symm
        exact ⟨rfl, rfl, rfl, cleared, fun _ same => same, .unchanged rfl rfl⟩
      | some offer =>
        have received := certified.2.1 offer pending
        simp only [core.option.Option.take, pending, query.Query.scope, gate.Query.input,
          machine.Reference.impl.input, bind_ok] at ran
        cases offer with
        | Exact claim initial =>
          obtain ⟨progress, checked, kept⟩ := returnedBind ran
          change family.check (scopeOf before) claim initial out.report.graph_slots = .ok progress at checked
          rw [atScope] at checked
          have verified := FamilyCertificate.check_preserves received.2 checked
          cases progress with
          | Accepted =>
            have saved : (do
                let compiler ← family_spans.SpanCompiler.new
                ok {before with admission := some (.Compile (FamilyCertificate.eraseFacts claim) compiler)}) =
                ok after := by
              cases found : claim.table <;>
                simpa only [found, FamilyCertificate.eraseFacts, TableScan.eraseFacts,
                  query.without_facts, Option.map, bind_ok] using kept
            obtain ⟨compiler, made, installed⟩ := returnedBind saved
            obtain rfl := (Result.ok_injective installed).symm
            refine ⟨rfl, rfl, rfl, ⟨certified.1, ?_, certified.2.2⟩,
              fun _ same => same, .unchanged rfl rfl⟩
            intro candidate atCandidate
            obtain rfl := Option.some.inj atCandidate
            exact ⟨received.1, FamilyCertificate.accepted_eraseFacts verified, .start made⟩
          | Rejected =>
            obtain rfl := (Result.ok_injective kept).symm
            exact ⟨rfl, rfl, rfl, cleared, fun _ same => same, .unchanged rfl rfl⟩
          | Table | TableProgress _ | Entries _ =>
            obtain rfl := (Result.ok_injective kept).symm
            refine ⟨rfl, rfl, rfl, ⟨certified.1, ?_, certified.2.2⟩, fun _ same => same, .unchanged rfl rfl⟩
            intro candidate atCandidate
            obtain rfl := Option.some.inj atCandidate
            exact ⟨received.1, verified⟩
        | Compile claim compiler =>
          obtain ⟨⟨done, next⟩, compiled, kept⟩ := returnedBind ran
          change compiler.advance (scopeOf before).input claim.entries.deref out.report.graph_slots =
            .ok (done, next) at compiled
          rw [atScope] at compiled
          have history := received.2.2.advance compiled
          cases done with
          | true =>
            obtain rfl := (Result.ok_injective kept).symm
            refine ⟨rfl, rfl, rfl, ⟨?_, by simp, certified.2.2⟩, by simp [received.1], .unchanged rfl rfl⟩
            intro actual stored
            obtain rfl := Option.some.inj stored
            exact ⟨FamilyCertificate.accepted_arena received.2.1 next.arena, next, rfl, history⟩
          | false =>
            obtain rfl := (Result.ok_injective kept).symm
            refine ⟨rfl, rfl, rfl, ⟨certified.1, ?_, certified.2.2⟩,
              fun _ same => same, .unchanged rfl rfl⟩
            intro candidate atCandidate
            obtain rfl := Option.some.inj atCandidate
            exact ⟨received.1, received.2.1, history⟩
        | Partial snapshot initial =>
          obtain ⟨progress, checked, kept⟩ := returnedBind ran
          change query.check_rows (scopeOf before) snapshot initial out.report.graph_slots = .ok progress at checked
          rw [atScope] at checked
          have verified := (PartialAdmission.check_rows_preserves received.2 checked).1
          cases scanned : progress.scan with
          | RowsDone =>
            rw [scanned] at kept
            have scopeReady : query.Query.scope {before with admission := none} = .ok scope := by
              rw [← atScope]
              simp [query.Query.scope, gate.Query.input, machine.Reference.impl.input, scopeOf]
            obtain ⟨frame, saved⟩ := PartialAdmission.publish_partial_at scopeReady
              (TableCheck.derivations verified scanned) kept
            have all : ∀ claim ∈ after.partial.val, PartialAdmission.PartialAt scope claim := by
              rcases saved with same | ⟨claim, _, added, _, checked, _, _⟩
              · simpa only [same] using certified.2.2
              · intro family member
                rw [added] at member
                rcases List.mem_append.mp member with prior | last
                · exact certified.2.2 _ prior
                · obtain rfl := List.mem_singleton.mp last
                  exact checked
            have visible : LowerSlot before after := by
              rcases saved with same | ⟨claim, id, added, _, _, address, recorded⟩
              · rw [same]
                exact .unchanged rfl rfl
              · exact .appended added (by simpa only [atScope] using address) recorded
            refine ⟨frame.protected, frame.automaton, frame.exact, ⟨?_, ?_, all⟩, ?_, visible⟩
            · have kept : after.family = before.family := frame.family
              simpa only [kept] using certified.1
            · simp [frame.admission]
            · intro claim stored
              exact (show after.family = before.family from frame.family).trans stored
          | Rejected =>
            rw [scanned] at kept
            obtain rfl := (Result.ok_injective kept).symm
            exact ⟨rfl, rfl, rfl, cleared, fun _ same => same, .unchanged rfl rfl⟩
          | _ =>
            rw [scanned] at kept
            obtain rfl := (Result.ok_injective kept).symm
            refine ⟨rfl, rfl, rfl, ⟨certified.1, ?_, certified.2.2⟩, fun _ same => same, .unchanged rfl rfl⟩
            intro candidate atCandidate
            obtain rfl := Option.some.inj atCandidate
            exact ⟨received.1, verified⟩

inductive Run (started : query.Query) : Nat → query.Query → Prop where
  | start : Run started 0 started
  | advance {before after : query.Query} {credits : Nat} {work : Usize} {available : Bool} {out : query.Advance}
      {proposal : Option query.Offer}
      (previous : Run started credits before) (executed : before.advance work available proposal = .ok (out, after)) :
      Run started (credits + out.report.spent.val) after

private theorem append_call {first middle final : gate.Query} {used : Nat} {work : Usize} {available : Bool} {out : gate.Advance}
    (prior : Gate.PublicRun first used middle) (step : middle.advance work available = .ok (out, final)) :
    Gate.PublicRun first (used + (out.spent.val - out.graph_slots.val)) final := by
  induction prior with
  | stop _ => simpa using Gate.PublicRun.more step (.stop _)
  | more taken _ ih => simpa only [Nat.add_assoc] using Gate.PublicRun.more taken (ih step)

private def familyCharge (state : query.Query) : Nat := if state.exact.isSome then 1 else 0

private def ExactPublished (state : query.Query) : Prop :=
  ∀ exact, state.exact = some exact →
    ∃ claim, state.family = some claim ∧ exact.root.val + 1 = claim.entries.val.length ∧
      exact.index = state.protected.published.len ∧
      ∃ size, family.publication_size claim exact.root = .ok size ∧ exact.end.val = exact.index.val + size.val

theorem Run.certified_service {started after : query.Query} {credits : Nat}
    (trace : Run started credits after) (noFamily : started.family = none) (unpublished : started.exact = none)
    (noAdmission : started.admission = none) (emptyPartial : started.partial.val = []) :
    scopeOf after = scopeOf started ∧ Pipeline (scopeOf started) after ∧
    (∃ calls, Gate.PublicRun started.protected calls after.protected ∧ credits + Gate.reservationDebt started.protected.reservation ≤
      2 * calls + Gate.reservationDebt after.protected.reservation + familyCharge after) ∧
    ExactPublished after := by
  induction trace with
  | start =>
    exact ⟨rfl, ⟨by simp [noFamily], by simp [noAdmission], by simp [emptyPartial]⟩,
      ⟨0, .stop _, by simp [familyCharge, unpublished]⟩, by simp [ExactPublished, unpublished]⟩
  | @advance before after credits work available out proposal prior executed ih =>
    obtain ⟨scopeAt, certified, ⟨calls, trace, charged⟩, exactAt⟩ := ih
    obtain ⟨prepared, serviced, recorded, stage, observed, writeout, finish, _, _⟩ := advance_parts executed
    have ready : prepared.protected = before.protected ∧ prepared.automaton = before.automaton ∧
        prepared.exact = before.exact ∧ prepared.family = before.family ∧
        Pipeline (scopeOf started) prepared := by
      rcases staged stage with rfl | ⟨offer, nothing, allowed, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl, certified⟩
      · refine ⟨rfl, rfl, rfl, rfl, ⟨certified.1, ?_, certified.2.2⟩⟩
        intro candidate stored
        obtain rfl := Option.some.inj stored
        exact ⟨nothing, scopeAt ▸ allowed⟩
    obtain ⟨atProtected, automaton, previous, familyAt, readyAt⟩ := ready
    have stable : scopeOf prepared = scopeOf started := by
      simpa only [scopeOf, atProtected, automaton] using scopeAt
    have traceAt : Gate.PublicRun started.protected calls prepared.protected := atProtected.symm ▸ trace
    have exactReady : ExactPublished prepared := by
      simpa only [ExactPublished, previous, familyAt, atProtected] using exactAt
    have chargeAt : credits + Gate.reservationDebt started.protected.reservation ≤
        2 * calls + Gate.reservationDebt prepared.protected.reservation + familyCharge prepared := by
      simpa only [familyCharge, previous, atProtected] using charged
    have served : scopeOf serviced = scopeOf started ∧ Pipeline (scopeOf started) serviced ∧
        (∃ calls, Gate.PublicRun started.protected calls serviced.protected ∧
          credits + out.report.spent.val + Gate.reservationDebt started.protected.reservation ≤
            2 * calls + Gate.reservationDebt serviced.protected.reservation + familyCharge serviced) ∧
        ExactPublished serviced := by
      cases observed with
      | delegated waiting ran kept =>
        rw [kept]
        refine ⟨?_, readyAt, ⟨_, append_call traceAt ran, ?_⟩, by simp [ExactPublished]⟩
        · simpa only [scopeOf, Gate.advance_keeps_input ran] using stable
        · have bounded := (Gate.advance_portfolio_credits ran).2.2
          simp [familyCharge, waiting] at chargeAt ⊢
          omega
      | published waiting _ offered root index emits endAt kept report =>
        rw [kept, report]
        refine ⟨stable, readyAt, ⟨calls, traceAt, ?_⟩, ?_⟩
        · simp [familyCharge, waiting] at chargeAt ⊢
          omega
        · intro selected read
          cases Option.some.inj read
          exact ⟨_, offered, root, index, _, emits, endAt⟩
      | settled _ kept report =>
        rw [kept, report]
        exact ⟨stable, readyAt, ⟨calls, traceAt, by simpa using chargeAt⟩, exactReady⟩
    obtain ⟨scopeAtService, known, ⟨used, usedTrace, cost⟩, exactServed⟩ := served
    rw [recorded_frame writeout] at finish
    obtain ⟨cursorAt, sortsAt, exactAfter, certifiedAfter, retains, _⟩ := finish.preserves scopeAtService known
    refine ⟨?_, certifiedAfter, ⟨used, cursorAt.symm ▸ usedTrace, ?_⟩, ?_⟩
    · simpa only [scopeOf, cursorAt, sortsAt] using scopeAtService
    · simpa only [cursorAt, familyCharge, exactAfter] using cost
    · intro exact published
      obtain ⟨claim, stored, root, index, size, measured, endAt⟩ :=
        exactServed exact (exactAfter ▸ published)
      exact ⟨claim, retains claim stored, root, cursorAt.symm ▸ index, size, measured, endAt⟩

/-- Public service preserves its source, certifies every exact publication,
and supplies a protected native prefix under every sequence of offers. -/
theorem Run.protected_service {started after : query.Query} {credits : Nat}
    (trace : Run started credits after) (noFamily : started.family = none) (unpublished : started.exact = none)
    (noAdmission : started.admission = none) (emptyPartial : started.partial.val = []) :
    scopeOf after = scopeOf started ∧
    (∀ claim, after.family = some claim → FamilyCertificate.CheckedPrefix (scopeOf started) claim .Accepted) ∧
    (∃ calls, Gate.PublicRun started.protected calls after.protected ∧ credits + Gate.reservationDebt started.protected.reservation ≤
      2 * calls + Gate.reservationDebt after.protected.reservation + familyCharge after) ∧
    ExactPublished after := by
  obtain ⟨scopeAt, certified, reference, emitted⟩ :=
    trace.certified_service noFamily unpublished noAdmission emptyPartial
  exact ⟨scopeAt, fun claim stored => (certified.1 claim stored).1, reference, emitted⟩

/-- The dynamic arena of an accepted family is produced by that circuit's
completed compiler history on the query's checked input. -/
theorem Run.compiled_family {started after : query.Query} {credits : Nat}
    (trace : Run started credits after) (noFamily : started.family = none) (unpublished : started.exact = none)
    (noAdmission : started.admission = none) (emptyPartial : started.partial.val = [])
    {claim : family.FamilyClaim} (stored : after.family = some claim) :
    ∃ compiler, claim.arena = some compiler.arena ∧
      CompilerRun (scopeOf started).input claim.entries.deref true compiler :=
  ((trace.certified_service noFamily unpublished noAdmission emptyPartial).2.1.1 claim stored).2

theorem Run.partial_claims {started after : query.Query} {credits : Nat}
    (trace : Run started credits after) (noFamily : started.family = none) (unpublished : started.exact = none)
    (noAdmission : started.admission = none) (emptyPartial : started.partial.val = []) :
    ∀ claim ∈ after.partial.val, PartialAdmission.PartialAt (scopeOf started) claim :=
  (trace.certified_service noFamily unpublished noAdmission emptyPartial).2.1.2.2

theorem Run.partial_derivations {started after : query.Query} {credits : Nat}
    (trace : Run started credits after) (noFamily : started.family = none) (unpublished : started.exact = none)
    (noAdmission : started.admission = none) (emptyPartial : started.partial.val = []) :
    ∀ claim ∈ after.partial.val, ∃ snapshot, claim.table = some snapshot ∧
      TableScan.DerivationsAt (scopeOf started) snapshot := by
  intro claim included
  have known := trace.partial_claims noFamily unpublished noAdmission emptyPartial claim included
  obtain ⟨snapshot, held, checked, _⟩ := known.table
  exact ⟨snapshot, held, checked⟩

theorem settled_status {state : query.Query} {exact : query.PublishedFamily}
    (available : state.exact = some exact) : state.status = .ok .Complete := by
  simp [query.Query.status, available, core.option.Option.is_some]

theorem protected_status {state : query.Query}
    (nothing : state.exact = none) : state.status = .ok state.protected.status := by
  simp [query.Query.status, nothing, core.option.Option.is_some, gate.Query.impl.status]

/-- Before an exact publication, twice a reference credit bound suffices
for any scheduler trace, including traces that spend slots checking offers. -/
theorem Run.protected_after {started after : query.Query} {credits steps : Nat}
    (run : Run started credits after) (noFamily : started.family = none)
    (unpublished : started.exact = none) (noAdmission : started.admission = none)
    (emptyPartial : started.partial.val = []) (nothing : after.exact = none)
    (enough : 2 * steps ≤ credits) :
    ∃ calls, Gate.PublicRun started.protected calls after.protected ∧ steps ≤ calls := by
  obtain ⟨_, _, ⟨calls, trace, charged⟩, _⟩ := run.protected_service noFamily unpublished noAdmission emptyPartial
  have debt := Gate.reservationDebt_le_one after.protected.reservation
  simp [familyCharge, nothing] at charged
  exact ⟨calls, trace, by omega⟩

/-- Even with arbitrary optimizer offers, a successful public run cannot
stay pending after twice the slots needed by the protected reference. -/
theorem Run.complete_after_reference {started after : query.Query} {credits steps : Nat}
    {rows : List Usize} {final : machine.Reference}
    (run : Run started credits after) (noFamily : started.family = none)
    (unpublished : started.exact = none) (noAdmission : started.admission = none)
    (emptyPartial : started.partial.val = [])
    (pending : started.protected.status = .Pending)
    (planned : Gate.ReferenceRun started.protected.reference steps rows .Complete final)
    (enough : 2 * steps ≤ credits) : after.status = .ok .Complete := by
  cases familyAt : after.exact with
  | some exact => exact settled_status familyAt
  | none =>
    obtain ⟨calls, trace, fits⟩ := run.protected_after noFamily unpublished noAdmission emptyPartial familyAt enough
    obtain ⟨_, _, _, completed | remaining⟩ := trace.compare pending planned (.inr rfl)
    · rw [protected_status familyAt, completed.2.2.1]
    · omega

theorem read_accepted {state : query.Query} {id : family.FamilyId} {index : U128}
    (recorded : state.ledger.read index = .ok (some (.Family id))) :
    state.read_answer index = .ok (some (.Family id)) := by
  simp [query.Query.read_answer, recorded]

theorem exact_family_at {state : query.Query} {exact : query.PublishedFamily}
    {claim : family.FamilyClaim} {id : family.FamilyId}
    (published : state.exact = some exact) (stored : state.family = some claim)
    (bound : id.val < state.protected.reference.input.instructions.val.length) :
    state.family_at id = .ok (some (claim, id)) := by
  let width := state.protected.reference.input.instructions.len
  have widthPositive : 0 < width.val := by change id.val < width.val at bound; omega
  have widthNotZero : width ≠ 0#usize := by scalar_tac
  have verified : state.family_at id ⦃ found => found = some (claim, id) ⦄ := by
    simp only [query.Query.family_at, gate.Query.input, machine.Reference.impl.input, bind_ok]
    rw [ite_eq_right widthNotZero]
    step with Usize.div_spec id (y := width) (Nat.ne_of_gt widthPositive) as ⟨decoded, quotient⟩
    have zero : decoded = 0#usize := UScalar.eq_of_val_eq (quotient.trans (Nat.div_eq_of_lt bound))
    simp [zero, published, stored]
  cases found : state.family_at id with
  | ret value =>
    rw [found, WP.spec_ok] at verified
    exact congrArg Result.ok verified
  | vis effect resume => rw [found, WP.spec_vis] at verified; exact verified.elim
  | div => rw [found, WP.spec_div] at verified; exact verified.elim

theorem read_family_node {state : query.Query} {exact : query.PublishedFamily}
    {claim : family.FamilyClaim} {id : family.FamilyId} {entry : family.ClaimEntry}
    (published : state.exact = some exact) (stored : state.family = some claim)
    (bound : id.val < state.protected.reference.input.instructions.val.length)
    (found : claim.entries.val[id.val]? = some entry) : state.family_node id = .ok (some entry.node) := by
  have read : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice family.ClaimEntry)
      claim.entries.deref id = .ok (some entry) := by
    have read : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice family.ClaimEntry)
        claim.entries.deref id = .ok claim.entries.deref.val[id.val]? := rfl
    rw [read, Runtime.Term.deref_list, found]
  simp [query.Query.family_node, exact_family_at published stored bound, read]

theorem Run.exact_root_readable {started after : query.Query} {credits : Nat} {exact : query.PublishedFamily}
    (trace : Run started credits after) (noFamily : started.family = none) (unpublished : started.exact = none)
    (noAdmission : started.admission = none) (emptyPartial : started.partial.val = [])
    (available : after.exact = some exact) :
    ∃ entry : family.ClaimEntry, after.family_node exact.root = .ok (some entry.node) := by
  obtain ⟨scopeAt, verified, _, exposed⟩ := trace.protected_service noFamily unpublished noAdmission emptyPartial
  obtain ⟨claim, stored, last, _, _⟩ := exposed exact available
  have inside : exact.root.val < claim.entries.val.length := by omega
  have width := FamilyCertificate.checked_size (verified claim stored)
  rw [← scopeAt] at width
  have rootAt : claim.entries.val[exact.root.val]? = some claim.entries.val[exact.root.val] :=
    List.getElem?_eq_getElem inside
  exact ⟨_, read_family_node available stored (inside.trans_le width) rootAt⟩

theorem read_table_pair {state : query.Query} {exact : query.PublishedFamily}
    {claim : family.FamilyClaim} {id : family.FamilyId} {index demand : Usize}
    {entry : family.ClaimEntry} {snapshot : table.TableClaim} {rows : Slice table.Row} {row : table.Row}
    (published : state.exact = some exact) (stored : state.family = some claim)
    (bound : id.val < state.protected.reference.input.instructions.val.length)
    (entryAt : claim.entries.val[id.val]? = some entry) (node : entry.node = .Table demand)
    (tableAt : claim.table = some snapshot) (found : TableScan.selected snapshot (TableScan.unbound demand) = some rows)
    (read : rows.val[index.val]? = some row) : state.ground_pair id index = row.value.ground := by
  simp [query.Query.ground_pair, exact_family_at published stored bound, family.ground_pair,
    TableScan.read_vec, entryAt, node, tableAt, TableScan.row_at found read]

/-- A partial family ID addresses its retained slot and the singleton circuit's local root. -/
theorem partial_family_at {state : query.Query} {id : family.FamilyId} {slot : Nat}
    {claim : family.FamilyClaim} (stored : state.partial.val[slot]? = some claim)
    (positive : 0 < state.protected.reference.input.instructions.val.length)
    (encoded : id.val = (slot + 1) * state.protected.reference.input.instructions.val.length) :
    state.family_at id = .ok (some (claim, 0#usize)) := by
  let width := state.protected.reference.input.instructions.len
  have widthPositive : 0 < width.val := positive
  have widthNonzero : width.val ≠ 0 := Nat.ne_of_gt widthPositive
  have widthNotZero : width ≠ 0#usize := by scalar_tac
  have verified : state.family_at id ⦃ found => found = some (claim, 0#usize) ⦄ := by
    simp only [query.Query.family_at, gate.Query.input, machine.Reference.impl.input, bind_ok]
    rw [ite_eq_right widthNotZero]
    step with Usize.div_spec id (y := width) widthNonzero as ⟨decoded, quotient⟩
    have slotAt : decoded.val = slot + 1 := by
      rw [quotient, encoded]
      exact Nat.mul_div_cancel _ widthPositive
    have decodedNotZero : decoded ≠ 0#usize := by scalar_tac
    rw [ite_eq_right decodedNotZero]
    step with Usize.sub_spec (x := decoded) (y := 1#usize) (by scalar_tac) as ⟨index, shifted⟩
    have indexAt : index.val = slot := by omega
    simp only [TableScan.read_vec, bind_ok, indexAt, stored]
    step with Usize.rem_spec id (y := width) widthNonzero as ⟨localId, remainder⟩
    have localAt : localId.val = 0 := by rw [remainder, encoded]; exact Nat.mul_mod_left _ _
    have zero : localId = 0#usize := UScalar.eq_of_val_eq localAt
    exact congrArg (fun id : Usize => some (claim, id)) zero
  cases returned : state.family_at id using Result.cases with
  | ret found =>
    rw [returned, WP.spec_ok] at verified
    exact congrArg Result.ok verified
  | vis effect resume => simp [returned] at verified
  | div => simp [returned] at verified

end RwLogVerified.FamilyGate
