import RwLogVerified.DirectReference.Readout
import RwLogVerified.DirectReference.PublicContract
import RwLogVerified.FamilyCertificate
import RwLogVerified.DirectReference.ReferenceHeap

/-! Observable events of the extracted public family gate. -/
namespace RwLogVerified.FamilyGate

open Aeneas Aeneas.Std Result rwlog_certificate
open SourceCertificate (returnedBind)

inductive Observation (before : query.Query) (work : Usize) (available : Bool) (out : gate.Advance)
    (after : query.Query) : Prop where
  | delegated {next : gate.Query} (waiting : before.exact = none)
      (executed : before.protected.advance work available = .ok (out, next))
      (kept : after = ⟨next, before.declarations, before.family, none, before.admission⟩)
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
      .ok (report, ⟨next, before.declarations, before.family, none, before.admission⟩)) :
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
  ⟨state.protected.reference.input, state.declarations.deref⟩

theorem created_family {base : gate.AdmittedSource} {started : query.Query}
    (created : query.Query.new base = .ok started) :
    started = ⟨base.protected, base.declarations, none, none, none⟩ :=
  (Result.ok_injective created).symm

private def Pipeline (scope : ground.Scope) (state : query.Query) : Prop :=
  (∀ claim, state.family = some claim → FamilyCertificate.CheckedPrefix scope claim .Accepted) ∧
  (∀ offer, state.admission = some offer →
    state.family = none ∧ FamilyCertificate.CheckedPrefix scope offer.claim offer.progress)

private theorem staged {before after : query.Query} {work : Usize} {proposal : Option family.FamilyClaim}
    (ran : before.stage work proposal = .ok after) :
    after = before ∨ ∃ claim, before.family = none ∧
      after = {before with admission := some ⟨claim, .Table⟩} := by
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
        | some claim => exact .inr ⟨claim, rfl, (Result.ok_injective ran).symm⟩
  · exact .inl (Result.ok_injective ran).symm

private inductive Finish (before : query.Query) (out : query.Advance) (after : query.Query) : Prop where
  | abandon (kept : after = {before with admission := none}) (slots : out.optimizer_slots = 0#usize)
  | check (ran : before.check_offer out.report.graph_slots = .ok after)
      (slots : out.optimizer_slots = 0#usize)
  | idle (kept : after = before) (slots : out.optimizer_slots = out.report.graph_slots)

private theorem advance_parts {before after : query.Query} {work : Usize} {available : Bool}
    {proposal : Option family.FamilyClaim} {out : query.Advance}
    (ran : before.advance work available proposal = .ok (out, after)) :
    ∃ prepared serviced,
      before.stage work proposal = .ok prepared ∧
      Observation prepared work (available || core.option.Option.is_some prepared.admission) out.report serviced ∧
      Finish serviced out after := by
  unfold query.Query.advance at ran
  obtain ⟨prepared, staged, service⟩ := returnedBind ran
  cases available
  all_goals simp only [Bool.false_eq_true, ite_false, ite_true, Bool.false_or, Bool.true_or] at service ⊢
  all_goals
    obtain ⟨⟨⟨status, spent, first, endAt, graphSlots⟩, serviced⟩, ranService, finished⟩ :=
      returnedBind service
    cases status
    case Pending =>
      cases checking : prepared.admission.isSome with
      | false =>
        have returned : (ok (⟨⟨.Pending, spent, first, endAt, graphSlots⟩, graphSlots⟩, serviced) :
            Result (query.Advance × query.Query)) = .ok (out, after) := by
          simpa [checking] using finished
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
        exact ⟨prepared, serviced, staged, observation ranService, .idle rfl rfl⟩
      | true =>
        have checked : Std.bind (serviced.check_offer graphSlots)
            (fun next => ok (⟨⟨.Pending, spent, first, endAt, graphSlots⟩, 0#usize⟩, next)) = .ok (out, after) := by
          simpa [checking] using finished
        obtain ⟨next, accepted, returned⟩ := returnedBind checked
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
        exact ⟨prepared, serviced, staged, observation ranService, .check accepted rfl⟩
    all_goals
      first
      | have returned : (ok (⟨⟨.Complete, spent, first, endAt, graphSlots⟩, 0#usize⟩,
            {serviced with admission := none}) : Result (query.Advance × query.Query)) = .ok (out, after) := by
          simpa using finished
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
        exact ⟨prepared, serviced, staged, observation ranService, .abandon rfl rfl⟩
      | have returned : (ok (⟨⟨.Malformed, spent, first, endAt, graphSlots⟩, 0#usize⟩,
            {serviced with admission := none}) : Result (query.Advance × query.Query)) = .ok (out, after) := by
          simpa using finished
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
        exact ⟨prepared, serviced, staged, observation ranService, .abandon rfl rfl⟩

/-- Checker and optimizer service share the caller's graph slots. The native
optimizer receives no grant while the extracted checker is using them. -/
theorem advance_budget {before after : query.Query} {work : Usize} {available : Bool}
    {proposal : Option family.FamilyClaim} {out : query.Advance}
    (run : before.advance work available proposal = .ok (out, after)) :
    out.optimizer_slots.val ≤ out.report.graph_slots.val ∧
      out.report.graph_slots.val ≤ out.report.spent.val ∧ out.report.spent.val ≤ work.val := by
  obtain ⟨_, _, _, observed, finish⟩ := advance_parts run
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

private theorem Finish.preserves {before after : query.Query} {out : query.Advance} {scope : ground.Scope}
    (finish : Finish before out after) (atScope : scopeOf before = scope) (certified : Pipeline scope before) :
    after.protected = before.protected ∧ after.declarations = before.declarations ∧ after.exact = before.exact ∧
      Pipeline scope after ∧ (∀ claim, before.family = some claim → after.family = some claim) := by
  cases finish with
  | abandon kept _ =>
    subst after
    exact ⟨rfl, rfl, rfl, ⟨certified.1, by simp⟩, fun _ same => same⟩
  | idle kept _ =>
    subst after
    exact ⟨rfl, rfl, rfl, certified, fun _ same => same⟩
  | check ran _ =>
    unfold query.Query.check_offer at ran
    split at ran
    · obtain rfl := (Result.ok_injective ran).symm
      exact ⟨rfl, rfl, rfl, certified, fun _ same => same⟩
    · cases pending : before.admission with
      | none =>
        simp only [core.option.Option.take, pending] at ran
        obtain rfl := (Result.ok_injective ran).symm
        exact ⟨rfl, rfl, rfl, ⟨certified.1, by simp⟩, fun _ same => same⟩
      | some offer =>
        simp only [core.option.Option.take, pending, query.Query.scope, gate.Query.input,
          machine.Reference.impl.input, bind_ok] at ran
        obtain ⟨progress, checked, kept⟩ := returnedBind ran
        have received := certified.2 offer pending
        change family.check (scopeOf before) offer.claim offer.progress out.report.graph_slots = .ok progress at checked
        rw [atScope] at checked
        have verified := FamilyCertificate.check_preserves received.2 checked
        cases progress with
        | Accepted =>
          obtain rfl := (Result.ok_injective kept).symm
          refine ⟨rfl, rfl, rfl, ⟨?_, by simp⟩, by simp [received.1]⟩
          intro claim stored
          obtain rfl := Option.some.inj stored
          exact verified
        | Rejected =>
          obtain rfl := (Result.ok_injective kept).symm
          exact ⟨rfl, rfl, rfl, ⟨certified.1, by simp⟩, fun _ same => same⟩
        | Table | Entries _ =>
          obtain rfl := (Result.ok_injective kept).symm
          refine ⟨rfl, rfl, rfl, ⟨certified.1, ?_⟩, fun _ same => same⟩
          intro candidate atCandidate
          obtain rfl := Option.some.inj atCandidate
          exact ⟨received.1, verified⟩

inductive Run (started : query.Query) : Nat → query.Query → Prop where
  | start : Run started 0 started
  | advance {before after : query.Query} {credits : Nat} {work : Usize} {available : Bool} {out : query.Advance}
      {proposal : Option family.FamilyClaim}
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

private theorem Run.certified_service {started after : query.Query} {credits : Nat}
    (trace : Run started credits after) (noFamily : started.family = none) (unpublished : started.exact = none)
    (noAdmission : started.admission = none) :
    scopeOf after = scopeOf started ∧ Pipeline (scopeOf started) after ∧
    (∃ calls, Gate.PublicRun started.protected calls after.protected ∧ credits + Gate.reservationDebt started.protected.reservation ≤
      2 * calls + Gate.reservationDebt after.protected.reservation + familyCharge after) ∧
    ExactPublished after := by
  induction trace with
  | start =>
    exact ⟨rfl, ⟨by simp [noFamily], by simp [noAdmission]⟩,
      ⟨0, .stop _, by simp [familyCharge, unpublished]⟩, by simp [ExactPublished, unpublished]⟩
  | @advance before after credits work available out proposal prior executed ih =>
    obtain ⟨scopeAt, certified, ⟨calls, trace, charged⟩, exactAt⟩ := ih
    obtain ⟨prepared, serviced, stage, observed, finish⟩ := advance_parts executed
    have ready : prepared.protected = before.protected ∧ prepared.declarations = before.declarations ∧
        prepared.exact = before.exact ∧ prepared.family = before.family ∧
        Pipeline (scopeOf started) prepared := by
      rcases staged stage with rfl | ⟨claim, nothing, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl, certified⟩
      · refine ⟨rfl, rfl, rfl, rfl, ⟨certified.1, ?_⟩⟩
        intro candidate stored
        obtain rfl := Option.some.inj stored
        exact ⟨nothing, trivial⟩
    obtain ⟨atProtected, declarations, previous, familyAt, readyAt⟩ := ready
    have stable : scopeOf prepared = scopeOf started := by
      simpa only [scopeOf, atProtected, declarations] using scopeAt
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
    obtain ⟨cursorAt, sortsAt, exactAfter, certifiedAfter, retains⟩ := finish.preserves scopeAtService known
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
    (noAdmission : started.admission = none) :
    scopeOf after = scopeOf started ∧
    (∀ claim, after.family = some claim → FamilyCertificate.CheckedPrefix (scopeOf started) claim .Accepted) ∧
    (∃ calls, Gate.PublicRun started.protected calls after.protected ∧ credits + Gate.reservationDebt started.protected.reservation ≤
      2 * calls + Gate.reservationDebt after.protected.reservation + familyCharge after) ∧
    ExactPublished after := by
  obtain ⟨scopeAt, certified, reference, emitted⟩ := trace.certified_service noFamily unpublished noAdmission
  exact ⟨scopeAt, certified.1, reference, emitted⟩

theorem settled_status {state : query.Query} {exact : query.PublishedFamily}
    (available : state.exact = some exact) : state.status = .ok .Complete := by
  simp [query.Query.status, available, core.option.Option.is_some]

theorem protected_status {state : query.Query}
    (nothing : state.exact = none) : state.status = .ok state.protected.status := by
  simp [query.Query.status, nothing, core.option.Option.is_some, gate.Query.impl.status]

/-- Even with arbitrary optimizer offers, a successful public run cannot
stay pending after twice the slots needed by the protected reference. -/
theorem Run.complete_after_reference {started after : query.Query} {credits steps : Nat}
    {rows : List Usize} {final : machine.Reference}
    (run : Run started credits after) (noFamily : started.family = none)
    (unpublished : started.exact = none) (noAdmission : started.admission = none)
    (pending : started.protected.status = .Pending)
    (planned : Gate.ReferenceRun started.protected.reference steps rows .Complete final)
    (enough : 2 * steps ≤ credits) : after.status = .ok .Complete := by
  cases familyAt : after.exact with
  | some exact => exact settled_status familyAt
  | none =>
    obtain ⟨_, _, ⟨calls, trace, charged⟩, _⟩ := run.protected_service noFamily unpublished noAdmission
    have fits : steps ≤ calls := by
      have debt := Gate.reservationDebt_le_one after.protected.reservation
      simp [familyCharge, familyAt] at charged
      omega
    obtain ⟨_, _, _, completed | remaining⟩ := trace.compare pending planned (.inr rfl)
    · rw [protected_status familyAt, completed.2.2.1]
    · omega

theorem read_accepted {state : query.Query} {exact : query.PublishedFamily}
    (available : state.exact = some exact) (emitted : exact.index < exact.end) :
    state.read_answer exact.index = .ok (some (.Family exact.root)) := by
  simp [query.Query.read_answer, available, emitted]

theorem read_family_node {state : query.Query} {exact : query.PublishedFamily}
    {claim : family.FamilyClaim} {id : family.FamilyId} {entry : family.ClaimEntry}
    (published : state.exact = some exact) (stored : state.family = some claim)
    (found : claim.entries.val[id.val]? = some entry) : state.family_node id = .ok (some entry.node) := by
  have read : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice family.ClaimEntry)
      claim.entries.deref id = .ok (some entry) := by
    have read : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice family.ClaimEntry)
        claim.entries.deref id = .ok claim.entries.deref.val[id.val]? := rfl
    rw [read, Runtime.Term.deref_list, found]
  simp [query.Query.family_node, core.option.Option.is_some, published, stored, read]

theorem read_table_pair {state : query.Query} {exact : query.PublishedFamily}
    {claim : family.FamilyClaim} {id : family.FamilyId} {index demand : Usize}
    {entry : family.ClaimEntry} {snapshot : table.TableClaim} {rows : Slice table.Row} {row : table.Row}
    (published : state.exact = some exact) (stored : state.family = some claim)
    (entryAt : claim.entries.val[id.val]? = some entry) (node : entry.node = .Table demand)
    (tableAt : claim.table = some snapshot) (found : TableScan.selected snapshot demand = some rows)
    (read : rows.val[index.val]? = some row) : state.ground_pair id index = .ok (some row.pair) := by
  simp [query.Query.ground_pair, core.option.Option.is_some, published, stored, family.ground_pair,
    TableScan.read_vec, entryAt, node, tableAt, TableScan.row_at found read]

private theorem delegate {state : query.Query} {work : Usize} {available : Bool}
    (nothing : state.exact = none) (noFamily : state.family = none) (noAdmission : state.admission = none) :
    state.advance work available none = (do
      let (out, after) ← state.protected.advance work available
      let slots := match out.status with
        | .Pending => out.graph_slots
        | _ => 0#usize
      ok (⟨out, slots⟩, ⟨after, state.declarations, none, none, none⟩)) := by
  have same : state.stage work none = .ok state := by
    unfold query.Query.stage
    split <;> simp [noFamily, noAdmission, core.option.Option.is_none]
  have service (enabled : Bool) :
      state.service work enabled = (do
        let (report, next) ← state.protected.advance work enabled
        ok (report, ⟨next, state.declarations, none, none, none⟩)) := by
    unfold query.Query.service
    rw [nothing]
    by_cases positive : 0#usize < work
    · cases status : state.protected.status <;>
        simp [positive, noFamily, noAdmission, status, gate.Query.impl.status]
    · simp [positive, noFamily, noAdmission]
  cases available
  all_goals
    simp only [query.Query.advance, same, bind_ok, noAdmission, core.option.Option.is_some,
      Bool.false_eq_true, ite_false, ite_true, service, Std.bind_assoc]
    apply congrArg (Std.bind _)
    funext pair
    rcases pair with ⟨⟨status, spent, first, endAt, graphSlots⟩, next⟩
    cases status <;> simp

/-- Protected service remains a possible public run without optimizer offers. -/
theorem follow_protected {started : query.Query} {credits : Nat} {target : gate.Query}
    (noFamily : started.family = none) (nothing : started.exact = none) (noAdmission : started.admission = none)
    (plan : Gate.PublicRun started.protected credits target) :
    ∃ total, Run started total ⟨target, started.declarations, none, none, none⟩ := by
  have extend {current : query.Query} {initial spent : Nat} {target : gate.Query}
      (trace : Run started initial current) (noFamily : current.family = none) (nothing : current.exact = none)
      (noAdmission : current.admission = none) (sameSorts : current.declarations = started.declarations)
      (plan : Gate.PublicRun current.protected spent target) :
      ∃ total, Run started total ⟨target, started.declarations, none, none, none⟩ := by
    generalize atHere : current.protected = base at plan
    induction plan generalizing current initial with
    | stop _ => exact ⟨initial, by cases current; simp_all⟩
    | @more before middle final work available report trailing taken suffix ih =>
      let next : query.Query := ⟨middle, started.declarations, none, none, none⟩
      let slots := match report.status with
        | .Pending => report.graph_slots
        | _ => 0#usize
      have executed : current.advance work available none = .ok (⟨report, slots⟩, next) := by
        simp [delegate nothing noFamily noAdmission, atHere, taken, next, slots, sameSorts]
      exact ih (Run.advance trace executed) rfl rfl rfl rfl (current := next) rfl
  exact extend (Run.start (started := started)) noFamily nothing noAdmission rfl plan

end RwLogVerified.FamilyGate
