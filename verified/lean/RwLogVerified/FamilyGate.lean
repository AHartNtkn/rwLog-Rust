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
      (kept : after = ⟨next, before.declarations, before.family, none⟩)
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
    (keeps : ∀ report next, finish (report, next) = .ok (report, ⟨next, before.declarations, before.family, none⟩)) :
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
    started = ⟨base.protected, base.declarations, none, none⟩ :=
  (Result.ok_injective created).symm

private theorem admitted {before after : query.Query} {work : Usize} {proposal : Option family.FamilyClaim}
    (run : before.admit work proposal = .ok after) :
    after = before ∨ ∃ claim, before.family = none ∧
      family.check (scopeOf before) claim = .ok true ∧
      after = {before with family := some claim} := by
  unfold query.Query.admit at run
  split at run
  · cases stored : before.family with
    | some _ =>
      exact .inl (by simpa [stored, core.option.Option.is_none] using run.symm)
    | none =>
      simp only [stored, core.option.Option.is_none] at run
      cases proposal with
      | none => exact .inl (Result.ok_injective run).symm
      | some claim =>
        simp only [query.Query.scope, gate.Query.input, machine.Reference.impl.input, bind_ok] at run
        obtain ⟨accepted, checked, returned⟩ := returnedBind run
        cases accepted with
        | false => exact .inl (Result.ok_injective returned).symm
        | true => exact .inr ⟨claim, rfl, checked, (Result.ok_injective returned).symm⟩
  · exact .inl (Result.ok_injective run).symm

/-- The native scheduler can spend only the graph slots returned by the
extracted gate. Those slots are part of the caller's single budget. -/
theorem advance_budget {before after : query.Query} {work : Usize} {available : Bool}
    {proposal : Option family.FamilyClaim} {out : gate.Advance}
    (run : before.advance work available proposal = .ok (out, after)) :
    out.graph_slots.val ≤ out.spent.val ∧ out.spent.val ≤ work.val := by
  obtain ⟨_, _, serviced⟩ := returnedBind run
  cases observation serviced with
  | delegated _ ran _ =>
    have bound := Gate.advance_portfolio_credits ran
    exact ⟨bound.1, bound.2.1⟩
  | published _ active _ _ _ _ _ _ report =>
    rw [report]
    exact ⟨le_rfl, active⟩
  | settled _ _ report => simp [report]

inductive Run (started : query.Query) : Nat → query.Query → Prop where
  | start : Run started 0 started
  | advance {before after : query.Query} {credits : Nat} {work : Usize} {available : Bool} {out : gate.Advance}
      {proposal : Option family.FamilyClaim}
      (previous : Run started credits before) (executed : before.advance work available proposal = .ok (out, after)) :
      Run started (credits + out.spent.val) after

private theorem append_call {first middle final : gate.Query} {used : Nat} {work : Usize} {available : Bool} {out : gate.Advance}
    (prior : Gate.PublicRun first used middle) (step : middle.advance work available = .ok (out, final)) :
    Gate.PublicRun first (used + (out.spent.val - out.graph_slots.val)) final := by
  induction prior with
  | stop _ => simpa using Gate.PublicRun.more step (.stop _)
  | more taken _ ih => simpa only [Nat.add_assoc] using Gate.PublicRun.more taken (ih step)

private def familyCharge (state : query.Query) : Nat := if state.exact.isSome then 1 else 0

/-- A public run preserves its source and accepts only checked families.
Its protected calls form a native prefix under every sequence of offers. -/
theorem Run.protected_service {started after : query.Query} {credits : Nat}
    (trace : Run started credits after) (noFamily : started.family = none) (unpublished : started.exact = none) :
    scopeOf after = scopeOf started ∧
    (∀ claim, after.family = some claim → family.check (scopeOf started) claim = .ok true) ∧
    (∃ calls, Gate.PublicRun started.protected calls after.protected ∧ credits + Gate.reservationDebt started.protected.reservation ≤
      2 * calls + Gate.reservationDebt after.protected.reservation + familyCharge after) ∧
    (∀ exact, after.exact = some exact →
      ∃ claim, after.family = some claim ∧ exact.root.val + 1 = claim.entries.val.length ∧
        exact.index = after.protected.published.len ∧
        ∃ size, family.publication_size claim exact.root = .ok size ∧ exact.end.val = exact.index.val + size.val) := by
  induction trace with
  | start =>
    refine ⟨rfl, ?_, ⟨0, .stop _, by simp [familyCharge, unpublished]⟩, ?_⟩
    · simp [noFamily]
    · simp [unpublished]
  | @advance before after credits work available out proposal prior executed ih =>
    obtain ⟨scopeAt, certified, ⟨calls, trace, charged⟩, exactAt⟩ := ih
    obtain ⟨prepared, accepted, serviced⟩ := returnedBind executed
    have main : prepared.protected = before.protected ∧ prepared.declarations = before.declarations ∧
        prepared.exact = before.exact ∧
        (∀ claim, prepared.family = some claim → family.check (scopeOf started) claim = .ok true) ∧
        (∀ claim, before.family = some claim → prepared.family = some claim) := by
      rcases admitted accepted with rfl | ⟨claim, empty, checked, rfl⟩
      · exact ⟨rfl, rfl, rfl, certified, fun _ kept => kept⟩
      · refine ⟨rfl, rfl, rfl, ?_, ?_⟩
        · intro stored atFamily
          obtain rfl := Option.some.inj atFamily
          rwa [scopeAt] at checked
        · simp [empty]
    obtain ⟨atProtected, declarations, previous, admittedAt, retains⟩ := main
    have stable : scopeOf prepared = scopeOf started := by
      simpa only [scopeOf, atProtected, declarations] using scopeAt
    have traceAt : Gate.PublicRun started.protected calls prepared.protected := atProtected.symm ▸ trace
    have chargeAt : credits + Gate.reservationDebt started.protected.reservation ≤
        2 * calls + Gate.reservationDebt prepared.protected.reservation + familyCharge prepared := by
      simpa only [familyCharge, previous, atProtected] using charged
    cases observation serviced with
    | @delegated next waiting ran kept =>
      rw [kept]
      refine ⟨?_, admittedAt, ⟨_, append_call traceAt ran, ?_⟩, by simp⟩
      · simpa only [scopeOf, Gate.advance_keeps_input ran] using stable
      · have bounded := (Gate.advance_portfolio_credits ran).2.2
        simp only [familyCharge, waiting, Option.isSome_none, Bool.false_eq_true, ite_false,
          Nat.add_zero] at chargeAt
        change credits + out.spent.val + Gate.reservationDebt started.protected.reservation ≤
          2 * (calls + (out.spent.val - out.graph_slots.val)) + Gate.reservationDebt next.reservation
        omega
    | published waiting _ available root index emits endAt kept report =>
      rw [kept, report]
      refine ⟨stable, admittedAt, ⟨calls, traceAt, ?_⟩, ?_⟩
      · simp [familyCharge, waiting] at chargeAt ⊢
        omega
      · intro selected read
        cases Option.some.inj read
        exact ⟨_, available, root, index, _, emits, endAt⟩
    | settled already kept report =>
      rw [kept, report]
      refine ⟨stable, admittedAt, ⟨calls, traceAt, by simpa using chargeAt⟩, ?_⟩
      intro exact read
      obtain ⟨claim, stored, root, atIndex, size, emits, endAt⟩ := exactAt exact (previous ▸ read)
      exact ⟨claim, retains claim stored, root, atProtected.symm ▸ atIndex, size, emits, endAt⟩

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
    (unpublished : started.exact = none) (pending : started.protected.status = .Pending)
    (planned : Gate.ReferenceRun started.protected.reference steps rows .Complete final)
    (enough : 2 * steps ≤ credits) : after.status = .ok .Complete := by
  cases familyAt : after.exact with
  | some exact => exact settled_status familyAt
  | none =>
    obtain ⟨_, _, ⟨calls, trace, charged⟩, _⟩ := run.protected_service noFamily unpublished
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
    (nothing : state.exact = none) (noFamily : state.family = none) :
    state.advance work available none = (do
      let (out, after) ← state.protected.advance work available
      ok (out, ⟨after, state.declarations, none, none⟩)) := by
  have same : state.admit work none = .ok state := by
    unfold query.Query.admit
    split <;> simp [noFamily, core.option.Option.is_none]
  simp only [query.Query.advance, same, bind_ok]
  unfold query.Query.service
  rw [nothing]
  by_cases positive : 0#usize < work
  · cases status : state.protected.status <;>
      simp [positive, noFamily, status, gate.Query.impl.status]
  · simp [positive, noFamily]

/-- Protected service remains a possible public run without optimizer offers. -/
theorem follow_protected {started : query.Query} {credits : Nat} {target : gate.Query}
    (noFamily : started.family = none) (nothing : started.exact = none)
    (plan : Gate.PublicRun started.protected credits target) :
    ∃ total, Run started total ⟨target, started.declarations, none, none⟩ := by
  have extend {current : query.Query} {initial spent : Nat} {target : gate.Query}
      (trace : Run started initial current) (noFamily : current.family = none) (nothing : current.exact = none)
      (sameSorts : current.declarations = started.declarations)
      (plan : Gate.PublicRun current.protected spent target) :
      ∃ total, Run started total ⟨target, started.declarations, none, none⟩ := by
    generalize atHere : current.protected = base at plan
    induction plan generalizing current initial with
    | stop _ => exact ⟨initial, by cases current; simp_all⟩
    | @more before middle final work available report trailing taken suffix ih =>
      let next : query.Query := ⟨middle, started.declarations, none, none⟩
      have executed : current.advance work available none = .ok (report, next) := by
        simp [delegate nothing noFamily, atHere, taken, next, sameSorts]
      exact ih (Run.advance trace executed) rfl rfl rfl (current := next) rfl
  exact extend (Run.start (started := started)) noFamily nothing rfl plan

end RwLogVerified.FamilyGate
