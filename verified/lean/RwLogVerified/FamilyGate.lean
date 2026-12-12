import RwLogVerified.DirectReference.Readout
import RwLogVerified.DirectReference.PublicContract
import RwLogVerified.FamilyCertificate

/-! Observable events of the extracted public family gate. -/
namespace RwLogVerified.FamilyGate

open Aeneas Aeneas.Std Result rwlog_certificate
open SourceCertificate (returnedBind)

inductive Observation (before : query.Query) (work : Usize) (out : gate.Advance)
    (after : query.Query) : Prop where
  | delegated {next : gate.Query} (waiting : before.exact = none)
      (executed : before.protected.advance work false = .ok (out, next))
      (kept : after = ⟨next, before.family, none⟩)
  | published {claim : family.FamilyClaim} {exact : query.PublishedFamily} {size : Usize}
      (waiting : before.exact = none) (available : before.family = some claim)
      (root : exact.root.val + 1 = claim.entries.val.length)
      (index : exact.index = before.protected.published.len)
      (emits : family.publication_size claim exact.root = .ok size)
      (endAt : exact.end.val = exact.index.val + size.val)
      (kept : after = {before with exact := some exact})
      (report : out = ⟨.Complete, 1#usize, exact.index, exact.end, 1#usize⟩)
  | settled {exact : query.PublishedFamily}
      (previous : before.exact = some exact) (kept : after = before)
      (report : out = ⟨.Complete, 0#usize, exact.end, exact.end, 0#usize⟩)

private theorem delegated {before after : query.Query} {work : Usize} {out : gate.Advance}
    {finish : gate.Advance × gate.Query → Result (gate.Advance × query.Query)}
    (waiting : before.exact = none)
    (executed : Std.bind (before.protected.advance work false) finish = .ok (out, after))
    (keeps : ∀ report next, finish (report, next) = .ok (report, ⟨next, before.family, none⟩)) :
    Observation before work out after := by
  obtain ⟨⟨report, next⟩, ran, returned⟩ := returnedBind executed
  rw [keeps] at returned
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
  exact .delegated waiting ran rfl

/-- The only source of an exact family publication is a stored checked family.
Otherwise the call runs the actual protected cursor or observes completion. -/
theorem observation {before after : query.Query} {work : Usize} {out : gate.Advance}
    (executed : before.advance work = .ok (out, after)) : Observation before work out after := by
  unfold query.Query.advance at executed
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
                had offered last rfl emits next.2.1 (by simp [offered]) rfl
    · simp only [active, ite_false] at executed
      exact delegated had executed (by intro _ _; rfl)

/-- The source offered by the native compiler is consumed at checked startup.
A returned family is exactly an offered circuit accepted on the live tape. -/
theorem created_family {base : gate.AdmittedSource} {offer : Option family.FamilyClaim} {started : query.Query}
    (created : query.Query.new base offer = .ok started) :
    started.protected = base.protected ∧ started.exact = none ∧
      ∀ claim, started.family = some claim → offer = some claim ∧
        family.check ⟨base.protected.reference.input, base.declarations.deref⟩ claim = .ok true := by
  unfold query.Query.new at created
  cases offer with
  | none =>
    obtain rfl := Result.ok_injective created
    simp
  | some offered =>
    simp only [gate.AdmittedSource.scope, gate.Query.input, machine.Reference.impl.input, bind_ok] at created
    obtain ⟨accepted, checked, returned⟩ := returnedBind created
    cases accepted with
    | false =>
      simp at returned
      subst started
      simp
    | true =>
      simp at returned
      subst started
      refine ⟨rfl, rfl, ?_⟩
      intro claim retained
      cases Option.some.inj retained
      exact ⟨rfl, checked⟩

inductive Run (started : query.Query) : Nat → query.Query → Prop where
  | start : Run started 0 started
  | advance {before after : query.Query} {credits : Nat} {work : Usize} {out : gate.Advance}
      (previous : Run started credits before) (executed : before.advance work = .ok (out, after)) :
      Run started (credits + out.spent.val) after

private theorem append_call {first middle final : gate.Query} {used : Nat} {work : Usize} {out : gate.Advance}
    (prior : Gate.PublicRun first used middle) (step : middle.advance work false = .ok (out, final)) :
    Gate.PublicRun first (used + out.spent.val) final := by
  induction prior with
  | stop _ => simpa using Gate.PublicRun.more step (.stop _)
  | more taken _ ih => simpa only [Nat.add_assoc] using Gate.PublicRun.more taken (ih step)

private def familyCharge (state : query.Query) : Nat := if state.exact.isSome then 1 else 0

/-- The family is immutable. Each credit goes either to protected execution
or to the one publication that settles the query. -/
theorem Run.protected_service {started after : query.Query} {credits : Nat}
    (trace : Run started credits after) :
    after.family = started.family ∧
    (∃ calls, Gate.PublicRun started.protected calls after.protected ∧
      calls + familyCharge after = credits + familyCharge started) ∧
    (∀ exact, after.exact = some exact → started.exact = none →
      ∃ claim, after.family = some claim ∧ exact.root.val + 1 = claim.entries.val.length ∧
        exact.index = after.protected.published.len ∧
        ∃ size, family.publication_size claim exact.root = .ok size ∧ exact.end.val = exact.index.val + size.val) := by
  induction trace with
  | start =>
    refine ⟨rfl, ⟨0, .stop _, rfl⟩, ?_⟩
    intro exact seen none
    rw [none] at seen
    cases seen
  | advance _ executed ih =>
    obtain ⟨familyAt, ⟨calls, trace, charged⟩, exactAt⟩ := ih
    cases observation executed with
    | delegated waiting ran kept =>
      rw [kept]
      refine ⟨familyAt, ⟨_, append_call trace ran, ?_⟩, by simp⟩
      simp [familyCharge, waiting] at charged ⊢
      omega
    | published waiting available root index emits endAt kept report =>
      rw [kept, report]
      refine ⟨familyAt, ⟨calls, trace, ?_⟩, ?_⟩
      · simp [familyCharge, waiting] at charged ⊢
        omega
      · intro selected read _
        cases Option.some.inj read
        exact ⟨_, available, root, index, _, emits, endAt⟩
    | settled _ kept report =>
      rw [kept, report]
      exact ⟨familyAt, ⟨calls, trace, by simpa using charged⟩, exactAt⟩

theorem settled_status {state : query.Query} {exact : query.PublishedFamily}
    (available : state.exact = some exact) : state.status = .ok .Complete := by
  simp [query.Query.status, available, core.option.Option.is_some]

theorem protected_status {state : query.Query}
    (nothing : state.exact = none) : state.status = .ok state.protected.status := by
  simp [query.Query.status, nothing, core.option.Option.is_some, gate.Query.impl.status]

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

private theorem delegate {state : query.Query} {work : Usize}
    (nothing : state.exact = none) (noFamily : state.family = none) :
    state.advance work = (do
      let (out, after) ← state.protected.advance work false
      ok (out, query.Query.mk after none none)) := by
  unfold query.Query.advance
  rw [nothing]
  by_cases available : 0#usize < work
  · cases status : state.protected.status <;>
      simp [available, noFamily, status, gate.Query.impl.status]
  · simp [available, noFamily]

/-- Any protected run lifts through the public gate after a declined offer. -/
theorem follow_protected {started : query.Query} {credits : Nat} {target : gate.Query}
    (noFamily : started.family = none) (nothing : started.exact = none)
    (plan : Gate.PublicRun started.protected credits target) :
    Run started credits ⟨target, none, none⟩ := by
  have extend {current : query.Query} {initial spent : Nat} {target : gate.Query}
      (trace : Run started initial current) (noFamily : current.family = none) (nothing : current.exact = none)
      (plan : Gate.PublicRun current.protected spent target) : Run started (initial + spent) ⟨target, none, none⟩ := by
    generalize atHere : current.protected = base at plan
    induction plan generalizing current initial with
    | stop _ => cases current; simp_all
    | @more before middle final work report trailing taken suffix ih =>
      let next : query.Query := ⟨middle, none, none⟩
      have executed : current.advance work = .ok (report, next) := by
        simp [delegate nothing noFamily, atHere, taken, next]
      have rest := ih (Run.advance trace executed) rfl rfl (current := next) rfl
      simpa only [Nat.add_assoc] using rest
  simpa only [Nat.zero_add] using extend (Run.start (started := started)) noFamily nothing plan

/-- Positive service exposes an already checked circuit as a single family. -/
theorem publish_startup {started : query.Query} {claim : family.FamilyClaim} {final : Nat}
    (available : started.family = some claim) (unpublished : started.exact = none)
    (pending : started.protected.status = .Pending) (empty : started.protected.published.val = [])
    (last : final + 1 = claim.entries.val.length) :
    ∃ after exact, Run started 1 after ∧ after.exact = some exact ∧ exact.root.val = final := by
  have noRows : started.protected.published.len = 0#usize := UScalar.eq_of_val_eq (by simp [empty])
  have indexEnd (size : Usize) : Usize.checked_add 0#usize size = some size := by
    have step := Usize.checked_add_bv_spec 0#usize size
    cases result : Usize.checked_add 0#usize size with
    | none => rw [result] at step; scalar_tac
    | some endIndex =>
      rw [result] at step
      congr 1
      exact UScalar.eq_of_val_eq (by have moved := step.2.1; scalar_tac)
  have active : 0#usize < 1#usize := by scalar_tac
  have lengthAt : claim.entries.len.val = claim.entries.val.length := rfl
  have cut := Usize.checked_sub_bv_spec claim.entries.len 1#usize
  cases cursor : Usize.checked_sub claim.entries.len 1#usize with
  | none =>
    rw [cursor] at cut
    change claim.entries.len.val < 1 at cut
    omega
  | some root =>
    rw [cursor] at cut
    have rootAt : root.val = claim.entries.len.val - 1 := cut.2.1
    obtain ⟨size, emits, _⟩ := FamilyCertificate.publication_size (fun _ => "") claim root
    let exactFamily : query.PublishedFamily := ⟨root, 0#usize, size⟩
    let after : query.Query := {started with exact := some exactFamily}
    let report : gate.Advance := ⟨.Complete, 1#usize, 0#usize, size, 1#usize⟩
    have taken : started.advance 1#usize = .ok (report, after) := by
      simp [after, report, exactFamily, query.Query.advance, gate.Query.impl.status, gate.Query.published_len,
        unpublished, available, pending, active, noRows, indexEnd, lift, cursor, emits]
    have used : report.spent.val = 1 := rfl
    refine ⟨after, exactFamily, ?_, rfl, ?_⟩
    · simpa only [Nat.zero_add, used] using Run.advance (Run.start (started := started)) taken
    · change root.val = final
      omega

end RwLogVerified.FamilyGate
