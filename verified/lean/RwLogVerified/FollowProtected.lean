import RwLogVerified.FamilyGate
import RwLogVerified.Publication

/-! A protected-only plan remains realizable through the same public query
and its ordered publication ledger. -/

namespace RwLogVerified.FamilyGate

open Aeneas Aeneas.Std Result rwlog_certificate

def referenceHistory (state : gate.Query) : List Publication.Observed :=
  (List.range state.published.val.length).map Publication.Observed.reference

private theorem segment_limit {ledger : publication.Ledger} {slots : List Publication.Observed}
    (checked : Publication.At ledger slots) : ledger.segments.val.length ≤ ledger.length.val := by
  have reached : ∀ (i : Nat) (segment : publication.Segment),
      ledger.segments.val[i]? = some segment → i < segment.end.val := by
    intro i
    induction i with
    | zero =>
      intro segment read
      have nonempty := (checked.fits _ _ read).1
      omega
    | succ i ih =>
      intro segment read
      have inside := (List.getElem?_eq_some_iff.mp read).choose
      have preceding : i < ledger.segments.val.length := by omega
      let prior := ledger.segments.val[i]'preceding
      have priorAt : ledger.segments.val[i]? = some prior := List.getElem?_eq_getElem preceding
      have used := ih prior priorAt
      have separated := checked.separated _ _ _ _ (Nat.lt_succ_self i) priorAt read
      have nonempty := (checked.fits _ _ read).1
      omega
  cases quantity : ledger.segments.val.length with
  | zero => omega
  | succ last =>
    have inside : last < ledger.segments.val.length := by omega
    let segment := ledger.segments.val[last]'inside
    have read : ledger.segments.val[last]? = some segment := List.getElem?_eq_getElem inside
    have used := reached last segment read
    have bounded := (checked.fits _ _ read).2.1
    omega

private theorem history_append {before after : gate.Query} {first stop : Usize}
    (firstAt : first.val = before.published.val.length) (stopAt : stop.val = after.published.val.length)
    (ordered : first.val ≤ stop.val) :
    referenceHistory before ++ Publication.referenceSlots first stop = referenceHistory after := by
  simp only [referenceHistory, Publication.referenceSlots, ← firstAt, ← stopAt]
  conv_rhs => rw [show stop.val = first.val + (stop.val - first.val) by omega, List.range_add]
  simp only [List.map_append, List.map_map, Function.comp_def]

private theorem append_reference {before after : gate.Query} {work : Usize} {available : Bool}
    {report : gate.Advance} {ledger : publication.Ledger}
    (checked : Publication.At ledger (referenceHistory before))
    (executed : before.advance work available = .ok (report, after)) :
    ∃ next, ledger.record_reference report.first report.end = .ok (some (), next) ∧
      Publication.At next (referenceHistory after) := by
  obtain ⟨_, _, firstAt, endAt, published, _, _⟩ := Gate.advance_publication executed
  have ordered : report.first.val ≤ report.end.val := by
    rw [firstAt, endAt, published, List.length_append]
    omega
  have history := history_append firstAt endAt ordered
  have lengthAt : ledger.length.val = report.first.val := by
    simpa [referenceHistory, firstAt] using checked.length
  by_cases same : report.end = report.first
  · refine ⟨ledger, by rw [same, Publication.record_reference_empty], ?_⟩
    rw [← history]
    simpa [Publication.referenceSlots, same] using checked
  · have positive : report.first.val < report.end.val :=
      Nat.lt_of_le_of_ne ordered (fun valAt => same (UScalar.eq_of_val_eq valAt.symm))
    have room : ledger.segments.val.length < Usize.max := by
      have used := segment_limit checked
      rw [lengthAt] at used
      scalar_tac
    have maxWide : Usize.max ≤ U128.max := by
      rcases Usize.bounds_eq with bound | bound <;>
        simp [bound, U32.max_eq, U64.max_eq, U128.max_eq]
    have total : ledger.length.val + (report.end.val - report.first.val) ≤ U128.max := by
      rw [lengthAt, Nat.add_sub_of_le ordered]
      exact (by scalar_tac : report.end.val ≤ Usize.max).trans maxWide
    obtain ⟨⟨flag, next⟩, ran, accepted⟩ := Gate.result_witness
      (Publication.record_reference_succeeds ledger _ _ ordered total room)
    obtain rfl : flag = some () := accepted
    refine ⟨next, ran, ?_⟩
    rw [← history]
    exact Publication.record_reference_of_ok checked ran

private theorem delegate {state : query.Query} {work : Usize} {available : Bool}
    {report : gate.Advance} {middle : gate.Query}
    (nothing : state.exact = none) (noFamily : state.family = none) (noAdmission : state.admission = none)
    (ledgerAt : Publication.At state.ledger (referenceHistory state.protected))
    (executed : state.protected.advance work available = .ok (report, middle)) :
    ∃ out ledger, state.advance work available none =
      .ok (out, {state with «protected» := middle, ledger}) ∧
      Publication.At ledger (referenceHistory middle) := by
  obtain ⟨ledger, appended, checked⟩ := append_reference ledgerAt executed
  have staged : state.stage work none = .ok state := by
    unfold query.Query.stage
    split <;> simp [noFamily, noAdmission, core.option.Option.is_none]
  have served : state.service work available = .ok (report, {state with «protected» := middle}) := by
    unfold query.Query.service
    rw [nothing]
    by_cases positive : 0#usize < work
    · cases status : state.protected.status <;>
        simp [positive, noFamily, status, gate.Query.impl.status, executed, bind_ok]
    · simp [positive, executed, bind_ok]
  have recorded : ({state with «protected» := middle} : query.Query).record_public true report =
      .ok {state with «protected» := middle, ledger} := by
    simp [query.Query.record_public, nothing, appended, bind_ok]
  rw [nothing, noAdmission] at recorded
  let slots := match report.status with
    | .Pending => report.graph_slots
    | _ => 0#usize
  refine ⟨⟨report, slots, state.ledger.length, ledger.length⟩, ledger, ?_, checked⟩
  rcases report with ⟨status, spent, first, last, graphSlots⟩
  cases available <;> cases status <;>
    simp [query.Query.advance, publication.Ledger.len, staged, served, recorded, nothing,
      noAdmission, core.option.Option.is_none, core.option.Option.is_some, slots, bind_ok]

/-- A native protected trace can be served through the public query without
optimizer offers, retaining every published reference slot in order. -/
theorem follow_protected {started : query.Query} {credits : Nat} {target : gate.Query}
    (noFamily : started.family = none) (nothing : started.exact = none) (noAdmission : started.admission = none)
    (emptyPartial : started.partial.val = []) (emptyProtected : started.protected.published.val = [])
    (emptyLedger : publication.Ledger.new = .ok started.ledger)
    (plan : Gate.PublicRun started.protected credits target) :
    ∃ total after, Run started total after ∧ after.protected = target ∧ after.exact = none ∧
      after.partial.val = [] ∧ Publication.At after.ledger (referenceHistory target) := by
  have extend {current : query.Query} {initial spent : Nat} {target : gate.Query}
      (trace : Run started initial current) (noFamily : current.family = none) (nothing : current.exact = none)
      (noAdmission : current.admission = none) (emptyPartial : current.partial.val = [])
      (indexed : Publication.At current.ledger (referenceHistory current.protected))
      (remaining : Gate.PublicRun current.protected spent target) :
      ∃ total after, Run started total after ∧ after.protected = target ∧ after.exact = none ∧
        after.partial.val = [] ∧ Publication.At after.ledger (referenceHistory target) := by
    generalize currentAt : current.protected = before at remaining
    induction remaining generalizing current initial with
    | stop final => exact ⟨initial, current, trace, currentAt, nothing, emptyPartial, currentAt ▸ indexed⟩
    | @more before middle final work available report rest ran suffix ih =>
      have serviced : current.protected.advance work available = .ok (report, middle) := by
        rwa [currentAt]
      obtain ⟨out, ledger, actual, preserved⟩ := delegate nothing noFamily noAdmission indexed serviced
      exact ih (Run.advance trace actual) noFamily nothing noAdmission emptyPartial preserved rfl
  have indexed := Publication.new_spec
  rw [emptyLedger, WP.spec_ok] at indexed
  exact extend .start noFamily nothing noAdmission emptyPartial
    (by simpa [referenceHistory, emptyProtected] using indexed) plan

end RwLogVerified.FamilyGate
