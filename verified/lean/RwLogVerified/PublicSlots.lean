import RwLogVerified.FamilyGate
import RwLogVerified.Publication

/-! The public ledger retains the exact reference and family catalogues. -/
namespace RwLogVerified.FamilyGate

open Aeneas Aeneas.Std Result rwlog_certificate
open SourceCertificate (returnedBind)

def partialIds (state : query.Query) : List Nat :=
  (List.range state.partial.val.length).map fun index =>
    (index + 1) * (scopeOf state).input.instructions.val.length

def exactIds (state : query.Query) : List Nat :=
  match state.exact with
  | none => []
  | some exact => if exact.index < exact.end then [exact.root.val] else []

structure SlotLayout (state : query.Query) (slots : List Publication.Observed) : Prop where
  ledger : Publication.At state.ledger slots
  references : Publication.references slots = List.range state.protected.published.val.length
  families : (Publication.families slots).Perm (partialIds state ++ exactIds state)

private theorem SlotLayout.frame {before after : query.Query} {slots : List Publication.Observed}
    (known : SlotLayout before slots) (cursor : after.protected = before.protected)
    (partials : after.partial.val = before.partial.val) (exposed : after.exact = before.exact)
    (retained : after.ledger = before.ledger) : SlotLayout after slots := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [retained] using known.ledger
  · simpa only [cursor] using known.references
  · simpa only [partialIds, scopeOf, cursor, partials, exactIds, exposed] using known.families

private theorem exact_length (state : query.Query) : (exactIds state).length ≤ 1 := by
  cases exposed : state.exact with
  | none => simp [exactIds, exposed]
  | some shown =>
    simp only [exactIds, exposed]
    split <;> simp

private theorem SlotLayout.capacity {state : query.Query} {slots : List Publication.Observed}
    (known : SlotLayout state slots) : state.ledger.length.val ≤ 2 * Usize.max + 1 := by
  have referenceCount : (Publication.references slots).length ≤ Usize.max := by
    rw [known.references, List.length_range]
    exact alloc.vec.Vec.property _
  have familyCount : (Publication.families slots).length ≤ Usize.max + 1 := by
    rw [known.families.length_eq, List.length_append]
    have partialCount : (partialIds state).length ≤ Usize.max := by
      simp only [partialIds, List.length_map, List.length_range]
      exact alloc.vec.Vec.property _
    have last := exact_length state
    omega
  have total := Publication.projection_lengths slots
  rw [known.ledger.length]
  omega

private theorem exact_ids_frame {before after : query.Query} (exposed : after.exact = before.exact) :
    exactIds after = exactIds before := by
  simp only [exactIds, exposed]

private theorem finish_slots {before after : query.Query} {slots : List Publication.Observed}
    (known : SlotLayout before slots) (cursor : after.protected = before.protected)
    (exposed : after.exact = before.exact) (saved : LowerSlot before after) :
    ∃ next, SlotLayout after next := by
  cases saved with
  | unchanged catalogue retained => exact ⟨slots, known.frame cursor catalogue exposed retained⟩
  | @appended claim id catalogue address recorded =>
    refine ⟨slots ++ [.family id], Publication.record_family_of_ok known.ledger recorded, ?_, ?_⟩
    · rw [Publication.references_append, cursor, known.references]
      simp [Publication.references]
    · have added : partialIds after = partialIds before ++ [id.val] := by
        unfold partialIds
        simp only [scopeOf, cursor, catalogue, List.length_append, List.length_singleton,
          List.range_succ, List.map_append, List.map_singleton]
        rw [address, scopeOf]
      rw [added, exact_ids_frame exposed, Publication.families_append]
      change (Publication.families slots ++ [id.val]).Perm
        ((partialIds before ++ [id.val]) ++ exactIds before)
      exact (known.families.append_right _).trans (by
        rw [List.append_assoc, List.append_assoc]
        exact List.Perm.append_left _ (List.perm_append_comm))


private theorem recorded_slots {prepared serviced recorded : query.Query}
    {work : Usize} {available : Bool} {report : gate.Advance}
    {slots : List Publication.Observed} (known : SlotLayout prepared slots)
    (service : Observation prepared work available report serviced)
    (executed : serviced.record_public (core.option.Option.is_none prepared.exact) report = .ok recorded) :
    ∃ next, SlotLayout recorded next := by
  have frame := recorded_frame executed
  cases service with
  | @delegated next waiting ran kept =>
    rw [kept] at executed frame
    simp only [query.Query.record_public, waiting, core.option.Option.is_none] at executed
    obtain ⟨⟨result, ledger⟩, written, returned⟩ := returnedBind executed
    have readout : ledger = recorded.ledger := congrArg query.Query.ledger (Result.ok_injective returned)
    obtain ⟨_, _, firstAt, endAt, appended, _, _⟩ := Gate.advance_publication ran
    have ordered : report.first.val ≤ report.end.val := by
      rw [firstAt, endAt, appended, List.length_append]
      omega
    have total : prepared.ledger.length.val + (report.end.val - report.first.val) ≤ U128.max := by
      have cap := known.capacity
      have last : report.end.val ≤ Usize.max := endAt.symm ▸ alloc.vec.Vec.property _
      have wide := Publication.publication_capacity
      omega
    obtain ⟨_, indexed⟩ := Publication.record_reference_observed known.ledger ordered total
      (readout ▸ written)
    refine ⟨slots ++ Publication.referenceSlots report.first report.end, ?_⟩
    rw [frame]
    refine ⟨indexed, ?_, ?_⟩
    · change Publication.references (slots ++ Publication.referenceSlots report.first report.end) =
        List.range next.published.val.length
      rw [Publication.references_append, known.references, ← firstAt, ← endAt]
      exact Publication.references_telescope ordered
    · simpa only [Publication.families_append, Publication.families_referenceSlots, List.append_nil,
        partialIds, scopeOf, Gate.advance_keeps_input ran, exactIds, waiting] using known.families
  | @published claim shown size waiting _ _ _ _ _ _ kept _ =>
    rw [kept] at executed frame
    by_cases nonempty : shown.index < shown.end
    · simp only [query.Query.record_public, waiting, core.option.Option.is_none, ite_true,
        nonempty] at executed
      obtain ⟨⟨result, ledger⟩, written, returned⟩ := returnedBind executed
      have readout : ledger = recorded.ledger := congrArg query.Query.ledger (Result.ok_injective returned)
      have total : prepared.ledger.length.val + 1 ≤ U128.max := by
        have cap := known.capacity
        have wide := Publication.publication_capacity
        omega
      obtain ⟨_, indexed⟩ := Publication.record_family_observed known.ledger total (readout ▸ written)
      refine ⟨slots ++ [.family shown.root], ?_⟩
      rw [frame]
      refine ⟨indexed, ?_, ?_⟩
      · rw [Publication.references_append]
        simpa [Publication.references] using known.references
      · have before : (Publication.families slots).Perm (partialIds prepared) := by
          simpa only [exactIds, waiting, List.append_nil] using known.families
        change (Publication.families (slots ++ [.family shown.root])).Perm
          (partialIds prepared ++ (if shown.index < shown.end then [shown.root.val] else []))
        rw [ite_eq_left nonempty, Publication.families_append]
        exact before.append_right _
    · simp only [query.Query.record_public, waiting, core.option.Option.is_none,
        nonempty, ite_false] at executed
      obtain rfl := (Result.ok_injective executed).symm
      refine ⟨slots, known.ledger, known.references, ?_⟩
      change (Publication.families slots).Perm
        (partialIds prepared ++ (if shown.index < shown.end then [shown.root.val] else []))
      simpa only [ite_eq_right nonempty, exactIds, waiting] using known.families
  | settled previous kept _ =>
    rw [kept] at executed
    simp only [query.Query.record_public, previous, core.option.Option.is_none] at executed
    obtain rfl := (Result.ok_injective executed).symm
    exact ⟨slots, known⟩

/-- Successful public runs maintain a ledger for every protected row and
exactly the retained partial families and exposed exact root. -/
theorem Run.public_slots {started after : query.Query} {credits : Nat}
    (trace : Run started credits after) (noFamily : started.family = none)
    (noExact : started.exact = none) (noAdmission : started.admission = none)
    (emptyPartial : started.partial.val = []) (emptyProtected : started.protected.published.val = [])
    (emptyLedger : publication.Ledger.new = .ok started.ledger) :
    ∃ slots, SlotLayout after slots := by
  induction trace with
  | start =>
    have empty := Publication.new_spec
    rw [emptyLedger, WP.spec_ok] at empty
    exact ⟨[], empty, by simp [Publication.references, emptyProtected],
      by simp [Publication.families, partialIds, exactIds, emptyPartial, noExact]⟩
  | @advance before after credits work available out proposal prior executed ih =>
    obtain ⟨slots, known⟩ := ih
    obtain ⟨scopeAt, certified, _, _⟩ := prior.certified_service noFamily noExact noAdmission emptyPartial
    obtain ⟨prepared, serviced, recorded, stage, service, writeout, finish, _, _⟩ :=
      advance_parts executed
    have ready : SlotLayout prepared slots ∧ prepared.exact = before.exact ∧
        scopeOf prepared = scopeOf started ∧ Pipeline (scopeOf started) prepared := by
      rcases staged stage with rfl | ⟨offer, nothing, admitted, rfl⟩
      · exact ⟨known, rfl, scopeAt, certified⟩
      · refine ⟨known.frame rfl rfl rfl rfl, rfl, scopeAt, ⟨certified.1, ?_, certified.2.2⟩⟩
        intro current stored
        obtain rfl := Option.some.inj stored
        exact ⟨nothing, scopeAt ▸ admitted⟩
    obtain ⟨preparedSlots, waiting, scopeReady, preparedAt⟩ := ready
    have servicedAt : scopeOf serviced = scopeOf started ∧ Pipeline (scopeOf started) serviced := by
      cases service with
      | delegated _ ran kept =>
        rw [kept]
        refine ⟨?_, preparedAt⟩
        simpa only [scopeOf, Gate.advance_keeps_input ran] using scopeReady
      | published _ _ _ _ _ _ _ kept _ =>
        rw [kept]
        exact ⟨scopeReady, preparedAt⟩
      | settled _ kept _ =>
        rw [kept]
        exact ⟨scopeReady, preparedAt⟩
    have ran : serviced.record_public (core.option.Option.is_none prepared.exact) out.report =
        .ok recorded := by rw [waiting]; exact writeout
    obtain ⟨next, nextAt⟩ := recorded_slots preparedSlots service ran
    have frame := recorded_frame writeout
    have recordedAt : scopeOf recorded = scopeOf started ∧ Pipeline (scopeOf started) recorded := by
      rw [frame]
      exact servicedAt
    obtain ⟨cursor, _, exposed, _, _, saved⟩ :=
      finish.preserves recordedAt.1 recordedAt.2
    exact finish_slots nextAt cursor exposed saved

/-- The native reader follows the checked ledger slot. Reference slots use
the protected row accessor and family slots return their native ID. -/
theorem read_answer_view {state : query.Query} {slots : List Publication.Observed}
    (known : SlotLayout state slots) (index : U128) :
    match slots[index.val]? with
    | none => state.read_answer index = .ok none
    | some (.family id) => state.read_answer index = .ok (some (.Family id))
    | some (.reference row) =>
      ∃ physical : Usize, physical.val = row ∧
        state.read_answer index = (do
          let result ← state.protected.read_answer physical
          ok (result.map query.ExactAnswer.Span)) := by
  obtain ⟨found, execution, exactRead⟩ := Gate.result_witness
    (Publication.read_spec state.ledger slots index known.ledger)
  rw [← exactRead, query.Query.read_answer, execution, bind_ok]
  cases found with
  | none => rfl
  | some slot =>
    cases slot with
    | Family _ => rfl
    | Reference row =>
      refine ⟨row, rfl, ?_⟩
      have aligned : (fun (result : Option answer.SpanReadout) =>
          match result with
          | none => ok none
          | some span => ok (some (.Span span : query.ExactAnswer))) =
          (fun result => ok (result.map query.ExactAnswer.Span)) := by
        funext result
        cases result <;> rfl
      exact congrArg (Std.bind (state.protected.read_answer row)) aligned

end RwLogVerified.FamilyGate
