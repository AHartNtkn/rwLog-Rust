import RwLogVerified.SynthesisRefine.Entry

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog alloc.vec

namespace RwLogVerified.SynthesisRefine

open RwLog.Optimized.Synthesis (Example Provenance Demand)
open RwLog.Optimized.SynthesisIndex (Index)
open SynthesisBatch (ExampleAt PlanAt Selected)
open SynthesisCheckpoint (DecisionAt)
open SynthesisIndex (maxCells)

variable {nm : Option Nat → Sym} {names : Nat → Name}

private theorem selected_row {slots cap : Nat} {d : Demand slots} {P : Program}
    {model : List (Index slots)} {grammar : Provenance slots} {earlier : List (Example slots)}
    {snapshot : Snapshot} {i : Nat} {event : synthesis_batch.Event}
    (h : SnapshotAt nm names P d cap model grammar earlier snapshot)
    (hread : snapshot.released.last.events.val[i]? = some event) :
    ∃ ordinal, DecisionAt nm snapshot.released.session.arena snapshot.released.plan grammar earlier event ordinal := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hread
  let ordinals := List.range' snapshot.released.last.first.val
    (snapshot.released.last.next.val - snapshot.released.last.first.val)
  have hj : i < ordinals.length := h.recorded.rows.length_eq ▸ hi
  refine ⟨ordinals[i], ?_⟩
  simpa only [List.get_eq_getElem, he] using h.recorded.rows.get hi hj

/-- The refined candidate is chosen from a sealed accepted row. Its original
program handle is reused, and the active plan contains exactly the suffix. -/
theorem begin_spec {slots cap : Nat} {d : Demand slots} (P : Program) (model : List (Index slots))
    (grammar : Provenance slots) (earlier additional : List (Example slots)) (snapshot : Snapshot)
    (raw : Vec synthesis_batch.Example) (row capacity : Usize)
    (h : SnapshotAt nm names P d cap model grammar earlier snapshot)
    (hobs : List.Forall₂ ExampleAt raw.val additional) :
    synthesis_refine.begin snapshot row raw capacity ⦃ out =>
      StartedAt nm names P d cap model grammar earlier additional snapshot raw row capacity out ⦄ := by
  unfold synthesis_refine.begin
  dsimp only
  step with max_examples_spec as ⟨max, hmax⟩
  split
  · have hh : maxCells < capacity.val := by scalar_tac
    rw [WP.spec_ok]
    exact ⟨rfl, rfl, fun hf => (Nat.not_le_of_lt hh) hf.1⟩
  · have hcap : capacity.val ≤ maxCells := by scalar_tac
    split
    · have hh : capacity.val < snapshot.released.plan.examples.val.length := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨rfl, rfl, fun hf => (Nat.not_le_of_lt hh) ((Nat.le_add_right _ _).trans hf.2)⟩
    · have hsize : snapshot.released.plan.examples.val.length ≤ capacity.val := by scalar_tac
      step with Usize.sub_spec (x := capacity) (y := snapshot.released.plan.examples.len) (by scalar_tac)
        as ⟨left, hleft, _⟩
      split
      · have hh : capacity.val < snapshot.released.plan.examples.val.length + raw.val.length := by scalar_tac
        rw [WP.spec_ok]
        exact ⟨rfl, rfl, fun hf => (Nat.not_le_of_lt hh) hf.2⟩
      · have hsum : snapshot.released.plan.examples.val.length + raw.val.length ≤ capacity.val := by scalar_tac
        have hfits : Fits snapshot raw capacity := ⟨hcap, hsum⟩
        step with SynthesisCheckpoint.events_spec snapshot.released.last as ⟨events, hevents⟩
        split
        · have hh : snapshot.released.last.events.val.length ≤ row.val := by scalar_tac
          rw [WP.spec_ok]
          exact ⟨rfl, rfl, hfits, List.getElem?_eq_none hh⟩
        · have hi : row.val < events.val.length := by scalar_tac
          step with Slice.index_usize_spec events row hi as ⟨event, he⟩
          have hrow : snapshot.released.last.events.val[row.val]? = some event := by
            rw [← hevents, List.getElem?_eq_getElem hi, ← he]
          obtain ⟨_, hrecord⟩ := selected_row h hrow
          cases event with
          | Pending _ | Done => exact False.elim hrecord
          | Refuted witness pos =>
            rw [WP.spec_ok]
            exact ⟨rfl, rfl, hfits, witness, pos, hrow⟩
          | Accepted picked =>
            obtain ⟨_, p, hselected, hpassed⟩ := hrecord
            step with copy_witness_spec picked as ⟨witness, hw⟩
            step with copy_witness_spec witness as ⟨copied, hc⟩
            subst copied
            subst witness
            let plan : synthesis_batch.Plan := { snapshot.released.plan with examples := raw }
            have hplan : PlanAt nm names P d cap model grammar additional plan := change_examples h.plan raw hobs
            have hlimit : plan.examples.val.length ≤ maxCells :=
              (Nat.le_add_left _ _).trans (hsum.trans hcap)
            have hp : Selected nm snapshot.released.session.arena plan grammar picked.ordinal picked p :=
              ⟨hselected.root, hselected.sameOrdinal, hselected.next, hselected.read, hselected.code⟩
            step with start_selected_spec P model grammar additional snapshot.released.session plan picked p
              hplan h.session hlimit hp as ⟨batch, hbatch⟩
            let state : State := ⟨batch, snapshot.released.plan.examples, snapshot.released.last, picked⟩
            have hsame : earlierPlan state = snapshot.released.plan := by
              unfold earlierPlan state
              dsimp only
              rw [hbatch.plan]
            have hraw : batch.plan.examples = raw := by rw [hbatch.plan]
            have hproved : CandidateAt nm names P d cap model grammar earlier additional p state :=
              ⟨hbatch.state_at, by rw [hsame, hbatch.session]; exact hselected, h.plan.examples, hpassed,
                by rw [hsame, hbatch.session]; exact h.recorded, by rw [hraw]; exact hsum.trans hcap⟩
            exact ⟨hfits, p, ⟨hproved, hbatch.ordinal, hbatch.limit⟩, hbatch.session, rfl,
              hsame, hraw, hbatch.phase, hrow⟩

end RwLogVerified.SynthesisRefine
