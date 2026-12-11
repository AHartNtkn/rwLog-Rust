import RwLogVerified.SynthesisRefine.Model

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog alloc.vec

namespace RwLogVerified.SynthesisRefine

open RwLog.Optimized.Synthesis (Example Provenance Demand Syntax)
open RwLog.Optimized.SynthesisIndex (Index index_exact)
open SynthesisBatch (BatchAt Plan PlanAt Selected CheckedPrefix packed)
open SynthesisCheckpoint (BufferedAt)
open SynthesisIndex (maxCells)

variable {nm : Option Nat → Sym} {names : Nat → Name}

def SealedAt {slots : Nat} (nm : Option Nat → Sym) (names : Nat → Name) (P : Program)
    (d : Demand slots) (cap : Nat) (model : List (Index slots)) (grammar : Provenance slots)
    (earlier : List (Example slots)) (state : synthesis_checkpoint.State) :
    core.result.Result Snapshot synthesis_checkpoint.State → Prop
  | .Ok snapshot => SnapshotAt nm names P d cap model grammar earlier snapshot ∧
      snapshot.released.session = state.core.session ∧ snapshot.released.plan = state.core.plan ∧
      snapshot.released.last.events = state.events
  | .Err returned => returned = state ∧ state.core.ordinal ≠ state.core.end

/-- The proof seals the final decisions and the precise evaluator snapshot
that produced them, including the immutable plan and retained arena handles. -/
theorem seal_spec {slots cap : Nat} {d : Demand slots} (P : Program) (model : List (Index slots))
    (grammar : Provenance slots) (earlier : List (Example slots)) (limit : U128)
    (state : synthesis_checkpoint.State) (hs : BufferedAt nm names P d cap model grammar earlier limit state) :
    synthesis_refine.seal state ⦃ result =>
      SealedAt nm names P d cap model grammar earlier state result ⦄ := by
  unfold synthesis_refine.seal
  step with SynthesisCheckpoint.finish_spec P model grammar earlier limit state hs as ⟨out, hout⟩
  cases out with
  | Err _ =>
    rw [WP.spec_ok]
    exact hout
  | Ok released =>
    obtain ⟨_, hsession, hplan, hrecords, _, _, hevents⟩ := hout
    rw [WP.spec_ok]
    exact ⟨⟨hplan.symm ▸ hs.core.plan, hsession.symm ▸ hs.core.session, hrecords⟩, hsession, hplan, hevents⟩

theorem examples_spec (snapshot : Snapshot) :
    synthesis_refine.examples snapshot ⦃ out => out.val = snapshot.released.plan.examples.val ⦄ := by
  rw [synthesis_refine.examples, WP.spec_ok]
  simp only [Vec.deref, Slice.from_val]

theorem chunk_spec (snapshot : Snapshot) :
    synthesis_refine.chunk snapshot ⦃ out => out = snapshot.released.last ⦄ := by
  rw [synthesis_refine.chunk, WP.spec_ok]

theorem release_spec (snapshot : Snapshot) :
    synthesis_refine.release snapshot ⦃ out => out = snapshot.released ⦄ := by
  rw [synthesis_refine.release, WP.spec_ok]

theorem ticks_spec (state : State) :
    synthesis_refine.ticks state ⦃ out => out = state.batch.session.arena.ticks ⦄ := by
  exact SynthesisBatch.ticks_spec state.batch

theorem copy_witness_spec (w : synthesis_witness.Witness) :
    synthesis_refine.copy_witness w ⦃ out => out = w ⦄ := by
  rw [synthesis_refine.copy_witness, WP.spec_ok]

theorem max_examples_spec : synthesis_refine.MAX_EXAMPLES ⦃ bound => bound.val = maxCells ⦄ := by
  simpa only [synthesis_refine.MAX_EXAMPLES, synthesis_index.MAX_CELLS] using SynthesisIndex.max_cells_spec

structure SeededAt {slots : Nat} (nm : Option Nat → Sym) (names : Nat → Name) (P : Program)
    (d : Demand slots) (cap : Nat) (model : List (Index slots)) (grammar : Provenance slots)
    (additional : List (Example slots)) (session : eval.Unfolding) (plan : Plan)
    (witness : synthesis_witness.Witness) (batch : synthesis_batch.State) : Prop where
  state_at : BatchAt nm names P d cap model grammar additional witness.next batch
  session : batch.session = session
  plan : batch.plan = plan
  ordinal : batch.ordinal = witness.ordinal
  limit : batch.end = witness.next
  phase : batch.phase = .Prepare witness 0#usize

/-- Start directly at point preparation for the previously materialized
syntax. There is no packed read or arena operation in this constructor. -/
theorem start_selected_spec {slots cap : Nat} {d : Demand slots} (P : Program) (model : List (Index slots))
    (grammar : Provenance slots) (additional : List (Example slots)) (session : eval.Unfolding)
    (plan : Plan) (witness : synthesis_witness.Witness) (p : Syntax slots)
    (hp : PlanAt nm names P d cap model grammar additional plan) (hs : UnfoldingAt nm names P session)
    (hsize : plan.examples.val.length ≤ maxCells)
    (hw : Selected nm session.arena plan grammar witness.ordinal witness p) :
    synthesis_batch.start_selected session plan witness ⦃ batch =>
      SeededAt nm names P d cap model grammar additional session plan witness batch ⦄ := by
  unfold synthesis_batch.start_selected
  rw [WP.spec_ok]
  have hi : witness.ordinal.val < (packed grammar).count :=
    ((index_exact grammar).1 witness.ordinal.val).mp (by simp only [hw.read, Option.isSome_some])
  have hlimit : witness.next.val ≤ (packed grammar).count := by
    rw [hw.next]
    exact hi
  have hnext : witness.ordinal.val < witness.next.val := by
    rw [hw.next]
    exact Nat.lt_succ_self _
  exact ⟨⟨hp, hs, hsize, (Nat.min_eq_left hlimit).symm, hnext.le,
    hnext, Nat.zero_le _, p, hw, CheckedPrefix.zero _ _⟩, rfl, rfl, rfl, rfl, rfl⟩

theorem complete_spec (state : State) (outcome : synthesis_refine.Outcome) :
    synthesis_refine.complete state outcome ⦃ out => CompletedFrame state outcome out ⦄ := by
  unfold synthesis_refine.complete
  step with SynthesisBatch.release_spec state.batch as ⟨session, suffix, hsession, hsuffix⟩
  subst suffix
  exact ⟨hsession, rfl, rfl, rfl, rfl, rfl⟩

end RwLogVerified.SynthesisRefine
