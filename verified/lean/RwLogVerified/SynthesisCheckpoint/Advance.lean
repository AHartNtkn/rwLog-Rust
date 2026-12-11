import RwLogVerified.SynthesisCheckpoint.Model

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog alloc.vec

namespace RwLogVerified.SynthesisCheckpoint

open RwLog.Optimized.Synthesis (Example Provenance Demand)
open RwLog.Optimized.SynthesisIndex (Index)
open SynthesisBatch (Event EventAt WorkBound)
open SynthesisObservation (Retained)
open SynthesisIndex (max_cells_lt)

variable {nm : Option Nat → Sym} {names : Nat → Name}

/-- One call either stops before touching a full buffer or performs exactly
one checked core advance. Only resolved ordinal decisions are recorded. -/
theorem advance_spec {slots cap : Nat} {d : Demand slots} (hnm : Function.Injective nm)
    (state : State) (limits : synthesis_batch.Limits) (P : Program)
    (model : List (Index slots)) (grammar : Provenance slots) (examples : List (Example slots))
    (limit : U128) (h : BufferedAt nm names P d cap model grammar examples limit state)
    (hroom : ∀ witness position point, state.core.phase = .Evaluate witness position point →
      ¬limits.depth > synthesis_batch.MAX_DEPTH → ¬limits.scans > synthesis_batch.MAX_SCANS →
      Room state.core.session.arena (WorkBound (nm none) names P grammar examples state.core limits)) :
    synthesis_checkpoint.advance state limits ⦃ status after =>
      Advanced nm names P d cap model grammar examples limit state limits status after ⦄ := by
  unfold synthesis_checkpoint.advance
  dsimp only
  split
  · have hf : state.events.val.length = state.capacity.val := by scalar_tac
    rw [WP.spec_ok]
    exact ⟨h, rfl, rfl, rfl, rfl, Retained.refl state.core.session h.core.session _, rfl, hf⟩
  · have hspace : state.events.val.length < state.capacity.val := by have := h.space; scalar_tac
    have hpush : state.events.val.length < Usize.max := hspace.trans_le (h.capacity.trans max_cells_lt.le)
    step with SynthesisBatch.advance_spec hnm state.core limits P model grammar examples limit
      h.core hroom as ⟨event, core, taken⟩
    have history : IntervalAt nm core.session.arena core.plan grammar examples
        state.first.val state.core.ordinal.val state.events.val := by
      rw [taken.plan]
      exact h.interval.extends taken.retained.nodes
    have record (resolved : Event) (hevent : EventAt nm state.core core grammar examples resolved)
        (hrow : DecisionAt nm core.session.arena core.plan grammar examples resolved state.core.ordinal.val)
        (hnext : core.ordinal.val = state.core.ordinal.val + 1) :
        (do let v ← Vec.push state.events resolved
            ok (synthesis_checkpoint.Status.Buffered, { state with core, events := v })) ⦃ status after =>
          Advanced nm names P d cap model grammar examples limit state limits status after ⦄ := by
      step with Vec.push_spec state.events resolved hpush as ⟨events, hvec⟩
      have hnewspace : events.val.length ≤ state.capacity.val := by
        rw [hvec, List.length_append, List.length_singleton]
        exact hspace
      have hhist : IntervalAt nm core.session.arena core.plan grammar examples
          state.first.val core.ordinal.val events.val := by
        rw [hvec, hnext]
        exact history.push hrow
      exact ⟨⟨taken.state, h.positive, h.capacity, hnewspace, hhist⟩, taken.plan, taken.endpos, rfl, rfl,
        taken.retained, resolved, hvec, hevent, hrow⟩
    cases event with
    | Done =>
      obtain ⟨hdone, hsame⟩ := taken.event
      subst core
      rw [WP.spec_ok]
      exact ⟨h, rfl, rfl, rfl, rfl, Retained.refl state.core.session h.core.session _, rfl, hdone⟩
    | Pending reason =>
      have hs : core.ordinal = state.core.ordinal := taken.event.1
      have hh : IntervalAt nm core.session.arena core.plan grammar examples
          state.first.val core.ordinal.val state.events.val := by rwa [hs]
      rw [WP.spec_ok]
      exact ⟨⟨taken.state, h.positive, h.capacity, h.space, hh⟩, taken.plan, taken.endpos, rfl, rfl,
        taken.retained, rfl, taken.event⟩
    | Accepted witness =>
      obtain ⟨hn, _, p, hselected, hp⟩ := taken.event
      have hnext : core.ordinal.val = state.core.ordinal.val + 1 := by rw [hn, hselected.next]
      have hr : DecisionAt nm core.session.arena core.plan grammar examples (.Accepted witness)
          state.core.ordinal.val := by
        refine ⟨congrArg UScalar.val hselected.sameOrdinal, p, ?_, hp⟩
        rw [taken.plan, hselected.sameOrdinal]
        exact hselected
      exact record (.Accepted witness) taken.event hr hnext
    | Refuted witness position =>
      obtain ⟨hn, _, p, e, hselected, hi, hprefix, hbad⟩ := taken.event
      have hnext : core.ordinal.val = state.core.ordinal.val + 1 := by rw [hn, hselected.next]
      have hr : DecisionAt nm core.session.arena core.plan grammar examples (.Refuted witness position)
          state.core.ordinal.val := by
        refine ⟨congrArg UScalar.val hselected.sameOrdinal, p, e, ?_, hi, hprefix, hbad⟩
        rw [taken.plan, hselected.sameOrdinal]
        exact hselected
      exact record (.Refuted witness position) taken.event hr hnext

end RwLogVerified.SynthesisCheckpoint
