import RwLogVerified.SynthesisCheckpoint.Model

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog alloc.vec

namespace RwLogVerified.SynthesisCheckpoint

open RwLog.Optimized.Synthesis (Example Provenance Demand)
open RwLog.Optimized.SynthesisIndex (Index)
open SynthesisBatch (BatchAt Plan)
open SynthesisIndex (maxCells)

variable {nm : Option Nat → Sym} {names : Nat → Name}

theorem max_events_spec : synthesis_checkpoint.MAX_EVENTS ⦃ bound => bound.val = maxCells ⦄ := by
  simpa only [synthesis_checkpoint.MAX_EVENTS, synthesis_index.MAX_CELLS] using SynthesisIndex.max_cells_spec

def StartedAt {slots : Nat} (nm : Option Nat → Sym) (names : Nat → Name) (P : Program)
    (d : Demand slots) (cap : Nat) (model : List (Index slots)) (grammar : Provenance slots)
    (examples : List (Example slots)) (limit : U128) (batch : synthesis_batch.State) (capacity : Usize) :
    core.result.Result State synthesis_batch.State → Prop
  | .Ok state => BufferedAt nm names P d cap model grammar examples limit state ∧ state.core = batch ∧
      state.capacity = capacity ∧ state.first = batch.ordinal ∧ state.events.val = []
  | .Err returned => returned = batch ∧ ¬(0 < capacity.val ∧ capacity.val ≤ maxCells)

theorem start_spec {slots cap : Nat} {d : Demand slots} (P : Program) (model : List (Index slots))
    (grammar : Provenance slots) (examples : List (Example slots)) (limit : U128)
    (batch : synthesis_batch.State) (capacity : Usize)
    (h : BatchAt nm names P d cap model grammar examples limit batch) :
    synthesis_checkpoint.start batch capacity ⦃ out =>
      StartedAt nm names P d cap model grammar examples limit batch capacity out ⦄ := by
  unfold synthesis_checkpoint.start
  split
  · have he : capacity.val = 0 := by scalar_tac
    rw [WP.spec_ok]
    exact ⟨rfl, fun hc => by have := hc.1; omega⟩
  · have hpositive : 0 < capacity.val := by scalar_tac
    step with max_events_spec as ⟨max, hmax⟩
    split
    · have hg : maxCells < capacity.val := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨rfl, fun hc => (Nat.not_le_of_lt hg) hc.2⟩
    · have hcap : capacity.val ≤ maxCells := by scalar_tac
      step with SynthesisBatch.cursor_spec batch as ⟨first, hfirst⟩
      subst first
      exact ⟨⟨h, hpositive, hcap, Nat.zero_le _, IntervalAt.empty _ _ _ _ _⟩, rfl, rfl, rfl, rfl⟩

theorem interval_spec (chunk : Chunk) : synthesis_checkpoint.interval chunk ⦃ first next =>
    first = chunk.first ∧ next = chunk.next ⦄ := by
  rw [synthesis_checkpoint.interval, WP.spec_ok]
  exact ⟨rfl, rfl⟩

theorem events_spec (chunk : Chunk) :
    synthesis_checkpoint.events chunk ⦃ events => events.val = chunk.events.val ⦄ := by
  rw [synthesis_checkpoint.events, WP.spec_ok]
  simp only [Vec.deref, Slice.from_val]

theorem ticks_spec (state : State) :
    synthesis_checkpoint.ticks state ⦃ out => out = state.core.session.arena.ticks ⦄ := by
  exact SynthesisBatch.ticks_spec state.core

structure DrainedAt {slots : Nat} (nm : Option Nat → Sym) (names : Nat → Name) (P : Program)
    (d : Demand slots) (cap : Nat) (model : List (Index slots)) (grammar : Provenance slots)
    (examples : List (Example slots)) (limit : U128) (before : State)
    (chunk : Chunk) (after : State) : Prop where
  state : BufferedAt nm names P d cap model grammar examples limit after
  core : after.core = before.core
  capacity : after.capacity = before.capacity
  next : after.first = before.core.ordinal
  reset : after.events.val = []
  records : ChunkAt nm before.core.session.arena before.core.plan grammar examples chunk
  first : chunk.first = before.first
  last : chunk.next = before.core.ordinal
  moved : chunk.events = before.events

/-- A drain returns exactly the buffered records. The entire core object,
including its prepared query and memo, survives the cut. -/
theorem drain_spec {slots cap : Nat} {d : Demand slots} (P : Program) (model : List (Index slots))
    (grammar : Provenance slots) (examples : List (Example slots)) (limit : U128)
    (state : State) (h : BufferedAt nm names P d cap model grammar examples limit state) :
    synthesis_checkpoint.drain state ⦃ chunk after =>
      DrainedAt nm names P d cap model grammar examples limit state chunk after ⦄ := by
  unfold synthesis_checkpoint.drain
  step with SynthesisBatch.cursor_spec state.core as ⟨next, hnext⟩
  subst next
  exact ⟨⟨h.core, h.positive, h.capacity, Nat.zero_le _, IntervalAt.empty _ _ _ _ _⟩,
    rfl, rfl, rfl, rfl, h.interval, rfl, rfl, rfl⟩

def FinishedAt {slots : Nat} (nm : Option Nat → Sym) (grammar : Provenance slots)
    (examples : List (Example slots)) (state : State) : core.result.Result synthesis_checkpoint.Released State → Prop
  | .Err returned => returned = state ∧ state.core.ordinal ≠ state.core.end
  | .Ok released => state.core.ordinal = state.core.end ∧
      released.session = state.core.session ∧ released.plan = state.core.plan ∧
      ChunkAt nm released.session.arena released.plan grammar examples released.last ∧
      released.last.first = state.first ∧ released.last.next = state.core.end ∧
      released.last.events = state.events

theorem finish_spec {slots cap : Nat} {d : Demand slots} (P : Program) (model : List (Index slots))
    (grammar : Provenance slots) (examples : List (Example slots)) (limit : U128)
    (state : State) (h : BufferedAt nm names P d cap model grammar examples limit state) :
    synthesis_checkpoint.finish state ⦃ out => FinishedAt nm grammar examples state out ⦄ := by
  unfold synthesis_checkpoint.finish
  step with SynthesisBatch.cursor_spec state.core as ⟨position, hposition⟩
  step with SynthesisBatch.end_spec state.core as ⟨last, hlast⟩
  split
  · have hn : state.core.ordinal ≠ state.core.end := by scalar_tac
    rw [WP.spec_ok]
    exact ⟨rfl, hn⟩
  · have he : state.core.ordinal = state.core.end := by scalar_tac
    step with drain_spec P model grammar examples limit state h as ⟨chunk, after, hcut⟩
    step with SynthesisBatch.release_spec after.core as ⟨session, plan, hs, hp⟩
    have hs' := hs.trans (congrArg synthesis_batch.State.session hcut.core)
    have hp' := hp.trans (congrArg synthesis_batch.State.plan hcut.core)
    exact ⟨he, hs', hp', by simpa only [hs', hp'] using hcut.records, hcut.first, hcut.last.trans he, hcut.moved⟩

end RwLogVerified.SynthesisCheckpoint
