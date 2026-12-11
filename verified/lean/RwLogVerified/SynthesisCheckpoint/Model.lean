import RwLogVerified.SynthesisBatch

open Aeneas Aeneas.Std Result rwlog_core RwLog alloc.vec

namespace RwLogVerified.SynthesisCheckpoint

open RwLog.Optimized.Synthesis (Example Provenance Demand Satisfies)
open RwLog.Optimized.SynthesisIndex (Index)
open SynthesisBatch (BatchAt Event Plan Selected CheckedPrefix EventAt WorkBound)
open SynthesisObservation (Retained)
open SynthesisIndex (maxCells)

abbrev State := synthesis_checkpoint.State
abbrev Chunk := synthesis_checkpoint.Chunk

variable {nm : Option Nat → Sym} {names : Nat → Name}

/-- A recorded row resolves only its selected syntax in the original grammar. -/
def DecisionAt {slots : Nat} (nm : Option Nat → Sym) (arena : store.Store)
    (plan : Plan) (grammar : Provenance slots) (examples : List (Example slots)) (event : Event)
    (ordinal : Nat) : Prop :=
  match event with
  | .Accepted w => w.ordinal.val = ordinal ∧
      ∃ p, Selected nm arena plan grammar w.ordinal w p ∧ Satisfies examples p
  | .Refuted w position => w.ordinal.val = ordinal ∧
      ∃ p e, Selected nm arena plan grammar w.ordinal w p ∧ examples[position.val]? = some e ∧
        CheckedPrefix examples p position.val ∧ p.eval e.observation ≠ e.expected
  | .Pending _ | .Done => False

theorem DecisionAt.extends {slots : Nat} {before after : store.Store} {plan : Plan} {grammar : Provenance slots}
    {examples : List (Example slots)} {event : Event} {i : Nat}
    (h : DecisionAt nm before plan grammar examples event i) (he : Extends before after) :
    DecisionAt nm after plan grammar examples event i := by
  cases event with
  | Pending _ | Done => exact h
  | Accepted _ =>
    obtain ⟨hi, p, hp, haccept⟩ := h
    exact ⟨hi, p, hp.extends he, haccept⟩
  | Refuted _ _ =>
    obtain ⟨hi, p, e, hp, hget, hprior, hreject⟩ := h
    exact ⟨hi, p, e, hp.extends he, hget, hprior, hreject⟩

structure IntervalAt {slots : Nat} (nm : Option Nat → Sym) (arena : store.Store)
    (plan : Plan) (grammar : Provenance slots) (examples : List (Example slots))
    (first next : Nat) (events : List Event) : Prop where
  order : first ≤ next
  rows : List.Forall₂ (DecisionAt nm arena plan grammar examples) events (List.range' first (next - first))

theorem IntervalAt.empty {slots : Nat} (arena : store.Store) (plan : Plan) (grammar : Provenance slots)
    (examples : List (Example slots)) (first : Nat) :
    IntervalAt nm arena plan grammar examples first first [] :=
  ⟨le_rfl, by simp⟩

theorem IntervalAt.extends {slots : Nat} {before after : store.Store} {plan : Plan} {grammar : Provenance slots}
    {examples : List (Example slots)} {first next : Nat} {events : List Event}
    (h : IntervalAt nm before plan grammar examples first next events) (he : Extends before after) :
    IntervalAt nm after plan grammar examples first next events :=
  ⟨h.order, h.rows.imp fun _ _ hr => hr.extends he⟩

theorem IntervalAt.append {slots : Nat} {arena : store.Store} {plan : Plan} {grammar : Provenance slots}
    {examples : List (Example slots)} {first middle last : Nat} {left right : List Event}
    (h₁ : IntervalAt nm arena plan grammar examples first middle left)
    (h₂ : IntervalAt nm arena plan grammar examples middle last right) :
    IntervalAt nm arena plan grammar examples first last (left ++ right) := by
  have hin : first + (middle - first) = middle := Nat.add_sub_of_le h₁.order
  have hlen : middle - first + (last - middle) = last - first := by
    have := h₁.order
    have := h₂.order
    omega
  have hcat := List.range'_append_1 (s := first) (m := middle - first) (n := last - middle)
  rw [hin, hlen] at hcat
  exact ⟨h₁.order.trans h₂.order, hcat ▸ List.rel_append h₁.rows h₂.rows⟩

theorem IntervalAt.push {slots : Nat} {arena : store.Store} {plan : Plan} {grammar : Provenance slots}
    {examples : List (Example slots)} {first next : Nat} {events : List Event} {event : Event}
    (h : IntervalAt nm arena plan grammar examples first next events)
    (he : DecisionAt nm arena plan grammar examples event next) :
    IntervalAt nm arena plan grammar examples first (next + 1) (events ++ [event]) := by
  apply h.append
  exact ⟨Nat.le_add_right _ _, by simpa using List.Forall₂.cons he List.Forall₂.nil⟩

abbrev ChunkAt {slots : Nat} (nm : Option Nat → Sym) (arena : store.Store) (plan : Plan)
    (grammar : Provenance slots) (examples : List (Example slots)) (chunk : Chunk) : Prop :=
  IntervalAt nm arena plan grammar examples chunk.first.val chunk.next.val chunk.events.val

structure BufferedAt {slots : Nat} (nm : Option Nat → Sym) (names : Nat → Name) (P : Program)
    (d : Demand slots) (cap : Nat) (model : List (Index slots)) (grammar : Provenance slots)
    (examples : List (Example slots)) (limit : U128) (state : State) : Prop where
  core : BatchAt nm names P d cap model grammar examples limit state.core
  positive : 0 < state.capacity.val
  capacity : state.capacity.val ≤ maxCells
  space : state.events.val.length ≤ state.capacity.val
  interval : IntervalAt nm state.core.session.arena state.core.plan grammar examples
    state.first.val state.core.ordinal.val state.events.val

def StatusAt {slots : Nat} (nm : Option Nat → Sym) (before after : State)
    (grammar : Provenance slots) (examples : List (Example slots)) :
    synthesis_checkpoint.Status → Prop
  | .DrainRequired => after = before ∧ before.events.val.length = before.capacity.val
  | .Done => after = before ∧ before.core.ordinal = before.core.end
  | .Pending reason => after.events = before.events ∧
      EventAt nm before.core after.core grammar examples (.Pending reason)
  | .Buffered => ∃ event, after.events.val = before.events.val ++ [event] ∧
      EventAt nm before.core after.core grammar examples event ∧
      DecisionAt nm after.core.session.arena after.core.plan grammar examples event before.core.ordinal.val

structure Advanced {slots : Nat} (nm : Option Nat → Sym) (names : Nat → Name) (P : Program)
    (d : Demand slots) (cap : Nat) (model : List (Index slots)) (grammar : Provenance slots)
    (examples : List (Example slots)) (limit : U128) (before : State) (limits : synthesis_batch.Limits)
    (status : synthesis_checkpoint.Status) (after : State) : Prop where
  state : BufferedAt nm names P d cap model grammar examples limit after
  plan : after.core.plan = before.core.plan
  endpos : after.core.end = before.core.end
  first : after.first = before.first
  capacity : after.capacity = before.capacity
  retained : Retained nm names P before.core.session after.core.session
    (WorkBound (nm none) names P grammar examples before.core limits)
  status : StatusAt nm before after grammar examples status

end RwLogVerified.SynthesisCheckpoint
