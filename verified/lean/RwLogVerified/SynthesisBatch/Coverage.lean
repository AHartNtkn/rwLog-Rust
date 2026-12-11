import RwLogVerified.SynthesisBatch.Model

open Aeneas Aeneas.Std Result rwlog_core RwLog

namespace RwLogVerified.SynthesisBatch

open RwLog.Optimized.Synthesis (Example Provenance Demand SourceSatisfies)
open RwLog.Optimized.SynthesisIndex (Index)

variable {nm : Option Nat → Sym} {names : Nat → Name}

def resolvedOrdinals : Event → List Nat
  | .Accepted w | .Refuted w _ => [w.ordinal.val]
  | .Done | .Pending _ => []

theorem EventAt.exact_interval {slots : Nat} {before after : State} {grammar : Provenance slots}
    {examples : List (Example slots)} {event : Event}
    (h : EventAt nm before after grammar examples event) :
    before.ordinal.val ≤ after.ordinal.val ∧
      resolvedOrdinals event = List.range' before.ordinal.val (after.ordinal.val - before.ordinal.val) := by
  cases event with
  | Done =>
    obtain ⟨_, rfl⟩ := h
    exact ⟨le_rfl, by simp [resolvedOrdinals]⟩
  | Pending why =>
    rw [h.1]
    exact ⟨le_rfl, by simp [resolvedOrdinals]⟩
  | Accepted w =>
    obtain ⟨hnext, _, _, hselected, _⟩ := h
    have hstep : after.ordinal.val = before.ordinal.val + 1 := by rw [hnext, hselected.next]
    exact ⟨by omega, by simp [resolvedOrdinals, hselected.sameOrdinal, hstep]⟩
  | Refuted w i =>
    obtain ⟨hnext, _, _, _, hselected, _, _, _⟩ := h
    have hstep : after.ordinal.val = before.ordinal.val + 1 := by rw [hnext, hselected.next]
    exact ⟨by omega, by simp [resolvedOrdinals, hselected.sameOrdinal, hstep]⟩

/-- A client may keep just the events from successive verified advances,
including any repeated suspensions. -/
inductive Trace {slots : Nat} (nm : Option Nat → Sym) (grammar : Provenance slots)
    (examples : List (Example slots)) : State → List Event → State → Prop where
  | nil (state : State) : Trace nm grammar examples state [] state
  | cons {before next after : State} {event : Event} {events : List Event} :
      EventAt nm before next grammar examples event → Trace nm grammar examples next events after →
      Trace nm grammar examples before (event :: events) after

theorem Trace.coverage {slots : Nat} {grammar : Provenance slots} {examples : List (Example slots)}
    {before after : State} {events : List Event} (trace : Trace nm grammar examples before events after) :
    before.ordinal.val ≤ after.ordinal.val ∧
      events.flatMap resolvedOrdinals = List.range' before.ordinal.val (after.ordinal.val - before.ordinal.val) := by
  induction trace with
  | nil => exact ⟨le_rfl, by simp⟩
  | @cons s t u event events hstep _ ih =>
    obtain ⟨hst, hevent⟩ := hstep.exact_interval
    obtain ⟨htu, hevents⟩ := ih
    refine ⟨hst.trans htu, ?_⟩
    have hmid : s.ordinal.val + (t.ordinal.val - s.ordinal.val) = t.ordinal.val := by omega
    have hsum : (t.ordinal.val - s.ordinal.val) + (u.ordinal.val - t.ordinal.val) =
        u.ordinal.val - s.ordinal.val := by omega
    have hcat := List.range'_append_1 (s := s.ordinal.val) (m := t.ordinal.val - s.ordinal.val)
      (n := u.ordinal.val - t.ordinal.val)
    rw [hmid, hsum] at hcat
    simpa only [List.flatMap_cons, hevent, hevents] using hcat

/-- A batch that reports completion resolved every ordinal of the bounded
prefix exactly once and in order. Pauses contribute no ordinal. -/
theorem complete_coverage {slots cap : Nat} {d : Demand slots} {P : Program} {model : List (Index slots)}
    {grammar : Provenance slots} {examples : List (Example slots)}
    {candidateLimit : U128} {start finish : State} {events : List Event}
    (htrace : Trace nm grammar examples start events finish) (hzero : start.ordinal.val = 0)
    (hs : BatchAt nm names P d cap model grammar examples candidateLimit finish)
    (hdone : EventAt nm finish finish grammar examples .Done) :
    events.flatMap resolvedOrdinals = List.range (min candidateLimit.val (packed grammar).count) := by
  rw [htrace.coverage.2, hzero, hdone.1, hs.endpos, Nat.sub_zero, List.range_eq_range']

theorem accepted_source {slots cap : Nat} {d : Demand slots} {P : Program}
    {model : List (Index slots)} {grammar : Provenance slots} {examples : List (Example slots)}
    {candidateLimit : U128} {before after : State} {limits : synthesis_batch.Limits}
    {witness : synthesis_witness.Witness}
    (h : Advanced nm names P d cap model grammar examples candidateLimit before limits (.Accepted witness) after) :
    ∃ p, Selected nm after.session.arena before.plan grammar before.ordinal witness p ∧
      grammar.Contains p ∧ SourceSatisfies P (call names before.plan) examples p.encode := by
  obtain ⟨_, _, p, hselected, hs⟩ := h.event
  have hplan : PlanAt nm names P d cap model grammar examples before.plan := h.plan ▸ h.state.plan
  have hmember := hselected.member
  exact ⟨p, hselected, hmember, fun e he =>
    (hplan.evaluator.exactEval p (hplan.allowed p hmember) e.observation e.expected).mpr (hs e he)⟩

theorem refuted_source {slots cap : Nat} {d : Demand slots} {P : Program}
    {model : List (Index slots)} {grammar : Provenance slots} {examples : List (Example slots)}
    {candidateLimit : U128} {before after : State} {limits : synthesis_batch.Limits}
    {witness : synthesis_witness.Witness} {position : Usize}
    (h : Advanced nm names P d cap model grammar examples candidateLimit before limits (.Refuted witness position) after) :
    ∃ p e, Selected nm after.session.arena before.plan grammar before.ordinal witness p ∧
      examples[position.val]? = some e ∧ CheckedPrefix examples p position.val ∧
      ¬SourceSatisfies P (call names before.plan) examples p.encode := by
  obtain ⟨_, _, p, e, hselected, he, hprefix, hs⟩ := h.event
  have hplan : PlanAt nm names P d cap model grammar examples before.plan := h.plan ▸ h.state.plan
  have hmember := hselected.member
  refine ⟨p, e, hselected, he, hprefix, fun source => hs ?_⟩
  exact (hplan.evaluator.exactEval p (hplan.allowed p hmember) e.observation e.expected).mp
    (source e (List.mem_of_getElem? he))

end RwLogVerified.SynthesisBatch
