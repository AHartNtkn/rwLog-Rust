import RwLogVerified.DirectReference.ProtectedRound
import RwLog.Optimized.EpochLaws

/-! Ordered observations of successive rounds of the extracted reference. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std rwlog_certificate RwLog
open SourceCertificate (RawExpr RawProgram)
open RwLog.Optimized.EpochNormalize (roundSpans roundFinal roundSpans_cover)
open Gate (ReferenceRun)

abbrev RoomAlong (start : machine.Reference) : Prop :=
  ∀ {steps rows state}, ReferenceRun start steps rows .Pending state → RootVisit state →
    ProtectedRoom state ∧ state.depth.val + 1 ≤ Usize.max

/-- A finite observation horizon only needs capacity for rounds up to that
depth. The resource premise says nothing about later, possibly unbounded,
protected work. -/
abbrev RoomThrough (start : machine.Reference) (depth : Nat) : Prop :=
  ∀ {steps rows state}, ReferenceRun start steps rows .Pending state → RootVisit state →
    state.depth.val ≤ depth → ProtectedRoom state ∧ state.depth.val + 1 ≤ Usize.max

/-- Pinned spans from the consecutive depths represented by a native prefix. -/
def pinnedRounds (P : Program) (q : Rel) (first count : Nat) : List Span :=
  (List.range' first count).flatMap (roundSpans P q)

theorem mem_pinnedRounds {P : Program} {q : Rel} {first count : Nat} {span : Span} :
    span ∈ pinnedRounds P q first count ↔
      ∃ depth, first ≤ depth ∧ depth < first + count ∧ span ∈ roundSpans P q depth := by
  simp only [pinnedRounds, List.mem_flatMap, List.mem_range'_1]
  constructor
  · rintro ⟨depth, ⟨first, last⟩, spans⟩
    exact ⟨depth, first, last, spans⟩
  · rintro ⟨depth, first, last, spans⟩
    exact ⟨depth, ⟨first, last⟩, spans⟩

structure ObservedPrefix (raw : RawProgram) (query : RawExpr) (spell : Nat → Sym)
    (before after : machine.Reference) (status : gate.Status) (rows : List Usize)
    (fuel last steps : Nat) : Prop where
  covered : before.depth.val ≤ last ∧ last ≤ before.depth.val + fuel
  emitted : List.Forall₂ (ConcreteRowAt spell after) rows
    (pinnedRounds (sourceProgram raw) (sourceRel query) before.depth.val (last + 1 - before.depth.val))
  earlier : ∀ depth, before.depth.val ≤ depth → depth < last →
    roundFinal (sourceProgram raw) (sourceRel query) depth = false
  exit : (status = .Complete ∧ roundFinal (sourceProgram raw) (sourceRel query) last = true) ∨
    (status = .Pending ∧ last = before.depth.val + fuel ∧ fuel + 1 ≤ steps ∧
      roundFinal (sourceProgram raw) (sourceRel query) last = false)

private theorem append_rows {spell : Nat → Sym} {state : machine.Reference}
    {r s : List Usize} {a b : List Span}
    (lhs : List.Forall₂ (ConcreteRowAt spell state) r a)
    (rhs : List.Forall₂ (ConcreteRowAt spell state) s b) :
    List.Forall₂ (ConcreteRowAt spell state) (r ++ s) (a ++ b) := by
  induction lhs with
  | nil => exact rhs
  | cons first _ ih => exact .cons first ih

/-- For a fixed public deadline, reserve only rounds which can start by
that deadline. The worklist and arena premises apply to those rounds. -/
abbrev RoomForSteps (start : machine.Reference) (slots : Nat) : Prop :=
  ∀ {steps rows state}, ReferenceRun start steps rows .Pending state → RootVisit state →
    steps ≤ slots → ProtectedRoom state ∧ state.depth.val + 1 ≤ Usize.max

/-- A round costs either one depth increment or the actual number of machine
steps. The two callers need the same ordered prefix and different horizons. -/
private theorem finish_horizon (byWork : Bool) {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {spell : Nat → Sym} {start : machine.Reference}
    (checked : SourceCertificate.SourceAt raw query tape) (source : LeafInputAt spell tape start.input)
    (bodies : start.input.bodies.val = tape.bodies.val) (root : start.input.root = tape.root)
    (distinct : Function.Injective spell) (initial : RootVisit start)
    (arena : LeafArenaAt spell tape start) (fuel : Nat)
    (room : ∀ {steps rows state}, ReferenceRun start steps rows .Pending state → RootVisit state →
      (if byWork then steps ≤ fuel else state.depth.val ≤ start.depth.val + fuel) →
        ProtectedRoom state ∧ state.depth.val + 1 ≤ Usize.max) :
    ∃ after steps rows status last n, ReferenceRun start steps rows status after ∧
      LeafHeapExtends start after ∧ ObservedPrefix raw query spell start after status rows n last steps ∧
      (if byWork then fuel < steps ∨ status = .Complete else n = fuel) := by
  induction fuel using Nat.strong_induction_on generalizing start with
  | h fuel ih =>
    obtain ⟨capacity, depthRoom⟩ := room (.pause start) initial (by split <;> omega)
    obtain ⟨middle, steps, rows, status, ran, observed⟩ :=
      finish_protected_round checked source bodies root distinct initial arena capacity depthRoom
    have single : start.depth.val + 1 - start.depth.val = 1 := by omega
    have exited := observed.exit
    by_cases final : roundFinal (sourceProgram raw) (sourceRel query) start.depth.val = true
    · rw [ite_eq_left final] at exited
      refine ⟨middle, steps, rows, status, start.depth.val, fuel, ran, observed.heap,
        ⟨⟨le_rfl, by omega⟩, ?_, by omega, .inl ⟨exited.1, final⟩⟩, ?_⟩
      · simpa [pinnedRounds, single, List.range'_succ] using observed.emitted
      · split
        · exact .inr exited.1
        · rfl
    rw [ite_eq_right final] at exited
    obtain ⟨rfl, depth, next⟩ := exited
    let charge := if byWork then steps else 1
    have paid : 0 < charge := by unfold charge; split; exact observed.worked; decide
    by_cases cutoff : fuel < charge
    · refine ⟨middle, steps, rows, .Pending, start.depth.val, 0, ran, observed.heap,
        ⟨⟨le_rfl, by omega⟩, ?_, by omega,
          .inr ⟨rfl, rfl, observed.worked, Bool.eq_false_iff.mpr final⟩⟩, ?_⟩
      · simpa [pinnedRounds, single, List.range'_succ] using observed.emitted
      · unfold charge at cutoff
        split_ifs at *
        · exact .inl cutoff
        · omega
    have remaining : ∀ {used emitted state}, ReferenceRun middle used emitted .Pending state →
        RootVisit state → (if byWork then used ≤ fuel - charge
          else state.depth.val ≤ middle.depth.val + (fuel - charge)) →
        ProtectedRoom state ∧ state.depth.val + 1 ≤ Usize.max := by
      intro used emitted state later ready bounded
      apply room (ran.append_pending later) ready
      unfold charge at *
      split_ifs at * <;> omega
    obtain ⟨after, credits, more, status, last, n, rest, heap, observedRest, stop⟩ :=
      ih (fuel-charge) (by omega) (observed.input.symm ▸ source)
        (by rw [observed.input]; exact bodies) (by rw [observed.input]; exact root) next observed.arena remaining
    refine ⟨after, steps + credits, rows ++ more, status, last, n+1, ran.append_pending rest,
      observed.heap.trans heap, ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
    · have := observedRest.covered.1
      omega
    · have := observedRest.covered.2
      omega
    · have retained := observed.emitted.imp (fun _ _ known => known.kept heap)
      have result := append_rows retained observedRest.emitted
      have count : last + 1 - start.depth.val = (last + 1 - middle.depth.val) + 1 := by
        have := observedRest.covered.1
        omega
      have layout : pinnedRounds (sourceProgram raw) (sourceRel query) start.depth.val
          (last + 1 - start.depth.val) =
        roundSpans (sourceProgram raw) (sourceRel query) start.depth.val ++
          pinnedRounds (sourceProgram raw) (sourceRel query) middle.depth.val
            (last + 1 - middle.depth.val) := by
        rw [pinnedRounds, count, List.range'_succ, List.flatMap_cons, pinnedRounds, depth]
      rwa [layout]
    · intro d lower upper
      by_cases first : d = start.depth.val
      · rw [first]
        exact Bool.eq_false_iff.mpr final
      · exact observedRest.earlier d (by omega) upper
    · rcases observedRest.exit with complete | ⟨pending, lastDepth, spent, hasMore⟩
      · exact .inl complete
      · exact .inr ⟨pending, by omega, by have := observed.worked; omega, hasMore⟩
    · unfold charge at *
      split_ifs at *
      · exact stop.imp_left (by omega)
      · omega

/-- Execute through a finite pinned depth, or stop at the first final round.
The only progress premises are capacities of reached native states. -/
theorem finish_protected_prefix {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {spell : Nat → Sym} {start : machine.Reference}
    (checked : SourceCertificate.SourceAt raw query tape) (source : LeafInputAt spell tape start.input)
    (bodies : start.input.bodies.val = tape.bodies.val) (root : start.input.root = tape.root)
    (distinct : Function.Injective spell) (initial : RootVisit start)
    (arena : LeafArenaAt spell tape start) (fuel : Nat)
    (room : RoomThrough start (start.depth.val + fuel)) :
    ∃ after steps rows status last, ReferenceRun start steps rows status after ∧
      LeafHeapExtends start after ∧ ObservedPrefix raw query spell start after status rows fuel last steps := by
  obtain ⟨after, steps, rows, status, last, n, ran, heap, seen, bound⟩ :=
    finish_horizon false checked source bodies root distinct initial arena fuel
      (fun ran ready depth => room ran ready depth)
  change n = fuel at bound
  exact ⟨after, steps, rows, status, last, ran, heap, bound ▸ seen⟩

theorem finish_protected_slots {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {spell : Nat → Sym} {start : machine.Reference}
    (checked : SourceCertificate.SourceAt raw query tape) (source : LeafInputAt spell tape start.input)
    (bodies : start.input.bodies.val = tape.bodies.val) (root : start.input.root = tape.root)
    (distinct : Function.Injective spell) (initial : RootVisit start)
    (arena : LeafArenaAt spell tape start) (fuel : Nat)
    (room : RoomForSteps start fuel) :
    ∃ after steps rows status last n, ReferenceRun start steps rows status after ∧
      LeafHeapExtends start after ∧ ObservedPrefix raw query spell start after status rows n last steps ∧
      (fuel < steps ∨ status = .Complete) :=
  finish_horizon true checked source bodies root distinct initial arena fuel
    (fun ran ready bound => room ran ready bound)

end RwLogVerified.DirectReference
