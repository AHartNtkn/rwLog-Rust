import RwLogVerified.DirectReference.PublicRows
import RwLogVerified.DirectReference.ReferenceHeap

/-! The native startup, protected scheduler and pinned semantic observations. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result rwlog_certificate RwLog
open Gate (ReferenceRun PublicRun)
open SourceCertificate (RawExpr RawProgram)
open RwLog.Optimized.EpochNormalize (roundSpans roundFinal)
open RwLog.Optimized

private theorem ObservedPrefix.pinned_run {raw : RawProgram} {query : RawExpr}
    {spell : Nat → Sym} {before after : machine.Reference} {status : gate.Status}
    {rows : List Usize} {fuel last steps : Nat}
    (known : ObservedPrefix raw query spell before after status rows fuel last steps)
    (depth : before.depth.val = 0) :
    ∃ time, last + 1 ≤ time ∧
      EpochTrace.runtime.emitted (EpochTrace.runtime.init (sourceProgram raw) (sourceRel query)) time =
        pinnedRounds (sourceProgram raw) (sourceRel query) 0 (last + 1) ∧
      (status = .Complete ↔
        EpochTrace.runtime.Halts (EpochTrace.runtime.init (sourceProgram raw) (sourceRel query)) time) := by
  obtain ⟨time, credits, exactRun⟩ := EpochTrace.through_rounds (sourceProgram raw) (sourceRel query)
    0 last (by
      intro k lower upper
      exact known.earlier k (by rw [depth]; exact lower) (by simpa using upper))
  have ran : EpochTrace.runtime.run (EpochTrace.runtime.init (sourceProgram raw) (sourceRel query)) time = _ :=
    exactRun
  refine ⟨time, credits, congrArg Prod.fst ran, ?_⟩
  simp only [Runtime.Halts, Runtime.final, ran, Nat.zero_add]
  rcases known.exit with ⟨complete, final⟩ | ⟨pending, _, _, openRound⟩
  · simp [complete, final]
  · simp [pending, openRound]

structure CheckedGate (raw : RawProgram) (query : RawExpr) (tape : source.SourceTape)
    (spell : Nat → Sym) (started : gate.Query) : Prop where
  accepted : SourceCertificate.SourceAt raw query tape
  input : LeafInputAt spell tape started.reference.input
  bodies : started.reference.input.bodies.val = tape.bodies.val
  root : started.reference.input.root = tape.root
  distinct : Function.Injective spell
  initial : RootVisit started.reference
  arena : LeafArenaAt spell tape started.reference
  depth : started.reference.depth.val = 0
  pending : started.status = .Pending
  empty : started.published.val = []

/-- Successful actual gate startup installs the exact typed query and the
empty protected arena. The symbol interpretation extends the checked table. -/
theorem checked_gate_start {Reader : Type} {view : source.NameBytes Reader} {reader : Reader}
    {raw : RawProgram} {query : RawExpr} {input : machine.Input}
    {claims : gate.SourceClaims} {started : gate.Query} {sorts : SortTransfer.NumericDeclarations}
    (bytesAt : SourceCertificate.NameBytesAt view reader)
    (executed : gate.Query.checked_source view reader raw query input claims = .ok (some (started, sorts))) :
    ∃ spell, CheckedGate raw query (Gate.inputTape input claims) spell started := by
  obtain ⟨accepted, _, initialized, inputAt, pending, empty, _, _⟩ := Gate.start_source bytesAt executed
  obtain ⟨decode, distinct, spelling⟩ := accepted.name_decoding
  let spell : Nat → Sym := fun id => decode (some id)
  have actual := new_spec input
  rw [initialized, WP.spec_ok] at actual
  obtain ⟨_, nodes, _, _, cache, frames, _, values, depth, phase⟩ := actual
  refine ⟨spell, accepted, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, pending, empty⟩
  · simp [inputAt, Gate.inputTape, Runtime.Term.deref_list]
  · rw [inputAt]; rfl
  · simp [inputAt, Gate.inputTape, Runtime.Term.deref_list]
  · intro id raw found
    exact spelling id.val raw found
  · simp [inputAt, Gate.inputTape, Runtime.Term.deref_list]
  · rw [inputAt]; rfl
  · intro a b equal
    exact Option.some.inj (distinct equal)
  · exact ⟨phase, by rw [inputAt, depth]; exact frames, values⟩
  · exact LeafArenaAt.of_init _ _ _ nodes (by rw [inputAt]; exact cache)
  · simp [depth]

structure GateRoom (started : gate.Query) : Prop where
  native : RoomAlong started.reference
  publication : ∀ {steps rows status after}, ReferenceRun started.reference steps rows status after →
    started.published.val.length + rows.length + 1 ≤ Usize.max

private theorem CheckedGate.plan {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {spell : Nat → Sym} {started : gate.Query} (checked : CheckedGate raw query tape spell started)
    (fuel : Nat) (room : RoomThrough started.reference (started.reference.depth.val + fuel)) :
    ∃ target steps rows status last, ReferenceRun started.reference steps rows status target ∧
      ObservedPrefix raw query spell started.reference target status rows fuel last steps := by
  obtain ⟨target, steps, rows, status, last, ran, _, observed⟩ :=
    finish_protected_prefix checked.accepted checked.input checked.bodies checked.root
      checked.distinct checked.initial checked.arena fuel room
  exact ⟨target, steps, rows, status, last, ran, observed⟩


private theorem realize_plan {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {spell : Nat → Sym} {started : gate.Query} (checked : CheckedGate raw query tape spell started)
    (fuel : Nat) (room : RoomThrough started.reference (started.reference.depth.val + fuel))
    (publication : ∀ {steps rows status target}, ReferenceRun started.reference steps rows status target →
      ∀ {last}, ObservedPrefix raw query spell started.reference target status rows fuel last steps →
      started.published.val.length + rows.length + 1 ≤ Usize.max) :
    ∃ after credits last referenceTime,
      PublicRun started credits after ∧
      publishedPairs spell after (sourceProgram raw).sorts.interp =
        EpochTrace.runtime.emittedPairs (sourceProgram raw) (sourceRel query) referenceTime ∧
      last + 1 ≤ referenceTime ∧
      (after.status = .Complete ↔
        EpochTrace.runtime.Halts (EpochTrace.runtime.init (sourceProgram raw) (sourceRel query)) referenceTime) ∧
      ((after.status = .Complete ∧ roundFinal (sourceProgram raw) (sourceRel query) last = true) ∨
        (after.status = .Pending ∧ last = fuel ∧ roundFinal (sourceProgram raw) (sourceRel query) last = false)) := by
  obtain ⟨target, steps, rows, status, last, plan, observed⟩ := checked.plan fuel room
  obtain ⟨after, exercised, reached, statusAt, published⟩ :=
    plan.realize_public checked.pending (publication plan observed)
  obtain ⟨time, enough, referenceSpans, terminal⟩ := observed.pinned_run checked.depth
  have matched : List.Forall₂ (ConcreteRowAt spell after.reference) after.published.val
      (EpochTrace.runtime.emitted (EpochTrace.runtime.init (sourceProgram raw) (sourceRel query)) time) := by
    simpa only [reached, published, checked.empty, List.nil_append, referenceSpans,
      checked.depth, Nat.sub_zero] using observed.emitted
  refine ⟨after, steps, last, time, exercised, publishedPairs_match matched _, enough, statusAt ▸ terminal, ?_⟩
  rw [statusAt]
  rcases observed.exit with complete | ⟨pending, depth, _, later⟩
  · exact .inl complete
  · exact .inr ⟨pending, by rwa [checked.depth, Nat.zero_add] at depth, later⟩

/-- Any finite prefix of the pinned reference is covered by an actual
finite sequence of public gate calls. -/
theorem reference_coverage_through {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {spell : Nat → Sym} {started : gate.Query}
    (checked : CheckedGate raw query tape spell started) (n : Nat)
    (room : RoomThrough started.reference (started.reference.depth.val + n))
    (publication : ∀ {steps rows status target}, ReferenceRun started.reference steps rows status target →
      ∀ {last}, ObservedPrefix raw query spell started.reference target status rows n last steps →
      started.published.val.length + rows.length + 1 ≤ Usize.max) :
    ∃ after credits, PublicRun started credits after ∧
      EpochTrace.runtime.emittedPairs (sourceProgram raw) (sourceRel query) n ⊆
        publishedPairs spell after (sourceProgram raw).sorts.interp := by
  obtain ⟨after, credits, last, time, exercised, exactPairs, enough, halts, status⟩ :=
    realize_plan checked n room publication
  have before : n ≤ time ∨
      EpochTrace.runtime.Halts (EpochTrace.runtime.init (sourceProgram raw) (sourceRel query)) time := by
    rcases status with ⟨complete, _⟩ | ⟨_, reached, _⟩
    · exact .inr (halts.mp complete)
    · exact .inl (by omega)
  have spans := EpochTrace.emissions_covered before
  refine ⟨after, credits, exercised, ?_⟩
  rw [exactPairs]
  intro point seen
  simp only [Runtime.emittedPairs, Answer.pairs, Set.mem_iUnion, exists_prop] at seen ⊢
  obtain ⟨span, earlier, denoted⟩ := seen
  exact ⟨span, spans.subset earlier, denoted⟩

theorem reference_coverage {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {spell : Nat → Sym} {started : gate.Query}
    (checked : CheckedGate raw query tape spell started) (room : GateRoom started) (n : Nat) :
    ∃ after credits, PublicRun started credits after ∧
      EpochTrace.runtime.emittedPairs (sourceProgram raw) (sourceRel query) n ⊆
        publishedPairs spell after (sourceProgram raw).sorts.interp :=
  reference_coverage_through checked n (fun ran ready _ => room.native ran ready)
    (by intro _ _ _ _ ran _ _; exact room.publication ran)

theorem gate_covers_derivable {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {spell : Nat → Sym} {started : gate.Query}
    (checked : CheckedGate raw query tape spell started) (room : GateRoom started)
    (formed : (sourceProgram raw).WellFormed (sourceRel query))
    {span : Span} (derivable : Derives (sourceProgram raw) (sourceRel query) span) :
    ∃ after credits, PublicRun started credits after ∧
      span.denAt (sourceProgram raw).sorts.interp ⊆ publishedPairs spell after (sourceProgram raw).sorts.interp := by
  obtain ⟨n, coverage⟩ := EpochTrace.coversDerivable _ _ formed _ derivable
  obtain ⟨after, steps, run, matched⟩ := reference_coverage checked room n
  exact ⟨after, steps, run, coverage.trans matched⟩

theorem gate_complete {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {spell : Nat → Sym} {started : gate.Query}
    (checked : CheckedGate raw query tape spell started) (room : GateRoom started)
    (formed : (sourceProgram raw).WellFormed (sourceRel query))
    {point : GTerm × GTerm} (member : point ∈ (sourceProgram raw).pairs (sourceRel query)) :
    ∃ after credits, PublicRun started credits after ∧
      point ∈ publishedPairs spell after (sourceProgram raw).sorts.interp := by
  obtain ⟨span, derivation, inSpan⟩ := mem_pairs_iff_derives.mp member
  obtain ⟨after, credits, run, cover⟩ := gate_covers_derivable checked room formed derivation
  exact ⟨after, credits, run, cover inSpan⟩

private theorem reference_termination_plan {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {spell : Nat → Sym} {started : gate.Query}
    (checked : CheckedGate raw query tape spell started) (room : RoomAlong started.reference)
    (halts : EpochTrace.runtime.Terminates (sourceProgram raw) (sourceRel query)) :
    ∃ target steps rows, ReferenceRun started.reference steps rows .Complete target := by
  obtain ⟨fuel, final⟩ := EpochTrace.terminates_iff_finalRound.mp halts
  obtain ⟨target, steps, rows, status, last, plan, observed⟩ :=
    checked.plan fuel (fun ran ready _ => room ran ready)
  rcases observed.exit with ⟨closed, _⟩ | ⟨_, reached, _, impossible⟩
  · exact ⟨target, steps, rows, closed ▸ plan⟩
  · rw [reached, checked.depth, Nat.zero_add, final] at impossible
    cases impossible

theorem gate_preserves_termination {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {spell : Nat → Sym} {started : gate.Query}
    (checked : CheckedGate raw query tape spell started) (room : GateRoom started)
    (halts : EpochTrace.runtime.Terminates (sourceProgram raw) (sourceRel query)) :
    ∃ after credits, PublicRun started credits after ∧ after.status = .Complete := by
  obtain ⟨_, steps, _, plan⟩ := reference_termination_plan checked room.native halts
  obtain ⟨after, executed, _, done, _⟩ := plan.realize_public checked.pending (room.publication plan)
  exact ⟨after, steps, executed, done⟩


private theorem ObservedPrefix.enough {raw : RawProgram} {query : RawExpr} {spell : Nat → Sym}
    {before after : machine.Reference} {status : gate.Status} {rows : List Usize} {fuel last steps : Nat}
    (observed : ObservedPrefix raw query spell before after status rows fuel last steps) :
    fuel ≤ steps ∨ status = .Complete := by
  rcases observed.exit with ⟨status, _⟩ | ⟨_, _, used, _⟩
  · exact .inr status
  · exact .inl (by omega)

private theorem published_pairs_mono {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {spell : Nat → Sym} {started earlier later : gate.Query} {short long : Nat}
    (checked : CheckedGate raw query tape spell started) (room : RoomAlong started.reference)
    (first : PublicRun started short earlier) (second : PublicRun started long later)
    (ordered : short ≤ long) {M : Interp} : publishedPairs spell earlier M ⊆ publishedPairs spell later M := by
  obtain ⟨_, _, _, _, _, plan, observed⟩ := checked.plan long (fun ran ready _ => room ran ready)
  obtain ⟨kept, same | extended⟩ := first.compare_observations second checked.pending plan observed.enough ordered
  · apply publishedPairs_kept kept
    rw [same.2.2]
    exact .refl _
  · obtain ⟨_, _, _, suffix, _⟩ := extended
    exact publishedPairs_kept kept suffix.heap_extends.2

theorem gate_honest_completion {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {spell : Nat → Sym} {started after : gate.Query} {credits : Nat}
    (checked : CheckedGate raw query tape spell started) (room : RoomAlong started.reference)
    (formed : (sourceProgram raw).WellFormed (sourceRel query))
    (actual : PublicRun started credits after) (complete : after.status = .Complete) :
    publishedPairs spell after (sourceProgram raw).sorts.interp =
      (sourceProgram raw).pairs (sourceRel query) := by
  obtain ⟨target, steps, rows, status, last, plan, observed⟩ := checked.plan credits (fun ran ready _ => room ran ready)
  obtain ⟨_, _, published, exactEnd | early⟩ := actual.compare checked.pending plan observed.enough
  · obtain ⟨_, rfl, statusAt, referenceAt⟩ := exactEnd
    obtain ⟨time, _, spans, closes⟩ := observed.pinned_run checked.depth
    have matched : List.Forall₂ (ConcreteRowAt spell after.reference) after.published.val
        (EpochTrace.runtime.emitted (EpochTrace.runtime.init (sourceProgram raw) (sourceRel query)) time) := by
      simpa only [referenceAt, published, checked.empty, List.nil_append, spans,
        checked.depth, Nat.sub_zero] using observed.emitted
    rw [publishedPairs_match matched]
    exact (EpochTrace.honestExhaustion _ _ formed time (closes.mp (statusAt.symm.trans complete))).symm
  · rw [early.2.1] at complete
    cases complete


/-- A shorter public prefix observes only persisted rows of an exact pinned
prefix. This applies to any sequence of successful public budgets. -/
theorem gate_sound {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {spell : Nat → Sym} {started after : gate.Query} {credits : Nat}
    (checked : CheckedGate raw query tape spell started) (room : GateRoom started)
    (formed : (sourceProgram raw).WellFormed (sourceRel query))
    (actual : PublicRun started credits after) :
    publishedPairs spell after (sourceProgram raw).sorts.interp ⊆
      (sourceProgram raw).pairs (sourceRel query) := by
  obtain ⟨target, steps, rows, status, last, plan, observed⟩ := checked.plan credits (fun ran ready _ => room.native ran ready)
  obtain ⟨replay, _, referenceAt, _, allRows⟩ := plan.realize_public checked.pending (room.publication plan)
  obtain ⟨seen, _, actualRows, compared⟩ := actual.compare checked.pending plan observed.enough
  have kept : after.published.val <+: replay.published.val ∧
      LeafHeapExtends after.reference replay.reference := by
    rcases compared with ⟨_, rfl, _, exactState⟩ | ⟨_, _, remaining, residual, ordered⟩
    · refine ⟨⟨[], by simp [actualRows, allRows]⟩, ?_⟩
      rw [exactState, referenceAt]
      exact .refl _
    · refine ⟨⟨remaining, by rw [actualRows, allRows, ordered, List.append_assoc]⟩, ?_⟩
      rw [referenceAt]
      exact residual.heap_extends.2
  have emitted := publishedPairs_kept (spell := spell) (M := (sourceProgram raw).sorts.interp) kept.1 kept.2
  obtain ⟨time, _, spans, _⟩ := observed.pinned_run checked.depth
  have matched : List.Forall₂ (ConcreteRowAt spell replay.reference) replay.published.val
      (EpochTrace.runtime.emitted (EpochTrace.runtime.init (sourceProgram raw) (sourceRel query)) time) := by
    simpa only [referenceAt, allRows, checked.empty, List.nil_append, spans,
      checked.depth, Nat.sub_zero] using observed.emitted
  rw [publishedPairs_match matched] at emitted
  exact emitted.trans (EpochTrace.runtime.emittedPairs_subset EpochTrace.sound formed time)

/-- Observation of all finite public call sequences agrees with both the
pinned evaluator and the denotation in the checked source's interpretation. -/
theorem gate_direct_equivalence {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {spell : Nat → Sym} {started : gate.Query}
    (checked : CheckedGate raw query tape spell started) (room : GateRoom started)
    (formed : (sourceProgram raw).WellFormed (sourceRel query)) :
    {point | ∃ after credits, PublicRun started credits after ∧
      point ∈ publishedPairs spell after (sourceProgram raw).sorts.interp} =
        EpochTrace.runtime.allEmittedPairs (sourceProgram raw) (sourceRel query) := by
  rw [EpochTrace.allEmittedPairs_eq_pairs formed]
  ext point
  constructor
  · rintro ⟨after, credits, trace, member⟩
    exact gate_sound checked room formed trace member
  · intro member
    exact gate_complete checked room formed member


/-- The denotational contract for the extracted Rust gate. Each progress
threshold applies to every successful trace from `started`. -/
structure PublicContract (P : Program) (q : Rel) {State : Type}
    (run : State → Nat → State → Prop) (pairs : State → PRel) (finished : State → Prop)
    (started : State) : Prop where
  wellFormed : P.WellFormed q
  sound : ∀ {after credits}, run started credits after → pairs after ⊆ P.pairs q
  symbolic : ∀ n, ∃ required : Nat, ∀ {after credits}, run started credits after → required ≤ credits →
    EpochTrace.runtime.emittedPairs P q n ⊆ pairs after
  completeReport : ∀ {after credits}, run started credits after → finished after → pairs after = P.pairs q
  preservesTermination : Epoch1.Reference.Terminates (Epoch1.ofProgram P) (Epoch1.ofRel q) →
    ∃ required : Nat, ∀ {after credits}, run started credits after → required ≤ credits → finished after
  equivalent : {point | ∃ after credits, run started credits after ∧ point ∈ pairs after} =
    EpochTrace.runtime.allEmittedPairs P q

/-- Every sufficiently charged successful trace covers the entire derived span. -/
theorem PublicContract.derivations {P : Program} {q : Rel} {State : Type}
    {run : State → Nat → State → Prop} {pairs : State → PRel} {finished : State → Prop} {started : State}
    (contract : PublicContract P q run pairs finished started) (span : Span) (derived : Derives P q span) :
    ∃ required : Nat, ∀ {after credits}, run started credits after → required ≤ credits →
      span.denAt P.sorts.interp ⊆ pairs after := by
  obtain ⟨n, covered⟩ := EpochTrace.coversDerivable P q contract.wellFormed span derived
  obtain ⟨required, observed⟩ := contract.symbolic n
  exact ⟨required, fun actual enough => covered.trans (observed actual enough)⟩

/-- Every source pair appears on every sufficiently charged successful trace. -/
theorem PublicContract.complete {P : Program} {q : Rel} {State : Type}
    {run : State → Nat → State → Prop} {pairs : State → PRel} {finished : State → Prop} {started : State}
    (contract : PublicContract P q run pairs finished started) (point : GTerm × GTerm) (member : point ∈ P.pairs q) :
    ∃ required : Nat, ∀ {after credits}, run started credits after → required ≤ credits → point ∈ pairs after := by
  obtain ⟨span, derived, included⟩ := mem_pairs_iff_derives.mp member
  obtain ⟨required, covered⟩ := contract.derivations span derived
  exact ⟨required, fun actual enough => covered actual enough included⟩

/-- The actual accepted source on the extracted startup and subsequent
actual Rust advance calls satisfy the pinned reference contract, at the
interpretation of the original ordered source sorts. -/
theorem checked_public_contract {Reader : Type} {view : source.NameBytes Reader} {reader : Reader}
    {Names : Type}
    {index : rwlog_graph.source_structure.DefinitionNames Names} {before after : Names}
    {raw : RawProgram} {query : RawExpr} {input : machine.Input}
    {claims : gate.SourceClaims} {started : gate.AdmittedSource}
    {structureAt : gate.CheckedStructure} {pending : gate.PendingStartup}
    {work left : Usize}
    {witness : Option (rwlog_certificate.rwlog_sorts.sort_wellformed.OwnedCertificate ×
      rwlog_certificate.rwlog_sorts.sort_wellformed.Limits)}
    (bytesAt : SourceCertificate.NameBytesAt view reader)
    (structureRun : gate.check_structure index raw query before = .ok (.Ok structureAt, after))
    (pendingRun : gate.Query.start_with_names view reader structureAt input claims work =
      .ok (.Ok (some pending), left))
    (finished : pending.finish witness = .ok (.Ok started)) :
    ∃ spell, CheckedGate raw query (Gate.inputTape input claims) spell started.protected ∧
      (GateRoom started.protected → PublicContract (sourceProgram raw) (sourceRel query) PublicRun
        (fun state => publishedPairs spell state (sourceProgram raw).sorts.interp)
        (fun state => state.status = .Complete) started.protected) := by
  obtain ⟨valid, sourceRun⟩ :=
    Gate.startup_checked_well_formed bytesAt structureRun pendingRun finished
  obtain ⟨spell, checked⟩ := checked_gate_start bytesAt sourceRun
  refine ⟨spell, checked, fun room => ⟨valid, gate_sound checked room valid, ?_,
    gate_honest_completion checked room.native valid, ?_, gate_direct_equivalence checked room valid⟩⟩
  · intro n
    obtain ⟨_, required, witness, covered⟩ := reference_coverage checked room n
    exact ⟨required, fun actual enough => covered.trans (published_pairs_mono checked room.native witness actual enough)⟩
  · intro pinned
    obtain ⟨_, steps, _, plan⟩ := reference_termination_plan checked room.native
      ((EpochTrace.terminates_iff_reference _ _).mp pinned)
    refine ⟨steps, ?_⟩
    intro after credits actual enough
    obtain ⟨_, _, _, complete | pending⟩ := actual.compare checked.pending plan (.inr rfl)
    · exact complete.2.2.1
    · exact (Nat.not_lt_of_ge enough pending.1).elim

end RwLogVerified.DirectReference
