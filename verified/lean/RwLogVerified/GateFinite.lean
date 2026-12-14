import RwLogVerified.GateBudget

/-! A finite public trace is compared with protected work only through its
spent budget. The comparison uses the observed handles directly, so it needs
no space to publish the remainder of the protected computation. -/
namespace RwLogVerified.Gate

open Aeneas Aeneas.Std rwlog_certificate RwLog RwLog.Optimized
open SourceCertificate (RawProgram RawExpr sourceRel)
open DirectReference

private theorem row_witness {spell : Nat → Sym} {target : machine.Reference}
    {rows : List Usize} {spans : List Span} {id : Usize}
    (matched : List.Forall₂ (ConcreteRowAt spell target) rows spans) (seen : id ∈ rows) :
    ∃ span ∈ spans, ConcreteRowAt spell target id span := by
  induction matched with
  | nil => cases seen
  | cons current _ ih =>
    rcases List.mem_cons.mp seen with rfl | later
    · exact ⟨_, List.mem_cons_self .., current⟩
    · obtain ⟨span, member, exactRow⟩ := ih later
      exact ⟨span, List.mem_cons_of_mem _ member, exactRow⟩

theorem finite_read {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {spell : Nat → Sym} {start state : gate.Query} {spent : Nat}
    (checked : CheckedGate raw query tape spell start)
    (formed : (sourceProgram raw).WellFormed (sourceRel query))
    (run : BudgetRun start spent state)
    (room : RoomForSteps start.reference spent) :
    publishedPairs spell state (sourceProgram raw).sorts.interp ⊆ (sourceProgram raw).pairs (sourceRel query) ∧
    (state.status = .Pending ∨ state.status = .Complete) ∧
    (state.status = .Complete →
      publishedPairs spell state (sourceProgram raw).sorts.interp = (sourceProgram raw).pairs (sourceRel query) ∧
      Epoch1.Reference.Terminates (Epoch1.ofProgram (sourceProgram raw)) (Epoch1.ofRel (sourceRel query))) := by
  obtain ⟨credits, actual, paid, _⟩ := run.to_public
  obtain ⟨target, steps, rows, status, last, _, plan, _, observed, bound⟩ :=
    finish_protected_slots checked.accepted checked.input checked.bodies checked.root
      checked.distinct checked.initial checked.arena spent room
  have enough : credits ≤ steps ∨ status = .Complete := bound.imp_left (by omega)
  obtain ⟨seen, _, written, compared⟩ := actual.compare checked.pending plan enough
  rw [checked.empty, List.nil_append] at written
  let P := sourceProgram raw
  let q := sourceRel query
  obtain ⟨time, _, exactRun⟩ := EpochTrace.through_rounds P q 0 last (by
    intro k lower upper
    exact observed.earlier k (by rwa [checked.depth]) (by simpa using upper))
  have ran : EpochTrace.runtime.run (EpochTrace.runtime.init P q) time = _ := exactRun
  have matched : List.Forall₂ (ConcreteRowAt spell target) rows
      (EpochTrace.runtime.emitted (EpochTrace.runtime.init P q) time) := by
    simpa only [Runtime.emitted, ran, checked.depth, Nat.sub_zero, pinnedRounds] using observed.emitted
  have subset := EpochTrace.runtime.emittedPairs_subset EpochTrace.sound formed time
  rcases compared with ⟨_, rfl, statusAt, referenceAt⟩ | ⟨_, pending, remaining, residual, ordered⟩
  · have pairs : publishedPairs spell state P.sorts.interp = EpochTrace.runtime.emittedPairs P q time :=
      publishedPairs_match (by rw [referenceAt, written]; exact matched) _
    refine ⟨pairs.symm ▸ subset, ?_, ?_⟩
    · rw [statusAt]
      exact observed.exit.elim (fun h => .inr h.1) (fun h => .inl h.1)
    · intro done
      have final : EpochNormalize.roundFinal P q last = true := by
        rcases observed.exit with ⟨_, final⟩ | ⟨pending, _⟩
        · exact final
        · cases (done.symm.trans statusAt).trans pending
      have halt : EpochTrace.runtime.Halts (EpochTrace.runtime.init P q) time := by
        simp [Runtime.Halts, Runtime.final, ran, final]
      exact ⟨pairs.trans (EpochTrace.honestExhaustion P q formed time halt).symm,
        (EpochTrace.terminates_iff_reference P q).mpr ⟨time, halt⟩⟩
  · refine ⟨?_, .inl pending, by simp [pending]⟩
    intro point present
    simp only [publishedPairs, Set.mem_iUnion, exists_prop, written] at present
    obtain ⟨id, found, payload, dense, addressed, decoded, belongs⟩ := present
    obtain ⟨span, member, concrete⟩ := row_witness matched (id := id)
      (by rw [ordered]; exact List.mem_append_left _ found)
    have heap := residual.heap_extends.2
    apply subset
    simp only [Runtime.emittedPairs, Answer.pairs, Set.mem_iUnion, exists_prop]
    refine ⟨span, member, ?_⟩
    change point ∈ span.denAt P.sorts.interp
    rw [← concrete.denotation]
    exact ⟨payload, dense, heap.rows.keeps addressed, decoded.kept heap.node_reads heap.guards.to_prefix,
      belongs⟩

end RwLogVerified.Gate
