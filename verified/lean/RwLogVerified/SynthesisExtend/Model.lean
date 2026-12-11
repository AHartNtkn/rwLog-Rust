import RwLogVerified.SynthesisResume

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog alloc.vec

namespace RwLogVerified.SynthesisExtend

open RwLog.Optimized.Synthesis (Syntax Observation Table behavior)
open SynthesisResume (ObservationAt)
open SynthesisObservation (OutcomeAt singletonProvenance)
open SynthesisPoint (GroundAt SymbolsAt)
open SynthesisBuckets (PackedAt BucketAt)
open SynthesisIndex (maxCells max_cells_lt)

variable {nm : Option Nat → Sym} {names : Nat → Name}

abbrev State := synthesis_extend.State
abbrev Certified := synthesis_extend.Certified

/-- A previous result owns the source session and the same candidate whose
entire earlier behavior vector it records. -/
structure CertifiedAt {slots : Nat} (nm : Option Nat → Sym) (names : Nat → Name) (P : Program)
    (result : Certified) (p : Syntax slots) (earlier : List (Observation slots)) : Prop where
  session : UnfoldingAt nm names P result.completed.session
  program : GroundAt nm result.completed.session.arena result.candidate.program p.encode
  symbols : SymbolsAt nm result.candidate.symbols
  signature : OutcomeAt result.completed.provenance.val result.candidate.root [] earlier p
    (.Verified result.completed.verified)

structure ExtensionAt {slots : Nat} (nm : Option Nat → Sym) (names : Nat → Name) (P : Program)
    (state : State) (p : Syntax slots) (earlier additional : List (Observation slots)) : Prop where
  suffix : SynthesisResume.StateAt nm names P state.suffix p additional
  candidate : state.candidate = state.suffix.candidate
  root : state.candidate.root.val < state.suffix.provenance.val.length
  values : state.prefix.val.map (fun x => x.val) = behavior earlier p
  room : state.prefix.val.length + state.suffix.observations.val.length ≤ Usize.max

def Fits (previous : Certified) (additional : Vec synthesis_resume.Observation) (capacity : Usize) : Prop :=
  capacity.val ≤ maxCells ∧ previous.completed.verified.values.val.length + additional.val.length ≤ capacity.val

def StartedAt {slots : Nat} (nm : Option Nat → Sym) (names : Nat → Name) (P : Program)
    (previous : Certified) (raw : Vec synthesis_resume.Observation) (capacity : Usize)
    (p : Syntax slots) (earlier additional : List (Observation slots)) :
    core.result.Result State synthesis_extend.Capacity → Prop
  | .Err refusal => refusal.previous = previous ∧ refusal.additional = raw ∧ ¬Fits previous raw capacity
  | .Ok state => Fits previous raw capacity ∧ ExtensionAt nm names P state p earlier additional ∧
      state.candidate = previous.candidate ∧
      state.prefix = previous.completed.verified.values ∧
      state.suffix.session = previous.completed.session ∧
      state.suffix.provenance = previous.completed.provenance ∧
      state.suffix.observations = raw ∧ state.suffix.position.val = 0

theorem result_spec (result : Certified) :
    synthesis_extend.result result ⦃ out => out = result.completed ⦄ := by
  unfold synthesis_extend.result
  rw [WP.spec_ok]

theorem max_observations_spec : synthesis_extend.MAX_OBSERVATIONS ⦃ cap => cap.val = maxCells ⦄ := by
  simpa only [synthesis_extend.MAX_OBSERVATIONS, synthesis_index.MAX_CELLS] using SynthesisIndex.max_cells_spec

theorem start_spec {slots : Nat} (session : eval.Unfolding) (P : Program)
    (provenance : Vec synthesis_index.Node) (candidate : synthesis_resume.Candidate)
    (raw : Vec synthesis_resume.Observation) (p : Syntax slots) (os : List (Observation slots))
    (hs : UnfoldingAt nm names P session)
    (hp : GroundAt nm session.arena candidate.program p.encode) (hsy : SymbolsAt nm candidate.symbols)
    (hroot : candidate.root.val < provenance.val.length) (hobs : List.Forall₂ ObservationAt raw.val os) :
    synthesis_extend.start session provenance candidate raw ⦃ state =>
      ExtensionAt nm names P state p [] os ∧ state.suffix.session = session ∧
      state.suffix.provenance = provenance ∧ state.candidate = candidate ∧
      state.suffix.observations = raw ∧ state.suffix.position.val = 0 ∧ state.prefix.val = [] ⦄ := by
  unfold synthesis_extend.start
  step with SynthesisResume.start_spec session P provenance candidate raw p os hs hp hsy hobs
    as ⟨suffix, hsuffix, hsession, hprov, hcand, hraw, hcursor⟩
  exact ⟨⟨hsuffix, hcand.symm, by rwa [hprov], rfl, by simp⟩,
    hsession, hprov, hraw, hcursor, rfl⟩

theorem extend_spec {slots : Nat} (previous : Certified) (P : Program)
    (raw : Vec synthesis_resume.Observation) (capacity : Usize)
    (p : Syntax slots) (earlier additional : List (Observation slots))
    (h : CertifiedAt nm names P previous p earlier)
    (hobs : List.Forall₂ ObservationAt raw.val additional) :
    synthesis_extend.extend previous raw capacity ⦃ out =>
      StartedAt nm names P previous raw capacity p earlier additional out ⦄ := by
  unfold synthesis_extend.extend
  dsimp only
  step with max_observations_spec as ⟨max, hmax⟩
  split
  · have hlarge : maxCells < capacity.val := by scalar_tac
    rw [WP.spec_ok]
    exact ⟨rfl, rfl, fun hfit => (Nat.not_le_of_lt hlarge) hfit.1⟩
  · have hcap : capacity.val ≤ maxCells := by scalar_tac
    split
    · have hlarge : capacity.val < previous.completed.verified.values.val.length := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨rfl, rfl, fun hfit => (Nat.not_le_of_lt hlarge) ((Nat.le_add_right _ _).trans hfit.2)⟩
    · have hsmall : previous.completed.verified.values.val.length ≤ capacity.val := by scalar_tac
      step with Usize.sub_spec (x := capacity) (y := previous.completed.verified.values.len) (by scalar_tac)
        as ⟨remaining, hremaining, _⟩
      split
      · have hlarge : capacity.val < previous.completed.verified.values.val.length + raw.val.length := by
          scalar_tac
        rw [WP.spec_ok]
        exact ⟨rfl, rfl, fun hfit => (Nat.not_le_of_lt hlarge) hfit.2⟩
      · have hfits : previous.completed.verified.values.val.length + raw.val.length ≤ capacity.val := by
          scalar_tac
        step with SynthesisResume.start_spec previous.completed.session P previous.completed.provenance
          previous.candidate raw p additional h.session h.program h.symbols hobs
          as ⟨suffix, hsuffix, hsession, hprov, hcand, hraw, hcursor⟩
        obtain ⟨_, _, hroot, hvalues⟩ := h.signature
        have hroom : previous.completed.verified.values.val.length + raw.val.length ≤ Usize.max :=
          hfits.trans (hcap.trans max_cells_lt.le)
        exact ⟨⟨hcap, hfits⟩, ⟨hsuffix, hcand.symm, by rwa [hprov], hvalues, by rwa [hraw]⟩,
          rfl, rfl, hsession, hprov, hraw, hcursor⟩

/-- A certified continuation's published record has the normal bucket
interpretation, with the same packed root used before extension. -/
theorem certified_bucket {slots : Nat} {P : Program} {result : Certified}
    {p : Syntax slots} {os : List (Observation slots)}
    (h : CertifiedAt nm names P result p os)
    (hpacked : PackedAt slots result.completed.provenance.val result.candidate.root.val (singletonProvenance p)) :
    let bucket : RwLog.Optimized.Synthesis.Bucket slots := ⟨behavior os p, singletonProvenance p⟩
    BucketAt result.completed.provenance.val result.completed.verified.values.val os.length
      result.completed.verified.bucket bucket ∧ Table.Exact os (fun q => q = p) [bucket] :=
  SynthesisObservation.verified_bucket h.signature hpacked

end RwLogVerified.SynthesisExtend
