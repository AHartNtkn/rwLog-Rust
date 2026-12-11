import RwLogVerified.SynthesisObservation.Collect
import RwLogVerified.SynthesisBuckets.Model

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog alloc.vec

namespace RwLogVerified.SynthesisObservation

open RwLog.Optimized.Synthesis (Syntax Observation Demand SourceEvaluator Provenance Table behavior)
open RwLogVerified.SynthesisBuckets (BucketAt PackedAt signature)
open RwLogVerified.SynthesisIndex (maxCells max_cells_lt)

variable {nm : Option Nat → Sym} {names : Nat → Name}

theorem max_points_spec : synthesis_observation.MAX_POINTS ⦃ out => out.val = maxCells ⦄ := by
  simpa only [synthesis_observation.MAX_POINTS, synthesis_index.MAX_CELLS] using SynthesisIndex.max_cells_spec

def OutcomeAt {slots : Nat} (provenance : List synthesis_index.Node) (root : Usize)
    (points : List synthesis_observation.Point) (os : List (Observation slots)) (p : Syntax slots) :
    synthesis_observation.Outcome → Prop
  | .Verified output => output.bucket.start.val = 0 ∧ output.bucket.root = root ∧
      root.val < provenance.length ∧ output.values.val.map (fun x => x.val) = behavior os p
  | .Absent i => AbsentAt points os p i.val
  | .Pending i => i.val < points.length
  | .InvalidRoot => provenance.length ≤ root.val
  | .CapacityLimit => True

/-- The whole vector is accepted only if every candidate value was witnessed
in the fixed source evaluator. Validation and refusal both return that
definition snapshot. -/
theorem verify_spec {slots : Nat} {d : Demand slots} (hnm : Function.Injective nm)
    (session : eval.Unfolding) (provenance : Slice synthesis_index.Node) (root : Usize)
    (P : Program) (query : Rel) (points : Slice synthesis_observation.Point)
    (os : List (Observation slots)) (p : Syntax slots) (limits : synthesis_observation.Limits)
    (credit : Nat) (cert : SourceEvaluator d P query) (hp : Syntax.Allowed d.atoms d.depth p)
    (hs : UnfoldingAt nm names P session)
    (hqueries : List.Forall₂ (PointAt nm names session.arena query p) points.val os)
    (hcredits : List.Forall₂ (CreditAt (nm none) P query p limits.depth limits.scans credit) points.val os)
    (hroom : Room session.arena (points.val.length * credit)) :
    synthesis_observation.verify session provenance root points limits ⦃ out next =>
      Retained nm names P session next (points.val.length * credit) ∧
      OutcomeAt provenance.val root points.val os p out ⦄ := by
  have hlen := hqueries.length_eq
  unfold synthesis_observation.verify
  dsimp only
  split
  · have hout : provenance.val.length ≤ root.val := by scalar_tac
    rw [WP.spec_ok]
    exact ⟨Retained.refl session hs _, hout⟩
  · rename_i hroot
    have hr : root.val < provenance.val.length := by scalar_tac
    split
    · rw [WP.spec_ok]
      exact ⟨Retained.refl session hs _, trivial⟩
    · step with max_points_spec as ⟨maxPoints, hmax⟩
      split
      · rw [WP.spec_ok]
        exact ⟨Retained.refl session hs _, trivial⟩
      · split
        · rw [WP.spec_ok]
          exact ⟨Retained.refl session hs _, trivial⟩
        · split
          · rw [WP.spec_ok]
            exact ⟨Retained.refl session hs _, trivial⟩
          · step with collect_spec hnm session P query points os p limits.depth limits.scans credit
              cert hp hs hqueries hcredits hroom as ⟨next, values, i, absent, hc⟩
            have hcursor : i.val ≤ points.val.length := hc.cursor
            split
            · rename_i hdone
              have he : i.val = (behavior os p).length := by
                have hb : (behavior os p).length = os.length := by simp [behavior]
                scalar_tac
              rw [WP.spec_ok]
              exact ⟨hc.retained, rfl, rfl, hr, by simpa [he] using hc.values⟩
            · rename_i hnot
              split
              · rename_i habsent
                rw [WP.spec_ok]
                exact ⟨hc.retained, hc.absent habsent⟩
              · have hi : i.val < points.val.length := by scalar_tac
                rw [WP.spec_ok]
                exact ⟨hc.retained, hi⟩

def singletonProvenance {slots : Nat} : Syntax slots → Provenance slots
  | .atom a => .atom a
  | .add l r => .add (singletonProvenance l) (singletonProvenance r)

theorem singleton_contains {slots : Nat} (p q : Syntax slots) :
    (singletonProvenance p).Contains q ↔ q = p := by
  induction p generalizing q with
  | atom a => rfl
  | add l r ihl ihr =>
    constructor
    · rintro ⟨left, right, hleft, hright, rfl⟩
      rw [(ihl _).1 hleft, (ihr _).1 hright]
    · rintro rfl
      exact ⟨l, r, (ihl _).2 rfl, (ihr _).2 rfl, rfl⟩

/-- A verified vector becomes an exact singleton constructor input using its
original packed syntax root. -/
theorem verified_bucket {slots : Nat} {provenance : List synthesis_index.Node}
    {root : Usize} {points : List synthesis_observation.Point} {os : List (Observation slots)}
    {p : Syntax slots} {output : synthesis_observation.Verified}
    (h : OutcomeAt provenance root points os p (.Verified output))
    (hroot : PackedAt slots provenance root.val (singletonProvenance p)) :
    let bucket : RwLog.Optimized.Synthesis.Bucket slots := ⟨behavior os p, singletonProvenance p⟩
    BucketAt provenance output.values.val os.length output.bucket bucket ∧
      Table.Exact os (fun other => other = p) [bucket] := by
  obtain ⟨hstart, hr, _, hvalues⟩ := h
  dsimp only
  have hlen : output.values.val.length = os.length := by
    simpa [behavior] using congrArg List.length hvalues
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · unfold RwLogVerified.SynthesisBuckets.Span
    omega
  · rw [signature, hstart, List.drop_zero, ← hlen, List.take_length]
    exact hvalues.symm
  · rwa [hr]
  · intro key other
    simp only [Table.Realizes, List.mem_singleton, exists_eq_left,
      RwLog.Optimized.Synthesis.Bucket.Realizes, singleton_contains]
    constructor
    · rintro ⟨hk, rfl⟩
      exact ⟨rfl, hk⟩
    · rintro ⟨rfl, hk⟩
      exact ⟨hk, rfl⟩

end RwLogVerified.SynthesisObservation
