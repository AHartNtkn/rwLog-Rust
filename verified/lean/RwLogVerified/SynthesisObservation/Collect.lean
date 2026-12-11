import RwLogVerified.SynthesisObservation.Point

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog alloc.vec

namespace RwLogVerified.SynthesisObservation

open RwLog.Optimized.Synthesis (Syntax Observation Demand SourceEvaluator behavior numeral evaluationInput)

variable {nm : Option Nat → Sym} {names : Nat → Name}

def PointAt {slots : Nat} (nm : Option Nat → Sym) (names : Nat → Name)
    (arena : store.Store) (query : Rel) (p : Syntax slots)
    (raw : synthesis_observation.Point) (o : Observation slots) : Prop :=
  ExprAt nm names arena raw.query
    (pointQuery query (evaluationInput p.encode o) (numeral raw.value.val))

def CreditAt {slots : Nat} (nil : Sym) (P : Program) (query : Rel) (p : Syntax slots)
    (depth scans : Usize) (credit : Nat)
    (raw : synthesis_observation.Point) (o : Observation slots) : Prop :=
  pointBudget nil P query (evaluationInput p.encode o) (numeral raw.value.val) depth scans ≤ credit

def AbsentAt {slots : Nat} (points : List synthesis_observation.Point) (os : List (Observation slots))
    (p : Syntax slots) (i : Nat) : Prop :=
  ∃ raw o, points[i]? = some raw ∧ os[i]? = some o ∧ raw.value.val ≠ p.eval o

structure Collected {slots : Nat} (P : Program)
    (before : eval.Unfolding) (points : Slice synthesis_observation.Point) (os : List (Observation slots))
    (p : Syntax slots) (credit : Nat)
    (state : eval.Unfolding × Vec U128 × Usize × Bool) : Prop where
  retained : Retained nm names P before state.1 (points.val.length * credit)
  cursor : state.2.2.1.val ≤ points.val.length
  values : state.2.1.val.map (fun x => x.val) = (behavior os p).take state.2.2.1.val
  absent : state.2.2.2 = true → AbsentAt points.val os p state.2.2.1.val

private structure CollectState {slots : Nat} (P : Program) (before : eval.Unfolding)
    (points : Slice synthesis_observation.Point) (os : List (Observation slots))
    (p : Syntax slots) (credit : Nat) (state : eval.Unfolding × Vec U128 × Usize) : Prop where
  retained : Retained nm names P before state.1 (state.2.2.val * credit)
  cursor : state.2.2.val ≤ points.val.length
  values : state.2.1.val.map (fun x => x.val) = (behavior os p).take state.2.2.val

theorem collect_spec {slots : Nat} {d : Demand slots} (hnm : Function.Injective nm)
    (session : eval.Unfolding) (P : Program) (query : Rel)
    (points : Slice synthesis_observation.Point) (os : List (Observation slots))
    (p : Syntax slots) (depth scans : Usize) (credit : Nat)
    (cert : SourceEvaluator d P query) (hp : Syntax.Allowed d.atoms d.depth p)
    (hs : UnfoldingAt nm names P session)
    (hqueries : List.Forall₂ (PointAt nm names session.arena query p) points.val os)
    (hcredits : List.Forall₂ (CreditAt (nm none) P query p depth scans credit) points.val os)
    (hroom : Room session.arena (points.val.length * credit)) :
    synthesis_observation.collect session points depth scans
      ⦃ Collected (nm := nm) (names := names) P session points os p credit ⦄ := by
  have hlen := hqueries.length_eq
  unfold synthesis_observation.collect synthesis_observation.collect_loop
  apply loop.spec_decr_nat (fun (s : eval.Unfolding × Vec U128 × Usize) => points.val.length - s.2.2.val)
    (CollectState (nm := nm) (names := names) P session points os p credit)
  · rintro ⟨current, vector, i⟩ ⟨hkeep, hcursor, hvector⟩
    unfold synthesis_observation.collect_loop.body
    dsimp only at hkeep hcursor hvector ⊢
    split
    · rename_i hlt
      have hi : i.val < points.val.length := by scalar_tac
      have hobs : i.val < os.length := by omega
      step with Slice.index_usize_spec points i hi as ⟨raw, hraw⟩
      let o := os[i.val]
      have hq : PointAt nm names session.arena query p raw o := by
        simpa only [← hraw, List.get_eq_getElem] using hqueries.get hi hobs
      have hcredit : CreditAt (nm none) P query p depth scans credit raw o := by
        simpa only [← hraw, List.get_eq_getElem] using hcredits.get hi hobs
      have hstepBound : i.val * credit + credit ≤ points.val.length * credit := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right credit (Nat.succ_le_of_lt hi)
      have hremainder : Room current.arena credit := hkeep.room (hroom.mono hstepBound)
      have hpoint : ExprAt nm names current.arena raw.query
          (pointQuery query (evaluationInput p.encode o) (numeral raw.value.val)) :=
        ExprAt.extends hq hkeep.nodes
      step with check_point_spec hnm current P query (evaluationInput p.encode o) (numeral raw.value.val)
        raw.query depth scans hkeep.state hpoint (hremainder.mono hcredit)
        as ⟨reported, next, hretained, hreported⟩
      have hnext := hkeep.trans (hretained.mono hcredit)
      cases reported with
      | Absent =>
        rw [WP.spec_ok]
        refine ⟨hnext.mono hstepBound, hcursor, hvector, fun _ => ?_⟩
        exact ⟨raw, o, by rw [List.getElem?_eq_getElem hi, hraw], List.getElem?_eq_getElem hobs,
          fun he => hreported ((cert.exactEval p hp o raw.value.val).mpr he.symm)⟩
      | Pending =>
        rw [WP.spec_ok]
        exact ⟨hnext.mono hstepBound, hcursor, hvector, by simp⟩
      | Found =>
        have hvalue : raw.value.val = p.eval o := closed_point_value cert p hp o raw.value.val hreported
        have hsize : vector.val.length = i.val := by
          have hl := congrArg List.length hvector
          simp only [List.length_map, List.length_take] at hl
          have hb : (behavior os p).length = os.length := by simp [behavior]
          rw [hb, Nat.min_eq_left hobs.le] at hl
          exact hl
        have hpush : vector.val.length < Usize.max := by scalar_tac
        step with Vec.push_spec vector raw.value hpush as ⟨pushed, hpushed⟩
        step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨later, hlater⟩
        have hlater' : later.val = i.val + 1 := by scalar_tac
        have hbound : later.val ≤ points.val.length := by omega
        have hdecr : points.val.length - later.val < points.val.length - i.val := by omega
        have hused : later.val * credit = i.val * credit + credit := by rw [hlater', Nat.add_mul, Nat.one_mul]
        refine ⟨⟨hused.symm ▸ hnext, hbound, ?_⟩, hdecr⟩
        have hbehavior : i.val < (behavior os p).length := by simpa [behavior] using hobs
        rw [hpushed, List.map_append, hvector, List.map_singleton, hlater',
          List.take_succ_eq_append_getElem hbehavior, hvalue]
        simp [behavior, o]
    · rename_i hge
      have hcost : i.val * credit ≤ points.val.length * credit := Nat.mul_le_mul_right credit hcursor
      rw [WP.spec_ok]
      exact ⟨hkeep.mono hcost, hcursor, hvector, by simp⟩
  · exact ⟨Retained.refl session hs _, by simp, by simp⟩

end RwLogVerified.SynthesisObservation
