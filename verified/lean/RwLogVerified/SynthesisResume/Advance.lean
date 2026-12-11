import RwLogVerified.SynthesisResume.Prepare
import RwLogVerified.SynthesisResume.Readout

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog alloc.vec

namespace RwLogVerified.SynthesisResume

open RwLog.Optimized.Synthesis (Syntax Observation Demand SourceEvaluator behavior evaluationInput numeral)
open SynthesisObservation (PointAt OutcomeAt CreditAt Retained pointBudget)
open SynthesisIndex (maxCells max_cells_lt)

variable {nm : Option Nat → Sym} {names : Nat → Name}

private theorem lookup_credit {slots : Nat} {P : Program} {state : State}
    {os : List (Observation slots)} {p : Syntax slots} {limits : synthesis_resume.Limits} {credit : Nat}
    (h : CreditsAt (nm none) names P state os p limits credit)
    {raw : synthesis_resume.Observation} {o : Observation slots} {i : Nat}
    (hr : state.observations.val[i]? = some raw) (ho : os[i]? = some o) :
    pointBudget (nm none) P (source names state) (evaluationInput p.encode o)
      (numeral raw.result.val) limits.depth limits.scans ≤ credit := by
  have hir := List.getElem?_eq_some_iff.mp hr
  have hio := List.getElem?_eq_some_iff.mp ho
  obtain ⟨hir, er⟩ := hir
  obtain ⟨hio, eo⟩ := hio
  have hc := h.get hir hio
  simpa only [CreditAt, List.get_eq_getElem, er, eo] using hc

private theorem checked_value {slots : Nat} (output : synthesis_observation.Verified)
    (p : Syntax slots) (o : Observation slots)
    (h : output.values.val.map (fun value => value.val) = behavior [o] p) :
    ∃ hi : (0#usize).val < output.values.val.length, output.values.val[(0#usize).val].val = p.eval o := by
  have hlen : output.values.val.length = 1 := by
    simpa only [behavior, List.length_map, List.length_cons, List.length_nil, Nat.zero_add]
      using congrArg List.length h
  have hi : (0#usize).val < output.values.val.length := by scalar_tac
  refine ⟨hi, ?_⟩
  have hr : (output.values.val.map (fun value => value.val))[0]? = some (p.eval o) :=
    congrArg (fun values : List Nat => values[0]?) h
  have hi₀ : 0 < output.values.val.length := hi
  rw [List.getElem?_map, List.getElem?_eq_getElem hi₀] at hr
  exact Option.some.inj hr

private theorem accept_point {slots : Nat} {P : Program} {state : State}
    {p : Syntax slots} {os : List (Observation slots)} {o : Observation slots}
    {next : eval.Unfolding} {credit : Nat} {value : U128} {values : Vec U128} {position : Usize}
    (hs : StateAt nm names P state p os) (hnext : Retained nm names P state.session next credit)
    (ho : os[state.position.val]? = some o) (hv : value.val = p.eval o)
    (hvalues : values.val = state.values.val ++ [value])
    (hposition : position.val = state.position.val + 1) :
    StateAt nm names P { state with session := next, prepared := Vec.new _, values, position } p os := by
  have hindex := List.getElem?_eq_some_iff.mp ho
  obtain ⟨hi, he⟩ := hindex
  have hroom : position.val ≤ state.observations.val.length := by
    have hlen := hs.observations.length_eq
    omega
  have hprefix : values.val.map (fun x => x.val) = (behavior os p).take position.val := by
    rw [hvalues, List.map_append, List.map_singleton, hs.values, hv, hposition]
    have hi' : state.position.val < (behavior os p).length := by simpa only [behavior, List.length_map] using hi
    rw [List.take_succ_eq_append_getElem hi']
    simp only [behavior, List.getElem_map, he]
  exact ⟨hnext.state, hnext.nodes.repr hs.program, hs.symbols, hs.observations, hroom, hprefix, Or.inl rfl⟩

private theorem absent_one {slots : Nat} {state : State} {p : Syntax slots} {os : List (Observation slots)}
    {o : Observation slots} {raw : synthesis_resume.Observation}
    {point : synthesis_observation.Point} {cursor : Usize}
    (hraw : state.observations.val[state.position.val]? = some raw)
    (ho : os[state.position.val]? = some o) (hv : point.value = raw.result)
    (h : SynthesisObservation.AbsentAt [point] [o] p cursor.val) :
    RefusedAt state p os state.position := by
  obtain ⟨actual, observed, hp, hobserved, hn⟩ := h
  have hi := (List.getElem?_eq_some_iff.mp hp).1
  have hzero : cursor.val = 0 := by simpa using hi
  simp only [hzero, List.getElem?_cons_zero, Option.some.injEq] at hp hobserved
  subst actual
  subst observed
  exact ⟨rfl, raw, o, hraw, ho, hv ▸ hn⟩

private theorem no_work (session : eval.Unfolding) :
    TickSplit session session ⟨0#u64, 0#u64⟩ :=
  ⟨session.arena.ticks.val, (Nat.sub_self _).symm, (Nat.sub_self _).symm⟩

/-- One resumption checks the next source point and preserves the immutable
candidate, source definitions and packed witnesses. A saved query is reused
with zero construction charge. Only a complete signature can be published. -/
theorem advance_spec {slots : Nat} {d : Demand slots} (hnm : Function.Injective nm)
    (state : State) (limits : synthesis_resume.Limits) (P : Program)
    (p : Syntax slots) (os : List (Observation slots)) (credit : Nat)
    (cert : SourceEvaluator d P (source names state)) (hp : Syntax.Allowed d.atoms d.depth p)
    (hs : StateAt nm names P state p os) (hcredits : CreditsAt (nm none) names P state os p limits credit)
    (hroom : Room state.session.arena (ConstructionBudget state limits.construction + credit)) :
    synthesis_resume.advance state limits ⦃ out charges =>
      Advanced nm names P state p os limits credit out charges ⦄ := by
  unfold synthesis_resume.advance
  dsimp only
  split
  · have hr : state.provenance.val.length ≤ state.candidate.root.val := by scalar_tac
    rw [WP.spec_ok]
    exact ⟨⟨hs, ⟨rfl, rfl, rfl⟩, rfl, hr⟩, Retained.refl state.session hs.session _,
      Nat.zero_le _, Nat.zero_le _, no_work state.session⟩
  · have hr : state.candidate.root.val < state.provenance.val.length := by scalar_tac
    step with max_points_spec as ⟨cap, hcap⟩
    split
    · have hc : maxCells < state.observations.val.length := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨⟨hs, ⟨rfl, rfl, rfl⟩, rfl, hc⟩, Retained.refl state.session hs.session _,
        Nat.zero_le _, Nat.zero_le _, no_work state.session⟩
    · have hlen : state.observations.val.length ≤ maxCells := by scalar_tac
      split
      · have hd : state.position.val = state.observations.val.length := by scalar_tac
        step with publish_spec P state p os hs hr hd as ⟨out, result, hpub, hout, hfinal⟩
        subst out
        have hwork : TickSplit state.session result.session ⟨0#u64, 0#u64⟩ := by
          rw [hfinal]
          exact no_work _
        exact ⟨hout, hfinal ▸ Retained.refl state.session hs.session _, Nat.zero_le _, Nat.zero_le _, hwork⟩
      · have hi : state.position.val < state.observations.val.length := by have := hs.position; scalar_tac
        step with unfolding_ticks_spec state.session as ⟨starting, hstarting⟩
        step with prepare_current_spec state limits.construction P p os hs hi as ⟨ready, built, hb⟩
        step with unfolding_ticks_spec built.session as ⟨constructed, hconstructed⟩
        step with delta_spec starting constructed as ⟨construction, hconstruction⟩
        have hconstr : construction.val = constructed.val - state.session.arena.ticks.val := by
          simpa only [hstarting] using hconstruction
        have hc : construction.val ≤ ConstructionBudget state limits.construction := by
          rw [hconstruction, hstarting, hconstructed]
          have := hb.retained.ticks
          omega
        cases ready with
        | Err error =>
          obtain ⟨herr, he⟩ := hb.ready
          subst error
          rw [WP.spec_ok]
          have hwork : TickSplit state.session built.session ⟨construction, 0#u64⟩ :=
            ⟨constructed.val, hconstr, by rw [hconstructed, Nat.sub_self]; rfl⟩
          exact ⟨⟨hb.state, hb.checkpoint.1, he⟩,
            hb.retained.mono (Nat.le_add_right _ _), hc, Nat.zero_le _, hwork⟩
        | Ok _ =>
          obtain ⟨raw, o, point, hraw, ho, hpoints, hvalue, hquery⟩ := hb.ready
          obtain ⟨hcandidate, hprovenance, hobservations⟩ := hb.checkpoint.1
          obtain ⟨_, hposition, _⟩ := hb.checkpoint
          have hsource : source names built = source names state := by unfold source; rw [hcandidate]
          have hraw₀ : state.observations.val[state.position.val]? = some raw := by rwa [hobservations, hposition]
          have ho₀ : os[state.position.val]? = some o := by rwa [hposition]
          have hcr := lookup_credit hcredits hraw₀ ho₀
          have hcr' : CreditAt (nm none) P (source names built) p limits.depth limits.scans credit point o := by
            simpa only [CreditAt, hsource, hvalue] using hcr
          have hslice : built.prepared.deref.val = [point] := by
            simpa only [Vec.deref, Slice.from_val] using hpoints
          have hprovenanceSlice : built.provenance.deref.val = state.provenance.val := by
            simp only [Vec.deref, Slice.from_val, hprovenance]
          have hroom' : Room built.session.arena (built.prepared.deref.val.length * credit) := by
            rw [hslice, List.length_singleton, Nat.one_mul]
            exact hb.retained.room hroom
          have hps : List.Forall₂ (PointAt nm names built.session.arena (source names built) p)
              built.prepared.deref.val [o] := hslice ▸ .cons hquery .nil
          have hcs : List.Forall₂ (CreditAt (nm none) P (source names built) p limits.depth limits.scans credit)
              built.prepared.deref.val [o] := hslice ▸ .cons hcr' .nil
          step with SynthesisObservation.verify_spec hnm built.session built.provenance.deref built.candidate.root
            P (source names built) built.prepared.deref [o] p ⟨1#usize, limits.depth, limits.scans⟩
            credit (hsource.symm ▸ cert) hp hb.state.session hps hcs hroom'
            as ⟨observed, next, hkeep, hout⟩
          have heval : Retained nm names P built.session next credit := by
            simpa only [hslice, List.length_singleton, Nat.one_mul] using hkeep
          have hretained := hb.retained.trans heval
          have hnext := hb.state.with_session heval
          step with unfolding_ticks_spec next as ⟨finished, hfinished⟩
          step with delta_spec constructed finished as ⟨evaluation, hevaluation⟩
          have hsplit : TickSplit state.session next ⟨construction, evaluation⟩ :=
            ⟨constructed.val, hconstr, by simpa only [hfinished] using hevaluation⟩
          have he : evaluation.val ≤ credit := by
            rw [hevaluation, hconstructed, hfinished]
            have := heval.ticks
            omega
          cases observed with
          | InvalidRoot =>
            have hbad : state.provenance.val.length ≤ state.candidate.root.val := by
              simpa only [OutcomeAt, hprovenanceSlice, ← hcandidate] using hout
            exact False.elim (Nat.not_le_of_lt hr hbad)
          | CapacityLimit =>
            have hnonempty : built.prepared.val ≠ [] := by rw [hpoints]; simp
            rw [WP.spec_ok]
            exact ⟨⟨hnext, hb.checkpoint.1, hposition, hnonempty⟩, hretained, hc, he, hsplit⟩
          | Pending _ =>
            have hnonempty : built.prepared.val ≠ [] := by rw [hpoints]; simp
            rw [WP.spec_ok]
            exact ⟨⟨hnext, hb.checkpoint.1, hposition, hnonempty⟩, hretained, hc, he, hsplit⟩
          | Absent i =>
            have ha : SynthesisObservation.AbsentAt [point] [o] p i.val := by
              simpa only [OutcomeAt, hslice] using hout
            have hn := absent_one hraw₀ ho₀ hvalue ha
            rw [WP.spec_ok]
            exact ⟨⟨hnext, hb.checkpoint.1, hb.checkpoint, hposition ▸ hn⟩, hretained, hc, he, hsplit⟩
          | Verified verified =>
            obtain ⟨_, _, _, hv⟩ := hout
            obtain ⟨hiv, hgood⟩ := checked_value verified p o hv
            step with Vec.index_usize_spec verified.values 0#usize hiv as ⟨value, hget⟩
            have hv' : value.val = p.eval o := by rw [hget]; exact hgood
            have hbound : built.position.val < Usize.max := by
              rw [← hposition]
              exact hi.trans_le (hlen.trans max_cells_lt.le)
            have hpush : built.values.val.length < Usize.max := hb.state.prefix_length ▸ hbound
            step with Vec.push_spec built.values value hpush as ⟨values, hvalues'⟩
            step with Usize.add_spec (x := built.position) (y := 1#usize) (by scalar_tac) as ⟨position, hpos⟩
            let after : State := { built with session := next, prepared := Vec.new _, values, position }
            have hafter : StateAt nm names P after p os :=
              accept_point hb.state heval ho hv' hvalues' hpos
            have hsame : SameCandidate state after := hb.checkpoint.1
            have hr' : after.candidate.root.val < after.provenance.val.length := by
              change built.candidate.root.val < built.provenance.val.length
              rwa [← hcandidate, ← hprovenance]
            split
            · have hd : after.position.val = after.observations.val.length := by
                show position.val = built.observations.val.length
                scalar_tac
              step with publish_spec P after p os hafter hr' hd as ⟨out, result, hpub, hout, hfinal⟩
              subst out
              have hrout : PublishedAt state p os result := by
                change result.provenance = state.provenance ∧ _
                exact ⟨hout.1.trans hprovenance.symm, by
                  simpa only [← hprovenance, ← hcandidate] using hout.2⟩
              have hfinalRetained : Retained nm names P state.session result.session
                  (ConstructionBudget state limits.construction + credit) := by
                rwa [hfinal]
              have hfinalSplit : TickSplit state.session result.session ⟨construction, evaluation⟩ := by
                rwa [hfinal]
              exact ⟨hrout, hfinalRetained, hc, he, hfinalSplit⟩
            · have hd : position.val < state.observations.val.length := by
                have hupper := hafter.position
                rw [hobservations]
                scalar_tac
              rw [WP.spec_ok]
              exact ⟨⟨hafter, hsame, hposition.symm ▸ hpos, hd, rfl⟩, hretained, hc, he, hsplit⟩

end RwLogVerified.SynthesisResume
