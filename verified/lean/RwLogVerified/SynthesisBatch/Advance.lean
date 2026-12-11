import RwLogVerified.SynthesisBatch.Point

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog alloc.vec

namespace RwLogVerified.SynthesisBatch

open RwLog.Optimized.Synthesis (Example Syntax Provenance Demand evaluationInput numeral)
open RwLog.Optimized.SynthesisIndex (Index)
open SynthesisObservation (Retained pointBudget)
open SynthesisIndex (max_cells_lt)

variable {nm : Option Nat → Sym} {names : Nat → Name}

/-- One cooperative step preserves the source snapshot and either keeps the
same ordinal or resolves exactly its selected witness. -/
theorem advance_spec {slots cap : Nat} {d : Demand slots} (hnm : Function.Injective nm)
    (state : State) (limits : synthesis_batch.Limits) (P : Program)
    (model : List (Index slots)) (grammar : Provenance slots) (examples : List (Example slots))
    (candidateLimit : U128) (h : BatchAt nm names P d cap model grammar examples candidateLimit state)
    (hroom : ∀ witness position point, state.phase = .Evaluate witness position point →
      ¬limits.depth > synthesis_batch.MAX_DEPTH → ¬limits.scans > synthesis_batch.MAX_SCANS →
      Room state.session.arena (WorkBound (nm none) names P grammar examples state limits)) :
    synthesis_batch.advance state limits ⦃ event after =>
      Advanced nm names P d cap model grammar examples candidateLimit state limits event after ⦄ := by
  have pause (why : synthesis_batch.Pending) (hwhy : PauseAt state state why) :
      Advanced nm names P d cap model grammar examples candidateLimit state limits (.Pending why) state :=
    ⟨h, rfl, rfl, Retained.refl state.session h.session _, rfl, hwhy⟩
  have restore {phase : Phase} (he : state.phase = phase) : { state with phase } = state := by
    rw [← he]
  unfold synthesis_batch.advance
  cases hphase : state.phase with
  | Read =>
    dsimp only
    split
    · rename_i hdone
      rw [WP.spec_ok]
      exact ⟨h, rfl, rfl, Retained.refl state.session h.session _, hdone, rfl⟩
    · have hmore : state.ordinal.val < state.end.val := by have := h.cursor; scalar_tac
      let request : synthesis_witness.Selection := ⟨state.plan.root, state.ordinal, limits.read⟩
      step with SynthesisWitness.prepare_spec state.session P state.plan.index model grammar request
        state.plan.syntax_symbols limits.syntax h.plan.rows h.plan.represented h.session h.plan.syntax_symbols
        as ⟨found, session, hsession, hdefs, hmemo, hread⟩
      cases found with
      | Err err =>
        have hsameArena : session.arena = state.session.arena := by cases err <;> exact hread.1
        have hsame := session_eq hsameArena hdefs hmemo
        subst session
        rw [WP.spec_ok, restore hphase]
        exact pause (.WitnessRead err) rfl
      | Ok found =>
        cases found with
        | Done =>
          have hr := hread.2.1
          have hend := h.endpos
          have hcap := Nat.min_le_right candidateLimit.val (packed grammar).count
          exact False.elim (by change (packed grammar).count ≤ state.ordinal.val at hr; omega)
        | Witness witness =>
          obtain ⟨hroot, hord, _, hnext, _, p, tokens, hselected, _, _, hcost, hgrow, hcode⟩ := hread
          have hkeep : Retained nm names P state.session session limits.syntax.val :=
            (show Retained nm names P state.session session (SynthesisWitness.cost tokens) from
              ⟨hsession, hdefs, hgrow.extension, hgrow.ticks_eq.le⟩).mono hcost
          have hsel : Selected nm session.arena state.plan grammar state.ordinal witness p :=
            ⟨hroot, hord, hnext, hselected, hcode⟩
          rw [WP.spec_ok]
          exact ⟨⟨h.plan, hsession, h.length, h.endpos, h.cursor,
            hmore, Nat.zero_le _, p, hsel, CheckedPrefix.zero examples p⟩, rfl, rfl,
            by simpa only [WorkBound, hphase] using hkeep, rfl, witness, rfl⟩
  | Prepare witness position =>
    dsimp only
    have hcurrent := h.phase
    rw [PhaseAt, hphase] at hcurrent
    obtain ⟨hmore, hpos, p, hselected, hprefix⟩ := hcurrent
    have hpos' : position.val ≤ state.plan.examples.val.length := h.plan.examples.length_eq.symm ▸ hpos
    split
    · have hfin : position.val = examples.length := by
        rw [← h.plan.examples.length_eq]
        scalar_tac
      have hok : RwLog.Optimized.Synthesis.Satisfies examples p := CheckedPrefix.complete (hfin ▸ hprefix)
      have hnext : witness.next.val ≤ state.end.val := by rw [hselected.next]; exact hmore
      rw [WP.spec_ok]
      exact ⟨⟨h.plan, h.session, h.length, h.endpos, hnext, trivial⟩, rfl, rfl,
        Retained.refl state.session h.session _, rfl, rfl, p, hselected, hok⟩
    · have hi : position.val < state.plan.examples.val.length := by scalar_tac
      have hj : position.val < examples.length := h.plan.examples.length_eq ▸ hi
      let e := examples[position.val]
      have he : examples[position.val]? = some e := List.getElem?_eq_getElem hj
      step with Vec.index_usize_spec state.plan.examples position hi as ⟨raw, hraw⟩
      have hrawAt : ExampleAt raw e := by
        simpa only [e, List.get_eq_getElem, ← hraw] using h.plan.examples.get hi hj
      let request : synthesis_point.Request :=
        ⟨state.plan.evaluator, witness.program, raw.argument, raw.expected⟩
      have hinput : SynthesisPoint.InputsAt nm state.session.arena request raw.environment.deref p e.observation :=
        ⟨hselected.code, hrawAt.1, by simpa only [Vec.deref, Slice.from_val] using hrawAt.2.1⟩
      step with prepare_budget_spec state.session P request raw.environment.deref state.plan.point_symbols
        limits.point p e.observation h.session h.plan.points hinput
        as ⟨out, next, hsession, hdefs, hmemo, hbuilt, hcost⟩
      cases out with
      | Err error =>
        obtain ⟨herr, ha, _⟩ := hbuilt
        subst error
        have hsame := session_eq ha hdefs hmemo
        subst next
        rw [WP.spec_ok, restore hphase]
        exact pause (.PointConstruction .CapacityLimit) ⟨rfl, rfl⟩
      | Ok point =>
        obtain ⟨hgrow, hvalue, hpoint⟩ := hbuilt
        have hkeep : Retained nm names P state.session next limits.point.val :=
          (show Retained nm names P state.session next _ from
            ⟨hsession, hdefs, hgrow.extension, hgrow.ticks_eq.le⟩).mono hcost
        have hexpected : point.value.val = e.expected := by
          rw [hvalue]
          exact hrawAt.2.2
        rw [WP.spec_ok]
        exact ⟨⟨h.plan, hsession, h.length, h.endpos, h.cursor,
          hmore, p, e, hselected.extends hkeep.nodes, he, hexpected, hpoint, hprefix⟩, rfl, rfl,
          by simpa only [WorkBound, hphase] using hkeep, rfl, witness, position, point, hphase, rfl⟩
  | Evaluate witness position point =>
    dsimp only
    have hcurrent := h.phase
    rw [PhaseAt, hphase] at hcurrent
    obtain ⟨hmore, p, e, hselected, hexample, hvalue, hpoint, hprefix⟩ := hcurrent
    split
    · rw [WP.spec_ok]
      exact pause .EvaluationLimit rfl
    · rename_i hdepth
      split
      · rw [WP.spec_ok]
        exact pause .EvaluationLimit rfl
      · rename_i hscans
        have hin : position.val < examples.length := (List.getElem?_eq_some_iff.mp hexample).1
        have hroom' : Room state.session.arena
            (pointBudget (nm none) P (call names state.plan) (evaluationInput p.encode e.observation)
              (numeral point.value.val) limits.depth limits.scans) := by
          simpa only [WorkBound, hphase, hselected.read, hexample] using
            hroom witness position point hphase hdepth hscans
        step with SynthesisObservation.check_point_spec hnm state.session P (call names state.plan)
          (evaluationInput p.encode e.observation) (numeral point.value.val) point.query limits.depth limits.scans
          h.session hpoint hroom' as ⟨verdict, session, hretain, hchecked⟩
        have hkeep : Retained nm names P state.session session (WorkBound (nm none) names P grammar examples state limits) := by
          simpa only [WorkBound, hphase, hselected.read, hexample] using hretain
        have hsel := hselected.extends hkeep.nodes
        have hsatisfies := h.plan.evaluator.exactEval p (h.plan.allowed p hselected.member) e.observation point.value.val
        cases verdict with
        | Pending =>
          have hphase' : PhaseAt nm names { state with session, phase := .Evaluate witness position point }
              grammar examples := by
            simp only [PhaseAt]
            exact ⟨hmore, p, e, hsel, hexample, hvalue, ExprAt.extends hpoint hkeep.nodes, hprefix⟩
          rw [WP.spec_ok]
          exact ⟨⟨h.plan, hkeep.state, h.length, h.endpos, h.cursor, hphase'⟩, rfl, rfl, hkeep, rfl, hphase.symm⟩
        | Absent =>
          have hnot : p.eval e.observation ≠ e.expected :=
            fun he => hchecked (hsatisfies.mpr (he.trans hvalue.symm))
          have hnext : witness.next.val ≤ state.end.val := by rw [hselected.next]; exact hmore
          rw [WP.spec_ok]
          exact ⟨⟨h.plan, hkeep.state, h.length, h.endpos, hnext, trivial⟩, rfl, rfl, hkeep,
            rfl, rfl, p, e, hsel, hexample, hprefix, hnot⟩
        | Found =>
          have hfound : p.eval e.observation = e.expected := (hsatisfies.mp hchecked).trans hvalue
          have hj : position.val < Usize.max := by
            have hlen : examples.length ≤ Usize.max := by
              rw [← h.plan.examples.length_eq]
              exact h.length.trans max_cells_lt.le
            exact hin.trans_le hlen
          step with Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
          have hin' : next.val ≤ examples.length := by omega
          have hp : CheckedPrefix examples p next.val := by
            rw [hnext]
            exact hprefix.succ hexample hfound
          exact ⟨⟨h.plan, hkeep.state, h.length, h.endpos, h.cursor,
            hmore, hin', p, hsel, hp⟩, rfl, rfl, hkeep, rfl, witness, position, point, next, hphase, rfl, hnext⟩

end RwLogVerified.SynthesisBatch
