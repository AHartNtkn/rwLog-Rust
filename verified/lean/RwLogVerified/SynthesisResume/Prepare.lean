import RwLogVerified.SynthesisResume.Model

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog alloc.vec

namespace RwLogVerified.SynthesisResume

open RwLog.Optimized.Synthesis (Syntax Observation behavior)
open SynthesisObservation (PointAt Retained)
open SynthesisPoint (GroundAt SymbolsAt BuiltAt InputsAt totalCost)

variable {nm : Option Nat → Sym} {names : Nat → Name}

private theorem prepare_budget_spec {slots : Nat} (session : eval.Unfolding) (P : Program)
    (request : synthesis_point.Request) (environment : Slice U128) (symbols : synthesis_point.Symbols)
    (allowance : Usize) (p : Syntax slots) (o : Observation slots)
    (hs : UnfoldingAt nm names P session) (hsy : SymbolsAt nm symbols)
    (hinput : InputsAt nm session.arena request environment p o) :
    synthesis_point.prepare session request environment symbols allowance ⦃ out next =>
      UnfoldingAt nm names P next ∧ next.definitions = session.definitions ∧ next.memo = session.memo ∧
      BuiltAt nm names session.arena next.arena request environment allowance p o out ∧
      (match out with
        | .Ok _ => totalCost request.argument request.result environment.val ≤ allowance.val
        | .Err _ => True) ⦄ := by
  by_cases hcost : totalCost request.argument request.result environment.val ≤ allowance.val
  · step with SynthesisPoint.prepare_spec nm names session P request environment symbols allowance
      p o hs hsy hinput as ⟨out, next, hstate, hdefs, hmemo, hbuilt⟩
    exact ⟨hstate, hdefs, hmemo, hbuilt, by cases out with | Ok _ => exact hcost | Err _ => exact True.intro⟩
  · unfold synthesis_point.prepare eval.Unfolding.prepare_synthesis_point synthesis_point.build
    step with SynthesisPoint.room_spec session.arena allowance as ⟨b, hb⟩
    split
    · step with SynthesisPoint.reserve_spec allowance request.argument environment request.result as ⟨r, hr⟩
      split
      · rename_i hc
        exact False.elim (hcost (hr.mp hc))
      · simp only [bind_ok]
        apply (WP.spec_ok _).mpr
        cases session
        exact ⟨hs, rfl, rfl, ⟨rfl, rfl, fun h => hcost h.2⟩, trivial⟩
    · simp only [bind_ok]
      apply (WP.spec_ok _).mpr
      cases session
      exact ⟨hs, rfl, rfl, ⟨rfl, rfl, fun h => hcost h.2⟩, trivial⟩

structure PreparedResult {slots : Nat} (nm : Option Nat → Sym) (names : Nat → Name)
    (P : Program) (before after : State) (p : Syntax slots) (os : List (Observation slots))
    (allowance : Usize) (out : core.result.Result Unit synthesis_point.Error) : Prop where
  state : StateAt nm names P after p os
  checkpoint : Checkpoints before after
  retained : Retained nm names P before.session after.session (ConstructionBudget before allowance)
  memo : after.session.memo = before.session.memo
  ready : match out with
    | .Ok _ => Due nm names after p os
    | .Err error => error = .CapacityLimit ∧ after = before

private theorem session_eq {before after : eval.Unfolding}
    (ha : after.arena = before.arena) (hd : after.definitions = before.definitions)
    (hm : after.memo = before.memo) : after = before := by
  cases before
  cases after
  simp_all

theorem prepare_current_spec {slots : Nat} (state : State) (allowance : Usize)
    (P : Program) (p : Syntax slots) (os : List (Observation slots))
    (hs : StateAt nm names P state p os)
    (hi : state.position.val < state.observations.val.length) :
    synthesis_resume.prepare_current state allowance ⦃ out after =>
      PreparedResult nm names P state after p os allowance out ⦄ := by
  unfold synthesis_resume.prepare_current
  dsimp only
  split
  · rename_i hnonempty
    have hn : state.prepared.val ≠ [] := by
      intro he
      have hs : state.prepared.val.length = 0 := by rw [he]; rfl
      scalar_tac
    have hq := hs.prepared.resolve_left hn
    rw [WP.spec_ok]
    exact ⟨hs, ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩, Retained.refl state.session hs.session _, rfl, hq⟩
  · rename_i hempty
    have he : state.prepared.val = [] := by
      apply List.eq_nil_of_length_eq_zero
      scalar_tac
    obtain ⟨raw, o, hraw, ho, hobs⟩ := hs.current hi
    let request : synthesis_point.Request :=
      ⟨state.candidate.evaluator, state.candidate.program, raw.argument, raw.result⟩
    step with Vec.index_usize_spec state.observations state.position hi as ⟨obs, hread⟩
    have heq : obs = raw := by
      have hr := hraw
      rw [List.getElem?_eq_getElem hi, ← hread] at hr
      exact Option.some.inj hr
    rw [heq]
    have hin : InputsAt nm state.session.arena request raw.environment.deref p o :=
      ⟨hs.program, hobs.1, by simpa only [Vec.deref, Slice.from_val] using hobs.2⟩
    step with prepare_budget_spec state.session P request raw.environment.deref state.candidate.symbols
      allowance p o hs.session hs.symbols hin as ⟨out, next, hnext, hdefs, hmemo, hbuilt, hcost⟩
    cases out with
    | Err error =>
      obtain ⟨herr, ha, _⟩ := hbuilt
      have hsame := session_eq ha hdefs hmemo
      subst next
      rw [WP.spec_ok]
      exact ⟨hs, ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩, Retained.refl state.session hs.session _, rfl, herr, by cases state; rfl⟩
    | Ok point =>
      obtain ⟨growth, hvalue, hpoint⟩ := hbuilt
      have keep : Retained nm names P state.session next (ConstructionBudget state allowance) := by
        simp only [ConstructionBudget, he, ite_true]
        exact (show Retained nm names P state.session next _ from
          ⟨hnext, hdefs, growth.extension, growth.ticks_eq.le⟩).mono hcost
      have hpush : state.prepared.val.length < Usize.max := by
        rw [he]
        scalar_tac
      step with Vec.push_spec state.prepared point hpush as ⟨prepared, hprepared⟩
      let after : State := { state with session := next, prepared := prepared }
      have hd : Due nm names after p os :=
        ⟨raw, o, point, hraw, ho, by simpa only [he, List.nil_append] using hprepared, hvalue, hpoint⟩
      have htransport := hs.with_session keep
      exact ⟨⟨htransport.session, htransport.program, htransport.symbols, htransport.observations,
        htransport.position, htransport.values, Or.inr hd⟩, ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩, keep, hmemo, hd⟩

end RwLogVerified.SynthesisResume
