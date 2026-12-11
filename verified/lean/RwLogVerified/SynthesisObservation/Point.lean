import RwLogVerified.SynthesisObservation.Model
import RwlogCore.Funs

open Aeneas Aeneas.Std Result rwlog_core RwLog

namespace RwLogVerified.SynthesisObservation

variable {nm : Option Nat → Sym} {names : Nat → Name}

structure Retained (nm : Option Nat → Sym) (names : Nat → Name) (P : Program)
    (before after : eval.Unfolding) (budget : Nat) : Prop where
  state : UnfoldingAt nm names P after
  definitions : after.definitions = before.definitions
  nodes : Extends before.arena after.arena
  ticks : after.arena.ticks.val ≤ before.arena.ticks.val + budget

theorem Retained.refl {P : Program} (s : eval.Unfolding) (hs : UnfoldingAt nm names P s) (budget : Nat) :
    Retained nm names P s s budget :=
  ⟨hs, rfl, Extends.refl _, Nat.le_add_right _ _⟩

theorem Retained.mono {P : Program} {s t : eval.Unfolding} {used budget : Nat}
    (h : Retained nm names P s t used) (hle : used ≤ budget) : Retained nm names P s t budget :=
  ⟨h.state, h.definitions, h.nodes, h.ticks.trans (Nat.add_le_add_left hle _)⟩

theorem Retained.trans {P : Program} {s t u : eval.Unfolding} {a b : Nat}
    (h : Retained nm names P s t a) (h' : Retained nm names P t u b) :
    Retained nm names P s u (a + b) :=
  ⟨h'.state, h'.definitions.trans h.definitions, h.nodes.trans h'.nodes, by have := h.ticks; have := h'.ticks; omega⟩

theorem Retained.room {P : Program} {s t : eval.Unfolding} {a b : Nat}
    (h : Retained nm names P s t a) (hr : Room s.arena (a + b)) : Room t.arena b := by
  simpa only [Nat.add_sub_cancel_left] using hr.next h.ticks (Nat.le_add_right _ _)

private theorem retained_inspect {P : Program} (session : eval.Unfolding) (term : store.TermId)
    (hs : UnfoldingAt nm names P session) (hroom : Room session.arena 1) :
    eval.Unfolding.inspect session term ⦃ node next =>
      node = session.arena.nodes.val[term.val]? ∧ Retained nm names P session next 1 ⦄ := by
  step with unfolding_inspect_spec session term hs hroom as ⟨node, next, hn, hkeep, hdefs, _, hnodes, ht⟩
  exact ⟨hn, ⟨hkeep, hdefs, Extends.of_eq hnodes, ht⟩⟩

theorem witness_spec {P : Program} (session : eval.Unfolding) (answers : eval.Answers)
    (scans : Usize) (spans : List Span)
    (hs : UnfoldingAt nm names P session) (ha : AnswersAt nm session.arena answers spans)
    (hroom : Room session.arena scans.val) :
    synthesis_observation.witness session answers scans ⦃ found next =>
      Retained nm names P session next scans.val ∧ (found = true → HasUnconstrained spans) ⦄ := by
  generalize hscans : scans.val = fuel
  induction fuel using Nat.strong_induction_on generalizing session answers scans spans with
  | h fuel ih =>
    rw [synthesis_observation.witness.eq_def]
    split
    · rw [WP.spec_ok]
      exact ⟨Retained.refl session hs _, by simp⟩
    · rename_i nonzero
      have hpos : 1 ≤ scans.val := by scalar_tac
      cases ha with
      | nil =>
        rw [WP.spec_ok]
        exact ⟨Retained.refl session hs _, by simp⟩
      | @cons raw tail head rest hhead htail =>
        step with retained_inspect session raw.c hs (hroom.mono hpos) as ⟨inspected, next, hget, hkeep⟩
        have retry :
            (do let less ← scans - 1#usize
                synthesis_observation.witness next tail less) ⦃ b final =>
              Retained nm names P session final fuel ∧ (b = true → HasUnconstrained (head :: rest)) ⦄ := by
          step with Usize.sub_spec (x := scans) (y := 1#usize) (by scalar_tac) as ⟨less, hless⟩
          have hstep : less.val < fuel := by scalar_tac
          have hsum : 1 + less.val = scans.val := by scalar_tac
          have hroom' : Room next.arena less.val := hkeep.room (hsum.symm ▸ hroom)
          step with ih less.val hstep next tail less rest hkeep.state (htail.extends hkeep.nodes)
            hroom' rfl as ⟨b, final, hfinal, hproof⟩
          refine ⟨(hsum.trans hscans) ▸ hkeep.trans hfinal, ?_⟩
          intro hb
          obtain ⟨row, hm, hc⟩ := hproof hb
          exact ⟨row, List.mem_cons_of_mem _ hm, hc⟩
        cases inspected with
        | none => exact retry
        | some rawNode =>
          cases rawNode with
          | V0 | VL _ | VR _ | Sym _ | App _ _ => exact retry
          | Nil =>
            rw [WP.spec_ok]
            exact ⟨hkeep.mono (hscans ▸ hpos), fun _ =>
              ⟨head, List.mem_cons_self, encList_of_not_app hhead.c hget.symm (by simp)⟩⟩

private theorem answers_nil {s : store.Store} {spans : List Span}
    (h : AnswersAt nm s .Nil spans) : spans = [] := by
  cases h
  rfl

def PointResultAt (P : Program) (source : Rel) (left right : GTerm) :
    synthesis_observation.PointResult → Prop
  | .Found => (left, right) ∈ P.pairs source
  | .Absent => (left, right) ∉ P.pairs source
  | .Pending => True

def pointBudget (nil : Sym) (P : Program) (source : Rel) (left right : GTerm)
    (depth scans : Usize) : Nat :=
  roundBudget nil P depth.val (pointQuery source left right) + scans.val

/-- A positive decision uses an unconstrained evaluator answer. A negative
decision requires a completed empty round of the represented point query. -/
theorem check_point_spec (hnm : Function.Injective nm) (session : eval.Unfolding)
    (P : Program) (source : Rel) (left right : GTerm) (query : eval.Expr) (depth scans : Usize)
    (hs : UnfoldingAt nm names P session)
    (hq : ExprAt nm names session.arena query (pointQuery source left right))
    (hroom : Room session.arena (pointBudget (nm none) P source left right depth scans)) :
    synthesis_observation.check_point session query depth scans ⦃ verdict next =>
      Retained nm names P session next (pointBudget (nm none) P source left right depth scans) ∧
      PointResultAt P source left right verdict ⦄ := by
  let relation := pointQuery source left right
  let budget := roundBudget (nm none) P depth.val relation
  unfold synthesis_observation.check_point
  step with unfolding_evaluate_spec hnm session P depth relation query hs hq
    (hroom.mono (Nat.le_add_right budget scans.val))
    as ⟨answers, closed, evaluated, hstate, hdefs, hext, hanswers, hclosed, _, hticks⟩
  have heval : Retained nm names P session evaluated budget := ⟨hstate, hdefs, hext, hticks⟩
  have hround : RoundObservation P relation depth.val
      (Answer.pairs P.sorts.interp (Naive.round P depth.val relation).1) closed := ⟨rfl, hclosed⟩
  cases answers <;> dsimp only
  case Nil =>
    have hspans := answers_nil hanswers
    split
    · rename_i hc
      rw [WP.spec_ok]
      refine ⟨heval.mono (Nat.le_add_right budget scans.val), ?_⟩
      apply empty_point
      have hcomplete := hround.honest_completion hc
      rw [hspans] at hcomplete
      simpa [Answer.pairs] using hcomplete.symm
    · rw [WP.spec_ok]
      exact ⟨heval.mono (Nat.le_add_right budget scans.val), trivial⟩
  case Cons head tail =>
    step with witness_spec evaluated (.Cons head tail) scans _ hstate hanswers (heval.room hroom)
      as ⟨found, next, hkept, hfound⟩
    have hretained := heval.trans hkept
    split
    · rename_i hf
      rw [WP.spec_ok]
      exact ⟨hretained, point_of_unconstrained P source left right _ (hfound hf) hround.sound⟩
    · rw [WP.spec_ok]
      exact ⟨hretained, trivial⟩

end RwLogVerified.SynthesisObservation
