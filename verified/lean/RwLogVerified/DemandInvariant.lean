import RwLogVerified.DemandHistory
import RwLogVerified.DemandCost
import RwLogVerified.DemandExhausted
import RwLogVerified.DemandSafety
import RwLogVerified.DemandStep

/-! The agenda, tables and subscriptions advance together. Their finite work
bound supplies the machine-word room required by the next extracted step. -/
namespace RwLogVerified.Closure
open Aeneas Aeneas.Std rwlog_certificate rwlog_driver closure
open SourceCertificate (RawExpr RawProgram sourceRel)
open DirectReference (sourceProgram)
open Factor (Context InputAt)

structure Good (ctx : Context) (raw : RawProgram) (tape : source.SourceTape)
    (input : machine.Input) (s : Tables) : Prop where
  selected : Selected input
  safe : Safety ctx raw tape input s
  cost : Cost input s
  history : History input s
  agenda : s.jobs.val.length ≤ 1 + 2 * s.next.val
  full : s.closed = true → s.store.bits.val.length = capacity input

variable {ctx : Context} {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {input : machine.Input} {s t : Tables}

def clock (s : Tables) := s.store.bits.val.length + s.next.val

theorem init_good (valid : InputAt ctx raw query tape input) (selected : Selected input)
    (empty : Tables.new = .ok s) : Good ctx raw tape input s ∧ clock s = 0 := by
  obtain ⟨u, started, fresh⟩ := new_exact
  cases Result.ok_injective (started.symm.trans empty)
  exact ⟨⟨selected, init_safety valid selected fresh, init_cost fresh, init_history fresh,
    by simp [fresh.jobs, fresh.pos], by simp [fresh.active]⟩, by simp [clock, fresh.bits, fresh.pos]⟩

theorem Good.ready (ok : Good ctx raw tape input s) : Ready input s := by
  have fits := ok.selected.1
  have pos : 0 < period input := by
    have n := fits.1
    unfold period capacity width
    positivity
  have room := fits.2
  have size := ok.cost.jobs fits
  have cursor := ok.cost.cursor
  refine ⟨ok.cost.size, ok.cost.slots, by omega, ?_, ?_, ok.safe.task⟩
  · intro active
    exact Nat.lt_of_le_of_ne cursor fun eq => Bool.false_ne_true (active.symm.trans (ok.cost.closed.mpr eq))
  · intro slot mem
    have h := ok.cost.listeners slot mem
    omega

private theorem Tick.agenda (tick : Tick input s t) (bound : s.jobs.val.length ≤ 1 + 2 * s.next.val) :
    t.jobs.val.length ≤ 1 + 2 * t.next.val := by
  cases tick with
  | idle => exact bound
  | grow _ _ _ _ jobs pos _ => rwa [jobs, pos]
  | @work _ _ _ _ e _ _ _ _ _ write _ =>
    have small : (added e).length ≤ 2 := by
      unfold added
      cases e.first <;> cases e.second <;> simp
    rw [write.jobs, List.length_append, write.count]
    omega

theorem tick_good (valid : InputAt ctx raw query tape input)
    (ok : Good ctx raw tape input s) (tick : Tick input s t) : Good ctx raw tape input t := by
  refine ⟨ok.selected, tick_safety valid ok.selected ok.safe tick, tick_cost ok.cost tick,
    tick_history ok.history tick ok.cost.wake, tick.agenda ok.agenda, ?_⟩
  cases tick with
  | idle => exact ok.full
  | grow _ _ _ _ _ _ active => simp [active]
  | work _ full _ _ _ write _ => simp [write.bits, full]

theorem Tick.paid (tick : Tick input s t) (active : s.closed = false) :
    clock t = clock s + 1 := by
  unfold clock
  cases tick with
  | idle done => simp [done] at active
  | grow _ _ bits _ _ pos _ => simp [bits, pos]; omega
  | work _ _ _ _ _ write _ => simp [write.count, write.bits, Nat.add_assoc]

theorem good_exact (valid : InputAt ctx raw query tape input)
    (ok : Good ctx raw tape input s) (done : s.closed = true) :
    relation ctx (present (width input) s.store) input.root =
      (sourceProgram raw).pairs (sourceRel query) := by
  have ex := ok.history.exhausted (ok.cost.closed.mp done)
  exact demand_exact valid ok.selected ok.safe.sound ex.closed ex.all

end RwLogVerified.Closure
