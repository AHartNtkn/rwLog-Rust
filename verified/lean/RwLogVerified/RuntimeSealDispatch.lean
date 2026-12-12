import RwLogVerified.RuntimeNestedSeal
import RwLogVerified.RuntimeComponentPrefix

/-! A scheduler credit locates its seal at the callback that actually ran.
The prefix to that callback preserves earlier sealed input slots. -/

namespace RwLogVerified.RuntimeSealDispatch

open Aeneas Aeneas.Std rwlog_agenda
open RuntimeAdvance (PumpReadout)
open RuntimeProducer (ServiceView ServiceStep)
open RuntimeSealPrefix (Prefix LocatedSeal ObserverTables)
open RuntimeSealReadout (bit NativeSealAt)
open RuntimeSnapshot (PublicationWrites)

variable {S Job ReductionState Key Effect Error : Type}
local notation "Row" => rwlog_answers.Answer
local notation "Work" => RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key
variable {pump : queue.Pump S (RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key) Effect Error}
  {service : ServiceView S (RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key) Effect Error}
  {pending : S → List (queue.Ticketed (RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key))}
  {first allocated : S → U64} {rows : S → List Row}
  {wellFormed failed closed : S → Prop} {invalid : Error}
  (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)

local notation "Bit" => bit readout.rootDispatch
inductive Site (S : Type) where
  | checked (site : RuntimeSealTrace.CheckSite S)
  | direct (before stamped released sealed : S)

inductive Located (before after : S) (slot : Usize) : Site S → Prop where
  | checked {entered exited : S} {reply : core.result.Result Unit Error} {site : RuntimeSealTrace.CheckSite S} :
      Prefix readout before entered →
      LocatedSeal readout slot entered reply exited site →
      Prefix readout exited after →
      Located before after slot (.checked site)
  | component {probing stamped released sealed : S} {probe next : completion.ComponentProbe}
      {reply : core.result.Result Unit Error} :
      Prefix readout before released →
      completion.service_component readout.component.graph probing probe = .ok (.Ok (.Sealed slot), stamped, next) →
      readout.component.requestView.released stamped slot released →
      service.closure.sealTable released slot reply sealed →
      NativeSealAt readout.rootDispatch released slot sealed →
      Prefix readout sealed after →
      Located before after slot (.direct probing stamped released sealed)

/-- Locate the actual closure check in a dispatched or retired credit.
Reader and component callbacks use their exact native invocation. -/
theorem of_service (publication : PublicationWrites readout)
    (writes : RuntimeSealTrace.PumpWrites readout) (leaf : RuntimeSealedBuffers.LeafWrites readout)
    (observer : ObserverTables readout)
    (nested : RuntimeNestedSeal.Writes readout)
    (component : RuntimeComponentSealTrace.Physical readout)
    (componentTables : RuntimeComponentPrefix.RegistryWrites readout)
    {before running after : S} {work : Work} {result : core.result.Result Effect Error}
    (healthy : wellFormed running)
    (offered : pump.offer before = .ok (.Ready work, running))
    (serviced : ServiceStep service running work invalid result after)
    {slot : Usize} (openBefore : Bit before slot = false) (closedAfter : Bit after slot = true) :
    ∃ site, Located readout before after slot site := by
  by_cases insideReader : RuntimeNestedSeal.Nested work
  · obtain ⟨_, _, _, site, beforeCheck, located, tail, _⟩ :=
      RuntimeNestedSeal.service_located readout publication writes nested observer healthy insideReader
        offered serviced openBefore closedAfter
    exact ⟨.checked site, .checked beforeCheck located tail⟩
  have taken := RuntimeSealPrefix.offer_prefix readout publication writes offered
  have openRunning := (congrFun taken.bits slot).trans openBefore
  have fromCheck {entered exited : S} {target : Usize} {reply : core.result.Result Unit Error}
      (prior : Prefix readout before entered)
      (called : service.checked entered target reply exited) (sealed : Bit exited slot = true) :
      ∃ site, Located readout before exited slot site := by
    obtain ⟨_, site, found⟩ := RuntimeSealPrefix.first_seal readout writes.closureWrites observer slot
      called ((congrFun prior.bits slot).trans openBefore) sealed
    exact ⟨.checked site, .checked prior found ⟨rfl, fun _ _ => rfl⟩⟩
  have dispatched {sent : S} {reply : core.result.Result Effect Error}
      (actual : service.dispatched running work reply sent) (sealed : Bit sent slot = true) :
      ∃ site, Located readout before sent slot site := by
    cases work with
    | CheckClose target =>
      obtain ⟨_, called, _⟩ := (readout.handler.notice _ _ _ _).mp actual
      exact fromCheck taken called sealed
    | Consume _ _ | CloseReaders _ _ _ => exact (insideReader trivial).elim
    | Closure =>
      obtain ⟨_, called⟩ := readout.component.dispatched _ _ _ actual
      have located := RuntimeComponentPrefix.of_native readout component componentTables writes.closureWrites
        slot healthy called openRunning sealed
      cases located with
      | retry beforeCheck _ _ checked wasOpen nowClosed tail =>
        obtain ⟨_, site, atCheck, _⟩ :=
          RuntimeComponentPrefix.locate_retry readout writes.closureWrites observer slot beforeCheck checked wasOpen nowClosed
        exact ⟨.checked site, .checked (taken.trans readout beforeCheck) atCheck tail⟩
      | sealed beforeSeal visited released sealed actual tail =>
        exact ⟨.direct _ _ _ _, .component (taken.trans readout beforeSeal) visited released sealed actual tail⟩
    | _ =>
      have same := congrFun (writes.dispatch _ _ _ _ (by simp [RuntimeSealTrace.uses_closure]) actual) slot
      simp [sealed, openRunning] at same
  cases serviced with
  | dispatchFailed actual | unowned _ actual | missingOwner _ actual _ | underflow _ actual _ _ =>
    exact dispatched actual closedAfter
  | retired owner actual _ _ installed _ checked =>
    exact fromCheck (RuntimeSealPrefix.owned_before_check readout publication writes leaf offered owner actual installed)
      checked closedAfter

end RwLogVerified.RuntimeSealDispatch
