import RwLogVerified.RuntimeSealPrefix

/-! The component ticket's preparatory writes preserve the slots read by its
actual release callback. The result retains that callback through the finish. -/

namespace RwLogVerified.RuntimeComponentPrefix

open Aeneas Aeneas.Std rwlog_agenda
open RuntimeAdvance (PumpReadout)
open RuntimeProducer (ServiceView)
open RuntimeSealPrefix (Prefix)
open RuntimeSealReadout (NativeSealAt bit seal_bit_spec)
open RuntimeSnapshot (TableRead registryTables)

variable {S Job ReductionState Key Effect Error : Type}
local notation "Row" => rwlog_answers.Answer
variable {pump : queue.Pump S (RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key) Effect Error}
  {service : ServiceView S (RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key) Effect Error}
  {pending : S → List (queue.Ticketed (RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key))}
  {first allocated : S → U64} {rows : S → List Row}
  {wellFormed failed closed : S → Prop} {invalid : Error}

variable (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)

local notation "Bit" => bit readout.rootDispatch
local notation "Tables" => registryTables readout.rootDispatch
local notation "Component" => readout.component

/-- The component tracker touches producer marks and request bookkeeping.
The exact native table payload projection is preserved by these writes. -/
structure RegistryWrites : Prop where
  stamp : RuntimeComponent.StampFrame (Component).graph Tables
  retain : ∀ before probe after, (Component).requestView.retained before probe after → Tables after = Tables before
  release : ∀ before target after, (Component).requestView.released before target after → Tables after = Tables before
  takeActive : ∀ before, wellFormed before → (Component).native.take_active_component before ⦃ out =>
    Tables out.2 = Tables before ⦄
  takeWaiting : ∀ before, wellFormed before → (Component).native.take_waiting_component before ⦃ out =>
    Tables out.2 = Tables before ⦄
  clear : ∀ before, wellFormed before → (Component).native.clear_component_ticket before ⦃ after =>
    Tables after = Tables before ⦄
  schedule : ∀ before, wellFormed before → (Component).native.schedule_component_visit before ⦃ out =>
    Tables out.2 = Tables before ⦄

private theorem preserved {before after : S} (bits : Bit after = Bit before) (tables : Tables after = Tables before) :
    Prefix readout before after :=
  ⟨bits, fun id _ => congrArg (fun tables : List TableRead => tables[id.val]?) tables⟩

private theorem same (state : S) : Prefix readout state state := ⟨rfl, fun _ _ => rfl⟩

/-- One outcome invocation from the real component ticket, with all earlier
sealed inputs retained up to the release and through the tail after the call. -/
inductive Invoked (before after : S) : Prop where
  | retry {probing stamped released checked : S} {probe next : completion.ComponentProbe}
      {target : Usize} {result : core.result.Result Unit Error} :
      Prefix readout before released →
      completion.service_component (Component).graph probing probe = .ok (.Ok (.Retry target), stamped, next) →
      (Component).requestView.released stamped target released →
      service.checked released target result checked → Prefix readout checked after → Invoked before after
  | sealed {probing stamped released sealed : S} {probe next : completion.ComponentProbe}
      {target : Usize} {result : core.result.Result Unit Error} :
      Prefix readout before released →
      completion.service_component (Component).graph probing probe = .ok (.Ok (.Sealed target), stamped, next) →
      (Component).requestView.released stamped target released →
      service.closure.sealTable released target result sealed → Prefix readout sealed after → Invoked before after

private theorem Invoked.enter {before between after : S} (prior : Prefix readout before between)
    (call : Invoked readout between after) : Invoked readout before after := by
  cases call with
  | retry prepared visited released checked tail =>
    exact .retry (Prefix.trans readout prior prepared) visited released checked tail
  | sealed prepared visited released sealed tail =>
    exact .sealed (Prefix.trans readout prior prepared) visited released sealed tail

private theorem Invoked.finish {before between after : S} (call : Invoked readout before between)
    (later : Prefix readout between after) : Invoked readout before after := by
  cases call with
  | retry prepared visited released checked tail =>
    exact .retry prepared visited released checked (Prefix.trans readout tail later)
  | sealed prepared visited released sealed tail =>
    exact .sealed prepared visited released sealed (Prefix.trans readout tail later)

set_option maxHeartbeats 900000 in
/-- The extracted component ticket either preserves the complete prefix or
records its sole outcome callback at the state it actually receives. -/
theorem service_spec (bits : RuntimeComponentSealTrace.Physical readout) (tables : RegistryWrites readout)
    (before : S) (ready : wellFormed before) :
    completion.service_component_ticket (Component).graph readout.closing (Component).requests
      (Component).native (Component).conversion before invalid ⦃ out =>
        Prefix readout before out.2 ∨ Invoked readout before out.2 ⦄ := by
  let fields := fun state => (Bit state, Tables state)
  have frames : RuntimeComponentDispatch.ExactSplitFrames readout.component (Prefix readout) (Invoked readout) :=
    { Snapshot := (Usize → Bool) × List TableRead
      snapshot := fields
      stamp := fun before slot token => WP.spec_mono (WP.spec_and (bits.stamp before slot token)
        (tables.stamp before slot token)) (fun _ fieldsAt => Prod.ext fieldsAt.1 fieldsAt.2)
      stamped := fun _ _ _ fieldsAt => preserved readout (congrArg Prod.fst fieldsAt) (congrArg Prod.snd fieldsAt)
      retain := fun _ _ _ ran => preserved readout (bits.retain _ _ _ ran) (tables.retain _ _ _ ran)
      release := fun _ _ _ ran => preserved readout (bits.release _ _ _ ran) (tables.release _ _ _ ran)
      takeActive := fun before ready => WP.spec_mono (WP.spec_and (bits.takeActive before ready)
        (tables.takeActive before ready)) (fun _ fieldsAt => preserved readout fieldsAt.1 fieldsAt.2)
      takeWaiting := fun before ready => WP.spec_mono (WP.spec_and (bits.takeWaiting before ready)
        (tables.takeWaiting before ready)) (fun _ fieldsAt => preserved readout fieldsAt.1 fieldsAt.2)
      clear := fun before ready => WP.spec_mono (WP.spec_and (bits.clear before ready)
        (tables.clear before ready)) (fun _ fieldsAt => preserved readout fieldsAt.1 fieldsAt.2)
      schedule := fun before ready => WP.spec_mono (WP.spec_and (bits.schedule before ready)
        (tables.schedule before ready)) (fun _ fieldsAt => preserved readout fieldsAt.1 fieldsAt.2)
      retry := fun _ _ _ _ _ released _ after ran freed checked =>
        .retry (same readout released) ran freed checked (same readout after)
      sealComponent := fun _ _ _ _ _ released _ after ran freed sealed =>
        .sealed (same readout released) ran freed sealed (same readout after) }
  exact (Component).service_exact_split_frame_spec readout.handler.check
    (frame := Prefix readout) (callback := Invoked readout)
    (fun _ _ _ early late => Prefix.trans readout early late)
    (fun _ _ _ early late => Invoked.enter readout early late)
    (fun _ _ _ early late => Invoked.finish readout early late) frames before ready

/-- The actual callback that caused a watched table to become sealed. A retry
hands its checked call and local changing bit to the ordinary seal classifier. -/
inductive AtInput (watched : Usize) (before after : S) : Prop where
  | retry {probing stamped released checked : S} {probe next : completion.ComponentProbe}
      {target : Usize} {result : core.result.Result Unit Error} :
      Prefix readout before released →
      completion.service_component (Component).graph probing probe = .ok (.Ok (.Retry target), stamped, next) →
      (Component).requestView.released stamped target released → service.checked released target result checked →
      Bit released watched = false → Bit checked watched = true → Prefix readout checked after → AtInput watched before after
  | sealed {probing stamped released sealed : S} {probe next : completion.ComponentProbe}
      {result : core.result.Result Unit Error} :
      Prefix readout before released →
      completion.service_component (Component).graph probing probe = .ok (.Ok (.Sealed watched), stamped, next) →
      (Component).requestView.released stamped watched released → service.closure.sealTable released watched result sealed →
      NativeSealAt readout.rootDispatch released watched sealed → Prefix readout sealed after → AtInput watched before after

/-- Bind the changing bit to the exact released state of this ticket. -/
theorem of_native (bits : RuntimeComponentSealTrace.Physical readout) (tables : RegistryWrites readout)
    (closure : RuntimeSealTrace.ClosureWrites readout) (watched : Usize)
    {before after : S} {result : core.result.Result Unit Error} (ready : wellFormed before)
    (native : completion.service_component_ticket (Component).graph readout.closing (Component).requests
      (Component).native (Component).conversion before invalid = .ok (result, after))
    (opened : Bit before watched = false) (closedNow : Bit after watched = true) : AtInput readout watched before after := by
  have trace := service_spec readout bits tables before ready
  rw [native, WP.spec_ok] at trace
  rcases trace with unchanged | invocation
  · have impossible : true = false := closedNow.symm.trans ((congrFun unchanged.bits watched).trans opened)
    cases impossible
  cases invocation with
  | retry prepared visited freed checked tail =>
    exact .retry prepared visited freed checked ((congrFun prepared.bits watched).trans opened)
      ((congrFun tail.bits watched).symm.trans closedNow) tail
  | @sealed probing stamped released sealed probe next target result prepared visited freed sealedAt tail =>
    have exactBit := seal_bit_spec readout.rootDispatch closure.root released target watched
    rw [readout.closureSeal _ _ _ _ sealedAt, WP.spec_ok] at exactBit
    rcases exactBit with unchanged | ⟨rfl, exactSeal⟩
    · have openAt := (congrFun prepared.bits watched).trans opened
      have closedAt := (congrFun tail.bits watched).symm.trans closedNow
      have impossible : true = false := closedAt.symm.trans (unchanged.trans openAt)
      cases impossible
    · exact .sealed prepared visited freed sealedAt exactSeal tail

/-- A retry that seals uses the same retained inputs at its exact ordinary
check read, including any observer writes before that read. -/
theorem locate_retry (writes : RuntimeSealTrace.ClosureWrites readout)
    (tables : RuntimeSealPrefix.ObserverTables readout) (watched : Usize)
    {before released checked : S} {target : Usize} {result : core.result.Result Unit Error}
    (prepared : Prefix readout before released) (called : service.checked released target result checked)
    (openAt : Bit released watched = false) (closedAt : Bit checked watched = true) :
    target = watched ∧ ∃ site, RuntimeSealPrefix.LocatedSeal readout watched released result checked site ∧
      Prefix readout before (RuntimeSealPrefix.readState site) := by
  obtain ⟨atTarget, site, located⟩ := RuntimeSealPrefix.first_seal readout writes tables watched called openAt closedAt
  exact ⟨atTarget, site, located, Prefix.trans readout prepared (located.prefix readout)⟩

end RwLogVerified.RuntimeComponentPrefix
