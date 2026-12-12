import RwLogVerified.RuntimeSealedBuffers

/-! Transport already-closed input reads through the physical prefix
of an ordinary check. -/

namespace RwLogVerified.RuntimeSealPrefix

open Aeneas Aeneas.Std Result rwlog_agenda
open RuntimeAdvance (PumpReadout)
open RuntimeProducer (ServiceView)
open RuntimeSealReadout (bit DrainAt observer_bit)
open RuntimeSealedBuffers (registered_of_sealed LeafWrites)
open RuntimeSnapshot (PublicationWrites RetainedTables registryTables)

variable {S Job Row Reduce Key Effect Error : Type}
variable {service : ServiceView S (RuntimeConsume.Work Job Row Reduce Key) Effect Error}
  {pending : S → List (queue.Ticketed (RuntimeConsume.Work Job Row Reduce Key))}
  {first allocated : S → U64} {rows : S → List Row}
  {storage : RuntimeConsume.StorageAt service pending}

private theorem exact_call {A : Type} {call : Result A} {expected : A} (known : call ⦃ out => out = expected ⦄) :
    call = .ok expected := by
  cases ran : call using Result.cases with
  | ret out =>
    rw [ran, WP.spec_ok] at known
    cases known
    rfl
  | vis event next => exact ((WP.spec_vis _ _).mp (ran ▸ known)).elim
  | div => exact (WP.spec_div.mp (ran ▸ known)).elim

private theorem DrainAt.cannot_report_false
    {root : RuntimeRootDispatch.Readout storage first allocated rows}
    {before after : S} {target : Usize} (drain : DrainAt root before target (.Ok false) after) : False := by
  obtain ⟨output, sealed, _⟩ := drain.sealed
  have count := (exact_call (root.laws.rows before target)).trans (congrArg Result.ok drain.idle)
  have drained : completion.observe_root root.host before target .Drain = .ok (.Ok .Drain, output) := by
    unfold completion.observe_root
    rw [count, Std.bind_ok]
    change (if 0#usize = 0#usize then _ else _) = _
    rw [ite_eq_left rfl, sealed.call, Std.bind_ok]
    simp [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
  have actual := root.observe _ _ _ _ drain.observed
  rw [ite_eq_left drain.rootRead, drain.phase] at actual
  obtain ⟨returned, stepped, called, placed⟩ := actual
  have same := Result.ok_injective (called.symm.trans drained)
  obtain ⟨resultAt, stepAt⟩ := Prod.mk.inj same
  rw [resultAt, stepAt] at placed
  cases phase : root.phase output with
  | none =>
    rw [phase] at placed
    obtain ⟨bad, _⟩ := placed
    cases bad
  | some old =>
    rw [phase] at placed
    obtain ⟨reported, kind, same, _, _⟩ := placed
    change Result.ok true = Result.ok reported at kind
    obtain rfl := Result.ok_injective kind
    cases same

/-- The wrapper's false return rules out the native Drain branch that
can seal a producer. Other observer branches only change its controller. -/
theorem false_observer_bits
    {root : RuntimeRootDispatch.Readout storage first allocated rows}
    (physical : RuntimeSealReadout.Physical root)
    {before after : S} {target : Usize} (observed : service.closure.observeRoot before target (.Ok false) after) :
    bit root after = bit root before := by
  funext slot
  rcases observer_bit root physical observed slot with unchanged | ⟨_, drained⟩
  · exact unchanged
  · exact (DrainAt.cannot_report_false drained).elim

section Scoped

variable {ReductionState : Type}
local notation "Answer" => rwlog_answers.Answer
variable {pump : queue.Pump S (RuntimeConsume.Work Job Answer (reduction.ReductionJob ReductionState) Key) Effect Error}
  {physical : ServiceView S (RuntimeConsume.Work Job Answer (reduction.ReductionJob ReductionState) Key) Effect Error}
  {waiting : S → List (queue.Ticketed (RuntimeConsume.Work Job Answer (reduction.ReductionJob ReductionState) Key))}
  {head tail : S → U64} {emitted : S → List Answer}
  {wellFormed failed closed : S → Prop} {invalid : Error}

variable (readout : PumpReadout pump physical waiting head tail emitted wellFormed failed closed invalid)
local notation "Bit" => bit readout.rootDispatch
local notation "Tables" => registryTables readout.rootDispatch

/-- Before the actual seal, the prior sealed inputs read through the
same registry slots. Neither side gains a newly closed producer. -/
structure Prefix (before after : S) : Prop where
  bits : Bit after = Bit before
  buffers : ∀ slot, Bit after slot = true → (Tables after)[slot.val]? = (Tables before)[slot.val]?

theorem Prefix.trans {a b c : S} (early : Prefix readout a b) (late : Prefix readout b c) :
    Prefix readout a c :=
  ⟨late.bits.trans early.bits, fun slot sealed =>
    (late.buffers slot sealed).trans (early.buffers slot ((congrFun late.bits slot).symm.trans sealed))⟩

theorem Prefix.of_retained {before after : S} (bits : Bit after = Bit before)
    (tables : RetainedTables (Tables before) (Tables after)) : Prefix readout before after := by
  refine ⟨bits, ?_⟩
  intro slot sealed
  obtain ⟨entry, prior⟩ := registered_of_sealed readout ((congrFun bits slot).symm.trans sealed)
  exact (tables.retains _ _ prior).trans prior.symm

theorem offer_prefix (publication : PublicationWrites readout) (checkWrites : RuntimeSealTrace.PumpWrites readout)
    {before running : S} {work : RuntimeConsume.Work Job Answer (reduction.ReductionJob ReductionState) Key}
    (offered : pump.offer before = .ok (.Ready work, running)) :
    Prefix readout before running := by
  obtain ⟨updated, next, installed⟩ := readout.offer.installs offered
  rw [installed]
  exact ⟨checkWrites.offer before updated next, fun slot _ =>
    congrArg (fun tables : List RuntimeSnapshot.TableRead => tables[slot.val]?) (publication.offer before updated next)⟩

/-- An owned dispatch cannot invoke a nested closure check. Its actual
retirement reaches the next check with all earlier sealed inputs intact. -/
theorem owned_before_check (publication : PublicationWrites readout)
    (checkWrites : RuntimeSealTrace.PumpWrites readout) (leaf : LeafWrites readout)
    {before running sent input : S} {work : RuntimeConsume.Work Job Answer (reduction.ReductionJob ReductionState) Key}
    {owner remaining : Usize} {effect : Effect}
    (offered : pump.offer before = .ok (.Ready work, running))
    (owned : physical.owner work = some owner)
    (dispatched : physical.dispatched running work (.Ok effect) sent)
    (retired : physical.installed sent owner remaining input) :
    Prefix readout before input := by
  have noCheck : ¬ RuntimeSealTrace.uses_closure work := by
    rw [readout.owns] at owned
    cases work <;> simp_all [RuntimeSealTrace.uses_closure, RuntimeProducer.workOwner]
  have sameBits := checkWrites.dispatch _ _ _ _ noCheck dispatched
  have dispatchPrefix : Prefix readout running sent := by
    refine ⟨sameBits, ?_⟩
    intro slot sealed
    have beforeSeal := (congrFun sameBits slot).symm.trans sealed
    obtain ⟨entry, stored⟩ := registered_of_sealed readout beforeSeal
    exact (RuntimeSealedBuffers.dispatch_rows_keeps readout publication leaf beforeSeal stored dispatched).trans stored.symm
  exact ((offer_prefix readout publication checkWrites offered).trans readout dispatchPrefix).trans readout
    (.of_retained readout (checkWrites.retire _ _ _ _ retired) (publication.retire _ _ _ _ retired))

/-- The indexed pre-seal input read can be used at the earlier snapshot. -/
theorem Prefix.reads {before reader : S} (frame : Prefix readout before reader)
    (slot : Usize) {entry : RuntimeSnapshot.TableRead}
    (stored : (Tables reader)[slot.val]? = some entry) (sealed : Bit reader slot = true) :
    (Tables before)[slot.val]? = some entry ∧ Bit before slot = true :=
  ⟨(frame.buffers slot sealed).symm.trans stored, (congrFun frame.bits slot).symm.trans sealed⟩

/-- The state read by the sealing operator. The Drain controller reads
its own outstanding work at the input of the check. -/
def readState : RuntimeSealTrace.CheckSite S → S
  | .drain before _ => before
  | .ordinary _ opened _ => opened

/-- A checked seal belongs to this exact closure call. The ordinary
branch also retains the closed input slots read after its observer. -/
inductive LocatedSeal (watched : Usize) (before : S) :
    core.result.Result Unit Error → S → RuntimeSealTrace.CheckSite S → Prop where
  | drain {result reply after} :
      physical.checked before watched result after →
      DrainAt readout.rootDispatch before watched reply after →
      LocatedSeal watched before result after (.drain before after)
  | ordinary {opened after} :
      RuntimeSealTrace.OrdinaryAt readout before opened after watched →
      Prefix readout before opened →
      LocatedSeal watched before (.Ok ()) after (.ordinary before opened after)

theorem LocatedSeal.prefix {watched : Usize} {before after : S} {result : core.result.Result Unit Error}
    {site : RuntimeSealTrace.CheckSite S} (located : LocatedSeal readout watched before result after site) :
    Prefix readout before (readState site) := by
  cases located with
  | drain _ _ => exact ⟨rfl, fun _ _ => rfl⟩
  | ordinary _ frame => exact frame

/-- The observer can register a fresh producer but leaves prior table
observations intact when it returns control to the ordinary check. -/
def ObserverTables : Prop :=
  ∀ before target opened, physical.closure.observeRoot before target (.Ok false) opened →
    RetainedTables (Tables before) (Tables opened)

/-- When the watched bit changes during the exact closure check, the
selected table was the watched table. In the ordinary case the check's
actual local probe and readiness gate precede its actual seal call. -/
theorem checked_with_prefix (writes : RuntimeSealTrace.ClosureWrites readout)
    (tables : ObserverTables readout) (watched : Usize)
    {before after : S} {target : Usize} {result : core.result.Result Unit Error}
    (tested : physical.checked before target result after) :
    Bit after watched = Bit before watched ∨
      target = watched ∧ ∃ site, LocatedSeal readout watched before result after site := by
  cases tested with
  | sealedFailed _ | alreadySealed _ => exact .inl rfl
  | rootFailed old observed =>
    rcases observer_bit readout.rootDispatch writes.root observed watched with unchanged | ⟨rfl, drained⟩
    · exact .inl unchanged
    · exact .inr ⟨rfl, _, .drain (.rootFailed old observed) drained⟩
  | rootOwns old observed =>
    rcases observer_bit readout.rootDispatch writes.root observed watched with unchanged | ⟨rfl, drained⟩
    · exact .inl unchanged
    · exact .inr ⟨rfl, _, .drain (.rootOwns old observed) drained⟩
  | @localCheck opened reply final old observed localStep =>
    have beforeLocal := false_observer_bits writes.root observed
    have same := congrFun beforeLocal watched
    cases localStep with
    | pending _ | probeFailed _ _ | probeWait _ _ _ | inputsFailed _ _ _ => exact .inl same
    | resume _ _ _ resumed => exact .inl ((congrFun (writes.resume _ _ _ _ _ resumed) watched).trans same)
    | component _ _ _ _ requested => exact .inl ((congrFun (writes.component _ _ _ _ requested) watched).trans same)
    | sealedReady noProbe inputs ready sealed =>
      have native := RuntimeSealReadout.seal_bit_spec readout.rootDispatch writes.root opened target watched
      have called := readout.closureSeal _ _ _ _ sealed
      rw [called, WP.spec_ok] at native
      rcases native with unchanged | ⟨rfl, exactSeal⟩
      · exact .inl (unchanged.trans same)
      · have replied := Prod.mk.inj (Result.ok_injective (called.symm.trans exactSeal.call))
        cases replied.1
        exact .inr ⟨rfl, _, .ordinary
          ⟨old, observed, noProbe, ⟨_, _, _, inputs, ready⟩, sealed, exactSeal⟩
          (.of_retained readout beforeLocal (tables _ _ _ observed))⟩

/-- A false-to-true bit transition in this check supplies the located
native seal, with its exact occupied inputs read before that seal. -/
theorem first_seal (writes : RuntimeSealTrace.ClosureWrites readout)
    (tables : ObserverTables readout) (watched : Usize)
    {before after : S} {target : Usize} {result : core.result.Result Unit Error}
    (tested : physical.checked before target result after)
    (wasOpen : Bit before watched = false) (nowClosed : Bit after watched = true) :
    target = watched ∧ ∃ site, LocatedSeal readout watched before result after site :=
  (checked_with_prefix readout writes tables watched tested).resolve_left (by simp [wasOpen, nowClosed])

end Scoped

end RwLogVerified.RuntimeSealPrefix
