import RwLogVerified.Component
import RwLogVerified.ComponentDispatch

/-! Startup of the combined runtime on the admitted source. -/
namespace RwLogVerified.Live

open Aeneas Aeneas.Std Result rwlog_certificate rwlog_driver
open SourceCertificate (RawProgram RawExpr returnedBind)
open Component
open Closure (Selected)

private theorem root_at (a : gate.AdmittedSource) :
    CombinedService.protectedPort.root ⟨a⟩ = .ok a.protected.reference.input.root := rfl

def Started (ctx : Factor.Context) (raw : RawProgram) (query : RawExpr)
    (tape : source.SourceTape) (d : Driver) : Prop :=
  match d with
  | .General s => Factor.Started ctx raw query tape s
  | .Component s => Component.Started ctx raw query tape s

def selectedDriver : Driver → Prop
  | .Component _ => True
  | .General _ => False

theorem start_total (a : gate.AdmittedSource) : ∃ d, start ⟨a⟩ = .ok d := by
  obtain ⟨flag, chosen, _⟩ := dispatch ⟨a⟩
  simp only [start, runtime.Runtime.start, root_at, chosen, bind_ok]
  cases flag with
  | true =>
    obtain ⟨_, empty, _⟩ := Closure.new_exact
    simp [empty]
  | false =>
    obtain ⟨s, general⟩ := Factor.start_total a
    simp [Factor.start] at general
    simp [general]

/-- Admission gives a checked initial state for the actual driver variant.
The dispatch criterion refers to the original input supplied at startup. -/
theorem checked_start {Reader : Type} {view : source.NameBytes Reader} {reader' : Reader}
    {Names : Type} {index : rwlog_graph.source_structure.DefinitionNames Names} {before after : Names}
    {raw : RawProgram} {query : RawExpr} {input : machine.Input} {claims : gate.SourceClaims}
    {admitted : gate.AdmittedSource} {structureAt : gate.CheckedStructure} {d : Driver}
    {pending : gate.PendingStartup} {work left : Usize}
    {witness : Option (rwlog_certificate.rwlog_sorts.sort_wellformed.OwnedCertificate ×
      rwlog_certificate.rwlog_sorts.sort_wellformed.Limits)}
    (bytesAt : SourceCertificate.NameBytesAt view reader')
    (structureRun : gate.check_structure index raw query before = .ok (.Ok structureAt, after))
    (pendingRun : gate.Query.start_with_names view reader' structureAt input claims work =
      .ok (.Ok (some pending), left))
    (finished : pending.finish witness = .ok (.Ok admitted))
    (initialized : start ⟨admitted⟩ = .ok d) :
    ∃ ctx, Started ctx raw query (Gate.inputTape input claims) d ∧
      (selectedDriver d ↔ Selected input) := by
  obtain ⟨formed, sourceRun⟩ := Gate.startup_checked_well_formed bytesAt structureRun pendingRun finished
  obtain ⟨_, _, _, same, _⟩ := Gate.start_source bytesAt sourceRun
  obtain ⟨flag, chosen, criterion⟩ := dispatch ⟨admitted⟩
  have selection : flag = true ↔ Selected input := by
    rw [← same]
    exact criterion
  simp only [start, runtime.Runtime.start, root_at, chosen, bind_ok] at initialized
  cases flag with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at initialized
    obtain ⟨s, general, result⟩ := returnedBind initialized
    cases Result.ok_injective result
    obtain ⟨ctx, valid⟩ := Factor.checked_start bytesAt structureRun pendingRun finished general
    exact ⟨ctx, valid, by simpa only [selectedDriver, Bool.false_eq_true] using selection⟩
  | true =>
    simp only [ite_true] at initialized
    obtain ⟨tables, empty, result⟩ := returnedBind initialized
    cases Result.ok_injective result
    obtain ⟨spell, checked⟩ := DirectReference.checked_gate_start bytesAt sourceRun
    obtain ⟨ctx, rfl, valid⟩ := Factor.start_input bytesAt structureRun pendingRun finished checked
    exact ⟨ctx, Component.Started.mk valid checked (criterion.mp rfl) empty formed,
      ⟨fun _ => selection.mp rfl, fun _ => trivial⟩⟩

end RwLogVerified.Live
