import RwLogVerified.RuntimeGrowth
import RwLogVerified.ReferenceSpace
import RwLogVerified.ReferenceScratch

/-! Storage of the running evaluator, counted in live vector entries.
This includes the protected phase's solver and reifier, and excludes the
read-only checked input, native allocator slack and caller-owned results. -/
namespace RwLogVerified.Live

open Aeneas Aeneas.Std Result rwlog_certificate rwlog_driver Component
open DirectReference (resident scratch resident_step scratch_step)
open SourceCertificate (RawProgram RawExpr returnedBind)
open Closure (nodes capacity limit)

def entries (s : State) : Nat :=
  s.tables.store.bits.val.length + (gateOf s).published.val.length +
    resident (gateOf s).reference + scratch (gateOf s).reference

private theorem initial {s : State} {input : machine.Input} {admitted : gate.AdmittedSource}
    (created : machine.Reference.new input = .ok admitted.protected.reference)
    (started : start ⟨admitted⟩ = .ok (.Component s)) :
    resident (gateOf s).reference = nodes input + 1 ∧ scratch (gateOf s).reference = 0 ∧
      inputOf s = input := by
  obtain ⟨selected, ran, _⟩ := dispatch ⟨admitted⟩
  simp only [start, runtime.Runtime.start, ran, bind_ok] at started
  cases selected with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at started
    obtain ⟨_, _, same⟩ := returnedBind started
    cases Result.ok_injective same
  | true =>
    simp only [ite_true] at started
    obtain ⟨tables, _, same⟩ := returnedBind started
    cases Result.ok_injective same
    have fresh := DirectReference.new_spec input
    rw [created, WP.spec_ok] at fresh
    obtain ⟨src, terms, guards, rows, cache, frames, products, values, _, phase⟩ := fresh
    simp [resident, scratch, gateOf, inputOf, nodes, phase, terms, guards, rows, cache,
      frames, products, values, src]

/-- Every prefix of the extracted public driver, including prefixes before
a completed sweep. The three growing parts of the protected path are row
handles, persistent reference vectors and active phase scratch storage. -/
theorem finite_space {Reader : Type} {view : source.NameBytes Reader} {reader : Reader}
    {raw : RawProgram} {query : RawExpr} {input : machine.Input} {claims : gate.SourceClaims}
    {admitted : gate.AdmittedSource} {sorts : SortTransfer.NumericDeclarations}
    {ctx : Factor.Context} {s : State} {d : Driver} {used : Nat}
    (bytesAt : SourceCertificate.NameBytesAt view reader)
    (checked : gate.Query.checked_source view reader raw query input claims =
      .ok (some (admitted.protected, sorts)))
    (started : start ⟨admitted⟩ = .ok (.Component s))
    (init : Component.Started ctx raw query (Gate.inputTape input claims) s)
    (run : Run (.Component s) used d) :
    ∃ t, d = .Component t ∧ used ≤ limit input ∧
      entries t ≤ nodes input + 1 + capacity input + 8 * used := by
  obtain ⟨_, _, created, _⟩ := Gate.start_source bytesAt checked
  obtain ⟨base, empty, same⟩ := initial created started
  obtain ⟨t, rfl, ran⟩ := run.component
  obtain ⟨paid, table, _⟩ := init.resources ran
  rw [same] at paid table
  have handles := ran.row_bound
  rw [init.checked.empty, List.length_nil] at handles
  have heap := ran.budget.growth (measure := resident) (cost := 4) resident_step
  have temporary := ran.budget.growth (measure := scratch) (cost := 3) scratch_step
  refine ⟨t, rfl, paid, ?_⟩
  unfold entries
  omega

end RwLogVerified.Live
