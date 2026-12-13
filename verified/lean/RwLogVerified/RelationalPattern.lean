import RwLogVerified.RelationalSource
import RwLogVerified.GroundCertificate

/-! Finite factor admission uses the checked guard automaton and the same
source position that provided the planner's term roots. -/

namespace RwLogVerified.RelationalPattern

open Aeneas Aeneas.Std Result RwLog rwlog_certificate rwlog_relational
open RelationalSource (scope admittedReader patternReader)
open SourceCertificate (ExprAt RawExpr returnedBind sourceRel)
open StorageRead (read_vec)

private theorem record_span {source : gate.AdmittedSource} {position a b first last : Usize}
    (record : admittedReader.record source position =
      .ok (some (1#u8, a, b, first, last))) :
    (scope source).input.instructions.val[position.val]? =
      some (.Span a b ⟨first, last⟩) := by
  change source.protected.plan_record position = _ at record
  rw [RelationalSource.plan_record_exact] at record
  change source.protected.reference.input.instructions.val[position.val]? = _
  cases found : source.protected.reference.input.instructions.val[position.val]? with
  | none => simp [found] at record
  | some instruction =>
    cases instruction <;> simp [found, RelationalSource.encode] at record
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := record
      rfl

private theorem seed_terms {source : gate.AdmittedSource} {position a b first last x y : Usize}
    (record : admittedReader.record source position =
      .ok (some (1#u8, a, b, first, last)))
    (checked : ground.seed (scope source) position = .ok (.Pair x y)) : x = a ∧ y = b := by
  simp only [ground.seed, read_vec, record_span record, bind_ok] at checked
  obtain ⟨verdict, _, verdictAt⟩ := returnedBind checked
  cases verdict with
  | none => cases Result.ok_injective verdictAt
  | some answer =>
    cases answer with
    | false => cases Result.ok_injective verdictAt
    | true =>
      simp only [ite_true] at verdictAt
      cases lhs : (scope source).input.term_ground.val[a.val]? with
      | none => simp [lhs] at verdictAt
      | some l =>
        cases rhs : (scope source).input.term_ground.val[b.val]? with
        | none => simp [lhs, rhs] at verdictAt
        | some r => cases l <;> cases r <;> simp_all

/-- A supported pattern either feeds the very tuple denoted by the
source, or leaves the factor unchanged and denotes the empty set. -/
theorem include_exact {source : gate.AdmittedSource} {tape : rwlog_certificate.source.SourceTape}
    {spell : Nat → Sym} {key : Nat → GTerm} {S : Sorts}
    (known : GroundCertificate.ScopeAt tape (scope source) spell key S)
    {position a b first last : Usize} {expr : RawExpr}
    (typed : ExprAt tape position expr)
    (record : admittedReader.record source position = .ok (some (1#u8, a, b, first, last)))
    {terms : alloc.vec.Vec Usize} (columns : terms.val = [a, b])
    {before after : demand.Input}
    (accepted : before.include patternReader source (.Pattern position terms first last) =
      .ok (true, after)) (rho : Name → PRel) :
    (before = after ∧ denoteAt S.interp rho (sourceRel expr) = ∅) ∨
    (before.feed terms.deref = .ok after ∧ ∃ x y, terms.val = [x, y] ∧
      denoteAt S.interp rho (sourceRel expr) = {(key x.val, key y.val)}) := by
  simp only [demand.Input.include, patternReader] at accepted
  obtain ⟨decision, decided, accepted⟩ := returnedBind accepted
  obtain ⟨seed, checked, decided⟩ := returnedBind decided
  cases seed with
  | Unsupported =>
    cases Result.ok_injective decided
    cases Result.ok_injective accepted
  | Empty =>
    cases Result.ok_injective decided
    cases Result.ok_injective accepted
    exact .inl ⟨rfl, GroundCertificate.empty_meaning known typed checked rho⟩
  | Pair x y =>
    cases Result.ok_injective decided
    obtain ⟨rfl,rfl⟩ := seed_terms record checked
    obtain ⟨result, fed, equal⟩ := returnedBind accepted
    cases Result.ok_injective equal
    exact .inr ⟨fed, x, y, columns, GroundCertificate.pair_meaning known typed checked rho⟩

end RwLogVerified.RelationalPattern
