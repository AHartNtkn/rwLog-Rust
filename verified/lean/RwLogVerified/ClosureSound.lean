import RwLogVerified.ClosureModel

/-! Each successful finite-table rule derives a pair of the original program. -/
namespace RwLogVerified.Closure

open Aeneas Aeneas.Std RwLog rwlog_certificate
open SourceCertificate (RawExpr RawProgram ExprAt sourceRel)
open DirectReference (sourceProgram source_call_body)
open Factor (Ground Context InputAt)
open SourceIndex.GroundAt (functional)

theorem fires_sound {ctx : Context} {raw : RawProgram} {query : RawExpr}
    {tape : source.SourceTape} {input : machine.Input} {f : Facts}
    {i : Usize} {e : RawExpr} {x y m : Usize} {recd : RelationalSource.Record}
    (valid : InputAt ctx raw query tape input) (sound : Sound ctx raw tape f)
    (typed : ExprAt tape i e) (read : recordAt input i = some recd)
    (good : admissible input recd) (hit : fires f recd x y m) :
    ∃ l r, Ground ctx x l ∧ Ground ctx y r ∧ (l,r) ∈ (sourceProgram raw).pairs (sourceRel e) := by
  unfold recordAt at read
  rw [valid.typed.instructions] at read
  cases typed with
  | zero inst =>
    simp [inst, RelationalSource.encode] at read
    subst recd
    simp [fires] at hit
  | @span _ span a b guards inst matched =>
    simp [inst, RelationalSource.encode] at read
    subst recd
    obtain ⟨rfl, rfl⟩ : x = a ∧ y = b := by simpa [fires] using hit
    obtain ⟨noGuards, left, right⟩ := good rfl
    obtain ⟨l, gl⟩ := (SourceIndex.ground_iff valid.layout ctx.spell _).mp left
    obtain ⟨r, gr⟩ := (SourceIndex.ground_iff valid.layout ctx.spell _).mp right
    refine ⟨l, r, gl, gr, fun _ => l, ?_, ?_, ?_⟩
    · rw [valid.same] at gl
      exact (GroundCertificate.ground_pattern valid.typed.spells matched.lhs gl _).symm
    · rw [valid.same] at gr
      exact (GroundCertificate.ground_pattern valid.typed.spells matched.rhs gr _).symm
    · have len := matched.window.2.2
      rw [noGuards, Nat.sub_self] at len
      simp [SourceCertificate.sourceSpan, List.length_eq_zero_iff.mp len.symm]
  | or inst _ _ left right =>
    simp [inst, RelationalSource.encode] at read
    subst recd
    simp [fires] at hit
    rcases hit with first | second
    · obtain ⟨l, r, gl, gr, member⟩ := sound left first
      exact ⟨l, r, gl, gr, .inl member⟩
    · obtain ⟨l, r, gl, gr, member⟩ := sound right second
      exact ⟨l, r, gl, gr, .inr member⟩
  | and inst _ _ left right =>
    simp [inst, RelationalSource.encode] at read
    subst recd
    simp [fires] at hit
    obtain ⟨l, r, gl, gr, first⟩ := sound left hit.1
    obtain ⟨l', r', gl', gr', second⟩ := sound right hit.2
    obtain rfl := functional gl gl'
    obtain rfl := functional gr gr'
    exact ⟨l, r, gl, gr, first, second⟩
  | seq inst _ _ left right =>
    simp [inst, RelationalSource.encode] at read
    subst recd
    simp [fires] at hit
    obtain ⟨l, mid, gl, gm, first⟩ := sound left hit.1
    obtain ⟨mid', r, gm', gr, second⟩ := sound right hit.2
    obtain rfl := functional gm gm'
    exact ⟨l, r, gl, gr, mid, first, second⟩
  | conv inst _ child =>
    simp [inst, RelationalSource.encode] at read
    subst recd
    simp [fires] at hit
    obtain ⟨r, l, gr, gl, member⟩ := sound child hit
    exact ⟨l, r, gl, gr, member⟩
  | @call _ _ _ spelling inst named spelled =>
    obtain ⟨entry, body, selected, bodyAt, definition⟩ :=
      source_call_body valid.accepted (.call inst named spelled) inst
    simp [inst, RelationalSource.encode, valid.bodies, selected] at read
    subst recd
    simp [fires] at hit
    have call : (sourceProgram raw).pairs (.call spelling) = (sourceProgram raw).pairs (sourceRel body) := by
      rw [← definition]
      exact ProgramOf.meaningAt_eq _ _ _
    rw [sourceRel, call]
    exact sound bodyAt hit

end RwLogVerified.Closure
