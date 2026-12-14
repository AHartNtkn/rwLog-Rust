import RwLogVerified.DirectReference.PublicContract

/-! Two finite recursive queries for which the pinned evaluator has no final
round. The second keeps emitting the same ground pair at every positive depth. -/
namespace RwLogVerified.RecursiveExample

open Aeneas Aeneas.Std RwLog RwLog.Optimized
open SourceCertificate (RawExpr RawProgram sourceRel)
open DirectReference (sourceProgram)
open EpochNormalize (normalize_products roundFinal_iff)

def query : RawExpr := .Call "p"

def unseeded : RawProgram :=
  ⟨alloc.vec.Vec.from [("p", .Call "q"), ("q", query)] (by scalar_tac), alloc.vec.Vec.new _⟩

def seed : RawExpr := .Span ⟨.Sym "a", .Sym "b", alloc.vec.Vec.new _⟩

def seeded : RawProgram :=
  ⟨alloc.vec.Vec.from [("p", .Or seed query)] (by scalar_tac), alloc.vec.Vec.new _⟩

private theorem no_final_round {P : Program} {q : Rel}
    (recursive : ∀ k, ∃ n, [.call n] ∈ EpochNormalize.normalize P k false q) :
    ¬ Epoch1.Reference.Terminates (Epoch1.ofProgram P) (Epoch1.ofRel q) := by
  intro halts
  obtain ⟨k, done⟩ := EpochTrace.terminates_iff_finalRound.mp
    ((EpochTrace.terminates_iff_reference P q).mp halts)
  obtain ⟨n, live⟩ := recursive k
  rw [normalize_products] at live
  have impossible := (roundFinal_iff.mp done) _ live
  cases impossible

theorem unseeded_diverges :
    ¬ Epoch1.Reference.Terminates (Epoch1.ofProgram (sourceProgram unseeded))
      (Epoch1.ofRel (sourceRel query)) := by
  let P := sourceProgram unseeded
  have p : P.body "p" = .call "q" := by rfl
  have q : P.body "q" = .call "p" := by rfl
  apply no_final_round
  intro k
  suffices (∃ n, [.call n] ∈ EpochNormalize.normalize P k false (.call "p")) ∧
      (∃ n, [.call n] ∈ EpochNormalize.normalize P k false (.call "q")) from this.1
  induction k with
  | zero => simp [EpochNormalize.normalize]
  | succ k ih =>
    constructor
    · rw [EpochNormalize.normalize, p]
      exact ih.2
    · rw [EpochNormalize.normalize, q]
      exact ih.1

theorem seeded_round (k : Nat) :
    EpochNormalize.normalize (sourceProgram seeded) k false (sourceRel query) =
      List.replicate k [sourceRel seed] ++ [[.call "p"]] := by
  let P := sourceProgram seeded
  have p : P.body "p" = .or (sourceRel seed) (.call "p") := by rfl
  change EpochNormalize.normalize P k false (.call "p") = _
  induction k with
  | zero => rw [EpochNormalize.normalize]; rfl
  | succ k ih =>
    rw [EpochNormalize.normalize, p, EpochNormalize.normalize, ih, List.replicate_succ]
    have fixed : EpochNormalize.normalize P k false (sourceRel seed) = [[sourceRel seed]] := by
      simp [seed, sourceRel, EpochNormalize.normalize]
    rw [fixed]
    rfl

theorem seeded_diverges :
    ¬ Epoch1.Reference.Terminates (Epoch1.ofProgram (sourceProgram seeded))
      (Epoch1.ofRel (sourceRel query)) := by
  apply no_final_round
  intro k
  exact ⟨"p", by simp [seeded_round]⟩

theorem unseeded_exact :
    (sourceProgram unseeded).pairs (sourceRel query) = ∅ := by
  let P := sourceProgram unseeded
  have pre : P.stepAt P.sorts.interp (fun _ => ∅) ≤ fun _ => ∅ := by
    intro n
    change denoteAt _ (fun _ => ∅) (P.body n) ⊆ ∅
    by_cases p : n = "p"
    · subst n
      exact Set.Subset.rfl
    by_cases q : n = "q"
    · subst n
      exact Set.Subset.rfl
    have missing : P.body n = .zero := by
      simp [P, sourceProgram, unseeded, ProgramOf.body, List.lookup,
        show (n == "p") = false by simp [p], show (n == "q") = false by simp [q]]
    rw [missing]
    exact Set.Subset.rfl
  exact Set.eq_empty_of_subset_empty (OrderHom.lfp_le _ pre "p")

private theorem seed_exact (M : Interp) (ρ : Name → PRel) :
    denoteAt M ρ (sourceRel seed) = {(.sym "a", .sym "b")} := by
  ext ⟨x,y⟩
  simp [seed, sourceRel, SourceCertificate.sourceSpan, SourceCertificate.rawPattern, denoteAt,
    Span.denAt, Term.bind, alloc.vec.Vec.new]
  exact fun _ _ => ⟨x⟩

theorem seeded_exact :
    (sourceProgram seeded).pairs (sourceRel query) = {(.sym "a", .sym "b")} := by
  let P := sourceProgram seeded
  let R : PRel := {(.sym "a", .sym "b")}
  have p : P.body "p" = .or (sourceRel seed) (.call "p") := by rfl
  change P.meaningAt P.sorts.interp "p" = R
  apply Set.Subset.antisymm
  · have pre : P.stepAt P.sorts.interp (fun _ => R) ≤ fun _ => R := by
      intro n
      change denoteAt _ (fun _ => R) (P.body n) ⊆ R
      by_cases same : n = "p"
      · subst n
        rw [p, denoteAt, seed_exact, denoteAt]
        exact Set.union_subset Set.Subset.rfl Set.Subset.rfl
      have missing : P.body n = .zero := by
        simp [P, sourceProgram, seeded, ProgramOf.body, List.lookup,
          show (n == "p") = false by simp [same]]
      rw [missing]
      exact Set.empty_subset _
    exact OrderHom.lfp_le _ pre "p"
  · rw [ProgramOf.meaningAt_eq, p, denoteAt, seed_exact]
    exact Set.subset_union_left

end RwLogVerified.RecursiveExample
