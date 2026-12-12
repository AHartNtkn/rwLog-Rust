import RwLogVerified.RuntimeKeyRestriction

/-! Exact draft denotations for kernels started from captured rows. -/

open Aeneas Aeneas.Std Result RwLog RwLogAnswers rwlog_answers

namespace RwLogVerified.RuntimeDerivedDraft

open RwLogAnswers.JoinAssembly (NativeDraft NativeAnswer Reserves decodedDraft)
open RwLogAnswers.ScopeAssembly (inputRow)
open RuntimeRowArena (Captured decode meaning)
open Runtime.Term (Node TermAt)
open RuntimeDemand (cells decodeBindings)
open RwLog.Runtime.DemandSemantics (Holds)

/-- The solver reads the raw draft in its recorded scope. -/
noncomputable def decoded (nodes : Slice Node) (names : Nat → Sym) (draft : NativeDraft) : RwLogAnswers.Draft :=
  decodedDraft (decode nodes names draft.width.val) draft

/-- Relate source assignments to the exact solver index. -/
def Denotes (M : Interp) (nodes : Slice Node) (names : Nat → Sym) (draft : NativeDraft)
    (relation : Assignment → Prop) : Prop :=
  ∀ external, (decoded nodes names draft).ValidInterp M external ↔ relation external

/-- Fresh selection starts with the retained row's width and empty buffers. -/
def Seeded (row : NativeAnswer) (draft : NativeDraft) : Prop :=
  draft.width = row.width ∧ draft.terms.columns.val = [] ∧ draft.equations.val = [] ∧ draft.terms.constraints.val = []

/-- From fresh native join selection to the completed draft. -/
def JoinReceipt {Space : Type} (storage : assemble.Reserve Space) (left right : NativeAnswer)
    (draft : NativeDraft) : Prop :=
  ∃ first, Seeded left first ∧ JoinAssembly.Compiled storage left right JoinAssembly.firstPosition first draft

/-- Restriction builds the right operand from the key and takes the same join
path as an ordinary pair. -/
def RestrictionReceipt {Space : Type} (storage : assemble.Reserve Space) (row : NativeAnswer)
    (key : RuntimeDemand.Key) (draft : NativeDraft) : Prop :=
  ∃ right, assemble.restriction storage key.first key.second = .ok (.Ok right) ∧ JoinReceipt storage row right draft

/-- The native assembler's returned width supplies the relocation bound for
all original column and constraint handles. -/
theorem JoinReceipt.exact {Space : Type} {storage : assemble.Reserve Space} (reserves : Reserves storage)
    {nodes : Slice Node} {names : Nat → Sym} {left right : NativeAnswer} {draft : NativeDraft}
    (receipt : JoinReceipt storage left right draft) (lhs : Captured nodes names left)
    (rhs : Captured nodes names right) (M : Interp) :
    Denotes M nodes names draft (fun σ => meaning M nodes names left σ ∧ meaning M nodes names right σ) := by
  obtain ⟨_, seeded, compiled⟩ := receipt
  have width : draft.width.val = left.width.val + right.width.val := (compiled.exact reserves).1
  have fits : left.width.val + right.width.val ≤ 2^UScalarTy.Usize.numBits := by
    rw [← width]
    exact (UScalar.hBounds draft.width).le
  let term := decode nodes names (left.width.val + right.width.val)
  have inputs := RuntimeRowArena.join_inputs lhs rhs fits
  have sameLeft : inputRow left term = inputRow left (decode nodes names left.width.val) :=
    lhs.decode_stable (PrefixAt.refl nodes) _ _ (by omega) (by omega) fits (UScalar.hBounds left.width).le
  have sameRight : inputRow right term = inputRow right (decode nodes names right.width.val) :=
    rhs.decode_stable (PrefixAt.refl nodes) _ _ (by omega) (by omega) fits (UScalar.hBounds right.width).le
  intro σ
  unfold decoded meaning
  rw [width]
  exact (compiled.decoded_exact reserves seeded.2 _ _ term inputs M σ).trans (by rw [sameLeft, sameRight])

/-- A successful native restriction keeps exactly the assignments supported
by the candidate and satisfying the installed ground key. -/
theorem RestrictionReceipt.exact {Space : Type} {storage : assemble.Reserve Space} (reserves : Reserves storage)
    {nodes : Slice Node} {names : Nat → Sym} {identify : Usize → GTerm} {row : NativeAnswer}
    {key : RuntimeDemand.Key} {draft : NativeDraft} (receipt : RestrictionReceipt storage row key draft)
    (captured : Captured nodes names row)
    (ground : ∀ cell ∈ cells key, TermAt nodes names 0 ⟨cell.2, 0#usize⟩ ((identify cell.2).rename Empty.elim))
    (M : Interp) :
    Denotes M nodes names draft (fun σ => meaning M nodes names row σ ∧ Holds (decodeBindings identify key) σ) := by
  obtain ⟨right, built, joined⟩ := receipt
  obtain ⟨rightCaptured, exactKey⟩ := RuntimeKeyRestriction.restriction_arena reserves built ground
  intro σ
  exact (joined.exact reserves captured rightCaptured M σ).trans (and_congr_right fun _ => exactKey M σ)

end RwLogVerified.RuntimeDerivedDraft
