import RwLog.Runtime.ScopedPublication
import RwLogVerified.RuntimePublicationKey

namespace RwLogVerified.RuntimePublication

open Aeneas Aeneas.Std Result rwlog_agenda
open RwLog RwLog.Optimized RwLog.Runtime
open ScopedEngineCorrect RuntimePublicationKey
open alloc.vec (Vec)

def ObservesRows {Row : Type} (decode : Row → Assignment → Prop)
    (rows : List Row) (σ : Assignment) : Prop :=
  ∃ row ∈ rows, decode row σ

def Updated {Row : Type} (before : Demand → Assignment → Prop) (target : Demand)
    (rows : List Row) (decode : Row → Assignment → Prop) (demand : Demand) (σ : Assignment) : Prop :=
  (demand = target ∧ ObservesRows decode rows σ) ∨ (demand ≠ target ∧ before demand σ)

/-- A row observed after the native commit was already retained or carries
the candidate's keyed inference receipt. -/
theorem commit_publication_step {Row : Type} (plan : DecodedPlan) (M : Interp)
    (before : Demand → Assignment → Prop) (target : Demand) (decode : Row → Assignment → Prop)
    (edges : Edge → Option Usize) (keyOf : Row → List publication.KeyCell)
    (leaves : Vec (Option Usize)) (path : Usize) (rows : Vec Row) (readers : Usize)
    (row : Row) (debt : Outstanding) (ordered : Ordered edges leaves.val.length) (root : 0 < leaves.val.length)
    (indexed : RowsIndexed edges keyOf leaves.val rows.val)
    (walk : Walk edges 0#usize (keyOf row) path)
    (retained : ∀ σ, ObservesRows decode rows.val σ → before target σ)
    (justified : ∀ σ, decode row σ → Publication plan M before target σ) :
    publication.commit_leaf leaves path rows readers row debt ⦃ result =>
      PublicationStep plan M before (Updated before target result.2.2.val decode) ⦄ := by
  apply WP.spec_mono (commit_indexed_spec edges keyOf leaves path rows readers row debt ordered root indexed walk)
  rintro ⟨result, updatedLeaves, updatedRows⟩ checked demand σ observed
  rcases observed with ⟨same, stored, member, semantics⟩ | ⟨_, old⟩
  · subst demand
    have inRows : stored ∈ updatedRows.val := member
    have origin : stored ∈ rows.val ∨ stored = row := by
      cases result with
      | Err _ =>
        have old : updatedRows.val = rows.val := checked.2
        exact Or.inl (old ▸ inRows)
      | Ok record =>
        have rowsChanged : match record.publication with
          | .Duplicate => updatedRows.val = rows.val ∧ ∃ old ∈ rows.val, keyOf old = keyOf row
          | .Appended index _ => updatedRows.val = rows.val ++ [row] ∧ index.val = rows.val.length :=
          checked.2
        cases applied : record.publication with
        | Duplicate =>
          rw [applied] at rowsChanged
          exact Or.inl (rowsChanged.1 ▸ inRows)
        | Appended index limit =>
          rw [applied] at rowsChanged
          rw [rowsChanged.1, List.mem_append, List.mem_singleton] at inRows
          exact inRows
    rcases origin with old | rfl
    · exact Or.inl (retained σ ⟨stored, old, semantics⟩)
    · exact Or.inr (justified σ semantics)
  · exact Or.inl old

/-- Successful publication covers the full candidate denotation. A
duplicate uses the retained row selected by the trie. -/
theorem commit_covers {Row : Type} (decode : Row → Assignment → Prop)
    (edges : Edge → Option Usize) (keyOf : Row → List publication.KeyCell)
    (sameDenotation : ∀ first second, keyOf first = keyOf second →
      ∀ σ, decode first σ ↔ decode second σ)
    (leaves : Vec (Option Usize)) (path : Usize) (rows : Vec Row) (readers : Usize)
    (row : Row) (debt : Outstanding) (ordered : Ordered edges leaves.val.length) (root : 0 < leaves.val.length)
    (indexed : RowsIndexed edges keyOf leaves.val rows.val)
    (walk : Walk edges 0#usize (keyOf row) path) :
    publication.commit_leaf leaves path rows readers row debt ⦃ result =>
      ∀ record, result.1 = .Ok record → ∀ σ,
        ObservesRows decode result.2.2.val σ ↔ ObservesRows decode rows.val σ ∨ decode row σ ⦄ := by
  apply WP.spec_mono (commit_indexed_spec edges keyOf leaves path rows readers row debt ordered root indexed walk)
  rintro ⟨outcome, finalLeaves, finalRows⟩ checked record returned σ
  change outcome = .Ok record at returned
  subst outcome
  have rowsChanged : match record.publication with
    | .Duplicate => finalRows.val = rows.val ∧ ∃ old ∈ rows.val, keyOf old = keyOf row
    | .Appended index _ => finalRows.val = rows.val ++ [row] ∧ index.val = rows.val.length :=
    checked.2
  change ObservesRows decode finalRows.val σ ↔ ObservesRows decode rows.val σ ∨ decode row σ
  cases event : record.publication with
  | Duplicate =>
    rw [event] at rowsChanged
    obtain ⟨retained, old, member, keyEq⟩ := rowsChanged
    rw [retained]
    exact ⟨Or.inl, fun accepted => accepted.elim id
      (fun fresh => ⟨old, member, (sameDenotation old row keyEq σ).mpr fresh⟩)⟩
  | Appended index limit =>
    rw [event] at rowsChanged
    rw [rowsChanged.1]
    constructor
    · rintro ⟨stored, member, holds⟩
      rcases List.mem_append.mp member with earlier | added
      · exact Or.inl ⟨stored, earlier, holds⟩
      · rcases List.mem_singleton.mp added with rfl
        exact Or.inr holds
    · rintro (⟨stored, earlier, holds⟩ | added)
      · exact ⟨stored, List.mem_append.mpr (.inl earlier), holds⟩
      · exact ⟨row, List.mem_append.mpr (.inr (List.mem_singleton.mpr rfl)), added⟩

end RwLogVerified.RuntimePublication
