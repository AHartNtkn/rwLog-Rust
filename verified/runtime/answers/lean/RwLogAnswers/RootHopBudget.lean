import RwLogAnswers.CapturedViews

/-! Binding-only root walks cannot revisit a scoped key. This applies to
the exact extracted one-hop operation used by matching and readback. -/

namespace RwLogAnswers

open Aeneas Aeneas.Std Result rwlog_term RwLog
open RwLogVerified.Runtime.Term RwLogAnswers.OccursBudget

noncomputable section

local instance : DecidableEq View := Classical.decEq _

theorem root_path_captured {nodes : Slice Node} {env : Slice (Option View)} {symbol : Nat → Sym}
    {allowed : Finset View} {rank : View → Nat} (capture : CapturedViews nodes env symbol allowed rank)
    {start last : View} {count : Nat} (path : RootPath nodes env start count last) (seeded : start ∈ allowed) :
    last ∈ allowed ∧ ∃ visited : List View, visited.length = count + 1 ∧ visited.Nodup ∧
      (∀ key ∈ visited, key ∈ allowed) ∧ ∀ key ∈ visited, rank last ≤ rank key := by
  induction path with
  | root =>
    exact ⟨seeded, [start], rfl, by simp, by simpa, by simp⟩
  | @next count current reached path edge ih =>
    obtain ⟨permitted, seen, length, unique, known, above⟩ := ih
    have reachedAt := capture.hop current reached permitted edge
    obtain ⟨less, decreased, rankNext⟩ := (capture.ranked current permitted).hop_lt edge
    have decreases : rank reached < rank current := rankNext.unique (capture.ranked reached reachedAt) ▸ decreased
    have new : reached ∉ seen := fun previously => Nat.not_lt_of_ge (above reached previously) decreases
    refine ⟨reachedAt, reached :: seen, by simp [length], List.nodup_cons.mpr ⟨new, unique⟩, ?_, ?_⟩
    · intro candidate member
      rcases List.mem_cons.mp member with rfl | prior
      · exact reachedAt
      · exact known candidate prior
    · intro candidate member
      rcases List.mem_cons.mp member with rfl | prior
      · rfl
      · exact decreases.le.trans (above candidate prior)

theorem root_path_credit_bound {nodes : Slice Node} {env : Slice (Option View)} {symbol : Nat → Sym}
    {allowed : Finset View} {rank : View → Nat} (capture : CapturedViews nodes env symbol allowed rank)
    {start last : View} {count : Nat} (path : RootPath nodes env start count last) (seeded : start ∈ allowed) :
    count + 1 ≤ allowed.card := by
  obtain ⟨_, visited, length, unique, permitted, _⟩ := root_path_captured capture path seeded
  have subset : visited.toFinset ⊆ allowed := fun _ seen => permitted _ (List.mem_toFinset.mp seen)
  have bounded := Finset.card_le_card subset
  rwa [List.toFinset_card_of_nodup unique, length] at bounded

/-- One live hop either supplies a ready constructor/unbound variable or
extends the same walk within its captured remaining budget. -/
theorem bounded_root_hop {nodes : Slice Node} {env : Slice (Option View)} {symbol : Nat → Sym}
    {allowed : Finset View} {rank : View → Nat} (capture : CapturedViews nodes env symbol allowed rank)
    {start last : View} {count : Nat} (path : RootPath nodes env start count last) (seeded : start ∈ allowed) :
    view.hop nodes env last ⦃ outcome =>
      match outcome with
      | .Ok (.Ready head) => Ready nodes env last head ∧ count + 1 ≤ allowed.card
      | .Ok (.Link next) => RootPath nodes env start (count + 1) next ∧ count + 1 < allowed.card
      | .Err _ => False ⦄ := by
  apply WP.spec_mono (hop_spec nodes env last)
  intro outcome checked
  cases outcome with
  | Err reason =>
    cases reason with
    | Limit => exact checked
    | Malformed =>
      obtain ⟨term, _, decoded, _⟩ := capture.ranked last (root_path_captured capture path seeded).1
      exact checked (valid_head ⟨term, decoded⟩)
  | Ok observed =>
    cases observed with
    | Ready head => exact ⟨checked, root_path_credit_bound capture path seeded⟩
    | Link next =>
      have advanced := path.next checked
      have bounded := root_path_credit_bound capture advanced seeded
      exact ⟨advanced, by omega⟩

end

end RwLogAnswers
