import RwLogVerified.RelationalIndex
import Mathlib.Data.List.Forall2

/-! Exact restriction of an ordered join frontier by a shared value. -/

namespace RwLogVerified.RelationalRestriction

open Aeneas Aeneas.Std Result ControlFlow rwlog_relational

/-- The tip exists in the arena and its concrete radix realizes the given edge map. -/
def PrefixAt (arena : trie.Trie) (edges : Usize → Nat → Option Usize) (tip : Usize) : Prop :=
  ∃ branch, arena.nodes.val[tip.val]? = some branch ∧ RelationalIndex.At branch.edges (edges tip)

theorem lookup_exact {arena : trie.Trie} {edges : Usize → Nat → Option Usize} {tip : Usize}
    (valid : PrefixAt arena edges tip) (value : Usize) :
    arena.lookup tip value = .ok (edges tip value.val) := by
  obtain ⟨branch, stored, mapped⟩ := valid
  have read : arena.nodes.index_usize tip = .ok branch := by
    simp only [alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq, stored]
  rw [trie.Trie.lookup, alloc.vec.Vec.index_slice_index, read, bind_ok]
  exact RelationalIndex.get_exact mapped value

/-- On success, each output is the child of the corresponding tip. On an
empty result, some incident tip excludes the value. -/
def Outcome (edge : Usize → Option Usize) (prefixes : List Usize) :
    Option (alloc.vec.Vec Usize) → Prop
  | none => ∃ tip ∈ prefixes, edge tip = none
  | some children => List.Forall₂ (fun tip child => edge tip = some child) prefixes children.val

private theorem restrict_loop (arena : trie.Trie) (prefixes : Slice Usize)
    (edges : Usize → Nat → Option Usize) (value : Usize)
    (valid : ∀ tip ∈ prefixes.val, PrefixAt arena edges tip) :
    join.restrict_loop arena prefixes value (alloc.vec.Vec.new Usize) 0#usize
      ⦃ result => Outcome (fun tip => edges tip value.val) prefixes.val result ⦄ := by
  unfold join.restrict_loop
  apply loop.spec_decr_nat
    (fun (s : alloc.vec.Vec Usize × Usize) => prefixes.val.length - s.2.val)
    (fun s => s.2.val ≤ prefixes.val.length ∧ List.Forall₂
      (fun tip child => edges tip value.val = some child) (prefixes.val.take s.2.val) s.1.val)
  · rintro ⟨children, cursor⟩ ⟨bounded, ordered⟩
    dsimp only at bounded ordered ⊢
    simp only [join.restrict_loop.body]
    split
    · rename_i active
      have inside : cursor.val < prefixes.val.length := by scalar_tac
      step with Slice.index_usize_spec prefixes cursor inside as ⟨tip, read⟩
      have member : tip ∈ prefixes.val := by rw [read]; exact List.getElem_mem inside
      rw [lookup_exact (valid tip member) value, bind_ok]
      cases chosen : edges tip value.val with
      | none =>
        rw [WP.spec_ok]
        exact ⟨tip, member, chosen⟩
      | some child =>
        have count : children.val.length = cursor.val := by
          simpa only [List.length_take, min_eq_left bounded] using ordered.length_eq.symm
        have room : children.val.length < Usize.max := by
          rw [count]
          exact inside.trans_le prefixes.property
        step with alloc.vec.Vec.push_spec children child room as ⟨nextChildren, appended⟩
        step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, advanced⟩
        have nextAt : next.val = cursor.val + 1 := advanced
        refine ⟨by omega, ?_, by omega⟩
        rw [nextAt, appended, List.take_succ_eq_append_getElem inside, ← read]
        exact List.rel_append ordered (.cons chosen .nil)
    · rename_i done
      have final : cursor.val = prefixes.val.length := by scalar_tac
      rw [WP.spec_ok]
      simpa only [Outcome, final, List.take_length] using ordered
  · exact ⟨by simp, .nil⟩

/-- The actual Rust restriction terminates when its input prefixes are valid.
Its ordered output and its empty result both reflect exactly the modeled edges. -/
theorem restrict_exact {arena : trie.Trie} {prefixes : Slice Usize}
    {edges : Usize → Nat → Option Usize}
    (valid : ∀ tip ∈ prefixes.val, PrefixAt arena edges tip) (value : Usize) :
    join.restrict arena prefixes value
      ⦃ result => Outcome (fun tip => edges tip value.val) prefixes.val result ⦄ :=
  restrict_loop arena prefixes edges value valid

theorem restrict_terminates {arena : trie.Trie} {prefixes : Slice Usize}
    {edges : Usize → Nat → Option Usize}
    (valid : ∀ tip ∈ prefixes.val, PrefixAt arena edges tip) (value : Usize) :
    ∃ result, join.restrict arena prefixes value = .ok result ∧
      Outcome (fun tip => edges tip value.val) prefixes.val result := by
  have verified := restrict_exact valid value
  cases returned : join.restrict arena prefixes value with
  | ret result => exact ⟨result, rfl, by simpa only [returned, WP.spec_ok] using verified⟩
  | vis effect next => simp only [returned, WP.spec_vis] at verified
  | div => simp only [returned, WP.spec_div] at verified

theorem restrict_result {arena : trie.Trie} {prefixes : Slice Usize}
    {edges : Usize → Nat → Option Usize} {value : Usize}
    {result : Option (alloc.vec.Vec Usize)}
    (valid : ∀ tip ∈ prefixes.val, PrefixAt arena edges tip)
    (returned : join.restrict arena prefixes value = .ok result) :
    Outcome (fun tip => edges tip value.val) prefixes.val result := by
  have verified := restrict_exact valid value
  rwa [returned, WP.spec_ok] at verified

private theorem every_prefix {edge : Usize → Option Usize} {prefixes children : List Usize}
    (ordered : List.Forall₂ (fun tip child => edge tip = some child) prefixes children) :
    ∀ tip ∈ prefixes, ∃ child, edge tip = some child := by
  induction ordered with
  | nil => simp
  | @cons tip child rest tail linked _ inherited =>
    intro candidate member
    rcases List.mem_cons.mp member with equal | remaining
    · subst candidate
      exact ⟨child, linked⟩
    · exact inherited candidate remaining

/-- A value is in the intersection of the incident domains exactly when
the Rust restriction returns a frontier, including an empty input frontier. -/
theorem restrict_some_iff {arena : trie.Trie} {prefixes : Slice Usize}
    {edges : Usize → Nat → Option Usize}
    (valid : ∀ tip ∈ prefixes.val, PrefixAt arena edges tip) (value : Usize) :
    (∃ children, join.restrict arena prefixes value = .ok (some children)) ↔
      ∀ tip ∈ prefixes.val, ∃ child, edges tip value.val = some child := by
  constructor
  · rintro ⟨_, returned⟩
    exact every_prefix (restrict_result valid returned)
  · intro included
    obtain ⟨result, returned, exactResult⟩ := restrict_terminates valid value
    cases result with
    | some children => exact ⟨children, returned⟩
    | none =>
      obtain ⟨tip, member, missing⟩ := exactResult
      obtain ⟨child, found⟩ := included tip member
      have impossible : (none : Option Usize) = some child := missing.symm.trans found
      cases impossible

/-- The restriction returns none exactly when an incident tip excludes the value. -/
theorem restrict_none_iff {arena : trie.Trie} {prefixes : Slice Usize}
    {edges : Usize → Nat → Option Usize}
    (valid : ∀ tip ∈ prefixes.val, PrefixAt arena edges tip) (value : Usize) :
    join.restrict arena prefixes value = .ok none ↔
      ∃ tip ∈ prefixes.val, edges tip value.val = none := by
  constructor
  · exact restrict_result valid
  · rintro ⟨tip, member, missing⟩
    obtain ⟨result, returned, exactResult⟩ := restrict_terminates valid value
    cases result with
    | none => exact returned
    | some children =>
      obtain ⟨child, found⟩ := every_prefix exactResult tip member
      have impossible : (none : Option Usize) = some child := missing.symm.trans found
      cases impossible

end RwLogVerified.RelationalRestriction
