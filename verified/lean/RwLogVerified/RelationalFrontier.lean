import RwLogVerified.RelationalFiber
import RwLogVerified.RelationalOpen
import RwLogVerified.RelationalKey

/-! The actual fresh separator demand tests at most the smallest available
domain, yet retains all extensions of the incident factors. -/

namespace RwLogVerified.RelationalFrontier

open Aeneas Aeneas.Std Result rwlog_relational
open RelationalFiber (Probes Ready answers Supports)
open RelationalPivot (ValidPrefixes labelCount)

private theorem witness {A : Type} {run : Result A} {post : A → Prop} (checked : WP.spec run post) :
    ∃ value, run = .ok value ∧ post value := by
  cases run using Result.cases with
  | ret value => exact ⟨value, rfl, (WP.spec_ok value).mp checked⟩
  | vis effect resume => simp at checked
  | div => simp at checked

/-- Interning the projected frontier and opening its cursor require only
bounds on the actual slots and index capacity. Every existing key keeps
its meaning under this transition. -/
theorem open_exact {arena : trie.Trie} {before : join.Join} {port : Usize}
    {incident : Slice Usize} {prefixes : List Usize}
    {map : Nat → Option Usize} {paths : RelationalKey.Edges}
    (cache : RelationalIndex.At before.by_key map)
    (tree : RelationalKey.Tree before.keys paths)
    (inBounds : ∀ id ∈ incident.val, id.val < before.tips.val.length)
    (projected : prefixes = incident.val.map (fun id => before.tips.val[id.val]!))
    (valid : ValidPrefixes arena prefixes)
    (pathRoom : RelationalKey.Room before.keys (port :: prefixes))
    (stackRoom : before.stack.val.length < Usize.max)
    (freshRoom : ∀ key : Usize, map key.val = none →
      before.by_key.nodes.val.length + RelationalIndex.keyWidth key.val ≤ Usize.max ∧
      before.by_key.keys.val < Usize.max ∧ before.fibers.val.length < Usize.max) :
    ∃ frontier : alloc.vec.Vec Usize, ∃ key keys next result, before.open arena port incident = .ok result ∧
      frontier.val = prefixes ∧ RelationalKey.Tree keys next ∧ RelationalKey.Keeps paths next ∧
      RelationalKey.Word next (port :: prefixes).reverse key ∧
      RelationalOpen.Effect arena before frontier map key keys result := by
  obtain ⟨frontier, gathered, columns⟩ :=
    witness (RelationalColumns.gather_spec incident before.tips.deref
      (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using inBounds))
  simp only [alloc.vec.Vec.deref, Slice.from_val] at columns
  have same : frontier.val = prefixes := columns.trans projected.symm
  have readout : frontier.deref.val = prefixes := by
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using same
  obtain ⟨key, keys, next, interned, stored, stable, exactKey⟩ :=
    RelationalKey.intern_exact tree port frontier.deref (by rwa [readout])
  obtain ⟨result, actual, _, effect⟩ := witness
    (RelationalOpen.open_spec (arena := arena) cache inBounds gathered interned
      (by rwa [same]) (fun _ => stackRoom) (fun missing _ => freshRoom key missing))
  exact ⟨frontier, key, keys, next, result, actual, same, stored, stable, readout ▸ exactKey, effect⟩

/-- This is the fiber appended by the cache miss in the Rust join. -/
theorem new_demand {arena : trie.Trie} {edges : Nat → Nat → Option Usize}
    {before after : join.Join} {frontier : alloc.vec.Vec Usize}
    {map : Nat → Option Usize} {key : Usize} {keys : trie.Trie}
    (indexed : RelationalTrie.At arena edges)
    (live : ValidPrefixes arena frontier.val)
    (opened : RelationalOpen.Effect arena before frontier map key keys (.Pending, after)) :
    ∃ fresh final count,
      after.fibers.val = before.fibers.val ++ [fresh] ∧
      Probes arena count fresh final ∧ final.probe arena = .ok (false, final) ∧
      (∀ id ∈ frontier.val, count ≤ labelCount arena id) ∧
      (∀ value, (∃ children, (value, children) ∈ answers final) ↔
        Supports (fun id => edges id.val) frontier.val value) := by
  obtain ⟨_, driver, minimum, _, _, added, _⟩ := opened
  have inside := live driver minimum.1
  let branch := arena.nodes.val[driver.val]
  have stored : arena.nodes.val[driver.val]? = some branch := List.getElem?_eq_getElem inside
  let fresh : join.Fiber := ⟨frontier, driver, 0#usize, alloc.vec.Vec.new _⟩
  have ready : Ready arena (fun id => edges id.val) branch fresh := by
    apply RelationalFiber.initial _ _ rfl rfl
    · exact ⟨stored, minimum.1, (indexed.branches _ _ stored).labels_exact⟩
    · intro tip member
      have read := List.getElem?_eq_getElem (live tip member)
      exact ⟨_, read, (indexed.branches _ _ read).indexed⟩
  obtain ⟨final, ran, correct, frontierAt, _, complete, stopped⟩ :=
    RelationalFiber.complete_after_remaining ready
  refine ⟨fresh, final, branch.labels.val.length, added, ?_, stopped, ?_, ?_⟩
  · simpa [fresh] using ran
  · intro id member
    have bound := minimum.2 id member
    simpa only [labelCount, stored, Option.map_some, Option.getD_some] using bound
  · intro value
    rw [RelationalFiber.exhausted_intersection correct complete, frontierAt]

end RwLogVerified.RelationalFrontier
