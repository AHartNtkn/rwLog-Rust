import RwLogVerified.RelationalColumns
import RwLogVerified.RelationalPivot

/-! The concrete join opens a fiber over its ordered incident frontier. -/
namespace RwLogVerified.RelationalOpen

open Aeneas Aeneas.Std Result rwlog_relational
open alloc.vec (Vec)

/-- The result records whether the join reused, created, or could not open a fiber. -/
def Effect (arena : trie.Trie) (before : join.Join) (prefixes : Vec Usize)
    (map : Nat → Option Usize) (key : Usize) (keys : trie.Trie) : join.JoinStep × join.Join → Prop
  | (.Reuse, after) => ∃ existing, map key.val = some existing ∧
      after = { before with keys, stack := after.stack } ∧
      after.stack.val = before.stack.val ++ [⟨existing, 0#usize⟩]
  | (.Pending, after) => map key.val = none ∧ ∃ driver,
      RelationalPivot.Smallest arena prefixes.val driver ∧
      after = { before with keys, by_key := after.by_key, fibers := after.fibers, stack := after.stack } ∧
      RelationalIndex.At after.by_key (RelationalIndex.updated map key.val before.fibers.len) ∧
      after.fibers.val = before.fibers.val ++ [⟨prefixes, driver, 0#usize, Vec.new _⟩] ∧
      after.stack.val = before.stack.val ++ [⟨before.fibers.len, 0#usize⟩]
  | (.Exhausted, after) =>
      map key.val = none ∧ prefixes.val = [] ∧ after = { before with keys }
  | _ => False

/-- Opening uses the concrete projection, cache lookup and minimum-domain pivot. -/
theorem open_spec {arena : trie.Trie} {before : join.Join} {port key : Usize}
    {incident : Slice Usize} {prefixes : Vec Usize} {keys : trie.Trie}
    {map : Nat → Option Usize}
    (known : RelationalIndex.At before.by_key map)
    (inBounds : ∀ id ∈ incident.val, id.val < before.tips.val.length)
    (gathered : join.gather incident before.tips.deref = .ok prefixes)
    (interned : join.intern before.keys port prefixes.deref = .ok (key, keys))
    (valid : RelationalPivot.ValidPrefixes arena prefixes.val)
    (frameRoom : map key.val ≠ none ∨ prefixes.val ≠ [] → before.stack.val.length < Usize.max)
    (freshRoom : map key.val = none → prefixes.val ≠ [] →
      before.by_key.nodes.val.length + RelationalIndex.keyWidth key.val ≤ Usize.max ∧
      before.by_key.keys.val < Usize.max ∧ before.fibers.val.length < Usize.max) :
    before.open arena port incident ⦃ result =>
      prefixes.val = incident.val.map (fun id => before.tips.val[id.val]!) ∧
        Effect arena before prefixes map key keys result ⦄ := by
  have projected : prefixes.val = incident.val.map (fun id => before.tips.val[id.val]!) := by
    have readable : ∀ id ∈ incident.val, id.val < before.tips.deref.val.length := by
      simpa only [Vec.deref, Slice.from_val] using inBounds
    have receipt := RelationalColumns.gather_spec incident before.tips.deref readable
    rw [gathered, WP.spec_ok] at receipt
    simpa only [Vec.deref, Slice.from_val] using receipt
  have observed : index.Radix.Insts.Rwlog_relationalIndexIndex.get before.by_key key =
      .ok (map key.val) := RelationalIndex.get_exact known key
  unfold join.Join.open
  simp only [gathered, interned, bind_ok]
  change WP.spec (Std.bind (index.Radix.Insts.Rwlog_relationalIndexIndex.get before.by_key key) _) _
  rw [observed, bind_ok]
  cases indexed : map key.val with
  | some existing =>
    have room := frameRoom (.inl (by rw [indexed]; exact Option.some_ne_none _))
    step with Vec.push_spec before.stack (⟨existing, 0#usize⟩ : join.Frame) room as ⟨stack, appended⟩
    exact ⟨projected, existing, indexed, rfl, appended⟩
  | none =>
    have good : RelationalPivot.ValidPrefixes arena prefixes.deref.val := by
      simpa only [Vec.deref, Slice.from_val] using valid
    step with RelationalPivot.pivot_spec good as ⟨chosen, minimum⟩
    cases chosen with
    | none =>
      change prefixes.deref.val = [] at minimum
      have empty : prefixes.val = [] := by
        simpa only [Vec.deref, Slice.from_val] using minimum
      change WP.spec (.ok _) _
      rw [WP.spec_ok]
      exact ⟨projected, indexed, empty, rfl⟩
    | some driver =>
      change RelationalPivot.Smallest arena prefixes.deref.val driver at minimum
      have smallest : RelationalPivot.Smallest arena prefixes.val driver := by
        simpa only [Vec.deref, Slice.from_val] using minimum
      have nonempty : prefixes.val ≠ [] := by
        intro empty
        have member := smallest.1
        simp [empty] at member
      obtain ⟨capacity, keyRoom, fiberRoom⟩ := freshRoom indexed nonempty
      have countRoom : before.by_key.keys.val + (if (map key.val).isNone then 1 else 0) ≤ Usize.max := by
        simp only [indexed, Option.isNone_none, ite_true]
        omega
      obtain ⟨cache, registered, indexedAfter, _, _⟩ :=
        RelationalIndex.insert_exact known key before.fibers.len capacity countRoom
      have written : index.Radix.Insts.Rwlog_relationalIndexIndex.insert before.by_key key before.fibers.len =
          .ok (none, cache) := by
        change before.by_key.insert_value key before.fibers.len = .ok (none, cache)
        rwa [indexed] at registered
      change WP.spec
        (Std.bind (index.Radix.Insts.Rwlog_relationalIndexIndex.insert before.by_key key before.fibers.len) _) _
      rw [written, bind_ok]
      change WP.spec (Std.bind (before.fibers.push _) _) _
      step with Vec.push_spec before.fibers (⟨prefixes, driver, 0#usize, Vec.new _⟩ : join.Fiber) fiberRoom
        as ⟨fibers, addedFiber⟩
      step with Vec.push_spec before.stack (⟨before.fibers.len, 0#usize⟩ : join.Frame)
        (frameRoom (.inr nonempty)) as ⟨stack, addedFrame⟩
      exact ⟨projected, indexed, driver, smallest, rfl, indexedAfter, addedFiber, addedFrame⟩

end RwLogVerified.RelationalOpen
