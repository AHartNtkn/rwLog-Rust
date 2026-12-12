module
public import Aeneas

/- Logical storage payloads for the standard operations used by the extracted
   answer job. A collection's allocation capacity and physical layout do not
   contribute to these payloads. -/
@[expose] public section

universe u v s a

@[rust_type "std::collections::hash::map::HashMap"]
abbrev std.collections.hash.map.HashMap (K : Type u) (V : Type v)
    (_S : Type s) (_A : Type a) := List (K × V)

@[rust_type "std::collections::hash::set::HashSet"]
abbrev std.collections.hash.set.HashSet (T : Type u) (_S : Type s) (_A : Type a) := List T

@[rust_type "alloc::collections::binary_heap::BinaryHeap"]
abbrev alloc.collections.binary_heap.BinaryHeap (T : Type u) (_A : Type a) := List T

@[rust_type "alloc::collections::btree::set::BTreeSet"]
abbrev alloc.collections.btree.set.BTreeSet (T : Type u) (_A : Type a) := List T

@[rust_type "alloc::sync::Arc"]
abbrev alloc.sync.Arc (T : Type u) := T

@[rust_type "std::hash::random::RandomState"]
abbrev std.hash.random.RandomState := UInt64 × UInt64

/-- Only checking whether reserve succeeded is observable in the answer job. -/
@[rust_type "alloc::collections::TryReserveError"]
inductive alloc.collections.TryReserveError where
  | unavailable

@[rust_type "std::hash::random::DefaultHasher"]
structure std.hash.random.DefaultHasher where
  seeds : UInt64 × UInt64
  bytes : List Aeneas.Std.U8
