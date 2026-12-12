module
public import RwlogNativeAnswers.FunsExternal
@[expose] public section

open Aeneas Aeneas.Std Result

universe u a

/-- Unconsumed values in the owning iterator's ascending order. -/
@[rust_type "alloc::collections::btree::set::IntoIter"]
abbrev alloc.collections.btree.set.IntoIter (T : Type u) (_A : Type a) := List T

@[rust_fun
  "alloc::collections::btree::set::{alloc::collections::btree::set::BTreeSet<@T, alloc::alloc::Global>}::new"]
def alloc.collections.btree.set.BTreeSetTGlobal.new (T : Type _) :
    Result (alloc.collections.btree.set.BTreeSet T alloc.alloc.Global) :=
  .ok []

@[rust_fun
  "alloc::collections::btree::set::{alloc::collections::btree::set::BTreeSet<@T, @A>}::len"]
def alloc.collections.btree.set.BTreeSet.len {T A : Type _}
    (_allocator : rwlog_native_answers.core.alloc.AllocatorClone A)
    (items : alloc.collections.btree.set.BTreeSet T A) : Result Usize :=
  StdStorage.checkedIndex items.length

@[rust_fun
  "alloc::collections::btree::set::{core::iter::traits::collect::IntoIterator<alloc::collections::btree::set::BTreeSet<@T, @A>, @T, alloc::collections::btree::set::IntoIter<@T, @A>>}::into_iter"]
def alloc.collections.btree.set.BTreeSet.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
    {T A : Type _} (_allocator : rwlog_native_answers.core.alloc.AllocatorClone A)
    (items : alloc.collections.btree.set.BTreeSet T A) :
    Result (alloc.collections.btree.set.IntoIter T A) :=
  .ok items

@[rust_fun
  "alloc::collections::btree::set::{core::iter::traits::iterator::Iterator<alloc::collections::btree::set::IntoIter<@T, @A>, @T>}::next"]
def alloc.collections.btree.set.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
    {T A : Type _} (_allocator : rwlog_native_answers.core.alloc.AllocatorClone A)
    (remaining : alloc.collections.btree.set.IntoIter T A) :
    Result (Option T × alloc.collections.btree.set.IntoIter T A) :=
  .ok (StdStorage.removeFirst remaining)

@[rust_fun "core::hash::impls::{core::hash::Hash<u32>}::hash"]
def U32.Insts.CoreHashHash.hash {H : Type _} (hasher : core.hash.Hasher H)
    (value : U32) (state : H) : Result H :=
  StdStorage.writeScalar hasher 4 value.val (by scalar_tac) state

@[rust_fun "core::hash::impls::{core::hash::Hash<bool>}::hash"]
def Bool.Insts.CoreHashHash.hash {H : Type _} (hasher : core.hash.Hasher H)
    (value : Bool) (state : H) : Result H :=
  StdStorage.writeScalar hasher 1 value.toNat (by cases value <;> scalar_tac) state

@[rust_fun "alloc::vec::{core::hash::Hash<alloc::vec::Vec<@T>>}::hash"]
def alloc.vec.Vec.Insts.CoreHashHash.hash {T : Type _} (_A : Type _) {H : Type _}
    (element : core.hash.Hash T) (hasher : core.hash.Hasher H)
    (items : alloc.vec.Vec T) (state : H) : Result H := do
  let state ← StdStorage.writeScalar hasher 8 items.val.length (by
    have := items.property
    scalar_tac) state
  items.val.foldlM (fun state item => element.hash hasher item state) state
