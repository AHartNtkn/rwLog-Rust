module
public import RwlogValidation.Types
public import RwlogNativeAnswers.SortStorage
@[expose] public section

open Aeneas Aeneas.Std Result

namespace rwlog

def sortStd.nativeBuilder {S H : Type _} (builder : core.hash.BuildHasher S H) :
    rwlog_native_answers.core.hash.BuildHasher S H :=
  ⟨builder.HasherInst, builder.build_hasher⟩

def sortStd.nativeAllocator {A : Type _} (allocator : core.alloc.AllocatorClone A) :
    rwlog_native_answers.core.alloc.AllocatorClone A :=
  ⟨allocator.cloneCloneInst⟩

def std.collections.hash.map.HashMap.get
    {K V S A Q H : Type _} (eq : core.cmp.Eq K) (hash : core.hash.Hash K)
    (builder : core.hash.BuildHasher S H) (borrow : core.borrow.Borrow K Q)
    (queryHash : core.hash.Hash Q) (queryEq : core.cmp.Eq Q) :
    _root_.std.collections.hash.map.HashMap K V S A → Q → Result (Option V) :=
  _root_.std.collections.hash.map.HashMap.get eq hash (sortStd.nativeBuilder builder) borrow queryHash queryEq

def std.collections.hash.map.HashMap.insert
    {K V S A H : Type _} (eq : core.cmp.Eq K) (hash : core.hash.Hash K)
    (builder : core.hash.BuildHasher S H) :
    _root_.std.collections.hash.map.HashMap K V S A → K → V → Result
      (Option V × _root_.std.collections.hash.map.HashMap K V S A) :=
  _root_.std.collections.hash.map.HashMap.insert eq hash (sortStd.nativeBuilder builder)

noncomputable def std.collections.hash.map.HashMap.try_reserve
    {K V S A H : Type _} (eq : core.cmp.Eq K) (hash : core.hash.Hash K)
    (builder : core.hash.BuildHasher S H) :
    _root_.std.collections.hash.map.HashMap K V S A → Usize → Result
      (core.result.Result Unit alloc.collections.TryReserveError ×
        _root_.std.collections.hash.map.HashMap K V S A) :=
  _root_.std.collections.hash.map.HashMap.try_reserve eq hash (sortStd.nativeBuilder builder)

def alloc.collections.btree.set.BTreeSet.insert
    {T A : Type _} (allocator : core.alloc.AllocatorClone A) (order : core.cmp.Ord T) :
    _root_.alloc.collections.btree.set.BTreeSet T A → T → Result
      (Bool × _root_.alloc.collections.btree.set.BTreeSet T A) :=
  _root_.alloc.collections.btree.set.BTreeSet.insert (sortStd.nativeAllocator allocator) order

def alloc.collections.btree.set.BTreeSet.len
    {T A : Type _} (allocator : core.alloc.AllocatorClone A) :
    _root_.alloc.collections.btree.set.BTreeSet T A → Result Usize :=
  _root_.alloc.collections.btree.set.BTreeSet.len (sortStd.nativeAllocator allocator)

def alloc.collections.btree.set.BTreeSet.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
    {T A : Type _} (allocator : core.alloc.AllocatorClone A) :
    _root_.alloc.collections.btree.set.BTreeSet T A →
      Result (_root_.alloc.collections.btree.set.IntoIter T A) :=
  _root_.alloc.collections.btree.set.BTreeSet.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
    (sortStd.nativeAllocator allocator)

def alloc.collections.btree.set.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
    {T A : Type _} (allocator : core.alloc.AllocatorClone A) :
    _root_.alloc.collections.btree.set.IntoIter T A → Result
      (Option T × _root_.alloc.collections.btree.set.IntoIter T A) :=
  _root_.alloc.collections.btree.set.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
    (sortStd.nativeAllocator allocator)

end rwlog
