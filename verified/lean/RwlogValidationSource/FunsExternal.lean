module
public import RwlogValidationSource.Types
public import RwlogNativeAnswers.FunsExternal
public import RwlogNativeGraph.StorageModel
public import RwlogValidation.FunsExternal

@[expose] public section

open Aeneas Aeneas.Std Result

namespace rwlog_validation_source

def Shared0T.Insts.CoreBorrowBorrow.borrow {T : Type _} (value : T) : Result T :=
  .ok value

def Str.Insts.CoreHashHash.hash {H : Type _} (hasher : core.hash.Hasher H)
    (value : Str) (state : H) : Result H := do
  let state ← hasher.write state value
  StdStorage.writeScalar hasher 1 255 (by scalar_tac) state

def Shared0T.Insts.CoreHashHash.hash {T H : Type _} (hash : core.hash.Hash T)
    (hasher : core.hash.Hasher H) : T → H → Result H :=
  hash.hash hasher

def Str.Insts.CoreCmpPartialEqStr.eq (left right : Str) : Result Bool :=
  .ok (left.val == right.val)

def std.collections.hash.set.HashSet.contains
    {T S A Q H : Type _}
    (_eq : core.cmp.Eq T) (_hash : core.hash.Hash T)
    (_builder : core.hash.BuildHasher S H) (borrow : core.borrow.Borrow T Q)
    (_queryHash : core.hash.Hash Q) (queryEq : core.cmp.Eq Q)
    (items : _root_.std.collections.hash.set.HashSet T S A) (query : Q) : Result Bool := do
  let found ← StdStorage.lookup borrow queryEq query (items.map fun item => (item, ()))
  .ok found.isSome

/-- Supply the existing set operation with the generated validator's hasher dictionary. -/
def std.collections.hash.set.HashSet.insert
    {T S A H : Type _} (eq : core.cmp.Eq T) (hash : core.hash.Hash T)
    (builder : core.hash.BuildHasher S H) :
    _root_.std.collections.hash.set.HashSet T S A → T →
      Result (Bool × _root_.std.collections.hash.set.HashSet T S A) :=
  _root_.std.collections.hash.set.HashSet.insert eq hash
    ⟨builder.HasherInst, builder.build_hasher⟩

def alloc.string.String.as_str : String → Result Str :=
  native_storage.Model.textView

end rwlog_validation_source
