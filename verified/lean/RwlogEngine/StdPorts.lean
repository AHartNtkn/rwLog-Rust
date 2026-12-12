module
public import RwlogEngine.Types
public import RwlogNativeAnswers.FunsExternal

@[expose] public section

open Aeneas Aeneas.Std Result
set_option linter.unusedVariables false

noncomputable section

namespace rwlog_engine

namespace MapEntry


def entryValue {K : Type _} {V : Type _} {A : Type _} : rwlog_engine.std.collections.hash.map.Entry K V A → Option V
  | .Occupied (_, value) => some value
  | .Vacant (_, value) => value

/-- Open the first matched map slot. Its writeback retains the stored key
and preserves every other key/value pair in the logical map. -/
def focusEntry {K : Type _} {V : Type _} {A : Type _} (eq : core.cmp.Eq K) (key : K) : List (K × V) →
    Result (rwlog_engine.std.collections.hash.map.Entry K V A ×
      (rwlog_engine.std.collections.hash.map.Entry K V A → List (K × V)))
  | [] => .ok (.Vacant (key, none), fun entry => (entryValue entry).toList.map (key, ·))
  | (stored, value) :: tail => do
    let equal ← eq.partialEqInst.eq key stored
    if equal then
      .ok (.Occupied (stored, value), fun entry => (stored, (entryValue entry).getD value) :: tail)
    else
      let (entry, replace) ← focusEntry eq key tail
      .ok (entry, fun next => (stored, value) :: replace next)

end MapEntry



def Bool.Insts.CoreCmpPartialEqBool.ne : Bool → Bool → Result Bool :=
  fun left right => .ok (left != right)

def Isize.Insts.CoreHashHash.hash
  {H : Type _} (HasherInst : core.hash.Hasher H) : Std.Isize → H → Result H :=
  fun value state => StdStorage.writeScalar HasherInst 8 value.bv.toNat (by scalar_tac) state

def Pair.Insts.CoreHashHash.hash
  {T : Type _} {B : Type _} {S : Type _} (HashInst : core.hash.Hash T)
  (HashInst1 : core.hash.Hash B) (HasherInst : core.hash.Hasher S) :
  (T × B) → S → Result S :=
  fun (left, right) state => do
    let first ← HashInst.hash HasherInst left state
    HashInst1.hash HasherInst right first

def core.mem.take
  {T : Type _} (defaultDefaultInst : core.default.Default T) :
  T → Result (T × T) :=
  fun previous => do
    let empty ← defaultDefaultInst.default
    .ok (previous, empty)

def core.option.Option.Insts.CoreHashHash.hash
  {T : Type _} {__H : Type _} (hashHashInst : core.hash.Hash T) (hashHasherInst
  : core.hash.Hasher __H) :
  Option T → __H → Result __H :=
  fun value state => do
    match value with
    | none => StdStorage.writeScalar hashHasherInst 8 0 (by scalar_tac) state
    | some payload =>
      let tagged ← StdStorage.writeScalar hashHasherInst 8 1 (by scalar_tac) state
      hashHashInst.hash hashHasherInst payload tagged

def core.option.Option.as_ref {T : Type _} : Option T → Result (Option T) :=
  Result.ok

def core.option.Option.as_mut
  {T : Type _} : Option T → Result ((Option T) × (Option T → Option T)) :=
  fun value => .ok (value, match value with
    | none => fun _ => none
    | some original => fun replacement => some (replacement.getD original))

def core.option.Option.map_or
  {T : Type _} {U : Type _} {F : Type _} (opsfunctionFnOnceFTupleTUInst :
  core.ops.function.FnOnce F T U) :
  Option T → U → F → Result U :=
  fun value fallback select => match value with
    | none => .ok fallback
    | some present => opsfunctionFnOnceFTupleTUInst.call_once select present

def core.option.OptionShared0T.cloned
  {T : Type _} (cloneCloneInst : core.clone.Clone T) :
  Option T → Result (Option T) :=
  fun
    | none => .ok none
    | some value => do
      let copy ← cloneCloneInst.clone value
      .ok (some copy)

def core.option.Option.Insts.CoreCmpPartialEqOption.eq
  {T : Type _} (cmpPartialEqInst : core.cmp.PartialEq T T) :
  Option T → Option T → Result Bool :=
  fun left right => match left, right with
    | none, none => .ok true
    | some a, some b => cmpPartialEqInst.eq a b
    | _, _ => .ok false

def core.option.Option.Insts.CoreOpsTry_traitTry.branch
  {T : Type _} :
  Option T → Result (core.ops.control_flow.ControlFlow (Option Never) T) :=
  fun
    | none => .ok (.Break none)
    | some value => .ok (.Continue value)

def
  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
  (T : Type _) : Option Never → Result (Option T) :=
  fun _ => .ok none

def Pair.Insts.CoreCmpPartialEqPair.ne
  {U : Type _} {T : Type _} (cmpPartialEqInst : core.cmp.PartialEq U U)
  (cmpPartialEqInst1 : core.cmp.PartialEq T T) :
  (U × T) → (U × T) → Result Bool :=
  fun (first, second) (otherFirst, otherSecond) => do
    let changed ← cmpPartialEqInst.ne first otherFirst
    if changed then .ok true else cmpPartialEqInst1.ne second otherSecond

def std.collections.hash.map.HashMap.try_reserve
  {K : Type _} {V : Type _} {S : Type _} {A : Type _} {Clause2_Hasher : Type _}
  (corecmpEqInst : core.cmp.Eq K) (corehashHashInst : core.hash.Hash K)
  (corehashBuildHasherInst : core.hash.BuildHasher S Clause2_Hasher) :
  std.collections.hash.map.HashMap K V S A → Std.Usize → Result
    ((core.result.Result Unit alloc.collections.TryReserveError) ×
    (std.collections.hash.map.HashMap K V S A)) :=
  _root_.std.collections.hash.map.HashMap.try_reserve corecmpEqInst corehashHashInst ⟨corehashBuildHasherInst.HasherInst, corehashBuildHasherInst.build_hasher⟩

def std.collections.hash.map.HashMap.entry
  {K : Type _} {V : Type _} {S : Type _} {A : Type _} {Clause2_Hasher : Type _}
  (corecmpEqInst : core.cmp.Eq K) (corehashHashInst : core.hash.Hash K)
  (corehashBuildHasherInst : core.hash.BuildHasher S Clause2_Hasher) :
  std.collections.hash.map.HashMap K V S A → K → Result
    ((std.collections.hash.map.Entry K V A) × (std.collections.hash.map.Entry
    K V A → std.collections.hash.map.HashMap K V S A)) :=
  fun items key => MapEntry.focusEntry corecmpEqInst key items

def std.collections.hash.map.HashMap.get
  {K : Type _} {V : Type _} {S : Type _} {A : Type _} {Q : Type _}
  {Clause2_Hasher : Type _} (corecmpEqInst : core.cmp.Eq K) (corehashHashInst :
  core.hash.Hash K) (corehashBuildHasherInst : core.hash.BuildHasher S
  Clause2_Hasher) (coreborrowBorrowInst : core.borrow.Borrow K Q)
  (corehashHashInst1 : core.hash.Hash Q) (corecmpEqInst1 : core.cmp.Eq Q) :
  std.collections.hash.map.HashMap K V S A → Q → Result (Option V) :=
  _root_.std.collections.hash.map.HashMap.get corecmpEqInst corehashHashInst ⟨corehashBuildHasherInst.HasherInst, corehashBuildHasherInst.build_hasher⟩ coreborrowBorrowInst corehashHashInst1 corecmpEqInst1

def std.collections.hash.map.HashMap.insert
  {K : Type _} {V : Type _} {S : Type _} {A : Type _} {Clause2_Hasher : Type _}
  (corecmpEqInst : core.cmp.Eq K) (corehashHashInst : core.hash.Hash K)
  (corehashBuildHasherInst : core.hash.BuildHasher S Clause2_Hasher) :
  std.collections.hash.map.HashMap K V S A → K → V → Result ((Option V)
    × (std.collections.hash.map.HashMap K V S A)) :=
  _root_.std.collections.hash.map.HashMap.insert corecmpEqInst corehashHashInst ⟨corehashBuildHasherInst.HasherInst, corehashBuildHasherInst.build_hasher⟩

def
  std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
  (K : Type _) (V : Type _) {S : Type _} (coredefaultDefaultInst :
  core.default.Default S) :
  Result (std.collections.hash.map.HashMap K V S alloc.alloc.Global) :=
  do
    let _ ← coredefaultDefaultInst.default
    .ok []

def std.collections.hash.map.EntryAKVGlobal.or_default
  {K : Type _} {V : Type _} (coredefaultDefaultInst : core.default.Default V) :
  std.collections.hash.map.Entry K V alloc.alloc.Global → Result (V × (V →
    std.collections.hash.map.Entry K V alloc.alloc.Global)) :=
  fun entry => match entry with
    | .Occupied (key, value) => .ok (value, fun replacement => .Occupied (key, replacement))
    | .Vacant (key, value) => do
      let initialized ← match value with
        | some present => .ok present
        | none => coredefaultDefaultInst.default
      .ok (initialized, fun replacement => .Vacant (key, some replacement))

def
  alloc.collections.vec_deque.VecDequeTGlobal.Insts.CoreDefaultDefault.default
  (T : Type _) :
  Result (alloc.collections.vec_deque.VecDeque T alloc.alloc.Global) :=
  .ok []

def alloc.collections.vec_deque.VecDeque.try_reserve
  {T : Type _} {A : Type _} :
  alloc.collections.vec_deque.VecDeque T A → Std.Usize → Result
    ((core.result.Result Unit alloc.collections.TryReserveError) ×
    (alloc.collections.vec_deque.VecDeque T A)) :=
  fun items needed => StdStorage.reserve .vecDeque T items items.length needed

def alloc.collections.vec_deque.VecDeque.is_empty
  {T : Type _} {A : Type _} :
  alloc.collections.vec_deque.VecDeque T A → Result Bool :=
  fun items => .ok items.isEmpty

def alloc.collections.vec_deque.VecDeque.pop_front
  {T : Type _} {A : Type _} :
  alloc.collections.vec_deque.VecDeque T A → Result ((Option T) ×
    (alloc.collections.vec_deque.VecDeque T A)) :=
  fun items => .ok (StdStorage.removeFirst items)

def alloc.collections.vec_deque.VecDeque.push_back
  {T : Type _} {A : Type _} :
  alloc.collections.vec_deque.VecDeque T A → T → Result
    (alloc.collections.vec_deque.VecDeque T A) :=
  fun items value => .ok (items ++ [value])

def alloc.sync.Arc.new {T : Type _} : T → Result (alloc.sync.Arc T) :=
  Result.ok

def alloc.sync.Arc.Insts.CoreCloneClone.clone
  {T : Type _} {A : Type _} (coreallocAllocatorCloneInst :
  core.alloc.AllocatorClone A) :
  alloc.sync.Arc T → Result (alloc.sync.Arc T) :=
  Result.ok

def alloc.vec.Vec.truncate
  {T : Type _} (A : Type _) :
  alloc.vec.Vec T → Std.Usize → Result (alloc.vec.Vec T) :=
  fun items kept => .ok (alloc.vec.Vec.from (items.val.take kept.val) (by
    have bounded := items.property
    simp only [List.length_take]
    omega))

end rwlog_engine
