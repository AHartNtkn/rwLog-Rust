-- Logical model of standard operations used by extracted rwLog answers.
module
public import Aeneas
public import RwlogNativeAnswers.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false

/- You can set the `maxHeartbeats` value with the `-max-heartbeats` CLI option -/
set_option maxHeartbeats 1000000

/- You can set the `maxRecDepth` value with the `-max-recdepth` CLI option -/
set_option maxRecDepth 2048
open rwlog_native_answers

noncomputable section

namespace StdStorage

def littleEndian : Nat → Nat → List U8
  | 0, _ => []
  | count + 1, value => U8.ofNatCore (value % 256) (Nat.mod_lt _ (by decide)) ::
      littleEndian count (value / 256)

theorem littleEndian_length (count value : Nat) : (littleEndian count value).length = count := by
  induction count generalizing value with
  | zero => rfl
  | succ count ih => simp [littleEndian, ih]

/-- Scalar hashing uses the native-endian bytes of the pinned x86-64 target.
The engine uses the standard default hasher, whose scalar writes use these bytes. -/
def writeScalar {H : Type _} (hasher : core.hash.Hasher H) (count value : Nat)
    (fits : count ≤ Usize.max) (state : H) : Result H :=
  hasher.write state (Slice.from (littleEndian count value) (by simpa only [littleEndian_length] using fits))

structure SipState where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64

def rotate (value amount : UInt64) : UInt64 :=
  (value <<< amount) ||| (value >>> (64 - amount))

def round (s : SipState) : SipState :=
  let a := s.a + s.b
  let b := rotate s.b 13 ^^^ a
  let a := rotate a 32
  let c := s.c + s.d
  let d := rotate s.d 16 ^^^ c
  let a := a + d
  let d := rotate d 21 ^^^ a
  let c := c + b
  let b := rotate b 17 ^^^ c
  ⟨a, b, rotate c 32, d⟩

def compress (s : SipState) (word : UInt64) : SipState :=
  let s := round { s with d := s.d ^^^ word }
  { s with a := s.a ^^^ word }

def littleWord : List U8 → UInt64
  | [] => 0
  | byte :: tail => UInt64.ofNat byte.val ||| (littleWord tail <<< 8)

def blocks (s : SipState) : List U8 → SipState × List U8
  | a :: b :: c :: d :: e :: f :: g :: h :: tail =>
      blocks (compress s (littleWord [a, b, c, d, e, f, g, h])) tail
  | rest => (s, rest)

/-- SipHash-1-3 with the supplied seed and accumulated byte stream. -/
def finishHash (state : std.hash.random.DefaultHasher) : U64 :=
  let (k0, k1) := state.seeds
  let initial : SipState := ⟨k0 ^^^ 0x736f6d6570736575, k1 ^^^ 0x646f72616e646f6d,
    k0 ^^^ 0x6c7967656e657261, k1 ^^^ 0x7465646279746573⟩
  let (full, rest) := blocks initial state.bytes
  let remainder := (UInt64.ofNat (state.bytes.length % 256) <<< 56) ||| littleWord rest
  let complete := compress full remainder
  let final := round (round (round { complete with c := complete.c ^^^ 0xff }))
  ⟨(final.a ^^^ final.b ^^^ final.c ^^^ final.d).toBitVec⟩

def checkedIndex (position : Nat) : Result Usize :=
  if bounded : position ≤ Usize.max then .ok (Usize.ofNatCore position (by scalar_tac))
  else .fail .maximumSizeExceeded

def readAt {T : Type _} (items : Slice T) (position : Nat) : Result T :=
  match items.val[position]? with
  | some element => .ok element
  | none => .fail .arrayOutOfBounds

/-- The pinned standard binary search keeps the midpoint when the key is
at least its key, shrinks by half even on equality, then compares the final
base again. The comparator's mutable state is threaded through every call. -/
def searchByKey {T : Type _} {B : Type _} {F : Type _} (keyOf : core.ops.function.FnMut F T B) (ord : core.cmp.Ord B)
    (items : Slice T) (needle : B) (size base : Nat) (state : F) :
    Result (core.result.Result Usize Usize) := do
  if _one : size ≤ 1 then
    let item ← readAt items base
    let (key, _) ← keyOf.call_mut state item
    let order ← ord.cmp key needle
    let index ← checkedIndex (base + if order == .lt then 1 else 0)
    match order with
    | .eq => .ok (.Ok index)
    | _ => .ok (.Err index)
  else
    let half := size / 2
    let middle := base + half
    let item ← readAt items middle
    let (key, state') ← keyOf.call_mut state item
    let order ← ord.cmp key needle
    let base' := match order with | .gt => base | _ => middle
    searchByKey keyOf ord items needle (size - half) base' state'
termination_by size
decreasing_by omega

inductive Reservation where
  | vector | hashMap | hashSet | binaryHeap

/-- The remaining allocator model selects availability for an operation. Its
    agreement with the concrete allocator is a resource assumption. The answer
    job sees the exact unchanged logical payload on both outcomes. -/
axiom allocationAllowed (kind : Reservation) (entry : Type _) (length additional : Nat) : Bool

def reserve (kind : Reservation) (entry : Type _) {Payload : Type _}
    (payload : Payload) (length : Nat) (additional : Usize) :
    Result ((core.result.Result Unit alloc.collections.TryReserveError) × Payload) :=
  .ok ((if length + additional.val ≤ Usize.max &&
      (additional.val == 0 || allocationAllowed kind entry length additional.val)
      then .Ok () else .Err .unavailable),
    payload)

def lookup {K Q V : Type _} (borrow : core.borrow.Borrow K Q) (eq : core.cmp.Eq Q)
    (query : Q) : List (K × V) → Result (Option V)
  | [] => .ok none
  | (key, value) :: tail => do
      let borrowed ← borrow.borrow key
      let matched ← eq.partialEqInst.eq query borrowed
      if matched then .ok (some value)
      else lookup borrow eq query tail

def insert {K V : Type _} (eq : core.cmp.Eq K) (key : K) (value : V) :
    List (K × V) → Result (Option V × List (K × V))
  | [] => .ok (none, [(key, value)])
  | (stored, previous) :: tail => do
      let matched ← eq.partialEqInst.eq key stored
      if matched then .ok (some previous, (stored, value) :: tail)
      else
        let (old, updated) ← insert eq key value tail
        .ok (old, (stored, previous) :: updated)

def insertUnique {T : Type _} (eq : core.cmp.Eq T) (value : T) : List T → Result (Bool × List T)
  | [] => .ok (true, [value])
  | head :: tail => do
      let matched ← eq.partialEqInst.eq value head
      if matched then .ok (false, head :: tail)
      else
        let (fresh, updated) ← insertUnique eq value tail
        .ok (fresh, head :: updated)

def contains {T Q : Type _} (borrow : core.borrow.Borrow T Q) (ord : core.cmp.Ord Q)
    (query : Q) : List T → Result Bool
  | [] => .ok false
  | head :: tail => do
      let value ← borrow.borrow head
      let order ← ord.cmp query value
      match order with
      | .lt => .ok false
      | .eq => .ok true
      | .gt => contains borrow ord query tail

def insertAscending {T : Type _} (ord : core.cmp.Ord T) (value : T) : List T → Result (Bool × List T)
  | [] => .ok (true, [value])
  | head :: tail => do
      let order ← ord.cmp value head
      match order with
      | .lt => .ok (true, value :: head :: tail)
      | .eq => .ok (false, head :: tail)
      | .gt =>
        let (fresh, updated) ← insertAscending ord value tail
        .ok (fresh, head :: updated)

def insertDescending {T : Type _} (ord : core.cmp.Ord T) (value : T) : List T → Result (List T)
  | [] => .ok [value]
  | head :: tail => do
      let order ← ord.cmp value head
      match order with
      | .gt => .ok (value :: head :: tail)
      | _ =>
        let updated ← insertDescending ord value tail
        .ok (head :: updated)

def removeFirst {T : Type _} : List T → Option T × List T
  | [] => (none, [])
  | head :: tail => (some head, tail)

def vectorPop {T : Type _} (items : alloc.vec.Vec T) : Option T × alloc.vec.Vec T :=
  (items.val.getLast?, alloc.vec.Vec.from items.val.dropLast (by
    have bounded := items.property
    simp only [List.length_dropLast]
    omega))

end StdStorage

/-- [core::cmp::{impl core::cmp::PartialEq<core::cmp::Reverse<T>> for core::cmp::Reverse<T>}::eq]:
    Source: '/rustc/library/core/src/cmp.rs', lines 696:15-696:24
    Name pattern: [core::cmp::{core::cmp::PartialEq<core::cmp::Reverse<@T>, core::cmp::Reverse<@T>>}::eq]
    Visibility: public -/
@[rust_fun
  "core::cmp::{core::cmp::PartialEq<core::cmp::Reverse<@T>, core::cmp::Reverse<@T>>}::eq"]
def core.cmp.Reverse.Insts.CoreCmpPartialEqReverse.eq
  {T : Type _} (PartialEqInst : core.cmp.PartialEq T T) :
  core.cmp.Reverse T → core.cmp.Reverse T → Result Bool :=
  PartialEqInst.eq

/-- [core::cmp::{impl core::cmp::Eq for core::cmp::Reverse<T>}::assert_fields_are_eq]:
    Source: '/rustc/library/core/src/cmp.rs', lines 696:26-696:28
    Name pattern: [core::cmp::{core::cmp::Eq<core::cmp::Reverse<@T>>}::assert_fields_are_eq]
    Visibility: public -/
@[rust_fun
  "core::cmp::{core::cmp::Eq<core::cmp::Reverse<@T>>}::assert_fields_are_eq"]
def core.cmp.Reverse.Insts.CoreCmpEq.assert_fields_are_eq
  {T : Type _} (_eq : core.cmp.Eq T) : core.cmp.Reverse T → Result Unit :=
  fun _ => .ok ()

/-- [core::cmp::{impl core::cmp::PartialOrd<core::cmp::Reverse<T>> for core::cmp::Reverse<T>}::partial_cmp]:
    Source: '/rustc/library/core/src/cmp.rs', lines 705:4-705:65
    Name pattern: [core::cmp::{core::cmp::PartialOrd<core::cmp::Reverse<@T>, core::cmp::Reverse<@T>>}::partial_cmp]
    Visibility: public -/
@[rust_fun
  "core::cmp::{core::cmp::PartialOrd<core::cmp::Reverse<@T>, core::cmp::Reverse<@T>>}::partial_cmp"]
def core.cmp.Reverse.Insts.CoreCmpPartialOrdReverse.partial_cmp
  {T : Type _} (PartialOrdInst : core.cmp.PartialOrd T T) :
  core.cmp.Reverse T → core.cmp.Reverse T → Result (Option Ordering) :=
  fun left right => PartialOrdInst.partial_cmp right left

/-- [core::cmp::{impl core::cmp::Ord for core::cmp::Reverse<T>}::cmp]:
    Source: '/rustc/library/core/src/cmp.rs', lines 731:4-731:49
    Name pattern: [core::cmp::{core::cmp::Ord<core::cmp::Reverse<@T>>}::cmp]
    Visibility: public -/
@[rust_fun "core::cmp::{core::cmp::Ord<core::cmp::Reverse<@T>>}::cmp"]
def core.cmp.Reverse.Insts.CoreCmpOrd.cmp
  {T : Type _} (OrdInst : core.cmp.Ord T) :
  core.cmp.Reverse T → core.cmp.Reverse T → Result Ordering :=
  fun left right => OrdInst.cmp right left

/-- [core::hash::impls::{impl core::hash::Hash for usize}::hash]:
    Source: '/rustc/library/core/src/hash/mod.rs', lines 813:16-813:56; this code is generated from a macro invocation at: '/rustc/library/core/src/hash/mod.rs', lines 831:4-844:5
    Name pattern: [core::hash::impls::{core::hash::Hash<usize>}::hash]
    Visibility: public -/
@[rust_fun "core::hash::impls::{core::hash::Hash<usize>}::hash"]
def Usize.Insts.CoreHashHash.hash
  {H : Type _} (HasherInst : core.hash.Hasher H) : Std.Usize → H → Result H :=
  fun value state => StdStorage.writeScalar HasherInst 8 value.val (by scalar_tac) state

/-- [core::hash::impls::{impl core::hash::Hash for isize}::hash]:
    Source: '/rustc/library/core/src/hash/mod.rs', lines 813:16-813:56; this code is generated from a macro invocation at: '/rustc/library/core/src/hash/mod.rs', lines 831:4-844:5
    Name pattern: [core::hash::impls::{core::hash::Hash<isize>}::hash]
    Visibility: public -/
@[rust_fun "core::hash::impls::{core::hash::Hash<isize>}::hash"]
def Isize.Insts.CoreHashHash.hash
  {H : Type _} (HasherInst : core.hash.Hasher H) : Std.Isize → H → Result H :=
  fun value state => StdStorage.writeScalar HasherInst 8 value.bv.toNat (by scalar_tac) state

/-- [core::option::{core::option::Option<T>}::and_then]:
    Source: '/rustc/library/core/src/option.rs', lines 1539:4-1541:61
    Name pattern: [core::option::{core::option::Option<@T>}::and_then]
    Visibility: public -/
@[rust_fun "core::option::{core::option::Option<@T>}::and_then"]
def core.option.Option.and_then
  {T : Type _} {U : Type _} {F : Type _} (opsfunctionFnOnceFTupleTOptionInst :
  core.ops.function.FnOnce F T (Option U)) :
  Option T → F → Result (Option U) :=
  fun value select => match value with
    | none => .ok none
    | some present => opsfunctionFnOnceFTupleTOptionInst.call_once select present

/-- [core::option::{core::option::Option<&'_0 T>}::copied]:
    Source: '/rustc/library/core/src/option.rs', lines 2135:4-2137:16
    Name pattern: [core::option::{core::option::Option<&'0 @T>}::copied]
    Visibility: public -/
@[rust_fun "core::option::{core::option::Option<&'0 @T>}::copied"]
def core.option.OptionShared0T.copied
  {T : Type _} (markerCopyInst : core.marker.Copy T) :
  Option T → Result (Option T) :=
  fun value => .ok value

/-- [core::result::{core::result::Result<T, E>}::is_err]:
    Source: '/rustc/library/core/src/result.rs', lines 647:4-647:38
    Name pattern: [core::result::{core::result::Result<@T, @E>}::is_err]
    Visibility: public -/
@[rust_fun "core::result::{core::result::Result<@T, @E>}::is_err"]
def core.result.Result.is_err
  {T : Type _} {E : Type _} : core.result.Result T E → Result Bool :=
  fun
    | .Ok _ => .ok false
    | .Err _ => .ok true

/-- [core::result::{core::result::Result<T, E>}::ok]:
    Source: '/rustc/library/core/src/result.rs', lines 709:4-712:28
    Name pattern: [core::result::{core::result::Result<@T, @E>}::ok]
    Visibility: public -/
@[rust_fun "core::result::{core::result::Result<@T, @E>}::ok"]
def core.result.Result.ok
  {T : Type _} {E : Type _} : core.result.Result T E → Result (Option T) :=
  fun
    | .Ok value => .ok (some value)
    | .Err _ => .ok none

/-- [core::slice::{[T]}::binary_search_by_key]:
    Source: '/rustc/library/core/src/slice/mod.rs', lines 3088:4-3091:42
    Name pattern: [core::slice::{[@T]}::binary_search_by_key]
    Visibility: public -/
@[rust_fun "core::slice::{[@T]}::binary_search_by_key"]
def core.slice.Slice.binary_search_by_key
  {T : Type _} {B : Type _} {F : Type _} (opsfunctionFnMutFTupleSharedATBInst :
  core.ops.function.FnMut F T B) (cmpOrdInst : core.cmp.Ord B) :
  Slice T → B → F → Result (core.result.Result Std.Usize Std.Usize) :=
  fun items needle state =>
    if items.val.isEmpty then .ok (.Err 0#usize)
    else StdStorage.searchByKey opsfunctionFnMutFTupleSharedATBInst cmpOrdInst items needle items.val.length 0 state

/-- [core::tuple::{impl core::cmp::Ord for (U, T)}::cmp]:
    Source: '/rustc/library/core/src/tuple.rs', lines 114:16-114:60; this code is generated from a macro invocation at: '/rustc/library/core/src/tuple.rs', lines 238:0-238:37
    Name pattern: [core::tuple::{core::cmp::Ord<(@U, @T)>}::cmp]
    Visibility: public -/
@[rust_fun "core::tuple::{core::cmp::Ord<(@U, @T)>}::cmp"]
def Pair.Insts.CoreCmpOrd.cmp
  {U : Type _} {T : Type _} (cmpOrdInst : core.cmp.Ord U) (cmpOrdInst1 :
  core.cmp.Ord T) :
  (U × T) → (U × T) → Result Ordering :=
  fun left right => do
    let order ← cmpOrdInst.cmp left.1 right.1
    match order with
    | .eq => cmpOrdInst1.cmp left.2 right.2
    | other => .ok other

/-- [core::tuple::{impl core::cmp::PartialOrd<(U, T)> for (U, T)}::partial_cmp]:
    Source: '/rustc/library/core/src/tuple.rs', lines 69:16-69:76; this code is generated from a macro invocation at: '/rustc/library/core/src/tuple.rs', lines 238:0-238:37
    Name pattern: [core::tuple::{core::cmp::PartialOrd<(@U, @T), (@U, @T)>}::partial_cmp]
    Visibility: public -/
@[rust_fun
  "core::tuple::{core::cmp::PartialOrd<(@U, @T), (@U, @T)>}::partial_cmp"]
def Pair.Insts.CoreCmpPartialOrdPair.partial_cmp
  {U : Type _} {T : Type _} (cmpPartialOrdInst : core.cmp.PartialOrd U U)
  (cmpPartialOrdInst1 : core.cmp.PartialOrd T T) :
  (U × T) → (U × T) → Result (Option Ordering) :=
  fun left right => do
    let order ← cmpPartialOrdInst.partial_cmp left.1 right.1
    match order with
    | some .eq => cmpPartialOrdInst1.partial_cmp left.2 right.2
    | other => .ok other

/-- [core::tuple::{impl core::cmp::PartialEq<(U, T)> for (U, T)}::eq]:
    Source: '/rustc/library/core/src/tuple.rs', lines 30:16-30:55; this code is generated from a macro invocation at: '/rustc/library/core/src/tuple.rs', lines 238:0-238:37
    Name pattern: [core::tuple::{core::cmp::PartialEq<(@U, @T), (@U, @T)>}::eq]
    Visibility: public -/
@[rust_fun "core::tuple::{core::cmp::PartialEq<(@U, @T), (@U, @T)>}::eq"]
def Pair.Insts.CoreCmpPartialEqPair.eq
  {U : Type _} {T : Type _} (cmpPartialEqInst : core.cmp.PartialEq U U)
  (cmpPartialEqInst1 : core.cmp.PartialEq T T) :
  (U × T) → (U × T) → Result Bool :=
  fun left right => do
    let matched ← cmpPartialEqInst.eq left.1 right.1
    if matched then cmpPartialEqInst1.eq left.2 right.2
    else .ok false

/-- [std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, std::hash::random::RandomState, alloc::alloc::Global>}::new]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 269:4-269:46
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, std::hash::random::RandomState, alloc::alloc::Global>}::new]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, std::hash::random::RandomState, alloc::alloc::Global>}::new"]
def std.collections.hash.map.HashMapKVRandomStateGlobal.new
  (K : Type _) (V : Type _) :
  Result (std.collections.hash.map.HashMap K V std.hash.random.RandomState
    alloc.alloc.Global) :=
  .ok []

/-- [std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::len]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 727:4-727:30
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::len]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::len"]
def std.collections.hash.map.HashMap.len
  {K : Type _} {V : Type _} {S : Type _} {A : Type _} :
  std.collections.hash.map.HashMap K V S A → Result Std.Usize :=
  fun items =>
    if h : items.length ≤ Usize.max then .ok (Usize.ofNatCore items.length (by scalar_tac))
    else .fail .maximumSizeExceeded

/-- [std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::try_reserve]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 940:4-940:83
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::try_reserve]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::try_reserve"]
def std.collections.hash.map.HashMap.try_reserve
  {K : Type _} {V : Type _} {S : Type _} {A : Type _} {Clause2_Hasher : Type _}
  (corecmpEqInst : core.cmp.Eq K) (corehashHashInst : core.hash.Hash K)
  (corehashBuildHasherInst : core.hash.BuildHasher S Clause2_Hasher) :
  std.collections.hash.map.HashMap K V S A → Std.Usize → Result
    ((core.result.Result Unit alloc.collections.TryReserveError) ×
    (std.collections.hash.map.HashMap K V S A)) :=
  fun items needed => StdStorage.reserve .hashMap (K × V) items items.length needed

/-- [std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::get]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 1034:4-1037:21
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::get]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::get"]
def std.collections.hash.map.HashMap.get
  {K : Type _} {V : Type _} {S : Type _} {A : Type _} {Q : Type _}
  {Clause2_Hasher : Type _} (corecmpEqInst : core.cmp.Eq K) (corehashHashInst :
  core.hash.Hash K) (corehashBuildHasherInst : core.hash.BuildHasher S
  Clause2_Hasher) (coreborrowBorrowInst : core.borrow.Borrow K Q)
  (corehashHashInst1 : core.hash.Hash Q) (corecmpEqInst1 : core.cmp.Eq Q) :
  std.collections.hash.map.HashMap K V S A → Q → Result (Option V) :=
  fun items query => StdStorage.lookup coreborrowBorrowInst corecmpEqInst1 query items

/-- [std::collections::hash::map::{std::collections::hash::map::HashMap<K, V, S, A>}::insert]:
    Source: '/rustc/library/std/src/collections/hash/map.rs', lines 1332:4-1332:53
    Name pattern: [std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::insert]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::map::{std::collections::hash::map::HashMap<@K, @V, @S, @A>}::insert"]
def std.collections.hash.map.HashMap.insert
  {K : Type _} {V : Type _} {S : Type _} {A : Type _} {Clause2_Hasher : Type _}
  (corecmpEqInst : core.cmp.Eq K) (corehashHashInst : core.hash.Hash K)
  (corehashBuildHasherInst : core.hash.BuildHasher S Clause2_Hasher) :
  std.collections.hash.map.HashMap K V S A → K → V → Result ((Option V)
    × (std.collections.hash.map.HashMap K V S A)) :=
  fun items key value => StdStorage.insert corecmpEqInst key value items

/-- [std::collections::hash::set::{std::collections::hash::set::HashSet<T, std::hash::random::RandomState, alloc::alloc::Global>}::new]:
    Source: '/rustc/library/std/src/collections/hash/set.rs', lines 149:4-149:43
    Name pattern: [std::collections::hash::set::{std::collections::hash::set::HashSet<@T, std::hash::random::RandomState, alloc::alloc::Global>}::new]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::set::{std::collections::hash::set::HashSet<@T, std::hash::random::RandomState, alloc::alloc::Global>}::new"]
def std.collections.hash.set.HashSetTRandomStateGlobal.new
  (T : Type _) :
  Result (std.collections.hash.set.HashSet T std.hash.random.RandomState
    alloc.alloc.Global) :=
  .ok []

/-- [std::collections::hash::set::{std::collections::hash::set::HashSet<T, S, A>}::try_reserve]:
    Source: '/rustc/library/std/src/collections/hash/set.rs', lines 613:4-613:83
    Name pattern: [std::collections::hash::set::{std::collections::hash::set::HashSet<@T, @S, @A>}::try_reserve]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::set::{std::collections::hash::set::HashSet<@T, @S, @A>}::try_reserve"]
def std.collections.hash.set.HashSet.try_reserve
  {T : Type _} {S : Type _} {A : Type _} {Clause2_Hasher : Type _}
  (corecmpEqInst : core.cmp.Eq T) (corehashHashInst : core.hash.Hash T)
  (corehashBuildHasherInst : core.hash.BuildHasher S Clause2_Hasher) :
  std.collections.hash.set.HashSet T S A → Std.Usize → Result
    ((core.result.Result Unit alloc.collections.TryReserveError) ×
    (std.collections.hash.set.HashSet T S A)) :=
  fun items needed => StdStorage.reserve .hashSet T items items.length needed

/-- [std::collections::hash::set::{std::collections::hash::set::HashSet<T, S, A>}::insert]:
    Source: '/rustc/library/std/src/collections/hash/set.rs', lines 1034:4-1034:46
    Name pattern: [std::collections::hash::set::{std::collections::hash::set::HashSet<@T, @S, @A>}::insert]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::set::{std::collections::hash::set::HashSet<@T, @S, @A>}::insert"]
def std.collections.hash.set.HashSet.insert
  {T : Type _} {S : Type _} {A : Type _} {Clause2_Hasher : Type _}
  (corecmpEqInst : core.cmp.Eq T) (corehashHashInst : core.hash.Hash T)
  (corehashBuildHasherInst : core.hash.BuildHasher S Clause2_Hasher) :
  std.collections.hash.set.HashSet T S A → T → Result (Bool ×
    (std.collections.hash.set.HashSet T S A)) :=
  fun items value => StdStorage.insertUnique corecmpEqInst value items

/-- [std::collections::hash::set::{impl core::default::Default for std::collections::hash::set::HashSet<T, S, alloc::alloc::Global>}::default]:
    Source: '/rustc/library/std/src/collections/hash/set.rs', lines 1285:4-1285:33
    Name pattern: [std::collections::hash::set::{core::default::Default<std::collections::hash::set::HashSet<@T, @S, alloc::alloc::Global>>}::default]
    Visibility: public -/
@[rust_fun
  "std::collections::hash::set::{core::default::Default<std::collections::hash::set::HashSet<@T, @S, alloc::alloc::Global>>}::default"]
def std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default
  (T : Type _) {S : Type _} (coredefaultDefaultInst : core.default.Default S) :
  Result (std.collections.hash.set.HashSet T S alloc.alloc.Global) :=
  do
    let _ ← coredefaultDefaultInst.default
    .ok []

/-- [std::hash::random::{impl core::hash::Hasher for std::hash::random::DefaultHasher}::finish]:
    Source: '/rustc/library/std/src/hash/random.rs', lines 140:4-140:27
    Name pattern: [std::hash::random::{core::hash::Hasher<std::hash::random::DefaultHasher>}::finish]
    Visibility: public -/
@[rust_fun
  "std::hash::random::{core::hash::Hasher<std::hash::random::DefaultHasher>}::finish"]
def std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish
  : std.hash.random.DefaultHasher → Result Std.U64 :=
  fun state => .ok (StdStorage.finishHash state)

/-- [std::hash::random::{impl core::hash::Hasher for std::hash::random::DefaultHasher}::write]:
    Source: '/rustc/library/std/src/hash/random.rs', lines 130:4-130:35
    Name pattern: [std::hash::random::{core::hash::Hasher<std::hash::random::DefaultHasher>}::write]
    Visibility: public -/
@[rust_fun
  "std::hash::random::{core::hash::Hasher<std::hash::random::DefaultHasher>}::write"]
def std.hash.random.DefaultHasher.Insts.CoreHashHasher.write
  :
  std.hash.random.DefaultHasher → Slice Std.U8 → Result
    std.hash.random.DefaultHasher :=
  fun state bytes => .ok { state with bytes := state.bytes ++ bytes.val }

/-- [std::hash::random::{impl core::hash::BuildHasher<std::hash::random::DefaultHasher> for std::hash::random::RandomState}::build_hasher]:
    Source: '/rustc/library/std/src/hash/random.rs', lines 83:4-83:43
    Name pattern: [std::hash::random::{core::hash::BuildHasher<std::hash::random::RandomState, std::hash::random::DefaultHasher>}::build_hasher]
    Visibility: public -/
@[rust_fun
  "std::hash::random::{core::hash::BuildHasher<std::hash::random::RandomState, std::hash::random::DefaultHasher>}::build_hasher"]
def
  std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher
  : std.hash.random.RandomState → Result std.hash.random.DefaultHasher :=
  fun seeds => .ok ⟨seeds, []⟩

/-- [std::hash::random::{impl core::default::Default for std::hash::random::RandomState}::default]:
    Source: '/rustc/library/std/src/hash/random.rs', lines 149:4-149:31
    Name pattern: [std::hash::random::{core::default::Default<std::hash::random::RandomState>}::default]
    Visibility: public -/
@[rust_fun
  "std::hash::random::{core::default::Default<std::hash::random::RandomState>}::default"]
def std.hash.random.RandomState.Insts.CoreDefaultDefault.default
  : Result std.hash.random.RandomState :=
  .ok (0, 0)

/-- [alloc::collections::binary_heap::{impl core::default::Default for alloc::collections::binary_heap::BinaryHeap<T, alloc::alloc::Global>}::default]:
    Source: '/rustc/library/alloc/src/collections/binary_heap/mod.rs', lines 470:4-470:33
    Name pattern: [alloc::collections::binary_heap::{core::default::Default<alloc::collections::binary_heap::BinaryHeap<@T, alloc::alloc::Global>>}::default]
    Visibility: public -/
@[rust_fun
  "alloc::collections::binary_heap::{core::default::Default<alloc::collections::binary_heap::BinaryHeap<@T, alloc::alloc::Global>>}::default"]
def
  alloc.collections.binary_heap.BinaryHeapTGlobal.Insts.CoreDefaultDefault.default
  (T : Type _) :
  Result (alloc.collections.binary_heap.BinaryHeap T alloc.alloc.Global) :=
  .ok []

/-- [alloc::collections::binary_heap::{alloc::collections::binary_heap::BinaryHeap<T, A>}::pop]:
    Source: '/rustc/library/alloc/src/collections/binary_heap/mod.rs', lines 673:4-673:38
    Name pattern: [alloc::collections::binary_heap::{alloc::collections::binary_heap::BinaryHeap<@T, @A>}::pop]
    Visibility: public -/
@[rust_fun
  "alloc::collections::binary_heap::{alloc::collections::binary_heap::BinaryHeap<@T, @A>}::pop"]
def alloc.collections.binary_heap.BinaryHeap.pop
  {T : Type _} {A : Type _} (corecmpOrdInst : core.cmp.Ord T) :
  alloc.collections.binary_heap.BinaryHeap T A → Result ((Option T) ×
    (alloc.collections.binary_heap.BinaryHeap T A)) :=
  fun items => .ok (StdStorage.removeFirst items)

/-- [alloc::collections::binary_heap::{alloc::collections::binary_heap::BinaryHeap<T, A>}::push]:
    Source: '/rustc/library/alloc/src/collections/binary_heap/mod.rs', lines 745:4-745:35
    Name pattern: [alloc::collections::binary_heap::{alloc::collections::binary_heap::BinaryHeap<@T, @A>}::push]
    Visibility: public -/
@[rust_fun
  "alloc::collections::binary_heap::{alloc::collections::binary_heap::BinaryHeap<@T, @A>}::push"]
def alloc.collections.binary_heap.BinaryHeap.push
  {T : Type _} {A : Type _} (corecmpOrdInst : core.cmp.Ord T) :
  alloc.collections.binary_heap.BinaryHeap T A → T → Result
    (alloc.collections.binary_heap.BinaryHeap T A) :=
  fun items value => StdStorage.insertDescending corecmpOrdInst value items

/-- [alloc::collections::binary_heap::{alloc::collections::binary_heap::BinaryHeap<T, A>}::try_reserve]:
    Source: '/rustc/library/alloc/src/collections/binary_heap/mod.rs', lines 1298:4-1298:83
    Name pattern: [alloc::collections::binary_heap::{alloc::collections::binary_heap::BinaryHeap<@T, @A>}::try_reserve]
    Visibility: public -/
@[rust_fun
  "alloc::collections::binary_heap::{alloc::collections::binary_heap::BinaryHeap<@T, @A>}::try_reserve"]
def alloc.collections.binary_heap.BinaryHeap.try_reserve
  {T : Type _} {A : Type _} :
  alloc.collections.binary_heap.BinaryHeap T A → Std.Usize → Result
    ((core.result.Result Unit alloc.collections.TryReserveError) ×
    (alloc.collections.binary_heap.BinaryHeap T A)) :=
  fun items needed => StdStorage.reserve .binaryHeap T items items.length needed

/-- [alloc::collections::btree::set::{alloc::collections::btree::set::BTreeSet<T, A>}::contains]:
    Source: '/rustc/library/alloc/src/collections/btree/set.rs', lines 606:4-609:15
    Name pattern: [alloc::collections::btree::set::{alloc::collections::btree::set::BTreeSet<@T, @A>}::contains]
    Visibility: public -/
@[rust_fun
  "alloc::collections::btree::set::{alloc::collections::btree::set::BTreeSet<@T, @A>}::contains"]
def alloc.collections.btree.set.BTreeSet.contains
  {T : Type _} {A : Type _} {Q : Type _} (coreallocAllocatorCloneInst :
  core.alloc.AllocatorClone A) (coreborrowBorrowInst : core.borrow.Borrow T Q)
  (corecmpOrdInst : core.cmp.Ord T) (corecmpOrdInst1 : core.cmp.Ord Q) :
  alloc.collections.btree.set.BTreeSet T A → Q → Result Bool :=
  fun items query => StdStorage.contains coreborrowBorrowInst corecmpOrdInst1 query items

/-- [alloc::collections::btree::set::{alloc::collections::btree::set::BTreeSet<T, A>}::pop_first]:
    Source: '/rustc/library/alloc/src/collections/btree/set.rs', lines 843:4-845:15
    Name pattern: [alloc::collections::btree::set::{alloc::collections::btree::set::BTreeSet<@T, @A>}::pop_first]
    Visibility: public -/
@[rust_fun
  "alloc::collections::btree::set::{alloc::collections::btree::set::BTreeSet<@T, @A>}::pop_first"]
def alloc.collections.btree.set.BTreeSet.pop_first
  {T : Type _} {A : Type _} (coreallocAllocatorCloneInst :
  core.alloc.AllocatorClone A) (corecmpOrdInst : core.cmp.Ord T) :
  alloc.collections.btree.set.BTreeSet T A → Result ((Option T) ×
    (alloc.collections.btree.set.BTreeSet T A)) :=
  fun items => .ok (StdStorage.removeFirst items)

/-- [alloc::collections::btree::set::{alloc::collections::btree::set::BTreeSet<T, A>}::insert]:
    Source: '/rustc/library/alloc/src/collections/btree/set.rs', lines 900:4-902:15
    Name pattern: [alloc::collections::btree::set::{alloc::collections::btree::set::BTreeSet<@T, @A>}::insert]
    Visibility: public -/
@[rust_fun
  "alloc::collections::btree::set::{alloc::collections::btree::set::BTreeSet<@T, @A>}::insert"]
def alloc.collections.btree.set.BTreeSet.insert
  {T : Type _} {A : Type _} (coreallocAllocatorCloneInst :
  core.alloc.AllocatorClone A) (corecmpOrdInst : core.cmp.Ord T) :
  alloc.collections.btree.set.BTreeSet T A → T → Result (Bool ×
    (alloc.collections.btree.set.BTreeSet T A)) :=
  fun items value => StdStorage.insertAscending corecmpOrdInst value items

/-- [alloc::collections::btree::set::{impl core::default::Default for alloc::collections::btree::set::BTreeSet<T, alloc::alloc::Global>}::default]:
    Source: '/rustc/library/alloc/src/collections/btree/set.rs', lines 1642:4-1642:31
    Name pattern: [alloc::collections::btree::set::{core::default::Default<alloc::collections::btree::set::BTreeSet<@T, alloc::alloc::Global>>}::default]
    Visibility: public -/
@[rust_fun
  "alloc::collections::btree::set::{core::default::Default<alloc::collections::btree::set::BTreeSet<@T, alloc::alloc::Global>>}::default"]
def
  alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default
  (T : Type _) :
  Result (alloc.collections.btree.set.BTreeSet T alloc.alloc.Global) :=
  .ok []

/-- [alloc::sync::{impl core::ops::deref::Deref<T> for alloc::sync::Arc<T>}::deref]:
    Source: '/rustc/library/alloc/src/sync.rs', lines 2570:4-2570:25
    Name pattern: [alloc::sync::{core::ops::deref::Deref<alloc::sync::Arc<@T>, @T>}::deref]
    Visibility: public -/
@[rust_fun
  "alloc::sync::{core::ops::deref::Deref<alloc::sync::Arc<@T>, @T>}::deref"]
def alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref
  {T : Type _} (A : Type _) : alloc.sync.Arc T → Result T :=
  fun value => .ok value

/-- [alloc::vec::{alloc::vec::Vec<T>}::try_reserve]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 1535:4-1535:83
    Name pattern: [alloc::vec::{alloc::vec::Vec<@T>}::try_reserve]
    Visibility: public -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::try_reserve"]
def alloc.vec.Vec.try_reserve
  {T : Type _} (A : Type _) :
  alloc.vec.Vec T → Std.Usize → Result ((core.result.Result Unit
    alloc.collections.TryReserveError) × (alloc.vec.Vec T)) :=
  fun items needed => StdStorage.reserve .vector T items items.val.length needed

/-- [alloc::vec::{alloc::vec::Vec<T>}::pop]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 2901:4-2901:38
    Name pattern: [alloc::vec::{alloc::vec::Vec<@T>}::pop]
    Visibility: public -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::pop"]
def alloc.vec.Vec.pop
  {T : Type _} (A : Type _) :
  alloc.vec.Vec T → Result ((Option T) × (alloc.vec.Vec T)) :=
  fun items => .ok (StdStorage.vectorPop items)

/-- [alloc::vec::{impl core::default::Default for alloc::vec::Vec<T>}::default]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 4417:4-4417:26
    Name pattern: [alloc::vec::{core::default::Default<alloc::vec::Vec<@T>>}::default]
    Visibility: public -/
@[rust_fun
  "alloc::vec::{core::default::Default<alloc::vec::Vec<@T>>}::default"]
def alloc.vec.Vec.Insts.CoreDefaultDefault.default
  (T : Type _) : Result (alloc.vec.Vec T) :=
  .ok (alloc.vec.Vec.new T)
