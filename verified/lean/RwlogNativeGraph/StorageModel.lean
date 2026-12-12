module
public import Aeneas
@[expose] public section

/-! Logical models of standard-library graph storage operations. The
compiler itself is emitted from Rust by Aeneas. Index order and shared
string reference counts are unobservable through the native storage API. -/

open Aeneas Aeneas.Std
open alloc.vec (Vec)

namespace native_storage

abbrev SharedName := Std.Str

structure Index (K V : Type) where
  entries : Vec (K × V)

namespace Model

def new {K V : Type} : Result (Index K V) := .ok ⟨Vec.new _⟩

def len {K V : Type} (index : Index K V) : Result Std.Usize :=
  .ok index.entries.len

def lookup {K V : Type} [DecidableEq K] (key : K) : List (K × V) → Option V
  | [] => none
  | (prior, value) :: rest =>
    if prior = key then some value else lookup key rest

def set {K V : Type} [DecidableEq K] (key : K) (value : V) : List (K × V) → List (K × V)
  | [] => [(key, value)]
  | (prior, current) :: rest =>
    if prior = key then (prior, value) :: rest else (prior, current) :: set key value rest

def get {K V : Type} [DecidableEq K] (index : Index K V) (key : K) : Result (Option V) :=
  .ok (lookup key index.entries.val)

def insert {K V : Type} [DecidableEq K] (index : Index K V) (key : K) (value : V) :
    Result (Unit × Index K V) :=
  let entries := set key value index.entries.val
  if fits : entries.length ≤ Usize.max then
    .ok ((), ⟨Vec.from entries fits⟩)
  else
    .fail .maximumSizeExceeded

def getOrInsert {K V : Type} [DecidableEq K] (index : Index K V) (key : K) (value : V) :
    Result (V × Index K V) :=
  match lookup key index.entries.val with
  | some existing => .ok (existing, index)
  | none => do
    let (_, updated) ← insert index key value
    .ok (value, updated)

def textView (value : String) : Result Std.Str :=
  let bytes := value.toByteArray.toList.map
    (fun x => U8.ofNatCore x.toNat x.toNat_lt_size)
  if fits : bytes.length ≤ Usize.max then
    .ok (Std.Slice.from bytes fits)
  else
    .fail .maximumSizeExceeded

end Model

end native_storage
