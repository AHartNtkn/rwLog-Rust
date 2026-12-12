module
public import RwlogNativeGraph.Types
@[expose] public section

/-! Aeneas leaf definitions for the native graph's standard collections.
Index operations use key equality. No lowering or scheduling callback
is implemented in this file. -/

open Aeneas Aeneas.Std rwlog_native_graph
open alloc.vec (Vec)

/-- Standard Option's clone dispatches exactly once on a present member. -/
def core.option.Option.Insts.CoreCloneClone.clone {T : Type} (cloner : core.clone.Clone T)
    (value : Option T) : Result (Option T) :=
  match value with
  | none => .ok none
  | some item => do
    let copy ← cloner.clone item
    .ok (some copy)

def core.option.Option.Insts.CoreDefaultDefault.default (T : Type) : Result (Option T) :=
  .ok none

def alloc.vec.Vec.Insts.CoreDefaultDefault.default (T : Type) : Result (Vec T) :=
  .ok (Vec.new T)

namespace native_storage

deriving instance DecidableEq for rwlog_native_graph.rwlog_term.view.Node
deriving instance DecidableEq for rwlog_native_graph.constructors.Constructor

def Index.new (K V : Type) : Result (Index K V) := Model.new

def Index.with_capacity (K V : Type) (_capacity : Usize) : Result (Index K V) := Model.new

def Index.len {K V : Type} : Index K V → Result Usize := Model.len

def SharedName.new : Str → Result SharedName := Result.ok
def SharedName.share : SharedName → Result SharedName := Result.ok
def SharedName.spelling : SharedName → Result Str := Result.ok

def text_view : String → Result Str := Model.textView

def empty_text : Result String := .ok ""
def unbox {T : Type} : T → Result T := Result.ok

def IndexNodeUsize.get : Index rwlog_native_graph.rwlog_term.view.Node Usize → rwlog_native_graph.rwlog_term.view.Node →
    Result (Option Usize) := Model.get

def IndexNodeUsize.insert (index : Index rwlog_native_graph.rwlog_term.view.Node Usize)
    (key : rwlog_native_graph.rwlog_term.view.Node) (value : Usize) : Result (Index rwlog_native_graph.rwlog_term.view.Node Usize) := do
  let (_, updated) ← Model.insert index key value
  .ok updated

def IndexSharedNameUsize.get_spelling : Index SharedName Usize → Str → Result (Option Usize) := Model.get

def IndexSharedNameUsize.insert (index : Index SharedName Usize) (key : SharedName) (value : Usize) :
    Result (Index SharedName Usize) := do
  let (_, updated) ← Model.insert index key value
  .ok updated

def IndexConstructorUsize.get : Index constructors.Constructor Usize → constructors.Constructor →
    Result (Option Usize) := Model.get

def IndexConstructorUsize.insert (index : Index constructors.Constructor Usize)
    (key : constructors.Constructor) (value : Usize) : Result (Index constructors.Constructor Usize) := do
  let (_, updated) ← Model.insert index key value
  .ok updated

def IndexUsizeUsize.get : Index Usize Usize → Usize → Result (Option Usize) := Model.get

def IndexUsizeUsize.insert (index : Index Usize Usize) (key value : Usize) : Result (Index Usize Usize) := do
  let (_, updated) ← Model.insert index key value
  .ok updated

def IndexUsizePairUsizeUsize.get : Index Usize (Usize × Usize) → Usize → Result (Option (Usize × Usize)) :=
  Model.get

def IndexUsizePairUsizeUsize.insert (index : Index Usize (Usize × Usize)) (key : Usize) (value : Usize × Usize) :
    Result (Index Usize (Usize × Usize)) := do
  let (_, updated) ← Model.insert index key value
  .ok updated

def IndexUsizeUsize.get_or_insert : Index Usize Usize → Usize → Usize → Result (Usize × Index Usize Usize) :=
  Model.getOrInsert

def IndexStringUsize.get : Index String Usize → String → Result (Option Usize) := Model.get

def IndexStringUsize.record_first (index : Index String Usize) (key : String) (value : Usize) :
    Result (Index String Usize) := do
  let (_, updated) ← Model.getOrInsert index key value
  .ok updated

end native_storage
