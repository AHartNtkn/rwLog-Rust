module
public import RwlogValidation.SortStd
@[expose] public section

open Aeneas Aeneas.Std

/-- Cloning a Rust string preserves its contents. -/
@[rust_fun "alloc::string::{core::clone::Clone<alloc::string::String>}::clone"]
def alloc.string.String.Insts.CoreCloneClone.clone (value : String) : Result String :=
  .ok value

namespace rwlog.rwlog_sorts.sort_input

/-- The encoder receives the graph's existing ordered sort rows. The two
Lean extraction scopes assign different names to the same Rust SortDef. -/
def checkedView (source : Slice (Usize × rwlog_native_graph.rwlog_sorts.sort_input.SortDef)) :
    Slice (Usize × _root_.rwlog_sorts.sort_input.SortDef) :=
  Slice.from (source.val.map fun row => (row.1, ⟨row.2.cases, row.2.rest⟩)) (by scalar_tac)

def checkedObserver {O : Type _} (observer : InputObserver O) :
    _root_.rwlog_sorts.sort_input.InputObserver O :=
  ⟨observer.declaration, observer.constructor⟩

/-- Link to the separately extracted Rust sort encoder. Both observer
methods, all declaration fields, and the remaining work pass through the link. -/
@[rust_fun "rwlog_sorts::sort_input::encode"]
def encode {O : Type _} (observer : InputObserver O) (state : O)
    (source : Slice (Usize × rwlog_native_graph.rwlog_sorts.sort_input.SortDef))
    (symbolCount work : Usize) : Result ((core.result.Result Input InputError) × O × Usize) := do
  let (reply, next, remaining) ← _root_.rwlog_sorts.sort_input.encode
    (checkedObserver observer) state (checkedView source) symbolCount work
  match reply with
  | .Ok input =>
    .ok (.Ok ⟨input.declarations, input.case_count, input.exclusion_count, input.overflow_arity⟩,
      next, remaining)
  | .Err .Capacity => .ok (.Err .Capacity, next, remaining)
  | .Err .UnknownSymbol => .ok (.Err .UnknownSymbol, next, remaining)

end rwlog.rwlog_sorts.sort_input
