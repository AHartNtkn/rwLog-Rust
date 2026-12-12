module
public import Aeneas

@[expose] public section
open Aeneas Aeneas.Std Result

/-- The UTF-8 view of Rust's owned string. The error covers Lean strings
outside the capacity of a Rust slice. -/
def spellingBytes (spelling : String) : List U8 :=
  spelling.toByteArray.data.toList.map (fun byte => ⟨byte.toBitVec⟩)

@[rust_fun "alloc::string::{alloc::string::String}::as_bytes"]
def alloc.string.String.as_bytes (spelling : String) : Result (Slice U8) :=
  if bounded : (spellingBytes spelling).length ≤ Usize.max then
    .ok (Slice.from (spellingBytes spelling) bounded)
  else
    .fail .maximumSizeExceeded
