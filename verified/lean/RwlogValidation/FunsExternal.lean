module
public import RwlogValidation.SortStd
@[expose] public section

open Aeneas Std

/-- Cloning a Rust string preserves its contents. -/
@[rust_fun "alloc::string::{core::clone::Clone<alloc::string::String>}::clone"]
def alloc.string.String.Insts.CoreCloneClone.clone (value : String) : Result String :=
  .ok value
