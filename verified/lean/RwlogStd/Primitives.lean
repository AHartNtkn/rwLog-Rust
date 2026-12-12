module
public import Aeneas
@[expose] public section

open Aeneas Aeneas.Std

@[rust_fun "alloc::vec::{core::default::Default<alloc::vec::Vec<@T>>}::default"]
def alloc.vec.Vec.Insts.CoreDefaultDefault.default
    (T : Type _) : Result (alloc.vec.Vec T) :=
  .ok (alloc.vec.Vec.new T)
