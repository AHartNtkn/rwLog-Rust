import RwLogAnswers.ReadbackStep

/-! Readback memo entries retain the checked interpretation of their views
as the shared arena and local dictionary grow. -/

namespace RwLogAnswers

open Aeneas Aeneas.Std RwLog
open RwLogVerified.Runtime.Term

def MemoAt (nodes : Slice Node) (bindings : Slice (Option View)) (allocated : List Nat)
    (find : View → Option Usize) : Prop :=
  ∀ key id, find key = some id → Reifies nodes bindings allocated key id

theorem MemoAt.stable {before after : Slice Node} {bindings : Slice (Option View)} {allocated : List Nat}
    {find : View → Option Usize} (known : MemoAt before bindings allocated find)
    (extension : PrefixAt before after) (newCodes : List Nat) :
    MemoAt after bindings (allocated ++ newCodes) find :=
  fun key id loaded => (known key id loaded).stable extension newCodes

/-- The runtime visits a held resolved view or uses its memo hit. Either
way, the retained root path lifts it to the originally requested view. -/
theorem MemoAt.hit {nodes : Slice Node} {bindings : Slice (Option View)} {allocated : List Nat}
    {find : View → Option Usize} (known : MemoAt nodes bindings allocated find)
    {original cursor : View} {hops : Nat} {id : Usize}
    (path : RootPath nodes bindings original hops cursor) (loaded : find cursor = some id) :
    Reifies nodes bindings allocated original id :=
  finish_cached path (known cursor id loaded)

noncomputable def insertMemo (find : View → Option Usize) (key : View) (id : Usize) : View → Option Usize := by
  classical
  exact fun queried => if queried = key then some id else find queried

theorem MemoAt.save {nodes : Slice Node} {bindings : Slice (Option View)} {allocated : List Nat}
    {find : View → Option Usize} (known : MemoAt nodes bindings allocated find)
    {key : View} {id : Usize} (observed : Reifies nodes bindings allocated key id) :
    MemoAt nodes bindings allocated (insertMemo find key id) := by
  intro queried output loaded
  classical
  by_cases same : queried = key
  · subst queried
    have equal : id = output := Option.some.inj (by simpa [insertMemo] using loaded)
    exact equal ▸ observed
  · exact known queried output (by simpa [insertMemo, same] using loaded)

/-- Storing the resolved and original views under the same result needs no
duplicate readback. Both future lookups retain the recorded interpretation. -/
theorem MemoAt.save_pair {nodes : Slice Node} {bindings : Slice (Option View)} {allocated : List Nat}
    {find : View → Option Usize} (known : MemoAt nodes bindings allocated find)
    {original resolved : View} {id : Usize} {hops : Nat}
    (path : RootPath nodes bindings original hops resolved)
    (observed : Reifies nodes bindings allocated resolved id) :
    MemoAt nodes bindings allocated (insertMemo (insertMemo find resolved id) original id) :=
  (known.save observed).save (finish_cached path observed)

end RwLogAnswers
