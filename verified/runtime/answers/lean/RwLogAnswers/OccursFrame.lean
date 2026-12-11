import RwLogAnswers.NativeOccursBudget

/-! Flat Rust Visit/Finish frames refine the ranked depth-first cursor.
Memo erasure begins only after all Visit and Finish work has finished. -/

namespace RwLogAnswers.OccursBudget

open Aeneas Aeneas.Std rwlog_term RwLog
open RwLogVerified.Runtime.Term

noncomputable section

local instance : DecidableEq View := Classical.decEq _

def Cursor.frames (cursor : Cursor View) : List ScanFrame :=
  cursor.todo.map unify.ScanFrame.Visit ++ cursor.ancestors.flatMap (fun (key, rest) =>
    unify.ScanFrame.Finish key :: rest.map unify.ScanFrame.Visit)

structure CursorAt (stack : List ScanFrame) (memo : Set View) (cursor : Cursor View) : Prop where
  stackAt : stack.reverse = cursor.frames
  memoAt : memo = ↑cursor.remembered

private theorem view_pending {todo : List View} {parents : List (View × List View)} {memo : Finset View}
    {key : View} {stack : List ScanFrame} (known : CursorAt (stack ++ [.Visit key]) ↑memo ⟨todo, parents, memo⟩) :
    ∃ rest, todo = key :: rest ∧ stack.reverse = (Cursor.mk rest parents memo).frames := by
  have queue := known.stackAt
  simp only [Cursor.frames, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append] at queue
  cases todo with
  | nil =>
    cases parents with
    | nil => simp at queue
    | cons frame parents => simp [List.flatMap_cons] at queue
  | cons candidate rest =>
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at queue
    exact ⟨rest, congrArg (· :: rest) (unify.ScanFrame.Visit.inj queue.1).symm, queue.2⟩

private theorem view_finishing {todo : List View} {parents : List (View × List View)} {memo : Finset View}
    {key : View} {stack : List ScanFrame} (known : CursorAt (stack ++ [.Finish key]) ↑memo ⟨todo, parents, memo⟩) :
    ∃ rest ancestors, todo = [] ∧ parents = (key, rest) :: ancestors ∧
      stack.reverse = (Cursor.mk rest ancestors memo).frames := by
  have queue := known.stackAt
  simp only [Cursor.frames, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append] at queue
  cases todo with
  | cons candidate rest => simp at queue
  | nil =>
    cases parents with
    | nil => simp at queue
    | cons frame parents =>
      simp only [List.map_nil, List.nil_append, List.flatMap_cons, List.cons_append, List.cons.injEq] at queue
      exact ⟨frame.2, parents, rfl, by rw [unify.ScanFrame.Finish.inj queue.1], queue.2⟩

private theorem view_empty {cursor : Cursor View} (empty : cursor.frames = []) :
    cursor.todo = [] ∧ cursor.ancestors = [] := by
  obtain ⟨todo, parents, memo⟩ := cursor
  cases todo with
  | cons candidate rest => simp [Cursor.frames] at empty
  | nil =>
    cases parents with
    | cons frame parents => simp [Cursor.frames, List.flatMap_cons] at empty
    | nil => exact ⟨rfl, rfl⟩

private theorem cursor_enter (tail : List ScanFrame) (key : View) (todo children : List View)
    (ancestors : List (View × List View)) (memo : Finset View)
    (previous : tail.reverse = (Cursor.mk todo ancestors memo).frames) :
    (tail ++ [unify.ScanFrame.Finish key] ++ (children.map unify.ScanFrame.Visit).reverse).reverse =
      (Cursor.mk children ((key, todo) :: ancestors) memo).frames := by
  simp [Cursor.frames, List.reverse_append, previous, List.append_assoc]

inductive CursorStep (allowed : Finset View) (rank : View → Nat) : Cursor View → Cursor View → Prop where
  | process {before after : Cursor View} : Visit allowed rank before after → CursorStep allowed rank before after
  | drain {memo : Finset View} {key : View} : key ∈ memo →
      CursorStep allowed rank ⟨[], [], memo⟩ ⟨[], [], memo.erase key⟩

/-- An actual pending scan transition consumes one represented stack item
or removes one remembered key after the stack has drained. -/
theorem ScanReceipt.charge {nodes : Slice Node} {env : Slice (Option View)} {symbol : Nat → Sym}
    {target : Usize} {rhs : View} {stack updated : List ScanFrame} {memo changed : Set View}
    {cursor : Cursor View} {allowed : Finset View} {rank : View → Nat}
    (raw : ScanReceipt nodes env target rhs stack memo (.Occurs target rhs) updated changed)
    (ranked : ∀ v ∈ allowed, ViewRank nodes symbol env v (rank v))
    (hopClosed : ∀ key next, key ∈ allowed → Link nodes env key next → next ∈ allowed)
    (appClosed : ∀ key left right, key ∈ allowed → HeadAt nodes env.val.length key (.App left right) →
      left ∈ allowed ∧ right ∈ allowed)
    (permitted : ∀ v, (.Visit v : ScanFrame) ∈ stack → v ∈ allowed)
    (known : CursorAt stack memo cursor) :
    ∃ next, CursorAt updated changed next ∧ CursorStep allowed rank cursor next := by
  obtain ⟨todo, parents, remembered⟩ := cursor
  have memo_eq := known.memoAt
  subst memo
  cases raw with
  | @hit tail _ key seen =>
    obtain ⟨rest, rfl, stacked⟩ := view_pending known
    exact ⟨⟨rest, parents, remembered⟩, ⟨stacked, rfl⟩, .process (.hit seen)⟩
  | @leaf tail _ key unseen =>
    obtain ⟨rest, rfl, stacked⟩ := view_pending known
    have admitted := permitted key (by simp)
    exact ⟨⟨rest, parents, insert key remembered⟩, ⟨stacked, by simp⟩, .process (.leaf admitted unseen)⟩
  | @link tail _ key next unseen edge =>
    obtain ⟨rest, rfl, stacked⟩ := view_pending known
    have admitted := permitted key (by simp)
    obtain ⟨lower, decreases, rankedNext⟩ := (ranked key admitted).hop_lt edge
    have admittedNext := hopClosed key next admitted edge
    have decreases' : rank next < rank key := rankedNext.unique (ranked next admittedNext) ▸ decreases
    have queued := cursor_enter tail key rest [next] parents remembered stacked
    refine ⟨⟨[next], (key, rest) :: parents, remembered⟩, ⟨?_, rfl⟩, .process (.enter admitted unseen (by simp) ?_)⟩
    · simpa [List.append_assoc] using queued
    · intro child queuedChild
      obtain rfl := List.mem_singleton.mp queuedChild
      exact decreases'
  | @application tail _ key left right unseen head =>
    obtain ⟨rest, rfl, stacked⟩ := view_pending known
    have admitted := permitted key (by simp)
    obtain ⟨⟨l, dl, atL⟩, ⟨r, dr, atR⟩⟩ := (ranked key admitted).app_lt head
    obtain ⟨admittedLeft, admittedRight⟩ := appClosed key left right admitted head
    have queued := cursor_enter tail key rest [left, right] parents remembered stacked
    refine ⟨⟨[left, right], (key, rest) :: parents, remembered⟩, ⟨?_, rfl⟩, .process (.enter admitted unseen (by simp) ?_)⟩
    · simpa [List.append_assoc] using queued
    · intro child queuedChild
      rcases List.mem_cons.mp queuedChild with rfl | there
      · exact atL.unique (ranked child admittedLeft) ▸ dl
      · obtain rfl := List.mem_singleton.mp there
        exact atR.unique (ranked child admittedRight) ▸ dr
  | @finish tail _ key =>
    obtain ⟨rest, ancestors, rfl, rfl, stacked⟩ := view_finishing known
    exact ⟨⟨rest, ancestors, insert key remembered⟩, ⟨stacked, by simp⟩, .process .finish⟩
  | @erase _ key seen =>
    have ⟨emptyTodo, emptyParents⟩ := view_empty known.stackAt.symm
    change todo = [] at emptyTodo
    change parents = [] at emptyParents
    subst todo parents
    refine ⟨⟨[], [], remembered.erase key⟩, ⟨rfl, ?_⟩, .drain seen⟩
    rw [Finset.coe_erase]

end

end RwLogAnswers.OccursBudget
