import RwLogAnswers.Readback

/-! Local live readback transitions. The stack retains the original view
and its current binding cursor. Memo hits reuse an earlier checked result. -/

namespace RwLogAnswers

open Aeneas Aeneas.Std Result rwlog_term rwlog_answers RwLog
open RwLogVerified.Runtime.Term

theorem RootPath.stable {before after : Slice Node} {bindings : Slice (Option View)}
    {start cursor : View} {hops : Nat} (extension : PrefixAt before after)
    (path : RootPath before bindings start hops cursor) :
    RootPath after bindings start hops cursor := by
  induction path with
  | root => exact .root
  | next _ edge ih => exact .next ih (Link_stable extension edge)

theorem finish_cached {nodes : Slice Node} {bindings : Slice (Option View)} {allocated : List Nat}
    {original cursor : View} {result : Usize} {hops : Nat}
    (path : RootPath nodes bindings original hops cursor)
    (cached : Reifies nodes bindings allocated cursor result) :
    Reifies nodes bindings allocated original result := by
  induction path with
  | root => exact cached
  | next _ edge ih => exact ih (.link edge cached)

private theorem native_link {nodes : Slice Node} {bindings : Slice (Option View)}
    {cursor next : View} (step : view.hop nodes bindings cursor = .ok (.Ok (.Link next))) :
    Link nodes bindings cursor next := by
  have checked := hop_spec nodes bindings cursor
  rw [step] at checked
  have observed := (WP.spec_ok _).mp checked
  exact observed

private theorem native_ready {nodes : Slice Node} {bindings : Slice (Option View)}
    {cursor : View} {head : Head} (step : view.hop nodes bindings cursor = .ok (.Ok (.Ready head))) :
    Ready nodes bindings cursor head := by
  have checked := hop_spec nodes bindings cursor
  rw [step] at checked
  have observed := (WP.spec_ok _).mp checked
  exact observed

private theorem native_stored {nodes : Slice Node} {id : Usize} {requested : Node}
    (checked : view.checks_interned nodes id requested = .ok true) :
    Stored nodes id requested := by
  have accepted := checks_interned_spec nodes id requested
  rw [checked] at accepted
  exact ((WP.spec_ok _).mp accepted).mp rfl

/-- The actual one-hop operation advances the held cursor without changing
the original view whose resolved value will be memoized. -/
theorem follow_link {nodes : Slice Node} {bindings : Slice (Option View)}
    {original cursor next : View} {hops : Nat} (path : RootPath nodes bindings original hops cursor)
    (step : view.hop nodes bindings cursor = .ok (.Ok (.Link next))) :
    RootPath nodes bindings original (hops + 1) next :=
  .next path (native_link step)

/-- The normalized free variable uses either its retained dense code or
the first free code issued by the actual native lookup decision. -/
inductive AlphaWrite (allocated : List Nat) (sourceSlot : Nat) :
    readback.Alpha → List Nat → Usize → Prop where
  | retained (slot : Usize) : AlphaWrite allocated sourceSlot (.Retained slot) allocated slot
  | fresh (slot : Usize) :
    AlphaWrite allocated sourceSlot (.Fresh slot) (allocated ++ [sourceSlot]) slot

theorem AlphaWrite.issued {allocated after : List Nat} {sourceSlot : Nat} {previous : Option Usize}
    {assigned dense : Usize} {choice : readback.Alpha}
    (count : assigned.val = allocated.length) (lookup : PreviousAt allocated sourceSlot previous)
    (step : readback.alpha previous assigned = .ok choice) (update : AlphaWrite allocated sourceSlot choice after dense) :
    after[dense.val]? = some sourceSlot := by
  have observed := alpha_allocates allocated sourceSlot previous assigned count lookup
  rw [step] at observed
  have known := (WP.spec_ok _).mp observed
  cases update with
  | retained _ => exact known
  | fresh _ => exact known.2.2.2

theorem finish_variable {before after : Slice Node} {bindings : Slice (Option View)}
    {allocated newCodes : List Nat} {original cursor : View} {hops : Nat}
    {slot dense result assigned : Usize} {previous : Option Usize} {choice : readback.Alpha}
    (path : RootPath before bindings original hops cursor)
    (step : view.hop before bindings cursor = .ok (.Ok (.Ready (.Var slot))))
    (count : assigned.val = allocated.length) (lookup : PreviousAt allocated slot.val previous)
    (alphaDecision : readback.alpha previous assigned = .ok choice)
    (update : AlphaWrite allocated slot.val choice newCodes dense)
    (extension : PrefixAt before after)
    (interned : view.checks_interned after result (.Var dense) = .ok true) :
    Reifies after bindings newCodes original result :=
  finish_cached (RootPath.stable extension path)
    (.var (Readiness_stable extension (native_ready step))
      (update.issued count lookup alphaDecision) (native_stored interned))

theorem finish_symbol {nodes : Slice Node} {bindings : Slice (Option View)} {allocated : List Nat}
    {original cursor : View} {hops : Nat} {code : Usize}
    (path : RootPath nodes bindings original hops cursor)
    (step : view.hop nodes bindings cursor = .ok (.Ok (.Ready (.Sym code)))) :
    Reifies nodes bindings allocated original cursor.term :=
  finish_cached path (.sym (native_ready step))

/-- Joining two completed child handles checks the application record
returned by the interner and preserves the path back to the original view. -/
theorem finish_application {before after : Slice Node} {bindings : Slice (Option View)} {allocated : List Nat}
    {original cursor left right : View} {hops : Nat} {l r result : Usize}
    (path : RootPath before bindings original hops cursor)
    (step : view.hop before bindings cursor = .ok (.Ok (.Ready (.App left right))))
    (extension : PrefixAt before after) (leftOutput : Reifies after bindings allocated left l)
    (rightOutput : Reifies after bindings allocated right r)
    (interned : view.checks_interned after result (.App l r) = .ok true) :
    Reifies after bindings allocated original result :=
  finish_cached (RootPath.stable extension path)
    (.app (Readiness_stable extension (native_ready step)) leftOutput rightOutput (native_stored interned))

end RwLogAnswers
