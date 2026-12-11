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

theorem finish_variable {Index : Type} (native : readback.AlphaIndex Index) (codes : Index → List Nat)
    (law : AlphaIndexAt native codes) {initial current : Index} (unique : (codes initial).Nodup)
    {before after : Slice Node} {bindings : Slice (Option View)}
    {original cursor : View} {hops : Nat} {slot dense result : Usize}
    (path : RootPath before bindings original hops cursor)
    (step : view.hop before bindings cursor = .ok (.Ok (.Ready (.Var slot))))
    (issued : readback.local_slot native initial slot = .ok (.Ok dense, current))
    (extension : PrefixAt before after)
    (interned : view.checks_interned after result (.Var dense) = .ok true) :
    Reifies after bindings (codes current) original result := by
  have assigned := local_slot_spec native codes law initial slot unique
  rw [issued, WP.spec_ok] at assigned
  exact finish_cached (RootPath.stable extension path)
    (.var (Readiness_stable extension (native_ready step)) assigned.1 (native_stored interned))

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
