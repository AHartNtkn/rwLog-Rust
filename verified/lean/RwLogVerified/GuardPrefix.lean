import RwLogVerified.SourceCertificate
import RwLogVerified.StorageRead

/-! The native guard index records the most recent false and unresolved
guard in every prefix, using a one-based offset for each read. -/

namespace RwLogVerified.GuardPrefix

open Aeneas Aeneas.Std Result ControlFlow rwlog_certificate
open SourceCertificate (returnedBind)
open StorageRead (read_vec row_read)
open alloc.vec (Vec)

def DecisionAt (scope : ground.Scope) (i : Nat) (verdict : Option Bool) : Prop :=
  ∃ handle, scope.input.guards.val[i]? = some handle ∧ ground.guard scope handle = .ok verdict

private theorem DecisionAt.unique {scope : ground.Scope} {i : Nat} {first second : Option Bool}
    (one : DecisionAt scope i first) (two : DecisionAt scope i second) : first = second := by
  obtain ⟨a, position, checked⟩ := one
  obtain ⟨b, other, test⟩ := two
  obtain rfl := Option.some.inj (position.symm.trans other)
  exact Result.ok_injective (checked.symm.trans test)

structure Latest (scope : ground.Scope) (stop : Nat) (verdict : Option Bool) (offset : Nat) : Prop where
  inBounds : offset ≤ stop
  witness : offset ≠ 0 → DecisionAt scope (offset - 1) verdict
  maximal : ∀ i, i < stop → DecisionAt scope i verdict → i < offset

private theorem Latest.empty (scope : ground.Scope) (verdict : Option Bool) : Latest scope 0 verdict 0 :=
  ⟨le_rfl, fun h => (h rfl).elim, fun _ below _ => below⟩

private theorem Latest.record {scope : ground.Scope} {i : Nat} {verdict : Option Bool}
    (seen : DecisionAt scope i verdict) : Latest scope (i + 1) verdict (i + 1) :=
  ⟨le_rfl, fun _ => by simpa using seen, fun _ inside _ => inside⟩

private theorem Latest.keep {scope : ground.Scope} {i last : Nat} {verdict answer : Option Bool}
    (prior : Latest scope i verdict last) (seen : DecisionAt scope i answer) (different : answer ≠ verdict) :
    Latest scope (i + 1) verdict last := by
  refine ⟨by have := prior.inBounds; omega, prior.witness, ?_⟩
  intro j inside found
  by_cases same : j = i
  · subst j
    exact (different (seen.unique found)).elim
  · exact prior.maximal j (by omega) found

/-- A window contains the specified decision exactly when its start
precedes the most recent one-based offset at its end. -/
theorem Latest.in_window_iff {scope : ground.Scope} {start stop offset : Nat} {verdict : Option Bool}
    (known : Latest scope stop verdict offset) :
    start < offset ↔ ∃ i, start ≤ i ∧ i < stop ∧ DecisionAt scope i verdict := by
  constructor
  · intro inside
    exact ⟨offset - 1, by omega, by have := known.inBounds; omega,
      known.witness (by omega)⟩
  · rintro ⟨i, found, inside, decision⟩
    exact Nat.lt_of_le_of_lt found (known.maximal i inside decision)

private structure Built (scope : ground.Scope) (processed : Nat) (entries : List (Usize × Usize)) : Prop where
  length : entries.length = processed
  read : ∀ i f u, entries[i]? = some (f, u) →
    Latest scope (i + 1) (some false) f.val ∧ Latest scope (i + 1) none u.val
  total : ∀ i, i < processed → ∃ result, DecisionAt scope i result

private theorem Built.empty (scope : ground.Scope) : Built scope 0 [] :=
  ⟨rfl, by intros; simp_all, fun i inside => (Nat.not_lt_zero i inside).elim⟩

private theorem Built.append {scope : ground.Scope} {i : Nat} {entries : List (Usize × Usize)}
    {f u : Usize} {verdict : Option Bool}
    (prior : Built scope i entries) (new : DecisionAt scope i verdict)
    (falseAt : Latest scope (i + 1) (some false) f.val)
    (unresolvedAt : Latest scope (i + 1) none u.val) :
    Built scope (i + 1) (entries ++ [(f, u)]) := by
  refine ⟨by simp [prior.length], ?_, ?_⟩
  · intro j first unknown read
    by_cases earlier : j < entries.length
    · rw [List.getElem?_append_left earlier] at read
      exact prior.read j first unknown read
    · have inside := (List.getElem?_eq_some_iff.mp read).choose
      rw [List.length_append, prior.length] at inside
      simp only [List.length_singleton] at inside
      have atEnd : j = i := by have := prior.length; omega
      subst j
      rw [List.getElem?_append_right (by simpa using prior.length.le), prior.length, Nat.sub_self] at read
      have same : (f,u) = (first,unknown) := by simpa using read
      cases same
      exact ⟨falseAt, unresolvedAt⟩
  · intro j inside
    by_cases earlier : j < i
    · exact prior.total j earlier
    · have same : j = i := by omega
      exact ⟨verdict, same.symm ▸ new⟩

/-- The input guard positions and the automaton's index agree. -/
def IndexAt (scope : ground.Scope) : Prop :=
  Built scope scope.input.guards.val.length scope.automaton.guard_prefix.val

theorem IndexAt.lookup {scope : ground.Scope} (index : IndexAt scope) {i : Nat}
    (inside : i < scope.input.guards.val.length) :
    ∃ f u : Usize, scope.automaton.guard_prefix.val[i]? = some (f, u) ∧
      Latest scope (i + 1) (some false) f.val ∧ Latest scope (i + 1) none u.val := by
  have bounded : i < scope.automaton.guard_prefix.val.length := (Built.length index).symm ▸ inside
  cases found : scope.automaton.guard_prefix.val[i]'bounded with
  | mk f u =>
    have stored := (List.getElem?_eq_getElem bounded).trans (congrArg some found)
    exact ⟨f, u, stored, Built.read index i f u stored⟩

private theorem guard_set_prefix (scope : ground.Scope) (entries : Vec (Usize × Usize)) (handle : Usize) :
    ground.guard {scope with automaton := {scope.automaton with guard_prefix := entries}} handle =
      ground.guard scope handle := by
  simp only [ground.guard, ground.member, ground.sort_column, ground.source_state,
    ground.column_member]

private theorem Latest.set_prefix {scope : ground.Scope} {stop offset : Nat} {verdict : Option Bool}
    (known : Latest scope stop verdict offset) (entries : Vec (Usize × Usize)) :
    Latest {scope with automaton := {scope.automaton with guard_prefix := entries}} stop verdict offset := by
  refine ⟨known.inBounds, ?_, ?_⟩
  · intro positive
    simpa only [DecisionAt, guard_set_prefix] using known.witness positive
  · intro i before seen
    exact known.maximal i before (by simpa only [DecisionAt, guard_set_prefix] using seen)

private theorem install_index {scope : ground.Scope} {entries : Vec (Usize × Usize)}
    (checked : Built scope scope.input.guards.val.length entries.val) :
    IndexAt {scope with automaton := {scope.automaton with guard_prefix := entries}} := by
  refine ⟨checked.length, ?_, ?_⟩
  · intro i first unknown read
    obtain ⟨falseAt, unknownAt⟩ := checked.read i first unknown read
    exact ⟨falseAt.set_prefix entries, unknownAt.set_prefix entries⟩
  · intro i inside
    obtain ⟨verdict, tested⟩ := checked.total i inside
    exact ⟨verdict, by simpa only [DecisionAt, guard_set_prefix] using tested⟩

private theorem step_exact (scope : ground.Scope) {entries : Vec (Usize × Usize)}
    {lastFalse lastUnknown index : Usize}
    {tick : ControlFlow (Vec (Usize × Usize) × Usize × Usize × Usize) (Vec (Usize × Usize))}
    (before : index.val ≤ scope.input.guards.val.length)
    (known : Built scope index.val entries.val)
    (falseAt : Latest scope index.val (some false) lastFalse.val)
    (unknownAt : Latest scope index.val none lastUnknown.val)
    (called : ground.guard_prefix_loop.body scope.input scope.automaton entries lastFalse lastUnknown index =
      .ok tick) :
    (tick = .done entries ∧ index.val = scope.input.guards.val.length) ∨
      ∃ updated f u next, tick = .cont (updated, f, u, next) ∧ next.val = index.val + 1 ∧
        next.val ≤ scope.input.guards.val.length ∧ Built scope next.val updated.val ∧
        Latest scope next.val (some false) f.val ∧ Latest scope next.val none u.val := by
  unfold ground.guard_prefix_loop.body at called
  dsimp only at called
  split at called
  · rename_i active
    have inside : index.val < scope.input.guards.val.length := by scalar_tac
    obtain ⟨handle, read, tail⟩ := returnedBind called
    rw [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize] at read
    have stored := row_read read
    obtain ⟨next, advanced, tail⟩ := returnedBind tail
    have step := UScalar.add_equiv index 1#usize
    rw [advanced] at step
    have cursor : next.val = index.val + 1 := step.2.1
    obtain ⟨verdict, tested, tail⟩ := returnedBind tail
    have seen : DecisionAt scope index.val verdict := ⟨handle, stored, tested⟩
    obtain ⟨⟨f, u⟩, classified, tail⟩ := returnedBind tail
    have newest : Latest scope next.val (some false) f.val ∧ Latest scope next.val none u.val := by
      cases verdict with
      | none =>
        have positions : (lastFalse, next) = (f, u) := Result.ok_injective classified
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj positions
        rw [cursor]
        exact ⟨falseAt.keep seen (by decide), Latest.record seen⟩
      | some flag =>
        cases flag with
        | false =>
          have positions : (next, lastUnknown) = (f, u) := by simpa [bind_ok] using classified
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj positions
          rw [cursor]
          exact ⟨Latest.record seen, unknownAt.keep seen (by decide)⟩
        | true =>
          have positions : (lastFalse, lastUnknown) = (f, u) := by simpa [bind_ok] using classified
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj positions
          rw [cursor]
          exact ⟨falseAt.keep seen (by decide), unknownAt.keep seen (by decide)⟩
    obtain ⟨updated, pushed, moved⟩ := returnedBind tail
    have room : entries.val.length < Usize.max := by rw [known.length]; scalar_tac
    have appended := Vec.push_spec entries (f, u) room
    rw [pushed, WP.spec_ok] at appended
    have nextAt : Built scope next.val updated.val := by
      rw [appended, cursor]
      exact known.append seen (cursor ▸ newest.1) (cursor ▸ newest.2)
    exact .inr ⟨updated, f, u, next, (Result.ok_injective moved).symm, cursor, by omega, nextAt, newest⟩
  · exact .inl ⟨(Result.ok_injective called).symm, by scalar_tac⟩

private theorem loop_exact (scope : ground.Scope) {entries output : Vec (Usize × Usize)}
    {lastFalse lastUnknown index : Usize}
    (before : index.val ≤ scope.input.guards.val.length)
    (known : Built scope index.val entries.val)
    (falseAt : Latest scope index.val (some false) lastFalse.val)
    (unknownAt : Latest scope index.val none lastUnknown.val)
    (ran : ground.guard_prefix_loop scope.input scope.automaton entries lastFalse lastUnknown index =
      .ok output) : Built scope scope.input.guards.val.length output.val := by
  generalize rank : scope.input.guards.val.length - index.val = remaining
  induction remaining using Nat.strong_induction_on generalizing entries lastFalse lastUnknown index with
  | h remaining ih =>
    unfold ground.guard_prefix_loop at ran
    rw [loop.eq_1] at ran
    obtain ⟨tick, called, continued⟩ := returnedBind ran
    change ground.guard_prefix_loop.body scope.input scope.automaton entries lastFalse lastUnknown index =
      .ok tick at called
    rcases step_exact scope before known falseAt unknownAt called with
      ⟨rfl, stopped⟩ | ⟨updated, f, u, next, rfl, cursor, within, nextAt, fa, ua⟩
    · have same : entries = output := Result.ok_injective continued
      simpa only [same, stopped] using known
    · change ground.guard_prefix_loop scope.input scope.automaton updated f u next =
        .ok output at continued
      exact ih _ (by omega) within nextAt fa ua continued rfl

theorem guard_prefix_checked {scope : ground.Scope} {entries : Vec (Usize × Usize)}
    (run : ground.guard_prefix scope = .ok entries) :
    IndexAt {scope with automaton := {scope.automaton with guard_prefix := entries}} :=
  install_index (loop_exact scope (entries := Vec.new _) (index := 0#usize)
    (lastFalse := 0#usize) (lastUnknown := 0#usize)
    (Nat.zero_le _) (Built.empty scope) (Latest.empty scope (some false)) (Latest.empty scope none) run)

theorem empty_index {input : machine.Input} {automaton : ground.Automaton}
    (run : ground.empty input = .ok automaton) : IndexAt ⟨input, automaton⟩ := by
  unfold ground.empty at run
  obtain ⟨_, built, installed⟩ := returnedBind run
  obtain rfl := (Result.ok_injective installed).symm
  exact guard_prefix_checked built

theorem prepared_index {input : machine.Input} {declarations : Slice (Usize × rwlog_sorts.sort_input.SortDef)}
    {symbolCount : Usize} {certificate : rwlog_sorts.sort_wellformed.OwnedCertificate}
    {automaton : ground.Automaton}
    (run : ground.prepare input declarations symbolCount certificate = .ok automaton) :
    IndexAt ⟨input, automaton⟩ := by
  unfold ground.prepare at run
  obtain ⟨_, _, tail⟩ := returnedBind run
  obtain ⟨_, _, tail⟩ := returnedBind tail
  obtain ⟨_, _, tail⟩ := returnedBind tail
  obtain ⟨_, _, tail⟩ := returnedBind tail
  obtain ⟨_, _, tail⟩ := returnedBind tail
  obtain ⟨_, built, installed⟩ := returnedBind tail
  obtain rfl := (Result.ok_injective installed).symm
  exact guard_prefix_checked built

private theorem all_true {scope : ground.Scope} {start stop : Nat} (index : IndexAt scope)
    (bounded : stop ≤ scope.input.guards.val.length) {lastFalse lastUnknown : Nat}
    (falseAt : Latest scope stop (some false) lastFalse)
    (unknownAt : Latest scope stop none lastUnknown)
    (noFalse : ¬ start < lastFalse) (noUnknown : ¬ start < lastUnknown) :
    ∀ i, start ≤ i → i < stop → DecisionAt scope i (some true) := by
  intro i after before
  obtain ⟨verdict, decided⟩ := Built.total index i (before.trans_le bounded)
  cases verdict with
  | none => exact (noUnknown (unknownAt.in_window_iff.mpr ⟨i, after, before, decided⟩)).elim
  | some bit =>
    cases bit with
    | false => exact (noFalse (falseAt.in_window_iff.mpr ⟨i, after, before, decided⟩)).elim
    | true => exact decided

/-- A true result proves every guard in the window is true. A false
result identifies a false guard in the window. -/
theorem window_exact {scope : ground.Scope} {window : source.Window} {out : Bool}
    (index : IndexAt scope) (run : ground.guards_hold scope window = .ok (some out)) :
    (out = true ∧ ∀ i, window.first.val ≤ i → i < window.end.val →
      ∃ handle, scope.input.guards.val[i]? = some handle ∧ ground.guard scope handle = .ok (some true)) ∨
    (out = false ∧ ∃ i handle, window.first.val ≤ i ∧ i < window.end.val ∧
      scope.input.guards.val[i]? = some handle ∧ ground.guard scope handle = .ok (some false)) := by
  unfold ground.guards_hold at run
  split at run
  · simp at run
  dsimp only at run
  split at run
  · simp at run
  have bounded : window.end.val ≤ scope.input.guards.val.length := by scalar_tac
  split at run
  · rename_i empty
    refine .inl ⟨(Option.some.inj (Result.ok_injective run)).symm, ?_⟩
    intro i after before
    rw [empty] at after
    omega
  · obtain ⟨last, subtracted, tail⟩ := returnedBind run
    have minus := UScalar.sub_equiv window.end 1#usize
    rw [subtracted] at minus
    have stop : last.val + 1 = window.end.val := minus.2.1.symm
    rw [read_vec, bind_ok] at tail
    cases found : scope.automaton.guard_prefix.val[last.val]? with
    | none => simp [found] at tail
    | some pair =>
      obtain ⟨f, u⟩ := pair
      obtain ⟨falseAt, unknownAt⟩ := Built.read index last.val f u found
      rw [stop] at falseAt unknownAt
      simp only [found] at tail
      change (if window.first.val < f.val then ok (some false) else
        if window.first.val < u.val then ok none else ok (some true)) = ok (some out) at tail
      by_cases bad : window.first.val < f.val
      · rw [ite_eq_left bad] at tail
        have output := (Option.some.inj (Result.ok_injective tail)).symm
        obtain ⟨i, after, before, handle, read, test⟩ := falseAt.in_window_iff.mp bad
        exact .inr ⟨output, i, handle, after, before, read, test⟩
      · rw [ite_eq_right bad] at tail
        by_cases unknown : window.first.val < u.val
        · rw [ite_eq_left unknown] at tail
          simp at tail
        · rw [ite_eq_right unknown] at tail
          have output := (Option.some.inj (Result.ok_injective tail)).symm
          exact .inl ⟨output, all_true index bounded falseAt unknownAt bad unknown⟩

end RwLogVerified.GuardPrefix
