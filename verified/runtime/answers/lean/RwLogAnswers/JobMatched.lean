import RwLogAnswers.SolverFrame

/-! Connect native arena views at join columns, one-credit matching and
the actual moved binding vector to the checked readback of a joined row. -/

namespace RwLogAnswers

open Aeneas Aeneas.Std Result rwlog_term RwLog
open RwLogVerified.Runtime.Term

variable {M : Type} {members : M → Set View} {impl : unify.OccursMemo M}

def scopeView (offset : Usize) (id : ScopedId) : View :=
  ⟨id.2, if id.1 then offset else 0#usize⟩

def scopeEquation (offset : Usize) (eq : ScopedEquation) : Equation :=
  (scopeView offset eq.1, scopeView offset eq.2)

theorem scope_equations_at {nodes : Slice Node} {symbol : Nat → Sym} {width : Nat}
    (offset : Usize) (equations : List ScopedEquation) (left right : Usize → Pat)
    (read : ∀ eq ∈ equations,
      TermAt nodes symbol width (scopeView offset eq.1) (decodeScope left right eq.1) ∧
      TermAt nodes symbol width (scopeView offset eq.2) (decodeScope left right eq.2)) :
    EquationListAt nodes symbol width (equations.map (scopeEquation offset))
      (equations.map (decodeEquation left right)) := by
  induction equations with
  | nil => exact .nil
  | cons eq rest ih =>
    exact .cons (read eq (List.mem_cons_self ..)) (ih fun entry seen => read entry (List.mem_cons_of_mem _ seen))

theorem native_join_start (laws : MemoLaws impl members) {nodes : Slice Node} {symbol : Nat → Sym}
    (bindings : alloc.vec.Vec (Option View)) (equations : alloc.vec.Vec Equation)
    (empty : ∀ i, slot bindings.val i = none) (offset : Usize) (pairs : List ScopedEquation)
    (left right : Usize → Pat) (selected : equations.val = pairs.map (scopeEquation offset))
    (read : ∀ eq ∈ pairs,
      TermAt nodes symbol bindings.val.length (scopeView offset eq.1) (decodeScope left right eq.1) ∧
      TermAt nodes symbol bindings.val.length (scopeView offset eq.2) (decodeScope left right eq.2)) :
    unify.Unification.with_memo impl bindings equations ⦃ state =>
      SolverAt (members := members) nodes symbol (pairs.map (decodeEquation left right)) state ⦄ := by
  apply solver_start laws bindings equations empty
  rw [selected]
  exact scope_equations_at offset pairs left right read

theorem take_solved_spec (after : KernelState M) (remaining : Usize)
    (reported : StatusAt .Solved after.phase remaining) :
    unify.take_solved_bindings impl after ⦃ moved => moved = some after.bindings ⦄ := by
  have done : after.phase = .Done .Solved := by
    cases phase : after.phase with
    | Done status =>
      have same : unify.Status.Solved = status := by simpa only [StatusAt, phase] using reported
      exact congrArg unify.Phase.Done same.symm
    | Pending | Left | Right | Occurs => simp [StatusAt, phase] at reported
  rw [unify.take_solved_bindings, unify.Unification.into_bindings, done]
  exact (WP.spec_ok _).mpr rfl

/-- The final native step certifies the moved delayed environment as a
most-general solution of the very equations admitted when the job began. -/
theorem solver_moved_exact (laws : MemoLaws impl members) {original nodes : Slice Node} {symbol : Nat → Sym} {source : Eqns Nat}
    (injective : Function.Injective symbol) {start current after : KernelState M}
    (visits : SolverVisits (impl := impl) original start nodes current) (initial : SolverAt (members := members) original symbol source start)
    (room : Room current (1#usize)) {remaining : Usize}
    (observed : unify.Unification.resume impl current nodes (1#usize) = .ok (.Solved, after, remaining)) :
    unify.take_solved_bindings impl after ⦃ moved => ∃ bindings : alloc.vec.Vec (Option View),
      moved = some bindings ∧ ∃ θ,
      Model nodes symbol bindings.val.length bindings.val θ ∧ source.Unifies θ ∧
        ∀ {W : Type} (σ : Nat → RwLog.Term W), source.Unifies σ → ∀ v, (θ v).bind σ = σ v ⦄ := by
  have final := (SolverPauses.refl (impl := impl) current).decide laws injective (visits.held laws injective initial) room observed
  apply WP.spec_mono (take_solved_spec (impl := impl) after remaining final.statusAt)
  intro moved native
  exact ⟨after.bindings, native, final.decision⟩

/-- Sound success and exact failure of the live joining match stage now
follow from native observations, without assuming a solver specification. -/
theorem joined_readback_exact (laws : MemoLaws impl members) (sorts : Sorts) (left right : Row) (width : Nat)
    (external : Assignment) {nativeLeft nativeRight : List NativeColumn}
    {columns : List ScopedColumn} {eqs : List ScopedEquation}
    (decodeLeft decodeRight : Usize → Pat) (leftScope : left.Supported (· < width))
    (leftRead : nativeLeft.map (decodeColumn decodeLeft) = left.columns)
    (rightRead : nativeRight.map (decodeColumn decodeRight) = (right.rename (width + ·)).columns)
    (ordering : MergeTrace nativeLeft nativeRight columns eqs)
    {original nodes readNodes : Slice Node} {symbol : Nat → Sym} {start current after : KernelState M}
    (injective : Function.Injective symbol) (visits : SolverVisits (impl := impl) original start nodes current)
    (initial : SolverAt (members := members) original symbol (mergeDraft left right width columns eqs decodeLeft decodeRight).equations start)
    (room : Room current (1#usize)) {remaining : Usize}
    (matchStep : unify.Unification.resume impl current nodes (1#usize) = .ok (.Solved, after, remaining))
    {bindings : alloc.vec.Vec (Option View)} (take : unify.take_solved_bindings impl after = .ok (some bindings))
    (extension : PrefixAt nodes readNodes) {allocated : List Nat} {output : Row} (unique : allocated.Nodup)
    (readback : RowReadbackAt readNodes bindings.deref allocated symbol
      (mergeDraft left right width columns eqs decodeLeft decodeRight).toRow output) :
    output.Valid sorts external ↔ left.Valid sorts external ∧ right.Valid sorts external := by
  have moved := solver_moved_exact laws injective visits initial room matchStep
  rw [take] at moved
  have accepted := (WP.spec_ok _).mp moved
  obtain ⟨stored, same, θ, modeled, sound, principal⟩ := accepted
  obtain rfl := Option.some.inj same
  have modelAtReadback : Model readNodes symbol bindings.deref.val.length bindings.deref.val θ := by
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using model_stable extension modeled
  exact join_job_exact sorts left right width external decodeLeft decodeRight leftScope leftRead rightRead
    ordering readback unique modelAtReadback sound principal

theorem joined_refutation_exact (laws : MemoLaws impl members) (sorts : Sorts) (left right : Row) (width : Nat)
    (external : Assignment) {nativeLeft nativeRight : List NativeColumn}
    {columns : List ScopedColumn} {eqs : List ScopedEquation}
    (decodeLeft decodeRight : Usize → Pat) (leftScope : left.Supported (· < width))
    (leftRead : nativeLeft.map (decodeColumn decodeLeft) = left.columns)
    (rightRead : nativeRight.map (decodeColumn decodeRight) = (right.rename (width + ·)).columns)
    (ordering : MergeTrace nativeLeft nativeRight columns eqs)
    {original nodes : Slice Node} {symbol : Nat → Sym} {start current after : KernelState M}
    (injective : Function.Injective symbol) (visits : SolverVisits (impl := impl) original start nodes current)
    (initial : SolverAt (members := members) original symbol (mergeDraft left right width columns eqs decodeLeft decodeRight).equations start)
    (room : Room current (1#usize)) {remaining : Usize}
    (matchStep : unify.Unification.resume impl current nodes (1#usize) = .ok (.NoSolution, after, remaining)) :
    ¬ (left.Valid sorts external ∧ right.Valid sorts external) := by
  have merged := ordering.decoded decodeLeft decodeRight
  rw [leftRead, rightRead] at merged
  have absent := solver_refutes_draft laws injective (SolverPauses.refl (impl := impl) current)
    (visits.held laws injective initial) room matchStep sorts external
  exact fun found => absent ((join_exact sorts left right width external leftScope _ _ merged).mpr found)

end RwLogAnswers
