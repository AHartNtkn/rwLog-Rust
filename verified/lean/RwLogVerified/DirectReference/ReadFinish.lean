import RwLogVerified.DirectReference.ReadWork
import RwLogVerified.DirectReference.GuardCursor

/-! Finite term reification and its faithful service inside the actual row
reader. Work is counted in native credits, including every scan probe. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open Runtime.Term (View Node)

inductive ReifierRun (ctx : ReadContext) (initial : readback.Reifier) (initialNodes : alloc.vec.Vec Node) :
    Nat → readback.Reifier → alloc.vec.Vec Node → Prop where
  | root : ReifierRun ctx initial initialNodes 0 initial initialNodes
  | step {n before nodes after recent} :
      ReifierRun ctx initial initialNodes n before nodes →
      before.step ctx.scope ctx.source nodes = .ok (.Pending, after, recent) →
      ReifierRun ctx initial initialNodes (n + 1) after recent

theorem NamesKept.trans {a b c : List Usize} (ab : NamesKept a b) (bc : NamesKept b c) :
    NamesKept a c := fun i nameAt stored => bc i nameAt (ab i nameAt stored)

/-- A typed request with room at its actual reachable states reifies in
finitely many native steps, returning the exact requested term. -/
theorem reifier_finishes (ctx : ReadContext) (rank : View → Nat) (order : ReadOrder ctx rank)
    (start : readback.Reifier) (initial : alloc.vec.Vec Node) (target : Pat) (well : ctx.Well)
    (entry : ReifierAt ctx start initial.deref target)
    (space : ∀ n current nodes, ReifierRun ctx start initial n current nodes → TermRoom current nodes) :
    ∃ n current nodes handle final recent,
      ReifierRun ctx start initial n current nodes ∧
      current.step ctx.scope ctx.source nodes = .ok (.Ready handle, final, recent) ∧
      ReifierObservation ctx start initial.deref target (.Ready handle) final recent.deref := by
  let Claim (bound : Nat × Nat) := ∀ n current nodes,
    readWork rank current = bound → ReifierRun ctx start initial n current nodes →
    ReifierAt ctx current nodes.deref target → Keeps initial.deref nodes.deref →
    NamesKept start.names.val current.names.val →
    ∃ n current nodes handle final recent,
      ReifierRun ctx start initial n current nodes ∧
      current.step ctx.scope ctx.source nodes = .ok (.Ready handle, final, recent) ∧
      ReifierObservation ctx start initial.deref target (.Ready handle) final recent.deref
  have finite : ∀ bound, Claim bound := by
    intro bound
    refine read_less_wellFounded.induction bound ?_
    intro limit ih n current nodes weight run represented arena alpha
    have room := space n current nodes run
    obtain ⟨⟨event, after, recent⟩, exactStep, semantic, less⟩ :=
      read_result (WP.spec_and (reifier_step_spec ctx current nodes target well represented room)
        (reifier_work_decreases ctx rank order current nodes target represented room))
    cases event with
    | Malformed => exact semantic.2.2.elim
    | Ready handle =>
      exact ⟨n, current, nodes, handle, after, recent, run, exactStep,
        arena.trans semantic.1, alpha.trans semantic.2.1, semantic.2.2⟩
    | Pending =>
      have lower := less rfl
      rw [weight] at lower
      exact ih _ lower (n + 1) after recent rfl (run.step exactStep) semantic.2.2
        (arena.trans semantic.1) (alpha.trans semantic.2.1)
  exact finite _ 0 start initial rfl .root entry (.refl _) (.refl _)

private theorem running_pending (ctx : ReadContext) (input : machine.Input) (reader : readback.Readback)
    (nodes recent : alloc.vec.Vec Node) (guards : alloc.vec.Vec Usize) (after : readback.Reifier)
    (source : input.terms.deref = ctx.source) (scope : reader.scope = ctx.scope)
    (running : reader.running = true) (idle : reader.append_guard = none) (active : RootInside reader)
    (taken : reader.reifier.step ctx.scope ctx.source nodes = .ok (.Pending, after, recent)) :
    reader.step input nodes guards = .ok (.Pending, { reader with reifier := after }, recent, guards) := by
  rw [← scope, ← source] at taken
  cases root : reader.root
  case Done => simp [RootInside, root] at active
  all_goals
    simp only [RootInside, root] at active
    simp only [readback.Readback.step, idle, root, running, ite_true, taken, bind_ok]
    try rw [ite_eq_right (ne_of_lt active)]
    simp [*]

private theorem reifier_run_lift {ctx : ReadContext} {input : machine.Input} {reader : readback.Readback}
    {nodes recent : alloc.vec.Vec Node} {guards : alloc.vec.Vec Usize}
    {n : Nat} {reifier : readback.Reifier}
    (source : input.terms.deref = ctx.source) (scope : reader.scope = ctx.scope)
    (running : reader.running = true) (idle : reader.append_guard = none) (active : RootInside reader)
    (trace : ReifierRun ctx reader.reifier nodes n reifier recent) :
    ReadRun input reader nodes guards n { reader with reifier } recent guards := by
  induction trace with
  | root =>
    have identity : { reader with reifier := reader.reifier } = reader := by cases reader; rfl
    rw [identity]
    exact .root _ _ _
  | @step _ before nativeNodes after recent _ physical ih =>
    exact ih.step (running_pending ctx input { reader with reifier := before } nativeNodes recent guards after
      source scope running idle active physical)

private theorem running_ready (ctx : ReadContext) (input : machine.Input) (reader : readback.Readback)
    (nodes recent : alloc.vec.Vec Node) (guards : alloc.vec.Vec Usize) (after : readback.Reifier) (id : Usize)
    (source : input.terms.deref = ctx.source) (scope : reader.scope = ctx.scope)
    (running : reader.running = true) (idle : reader.append_guard = none) (active : RootInside reader)
    (taken : reader.reifier.step ctx.scope ctx.source nodes = .ok (.Ready id, after, recent)) :
    reader.step input nodes guards ⦃ event finished kept records =>
      event = .Pending ∧ finished.reifier = after ∧ kept = recent ∧ records = guards ∧
      FinishRoot reader after id finished ⦄ := by
  rw [← scope, ← source] at taken
  cases root : reader.root
  case Done => simp [RootInside, root] at active
  all_goals
    simp only [RootInside, root] at active
    simp only [readback.Readback.step, idle, root, running, ite_true, taken, bind_ok]
    try rw [ite_eq_right (ne_of_lt active)]
    try (solve | simp [WP.spec_ok, FinishRoot, root, idle])
  all_goals
    rename_i index
    step with UScalar.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, moved⟩
    rw [FinishRoot, root]
    exact ⟨next, moved, rfl⟩

private theorem finish_reifier_change (before : readback.Readback) (current : readback.Reifier)
    (after : readback.Readback) (termId : Usize) :
    FinishRoot { before with reifier := current } after.reifier termId after →
      FinishRoot before after.reifier termId after := by
  cases before
  rename_i old scope left right first second root running guard row
  cases root <;> intro h <;> exact h

/-- A live row root completes in finitely many actual row-reader steps. In
the guard case the returned state carries its native duplicate obligation. -/
theorem running_root_finishes (ctx : ReadContext) (input : machine.Input) (reader : readback.Readback)
    (nodes : alloc.vec.Vec Node) (guards : alloc.vec.Vec Usize) (target : Pat)
    (rank : View → Nat) (order : ReadOrder ctx rank) (well : ctx.Well)
    (source : input.terms.deref = ctx.source) (scope : reader.scope = ctx.scope)
    (running : reader.running = true) (idle : reader.append_guard = none) (active : RootInside reader)
    (known : ReifierAt ctx reader.reifier nodes.deref target)
    (space : ∀ n current recent, ReadRun input reader nodes guards n { reader with reifier := current } recent guards →
      TermRoom current recent) :
    ∃ n after recent id, ReadRun input reader nodes guards n after recent guards ∧
      FinishRoot reader after.reifier id after ∧
      ReifierObservation ctx reader.reifier nodes.deref target (.Ready id) after.reifier recent.deref := by
  have room : ∀ n reifier recent, ReifierRun ctx reader.reifier nodes n reifier recent → TermRoom reifier recent :=
    fun n reifier recent run => space n reifier recent (reifier_run_lift source scope running idle active run)
  obtain ⟨n, current, stored, id, final, recent, run, ready, meaning⟩ :=
    reifier_finishes ctx rank order reader.reifier nodes target well known room
  have lift := reifier_run_lift (guards := guards) source scope running idle active run
  let physical := { reader with reifier := current }
  have emits := running_ready ctx input physical stored recent guards final id source scope running idle active ready
  obtain ⟨⟨event, after, retainedNodes, retainedGuards⟩, taken, reported, storage, sameNodes, sameGuards, position⟩ :=
    read_result emits
  subst event
  subst retainedNodes
  subst retainedGuards
  subst final
  exact ⟨n + 1, after, recent, id, lift.step taken, finish_reifier_change reader current after id position, meaning⟩

end RwLogVerified.DirectReference
