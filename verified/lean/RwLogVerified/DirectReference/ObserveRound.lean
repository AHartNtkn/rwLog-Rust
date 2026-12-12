import RwLogVerified.Gate

/-! Finite observation and restart on the actual protected lane. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result rwlog_certificate RwLog
open RwLog.Optimized.EpochNormalize

private theorem unread_cons {values : List machine.Product} {first stop : Nat} {head : machine.Product}
    (read : values[first]? = some head) (inside : first < stop) :
    window values first stop = head :: window values (first + 1) stop := by
  obtain ⟨bounded, selected⟩ := List.getElem?_eq_some_iff.mp read
  unfold window
  rw [List.drop_eq_getElem_cons bounded, selected,
    show stop - first = stop - (first + 1) + 1 by omega, List.take_succ_cons]

private theorem empty_unread {values : List machine.Product} {first stop : Nat} (endOfRange : stop ≤ first) :
    window values first stop = [] := by
  simp [window, Nat.sub_eq_zero_of_le endOfRange]

/-- An observed round either closes at the pinned final flag or installs
the next pinned normalization obligation on the same input and row arena. -/
structure RoundExit (P : Program) (tape : source.SourceTape) (row : Usize → Span → Prop)
    (query : SourceCertificate.RawExpr) (before after : machine.Reference)
    (status : gate.Status) (closed : Bool) : Prop where
  keeps_input : after.input = before.input
  keeps_nodes : after.nodes = before.nodes
  keeps_guards : after.guards = before.guards
  keeps_rows : after.rows = before.rows
  result : if closed then status = .Complete ∧ after.phase = .Complete
    else status = .Pending ∧ after.depth.val = before.depth.val + 1 ∧
      Normalizing P tape row after (normalize P after.depth.val false (sourceRel query))

/-- Every remaining observation is a finite native step. This reaches the
next round or completes without depending on another evaluation policy. -/
theorem finish_emitting (P : Program) (tape : source.SourceTape) (row : Usize → Span → Prop)
    {query : SourceCertificate.RawExpr} {before : machine.Reference} {start : Nat}
    {range : machine.Range} {closed : Bool} {past : List Usize}
    (known : EmittingPrefix before start range closed past)
    (root : SourceCertificate.ExprAt tape before.input.root query)
    (values : before.values.val = [])
    (nextDepthRoom : before.depth.val + 1 ≤ Usize.max) :
    ∃ after status, Gate.ReferenceRun before (range.end.val - range.first.val + 1)
      ((window before.products.val range.first.val range.end.val).filterMap emission) status after ∧
      RoundExit P tape row query before after status (allClosed (window before.products.val start range.end.val)) := by
  generalize rankAt : range.end.val - range.first.val = rank
  induction rank using Nat.strong_induction_on generalizing before range closed past with
  | h rank ih =>
    rw [← rankAt]
    obtain ⟨⟨event, after⟩, step, observed⟩ := Gate.result_witness
      (step_emitting_spec before range closed known.phase known.inTape (by
        simp [known.framesEmpty]
        scalar_tac))
    cases observed with
    | @row id next read inside advance =>
      have later := known.observe (EmitTransition.row read inside advance)
      obtain ⟨cursor, flag, advanced, retained, seen⟩ := later
      have shorter : cursor.end.val - cursor.first.val < rank := by
        rw [retained, advanced]
        omega
      obtain ⟨final, status, run, outgoing⟩ := ih _ shorter seen root values nextDepthRoom rfl
      refine ⟨final, status, ?_, ?_⟩
      · rw [retained, advanced] at run
        rw [unread_cons read inside, List.filterMap_cons]
        simp only [emission]
        rw [show range.end.val - range.first.val + 1 =
          range.end.val - (range.first.val + 1) + 1 + 1 by omega]
        exact .emit step run
      · refine ⟨outgoing.keeps_input, outgoing.keeps_nodes, outgoing.keeps_guards, outgoing.keeps_rows, ?_⟩
        simpa only [retained] using outgoing.result
    | @openProduct lhs rhs next read inside advance =>
      have later := known.observe (EmitTransition.openProduct read inside advance)
      rcases later with ⟨cursor, advanced, retained, seen⟩ | exhausted
      · have shorter : cursor.end.val - cursor.first.val < rank := by
          rw [retained, advanced]
          omega
        obtain ⟨final, status, run, outgoing⟩ := ih _ shorter seen root values nextDepthRoom rfl
        refine ⟨final, status, ?_, ?_⟩
        · rw [retained, advanced] at run
          rw [unread_cons read inside, List.filterMap_cons]
          simp only [emission]
          rw [show range.end.val - range.first.val + 1 =
            range.end.val - (range.first.val + 1) + 1 + 1 by omega]
          exact .pending step run
        · refine ⟨outgoing.keeps_input, outgoing.keeps_nodes, outgoing.keeps_guards, outgoing.keeps_rows, ?_⟩
          simpa only [retained] using outgoing.result
      · have equal := congrArg (fun i : Usize => i.val) exhausted.1
        omega
    | complete exhausted all =>
      have observed := known.observe (EmitTransition.complete exhausted all)
      have empty := empty_unread (values := before.products.val) exhausted
      rw [empty, List.filterMap_nil, Nat.sub_eq_zero_of_le exhausted, Nat.zero_add]
      exact ⟨_, .Complete, .complete step, ⟨rfl, rfl, rfl, rfl, by simp [observed.2.1]⟩⟩
    | @nextRound depth products frames exhausted openProduct advance cleared restart =>
      have observed := known.observe (EmitTransition.nextRound exhausted openProduct advance cleared restart)
      rcases observed with ⟨_, _, _, impossible⟩ | ⟨_, actualFlag, _, _, _, restarted, _⟩
      · have phase := impossible.phase
        cases phase
      rw [empty_unread (values := before.products.val) exhausted, List.filterMap_nil,
        Nat.sub_eq_zero_of_le exhausted, Nat.zero_add]
      refine ⟨_, .Pending, .pending step (.pause _), ⟨rfl, rfl, rfl, rfl, ?_⟩⟩
      simp only [actualFlag, Bool.false_eq_true, ite_false]
      refine ⟨trivial, advance, .dispatch (values := []) rfl ?_ ?_⟩
      · change List.Forall₂ _ before.values.val []
        rw [values]
        exact .nil
      · change Continuation P tape frames.val [] _
        rw [restarted]
        exact Continuation.visit (outer := []) (values := [])
          (visit := ⟨before.input.root, depth, false⟩) root (.done _)
    | limit _ _ exceeds =>
      exact False.elim (by omega)

/-- The concrete round cursor emits the pinned span list in order and
enters the next depth exactly when the pinned final flag is false. -/
theorem observe_pinned_round (P : Program) (tape : source.SourceTape) (row : Usize → Span → Prop)
    {query : SourceCertificate.RawExpr} {before : machine.Reference} {range : machine.Range}
    (phase : before.phase = .Normalize) (frames : before.frames.val = [])
    (values : before.values.val = [range])
    (root : SourceCertificate.ExprAt tape before.input.root query)
    (represented : RangeAt row before range (normalize P before.depth.val false (sourceRel query)))
    (nextDepthRoom : before.depth.val + 1 ≤ Usize.max) :
    ∃ after status rows,
      Gate.ReferenceRun before (range.end.val - range.first.val + 2) rows status after ∧
      List.Forall₂ row rows (roundSpans P (sourceRel query) before.depth.val) ∧
      RoundExit P tape row query before after status (roundFinal P (sourceRel query) before.depth.val) := by
  obtain ⟨⟨event, observing⟩, opened, pending, empty, same, started⟩ := Gate.result_witness
    (step_round_entry before range phase frames values represented.ordered represented.bounded)
  subst event
  have sameProducts : observing.products = before.products := by
    have projection := congrArg machine.Reference.products same
    exact projection
  have sameInput : observing.input = before.input := by
    have projection := congrArg machine.Reference.input same
    exact projection
  have sameDepth : observing.depth = before.depth := by
    have projection := congrArg machine.Reference.depth same
    exact projection
  have atRoot : SourceCertificate.ExprAt tape observing.input.root query := by
    simpa only [sameInput] using root
  have rangeFits : observing.depth.val + 1 ≤ Usize.max := by simpa only [sameDepth] using nextDepthRoom
  obtain ⟨after, status, run, exit⟩ := finish_emitting P tape row started atRoot empty rangeFits
  rw [sameProducts] at run exit
  have collected := collect_products represented.exact
  rw [normalize_products, filterProductSpans_eq_roundSpans, allProductSpan_isSome_eq_roundFinal] at collected
  refine ⟨after, status, _, .pending opened run, collected.1, ?_⟩
  rw [← collected.2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact exit.keeps_input.trans sameInput
  · have projection := congrArg machine.Reference.nodes same
    exact exit.keeps_nodes.trans projection
  · have projection := congrArg machine.Reference.guards same
    exact exit.keeps_guards.trans projection
  · have projection := congrArg machine.Reference.rows same
    exact exit.keeps_rows.trans projection
  · have exited := exit.result
    by_cases closed : allClosed (rangeProducts before range) = true
    · have closed' : allClosed (window before.products.val range.first.val range.end.val) = true := closed
      rw [ite_eq_left closed]
      rwa [ite_eq_left closed'] at exited
    · have openProduct : allClosed (window before.products.val range.first.val range.end.val) ≠ true := closed
      rw [ite_eq_right closed]
      rw [ite_eq_right openProduct, sameDepth] at exited
      exact exited

/-- Once the concrete normalizer has produced the pinned products, the
public gate can execute that round from its original suspended query.
The exact native budget includes both normalization and observation. -/
theorem advance_pinned_round (P : Program) (tape : source.SourceTape) (row : Usize → Span → Prop)
    {query : SourceCertificate.RawExpr} {before : gate.Query} {normalized : machine.Reference}
    {normalizeSteps : Nat} {range : machine.Range}
    (pending : before.status = .Pending)
    (normalizeRun : Gate.ReferenceRun before.reference normalizeSteps [] .Pending normalized)
    (phase : normalized.phase = .Normalize) (frames : normalized.frames.val = [])
    (values : normalized.values.val = [range])
    (root : SourceCertificate.ExprAt tape normalized.input.root query)
    (represented : RangeAt row normalized range (normalize P normalized.depth.val false (sourceRel query)))
    (nextDepthRoom : normalized.depth.val + 1 ≤ Usize.max)
    (room : before.published.val.length +
      (normalizeSteps + (range.end.val - range.first.val + 2)) ≤ Usize.max) :
    ∃ work : Usize, before.advance work false ⦃ output after =>
      ∃ rows, after.published.val = before.published.val ++ rows ∧ output.status = after.status ∧
        List.Forall₂ row rows (roundSpans P (sourceRel query) normalized.depth.val) ∧
        RoundExit P tape row query normalized after.reference after.status
          (roundFinal P (sourceRel query) normalized.depth.val) ⦄ := by
  obtain ⟨final, status, rows, observed, reports, exit⟩ :=
    observe_pinned_round P tape row phase frames values root represented nextDepthRoom
  let credits := normalizeSteps + (range.end.val - range.first.val + 2)
  have bound : credits ≤ Usize.max := by dsimp [credits]; omega
  let work := Usize.ofNatCore credits (by
    rw [Usize.max, Usize.numBits] at bound
    omega)
  have budget : work.val = credits := rfl
  have roundRun : Gate.ReferenceRun before.reference credits rows status final := by
    simpa only [List.nil_append, credits] using normalizeRun.append_pending observed
  refine ⟨work, WP.spec_mono (Gate.advance_executes_native_run before work roundRun pending
    (by rw [budget]) (by intro _; exact budget.symm) room) ?_⟩
  rintro ⟨out, after⟩ ⟨outStatus, afterStatus, reference, appended, _⟩
  exact ⟨rows, appended, outStatus.trans afterStatus.symm, reports, by
    rw [reference, afterStatus]
    exact exit⟩

end RwLogVerified.DirectReference
