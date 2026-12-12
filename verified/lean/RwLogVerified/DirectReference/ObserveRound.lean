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
    ∃ after status rows steps,
      Gate.ReferenceRun before steps rows status after ∧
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
  refine ⟨after, status, _, _, .pending opened run, collected.1, ?_⟩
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

end RwLogVerified.DirectReference
