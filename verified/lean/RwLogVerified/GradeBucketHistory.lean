import RwLogVerified.GradeBucketCompute
import RwLogVerified.Graded

/-!
# Repeated native weight advances and selected history reads

One advance adds one exact bucket to the immutable prefix. A completed
range can be read directly, grouping its stored spans by their exact weight.
-/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_core alloc.vec RwLog RwLog.Optimized

namespace RwLogVerified.GradeBuckets

variable {nm : Option Nat → Sym} {names : Nat → Name}

/-- The constant-time cursor is the number of already completed weights. -/
theorem next_weight_spec (state : grade_buckets.GradedBuckets) :
    grade_buckets.GradedBuckets.next_weight state ⦃ weight =>
      weight.val = state.history.val.length ⦄ := by
  rw [grade_buckets.GradedBuckets.next_weight, WP.spec_ok]
  rfl

/-- A refused advance preserves the entire native session. -/
theorem advance_rejected (state : grade_buckets.GradedBuckets)
    (h : state.max_budget.val < state.history.val.length ∨ state.history.val.length = Usize.max) :
    grade_buckets.GradedBuckets.advance state = ok (none, state) := by
  rw [grade_buckets.GradedBuckets.advance, grade_buckets.GradedBuckets.next_weight, bind_ok]
  split
  · rfl
  · split
    · rfl
    · rcases h with h | h
      · exfalso; scalar_tac
      · exfalso; scalar_tac

/-- This step accounts for the new bucket using the actual stored history.
The resulting session retains the graph, cap, and previous bucket indices. -/
theorem advance_spec (hnm : Function.Injective nm) (state : grade_buckets.GradedBuckets)
    {P : Program} {q : Rel} {source : List Rel} {read : Nat → Nat → List Span}
    (hi : Inv state.arena) (hg : GraphAt nm names state.arena P q state.graph source)
    (hh : HistoryAt nm state.arena P source state.history.val read)
    (hcap : state.history.val.length ≤ state.max_budget.val) (hmax : state.history.val.length < Usize.max)
    (hroom : Room state.arena (bucketBudget (nm none) read state.history.val.length state.graph)) :
    grade_buckets.GradedBuckets.advance state ⦃ result next =>
      result = some state.history.len ∧ next.graph = state.graph ∧ next.max_budget = state.max_budget ∧
      Inv next.arena ∧ Extends state.arena next.arena ∧
      next.arena.ticks.val ≤ state.arena.ticks.val + bucketBudget (nm none) read state.history.val.length state.graph ∧
      ∃ values bucket, next.history.val = state.history.val ++ [values] ∧
        BucketAt nm next.arena P source state.history.val.length values bucket ∧
        HistoryAt nm next.arena P source next.history.val (appendRead read state.history.val.length bucket) ⦄ := by
  rw [grade_buckets.GradedBuckets.advance, grade_buckets.GradedBuckets.next_weight, bind_ok]
  have hcap' : ¬ state.history.len > state.max_budget := by scalar_tac
  have hmax' : state.history.len ≠ core.num.Usize.MAX := by scalar_tac
  simp only [ite_eq_right hcap', ite_eq_right hmax']
  have hh' : HistoryAt nm state.arena P source state.history.deref.val read := by
    simpa only [Vec.deref, Slice.from_val] using hh
  have hroom' : Room state.arena (bucketBudget (nm none) read state.history.deref.val.length state.graph) := by
    simpa only [Vec.deref, Slice.from_val] using hroom
  step with calculate_bucket_spec hnm state.arena state.graph state.history.deref hi hg hh' hroom'
    as ⟨values, arena, hi', he, ht, bucket, hbucket⟩
  step with Vec.push_spec state.history values hmax as ⟨stored, hstored⟩
  simp only [Vec.deref, Slice.from_val] at ht hbucket
  refine ⟨hi', he, ht, values, bucket, hstored, hbucket, ?_⟩
  rw [hstored]
  exact (hh.extends he).push hbucket

private theorem prepend_weight_spec {arena : store.Store} (weight : Usize)
    {values : eval.Answers} {rest : graded.GradedAnswers} {spans : List Span} {suffix : List GradedSpan}
    (h : AnswersAt nm arena values spans) (hr : GradedAnswersAt nm arena rest suffix) :
    grade_buckets.prepend_weight weight values rest ⦃ out =>
      GradedAnswersAt nm arena out ((spans.map fun span => (weight.val, span)) ++ suffix) ⦄ := by
  induction h with
  | nil => rw [grade_buckets.prepend_weight, WP.spec_ok]; exact hr
  | cons hspan _ ih =>
    rw [grade_buckets.prepend_weight]
    step with ih as ⟨tail, htail⟩
    exact .cons hspan htail

/-- Read the completed prefix in increasing weight and retain each bucket's
stored span order. -/
def queryPrefix (read : Nat → Nat → List Span) (query stop : Nat) : List GradedSpan :=
  (List.range stop).flatMap fun weight => (read weight query).map fun span => (weight, span)

private theorem queryPrefix_succ (read : Nat → Nat → List Span) (query stop : Nat) :
    queryPrefix read query (stop + 1) = queryPrefix read query stop ++
      (read stop query).map (fun span => (stop, span)) := by
  simp [queryPrefix, List.range_succ, List.flatMap_append]

/-- Appending a later bucket leaves every smaller ordered range unchanged. -/
theorem queryPrefix_appendRead (read : Nat → Nat → List Span) (query weight stop : Nat)
    (bucket : Nat → List Span) (h : stop ≤ weight) :
    queryPrefix (appendRead read weight bucket) query stop = queryPrefix read query stop := by
  induction stop with
  | zero => rfl
  | succ stop ih =>
    rw [queryPrefix_succ, queryPrefix_succ, ih (by omega)]
    have hn : stop ≠ weight := by omega
    simp only [appendRead, ite_eq_right hn]


/-- The resulting list has one record for each stored query span in the
selected buckets. -/
theorem queryPrefix_length (read : Nat → Nat → List Span) (query stop : Nat) :
    (queryPrefix read query stop).length = ((List.range stop).map fun w => (read w query).length).sum := by
  simp [queryPrefix, List.length_flatMap]

/-- Reading a completed prefix covers exactly the source derivations at or
below the requested budget. -/
theorem queryPrefix_spec (state : grade_buckets.GradedBuckets) (budget : Nat)
    {P : Program} {q : Rel} {source : List Rel} {read : Nat → Nat → List Span}
    (hg : GraphAt nm names state.arena P q state.graph source)
    (hh : HistoryAt nm state.arena P source state.history.val read) (hb : budget < state.history.val.length)
    (weight : Nat) (span : Span) :
    (weight, span) ∈ queryPrefix read state.graph.query.val (budget + 1) ↔
      (weight, span) ∈ gradedAnswers P budget q := by
  have hexact (w : Nat) (hw : w ≤ budget) (s : Span) :
      s ∈ read w state.graph.query.val ↔ GradedDerives P w q s := by
    have hidx : w < state.history.val.length := by omega
    exact (hh w (state.history.val[w]'hidx) (List.getElem?_eq_getElem hidx)).exact_spans _ _ hg.query s
  simp only [queryPrefix, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq, mem_gradedAnswers]
  constructor
  · rintro ⟨u, hu, s, hs, rfl, rfl⟩
    exact ⟨(hexact _ (by omega) _).mp hs, by omega⟩
  · rintro ⟨h, hw⟩
    exact ⟨weight, by omega, span, (hexact weight hw span).mpr h, rfl, rfl⟩

private theorem read_through_loop_spec (state : grade_buckets.GradedBuckets) (start : Usize)
    {P : Program} {q : Rel} {source : List Rel} {read : Nat → Nat → List Span}
    (hg : GraphAt nm names state.arena P q state.graph source)
    (hh : HistoryAt nm state.arena P source state.history.val read) (hstart : start.val ≤ state.history.val.length) :
    grade_buckets.GradedBuckets.read_through_loop state.graph state.history start .Nil ⦃ out =>
      GradedAnswersAt nm state.arena out (queryPrefix read state.graph.query.val start.val) ⦄ := by
  unfold grade_buckets.GradedBuckets.read_through_loop
  let selected := queryPrefix read state.graph.query.val start.val
  let I (st : Usize × graded.GradedAnswers) : Prop :=
    st.1.val ≤ start.val ∧ ∃ suffix,
      GradedAnswersAt nm state.arena st.2 suffix ∧ queryPrefix read state.graph.query.val st.1.val ++ suffix = selected
  apply loop.spec_decr_nat (fun st : Usize × graded.GradedAnswers => st.1.val) I
  · rintro ⟨cursor, accumulated⟩ ⟨hbound, suffix, hacc, hcat⟩
    change cursor.val ≤ start.val at hbound
    change queryPrefix read state.graph.query.val cursor.val ++ suffix = selected at hcat
    unfold grade_buckets.GradedBuckets.read_through_loop.body
    dsimp only
    split
    · have hc : 0 < cursor.val := by scalar_tac
      step with Usize.sub_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨weight, hweight⟩
      have hw : weight.val + 1 = cursor.val := by scalar_tac
      have hidx : weight.val < state.history.val.length := by omega
      step with Vec.index_usize_spec state.history weight hidx as ⟨row, hrow⟩
      have hlook : state.history.val[weight.val]? = some row := by rw [List.getElem?_eq_getElem hidx, hrow]
      have hr := hh weight.val row hlook
      have hquery : state.graph.query.val < row.val.length :=
        hr.length.symm ▸ (List.getElem?_eq_some_iff.mp hg.query).1
      step with Vec.index_usize_spec row state.graph.query hquery as ⟨answers, ha⟩
      have hp : row.val[state.graph.query.val]? = some answers := by rw [List.getElem?_eq_getElem hquery, ha]
      step with prepend_weight_spec weight (hr.answers _ _ hp) hacc as ⟨out, hout⟩
      have hdecr : weight.val < cursor.val := by omega
      have hweightBound : weight.val ≤ start.val := by omega
      refine ⟨⟨hweightBound, _, hout, ?_⟩, hdecr⟩
      change queryPrefix read state.graph.query.val weight.val ++
        (List.map (fun span => (weight.val, span)) (read weight.val state.graph.query.val) ++ suffix) = selected
      rw [← List.append_assoc, ← queryPrefix_succ, hw]
      exact hcat
    · have hz : cursor.val = 0 := by scalar_tac
      rw [hz] at hcat
      have heq : suffix = selected := by simpa [queryPrefix] using hcat
      rw [WP.spec_ok]
      change GradedAnswersAt nm state.arena accumulated selected
      exact heq ▸ hacc
  · exact ⟨Nat.le_refl _, [], .nil, List.append_nil _⟩

/-- The native reader distinguishes a pending range from a completed empty
range, and returns the exact selected grades for every completed range. -/
theorem read_through_spec (state : grade_buckets.GradedBuckets) (budget : Usize)
    {P : Program} {q : Rel} {source : List Rel} {read : Nat → Nat → List Span}
    (hg : GraphAt nm names state.arena P q state.graph source)
    (hh : HistoryAt nm state.arena P source state.history.val read) :
    grade_buckets.GradedBuckets.read_through state budget ⦃ out =>
      match out with
      | none => state.history.val.length ≤ budget.val
      | some answers => budget.val < state.history.val.length ∧
          GradedAnswersAt nm state.arena answers (queryPrefix read state.graph.query.val (budget.val + 1)) ∧
          ∀ weight span, (weight, span) ∈ queryPrefix read state.graph.query.val (budget.val + 1) ↔
            (weight, span) ∈ gradedAnswers P budget.val q ⦄ := by
  rw [grade_buckets.GradedBuckets.read_through]
  split
  · rw [WP.spec_ok]; scalar_tac
  · have hb : budget.val < state.history.val.length := by scalar_tac
    have hroom : budget.val + 1 ≤ Usize.max := by have := state.history.property; omega
    step with Usize.add_spec (x := budget) (y := 1#usize) (by scalar_tac) as ⟨start, hs⟩
    have hstart : start.val = budget.val + 1 := by scalar_tac
    step with read_through_loop_spec state start hg hh (by omega) as ⟨answers, ha⟩
    rw [hstart] at ha
    exact ⟨hb, ha, queryPrefix_spec state budget.val hg hh hb⟩

end RwLogVerified.GradeBuckets
