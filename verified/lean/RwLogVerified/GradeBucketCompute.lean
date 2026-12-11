import RwLogVerified.GradeBuckets
import RwLogVerified.GradeBucketJoin

/-!
# Computing one new exact-weight bucket

The calculation reads completed smaller weights and the earlier rows of
its current bucket. Each successful span operation extends the arena and
leaves every old row's interpretation valid.
-/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_core alloc.vec RwLog

namespace RwLogVerified.GradeBuckets

open RwLog.Optimized (GradedDerives)

variable {nm : Option Nat → Sym} {names : Nat → Name}

private theorem source_lookup {source : List Rel} {i cursor : Nat} {q : Rel}
    (h : (source.take cursor)[i]? = some q) : source[i]? = some q := by
  have hb := (List.getElem?_eq_some_iff.mp h).1
  have hi : i < cursor := by simp only [List.length_take] at hb; omega
  rwa [List.getElem?_take, ite_eq_left hi] at h

private theorem current_index_spec {arena : store.Store} {P : Program} {source : List Rel}
    {weight : Nat} {values : Vec eval.Answers} {read : Nat → List Span} {i : Usize} {q : Rel}
    (hcur : BucketAt nm arena P source weight values read) (hi : source[i.val]? = some q) :
    Vec.index_usize values i ⦃ out => ExactAnswersAt nm arena P weight q out ⦄ := by
  have hb : i.val < values.val.length := hcur.length.symm ▸ (List.getElem?_eq_some_iff.mp hi).1
  refine WP.spec_mono (Vec.index_usize_spec values i hb) ?_
  intro out hout
  have hv : values.val[i.val]? = some out := by rw [List.getElem?_eq_getElem hb, hout]
  exact ⟨_, hcur.answers _ _ hv, hcur.exact_spans _ _ hi⟩

private theorem bucket_snoc {arena : store.Store} {P : Program} {source : List Rel}
    {weight : Nat} {values out : Vec eval.Answers} {read : Nat → List Span} {q : Rel} {raw : eval.Answers}
    (hcur : BucketAt nm arena P source weight values read) (hval : ExactAnswersAt nm arena P weight q raw)
    (hout : out.val = values.val ++ [raw]) : ∃ nextRead, BucketAt nm arena P (source ++ [q]) weight out nextRead := by
  obtain ⟨spans, ha, hspans⟩ := hval
  let nextRead := fun i => if i < source.length then read i else spans
  refine ⟨nextRead, ⟨by simp [hout, hcur.length], ?_, ?_⟩⟩
  · intro i value hv
    rw [hout] at hv
    by_cases hi : i < source.length
    · have hb : i < values.val.length := hcur.length.symm ▸ hi
      rw [List.getElem?_append_left hb] at hv
      simpa only [nextRead, ite_eq_left hi] using hcur.answers i value hv
    · have hb := (List.getElem?_eq_some_iff.mp hv).1
      have he : i = values.val.length := by simp at hb; have := hcur.length; omega
      subst i
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq] at hv
      subst value
      simpa only [nextRead, ite_eq_right hi] using ha
  · intro i expr hq span
    by_cases hi : i < source.length
    · rw [List.getElem?_append_left hi] at hq
      simpa only [nextRead, ite_eq_left hi] using hcur.exact_spans i expr hq span
    · have hb := (List.getElem?_eq_some_iff.mp hq).1
      have he : i = source.length := by simp at hb; omega
      subst i
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq] at hq
      subst expr
      simpa only [nextRead, ite_eq_right hi] using hspans span

private theorem history_exact {arena : store.Store} {P : Program} {source : List Rel}
    {history : List (Vec eval.Answers)} {read : Nat → Nat → List Span} {w i : Nat} {q : Rel}
    (h : HistoryAt nm arena P source history read) (hw : w < history.length) (hq : source[i]? = some q)
    (span : Span) : span ∈ read w i ↔ GradedDerives P w q span :=
  (h w (history[w]'hw) (List.getElem?_eq_getElem hw)).exact_spans i q hq span

private theorem mem_or_spans {P : Program} {weight : Nat} {a b : Rel} {xs ys : List Span} {span : Span}
    (ha : ∀ s, s ∈ xs ↔ GradedDerives P weight a s) (hb : ∀ s, s ∈ ys ↔ GradedDerives P weight b s) :
    span ∈ xs ++ ys ↔ GradedDerives P weight (.or a b) span := by
  rw [List.mem_append, ha, hb]
  constructor
  · exact fun h => h.elim GradedDerives.orl GradedDerives.orr
  · intro h
    cases h with
    | orl h => exact Or.inl h
    | orr h => exact Or.inr h

private theorem mem_converse_spans {P : Program} {weight : Nat} {q : Rel} {xs : List Span} {span : Span}
    (ha : ∀ s, s ∈ xs ↔ GradedDerives P weight q s) :
    span ∈ xs.map Span.swap ↔ GradedDerives P weight (.conv q) span := by
  rw [List.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact .conv ((ha s).mp hs)
  · intro h
    cases h with
    | conv h => exact ⟨_, (ha _).mpr h, rfl⟩

private def joinRel : eval.Operation → Rel → Rel → Rel
  | .Compose => RelOf.seq
  | .Meet => RelOf.and

private theorem join_spans_exact {P : Program} {a b : Rel} (op : eval.Operation)
    (read : Nat → Nat → List Span) (weight left right : Nat) (span : Span)
    (hl : ∀ k < weight, ∀ s, s ∈ read k left ↔ GradedDerives P k a s)
    (hr : ∀ k < weight, ∀ s, s ∈ read k right ↔ GradedDerives P k b s) :
    span ∈ joinSpans op read weight left right ↔ GradedDerives P weight (joinRel op a b) span := by
  rw [mem_joinSpans]
  constructor
  · rintro ⟨k, hk, hkw, x, hx, y, hy, hxy⟩
    have hx' := (hl k hkw x).mp hx
    have hy' := (hr (weight - k) (by omega) y).mp hy
    have he : k + (weight - k) = weight := by omega
    cases op
    · exact he ▸ GradedDerives.seq hx' hy' hxy
    · exact he ▸ GradedDerives.and hx' hy' hxy
  · have pack {u v : Nat} {x y : Span} (hx : GradedDerives P u a x) (hy : GradedDerives P v b y)
        (hw : u + v = weight) (hxy : combine op x y = some span) :
        ∃ k, 0 < k ∧ k < weight ∧ ∃ x ∈ read k left, ∃ y ∈ read (weight - k) right,
          combine op x y = some span := by
      have hu := RwLog.Optimized.GradeBuckets.derive_positive hx
      have hv := RwLog.Optimized.GradeBuckets.derive_positive hy
      have he : weight - u = v := by omega
      exact ⟨u, hu, by omega, x, (hl u (by omega) x).mpr hx, y,
        by rw [he]; exact (hr v (by omega) y).mpr hy, hxy⟩
    intro h
    cases op with
    | Compose =>
      cases h with
      | seq hx hy hxy => exact pack hx hy rfl hxy
    | Meet =>
      cases h with
      | and hx hy hxy => exact pack hx hy rfl hxy

/-- Only a join needs arena ticks when computing a new bucket row. -/
def rowBudget (nil : Sym) (read : Nat → Nat → List Span) (weight : Nat) : grade_buckets.Expression → Nat
  | .Seq left right => joinBudget .Compose nil read weight left.val right.val
  | .And left right => joinBudget .Meet nil read weight left.val right.val
  | _ => 0

private def rowAction (arena : store.Store) (graph : grade_buckets.Graph)
    (history : Slice (Vec eval.Answers)) (weight : Usize) (current : Vec eval.Answers) :
    grade_buckets.Expression → Result (store.Store × eval.Answers)
  | .Zero => ok (arena, .Nil)
  | .Span raw => do
    let answers ← grade_buckets.span_at raw weight
    ok (arena, answers)
  | .Or left right => do
    let a ← Vec.index_usize current left
    let a' ← eval.copy_answers a
    let b ← Vec.index_usize current right
    let b' ← eval.copy_answers b
    let answers ← eval.append a' b'
    ok (arena, answers)
  | .Seq left right => do
    let (answers, arena') ← grade_buckets.join arena history weight .Compose left right
    ok (arena', answers)
  | .And left right => do
    let (answers, arena') ← grade_buckets.join arena history weight .Meet left right
    ok (arena', answers)
  | .Conv inner => do
    let a ← Vec.index_usize current inner
    let a' ← eval.copy_answers a
    let answers ← eval.converse a'
    ok (arena, answers)
  | .Call idx => do
    let answers ← grade_buckets.call_at graph history weight idx
    ok (arena, answers)

private theorem row_join_spec (hnm : Function.Injective nm) (arena : store.Store)
    (history : Slice (Vec eval.Answers)) (weight left right : Usize) (op : eval.Operation)
    {P : Program} {source : List Rel} {read : Nat → Nat → List Span} {a b : Rel}
    (hInv : Inv arena) (hh : HistoryAt nm arena P source history.val read) (hw : weight.val = history.val.length)
    (ha : source[left.val]? = some a) (hb : source[right.val]? = some b)
    (hroom : Room arena (joinBudget op (nm none) read weight.val left.val right.val)) :
    (do let (answers, next) ← grade_buckets.join arena history weight op left right; ok (next, answers))
      ⦃ next answers => Inv next ∧ Extends arena next ∧
        ExactAnswersAt nm next P weight.val (joinRel op a b) answers ∧
        next.ticks.val ≤ arena.ticks.val + joinBudget op (nm none) read weight.val left.val right.val ⦄ := by
  have hshape : ∀ (k : Nat) (row : Vec eval.Answers), history.val[k]? = some row →
      left.val < row.val.length ∧ right.val < row.val.length := by
    intro k row hk
    rw [(hh k row hk).length]
    exact ⟨(List.getElem?_eq_some_iff.mp ha).1, (List.getElem?_eq_some_iff.mp hb).1⟩
  have hread : ∀ (k j : Nat) (row : Vec eval.Answers) raw, history.val[k]? = some row →
      row.val[j]? = some raw → AnswersAt nm arena raw (read k j) :=
    fun k j row raw hk hr => (hh k row hk).answers j raw hr
  step with join_spec hnm arena history weight left right op read hInv hw hshape hread hroom
    as ⟨answers, next, hi, he, hout, ht⟩
  refine ⟨hi, he, ⟨_, hout, ?_⟩, ht⟩
  intro span
  exact join_spans_exact op read weight.val left.val right.val span
    (fun k hk => history_exact hh (hw ▸ hk) ha)
    (fun k hk => history_exact hh (hw ▸ hk) hb)

private theorem row_action_spec (hnm : Function.Injective nm) (arena : store.Store) (graph : grade_buckets.Graph)
    (history : Slice (Vec eval.Answers)) (weight : Usize) (current : Vec eval.Answers)
    {P : Program} {query : Rel} {source : List Rel} {read : Nat → Nat → List Span} {now : Nat → List Span}
    {cursor : Nat} {raw : grade_buckets.Expression} {q : Rel}
    (hInv : Inv arena) (hg : GraphAt nm names arena P query graph source)
    (hh : HistoryAt nm arena P source history.val read) (hw : weight.val = history.val.length)
    (hc : BucketAt nm arena P (source.take cursor) weight.val current now)
    (hr : RowAt nm names arena (source.take cursor) raw q)
    (hroom : Room arena (rowBudget (nm none) read weight.val raw)) :
    rowAction arena graph history weight current raw ⦃ next answers =>
      Inv next ∧ Extends arena next ∧ ExactAnswersAt nm next P weight.val q answers ∧
        next.ticks.val ≤ arena.ticks.val + rowBudget (nm none) read weight.val raw ⦄ := by
  cases hr with
  | zero =>
    rw [rowAction, WP.spec_ok]
    exact ⟨hInv, .refl _, ⟨[], .nil, fun _ => ⟨by simp, fun h => (zero_no_derivation h).elim⟩⟩,
      Nat.le_refl _⟩
  | span hspan =>
    rw [rowAction]
    step with span_at_spec (P := P) _ weight hspan as ⟨answers, ha⟩
    exact ⟨hInv, .refl _, ha, Nat.le_refl _⟩
  | call index =>
    rw [rowAction]
    step with call_at_spec graph history weight index hg hh hw as ⟨answers, ha⟩
    exact ⟨hInv, .refl _, ha, Nat.le_refl _⟩
  | or ha hb =>
    rw [rowAction]
    step with current_index_spec hc ha as ⟨a, hxa⟩
    obtain ⟨xs, hx, hxs⟩ := hxa
    step with copy_answers_spec hx as ⟨a', ha'⟩
    step with current_index_spec hc hb as ⟨b, hyb⟩
    obtain ⟨ys, hy, hys⟩ := hyb
    step with copy_answers_spec hy as ⟨b', hb'⟩
    step with append_answers ha' hb' as ⟨row, hrow⟩
    exact ⟨hInv, .refl _, ⟨_, hrow, fun _ => mem_or_spans hxs hys⟩, Nat.le_refl _⟩
  | conv ha =>
    rw [rowAction]
    step with current_index_spec hc ha as ⟨a, hxa⟩
    obtain ⟨xs, hx, hxs⟩ := hxa
    step with copy_answers_spec hx as ⟨a', ha'⟩
    step with converse_answers ha' as ⟨row, hrow⟩
    exact ⟨hInv, .refl _, ⟨_, hrow, fun _ => mem_converse_spans hxs⟩, Nat.le_refl _⟩
  | seq ha hb =>
    exact row_join_spec hnm arena history weight _ _ .Compose hInv hh hw
      (source_lookup ha) (source_lookup hb) hroom
  | and ha hb =>
    exact row_join_spec hnm arena history weight _ _ .Meet hInv hh hw
      (source_lookup ha) (source_lookup hb) hroom


private def remainingBudget (nil : Sym) (read : Nat → Nat → List Span) (weight cursor : Nat)
    (nodes : List grade_buckets.Expression) : Nat :=
  ((nodes.drop cursor).map (rowBudget nil read weight)).sum

/-- Arena allowance for all joins at the next exact weight. It uses the
stored lists for the smaller weights, with their original order and multiplicity. -/
def bucketBudget (nil : Sym) (read : Nat → Nat → List Span) (weight : Nat) (graph : grade_buckets.Graph) : Nat :=
  remainingBudget nil read weight 0 graph.nodes.val

private theorem calculate_bucket_loop_spec (hnm : Function.Injective nm) (arena : store.Store)
    (graph : grade_buckets.Graph) (history : Slice (Vec eval.Answers)) (weight : Usize)
    {P : Program} {q : Rel} {source : List Rel} {read : Nat → Nat → List Span}
    (hi : Inv arena) (hg : GraphAt nm names arena P q graph source)
    (hh : HistoryAt nm arena P source history.val read) (hw : weight.val = history.val.length)
    (hroom : Room arena (bucketBudget (nm none) read weight.val graph)) :
    grade_buckets.calculate_bucket_loop arena graph history weight (Vec.new _) 0#usize ⦃ values next =>
      Inv next ∧ Extends arena next ∧
      next.ticks.val ≤ arena.ticks.val + bucketBudget (nm none) read weight.val graph ∧
      ∃ bucket, BucketAt nm next P source weight.val values bucket ⦄ := by
  unfold grade_buckets.calculate_bucket_loop
  let total := bucketBudget (nm none) read weight.val graph
  let rest := fun i => remainingBudget (nm none) read weight.val i graph.nodes.val
  let I (st : store.Store × Vec eval.Answers × Usize) : Prop :=
    Inv st.1 ∧ Extends arena st.1 ∧ st.2.2.val ≤ graph.nodes.val.length ∧
    st.1.ticks.val + rest st.2.2.val ≤ arena.ticks.val + total ∧
    ∃ now, BucketAt nm st.1 P (source.take st.2.2.val) weight.val st.2.1 now
  apply loop.spec_decr_nat (fun st : store.Store × Vec eval.Answers × Usize =>
    graph.nodes.val.length - st.2.2.val) I
  · rintro ⟨currentArena, current, cursor⟩ ⟨hInv, he, hcursor, hcost, now, hcur⟩
    change cursor.val ≤ graph.nodes.val.length at hcursor
    change currentArena.ticks.val + rest cursor.val ≤ arena.ticks.val + total at hcost
    change BucketAt nm currentArena P (source.take cursor.val) weight.val current now at hcur
    unfold grade_buckets.calculate_bucket_loop.body
    dsimp only
    split
    · have hidx : cursor.val < graph.nodes.val.length := by scalar_tac
      step with Vec.index_usize_spec graph.nodes cursor hidx as ⟨raw, hraw⟩
      have hs : cursor.val < source.length := hg.nodes.length_eq ▸ hidx
      have hiRaw : graph.nodes.val[cursor.val]? = some raw := by
        rw [List.getElem?_eq_getElem hidx, hraw]
      have hr := (hg.nodes.extends he).get_row hiRaw (List.getElem?_eq_getElem hs)
      have hrest : rest cursor.val = rowBudget (nm none) read weight.val raw + rest (cursor.val + 1) := by
        simp only [rest, remainingBudget, List.drop_eq_getElem_cons hidx, List.map_cons, List.sum_cons, ← hraw]
      have hrowRoom : Room currentArena (rowBudget (nm none) read weight.val raw) := by
        change Room arena total at hroom
        unfold Room at hroom ⊢
        rw [hrest] at hcost
        omega
      change WP.spec (Bind.bind (rowAction currentArena graph history weight current raw) _) _
      step with row_action_spec hnm currentArena graph history weight current hInv (hg.extends he)
        (hh.extends he) hw hcur hr hrowRoom as ⟨next, answers, hInv', he', ha, ht⟩
      have hcurrLen : current.val.length = cursor.val := by
        simpa only [List.length_take, Nat.min_eq_left hs.le] using hcur.length
      have hroomVec : current.val.length < Usize.max := by rw [hcurrLen]; exact hidx.trans_le graph.nodes.property
      step with Vec.push_spec current answers hroomVec as ⟨pushed, hpush⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨nextCursor, hnext⟩
      have hc : nextCursor.val = cursor.val + 1 := by scalar_tac
      have hb : nextCursor.val ≤ graph.nodes.val.length := by omega
      have hdecr : graph.nodes.val.length - nextCursor.val < graph.nodes.val.length - cursor.val := by omega
      have hcost' : next.ticks.val + rest nextCursor.val ≤ arena.ticks.val + total := by
        rw [hrest] at hcost
        rw [hc]
        omega
      obtain ⟨nextRead, hbucket⟩ := bucket_snoc (hcur.extends he') ha hpush
      rw [← List.take_succ_eq_append_getElem hs, ← hc] at hbucket
      exact ⟨⟨hInv', he.trans he', hb, hcost', nextRead, hbucket⟩, hdecr⟩
    · have heq : cursor.val = source.length := by rw [hg.nodes.length_eq]; scalar_tac
      rw [WP.spec_ok]
      refine ⟨hInv, he, by change _ ≤ _ + total; omega, now, ?_⟩
      simpa only [heq, List.take_length] using hcur
  · refine ⟨hi, .refl _, by simp, ?_, fun _ => [], ?_⟩
    · change arena.ticks.val + rest 0 ≤ arena.ticks.val + total
      exact Nat.le_refl _
    · exact ⟨by simp, by simp, by simp⟩

/-- The extracted calculator constructs the complete bucket for the first
weight beyond the current history. Existing buckets stay valid in its arena. -/
theorem calculate_bucket_spec (hnm : Function.Injective nm) (arena : store.Store)
    (graph : grade_buckets.Graph) (history : Slice (Vec eval.Answers))
    {P : Program} {q : Rel} {source : List Rel} {read : Nat → Nat → List Span}
    (hi : Inv arena) (hg : GraphAt nm names arena P q graph source)
    (hh : HistoryAt nm arena P source history.val read)
    (hroom : Room arena (bucketBudget (nm none) read history.val.length graph)) :
    grade_buckets.calculate_bucket arena graph history ⦃ values next =>
      Inv next ∧ Extends arena next ∧
      next.ticks.val ≤ arena.ticks.val + bucketBudget (nm none) read history.val.length graph ∧
      ∃ bucket, BucketAt nm next P source history.val.length values bucket ⦄ := by
  rw [grade_buckets.calculate_bucket]
  exact calculate_bucket_loop_spec hnm arena graph history history.len hi hg hh rfl hroom


/-- Add the one computed row to the read function for the represented history. -/
def appendRead (read : Nat → Nat → List Span) (weight : Nat) (bucket : Nat → List Span) : Nat → Nat → List Span :=
  fun w => if w = weight then bucket else read w

theorem HistoryAt.push {arena : store.Store} {P : Program} {source : List Rel}
    {history : List (Vec eval.Answers)} {read : Nat → Nat → List Span}
    {values : Vec eval.Answers} {bucket : Nat → List Span}
    (hh : HistoryAt nm arena P source history read)
    (hb : BucketAt nm arena P source history.length values bucket) :
    HistoryAt nm arena P source (history ++ [values]) (appendRead read history.length bucket) := by
  intro w stored hlook
  by_cases hw : w < history.length
  · rw [List.getElem?_append_left hw] at hlook
    simpa only [appendRead, ite_eq_right hw.ne] using hh w stored hlook
  · have hlen := (List.getElem?_eq_some_iff.mp hlook).1
    have heq : w = history.length := by simp at hlen; omega
    subst w
    simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
      Option.some.injEq] at hlook
    subst stored
    simpa only [appendRead, ite_true] using hb

private theorem extend_loop_existing (arena : store.Store) (graph : grade_buckets.Graph)
    (stored : Vec (Vec eval.Answers)) (budget : Usize) (h : budget.val < stored.val.length) :
    grade_buckets.GradedBuckets.extend_to_loop arena graph stored budget = ok (arena, stored) := by
  rw [grade_buckets.GradedBuckets.extend_to_loop, loop.eq_def]
  unfold grade_buckets.GradedBuckets.extend_to_loop.body
  have hskip : ¬ stored.len ≤ budget := by change ¬ stored.val.length ≤ budget.val; omega
  simp only [ite_eq_right hskip, bind_ok]

/-- Requests past capacity, including a maximum-width index, preserve the
exact native session while reporting refusal. -/
theorem extend_to_rejected (state : grade_buckets.GradedBuckets) (budget : Usize)
    (h : state.max_budget.val < budget.val ∨ budget.val = Usize.max) :
    grade_buckets.GradedBuckets.extend_to state budget = ok (false, state) := by
  rw [grade_buckets.GradedBuckets.extend_to]
  split
  · rfl
  · split
    · rfl
    · rcases h with h | h
      · exfalso; scalar_tac
      · exfalso; scalar_tac

/-- A request for an existing weight performs no calculation and returns the
same native session. -/
theorem extend_to_existing (state : grade_buckets.GradedBuckets) (budget : Usize)
    (hcap : budget.val ≤ state.max_budget.val) (hmax : budget.val < Usize.max)
    (hexisting : budget.val < state.history.val.length) :
    grade_buckets.GradedBuckets.extend_to state budget = ok (true, state) := by
  rw [grade_buckets.GradedBuckets.extend_to]
  have hcap' : ¬ budget > state.max_budget := by scalar_tac
  have hmax' : budget ≠ core.num.Usize.MAX := by scalar_tac
  simp only [ite_eq_right hcap', ite_eq_right hmax', extend_loop_existing _ _ _ _ hexisting, bind_ok]
  rfl

private theorem extend_loop_one_spec (hnm : Function.Injective nm) (state : grade_buckets.GradedBuckets)
    (budget : Usize) {P : Program} {q : Rel} {source : List Rel} {read : Nat → Nat → List Span}
    (hi : Inv state.arena) (hg : GraphAt nm names state.arena P q state.graph source)
    (hh : HistoryAt nm state.arena P source state.history.val read)
    (hweight : budget.val = state.history.val.length) (hmax : budget.val < Usize.max)
    (hroom : Room state.arena (bucketBudget (nm none) read budget.val state.graph)) :
    grade_buckets.GradedBuckets.extend_to_loop state.arena state.graph state.history budget ⦃ arena stored =>
      Inv arena ∧ Extends state.arena arena ∧
      arena.ticks.val ≤ state.arena.ticks.val + bucketBudget (nm none) read budget.val state.graph ∧
      ∃ values bucket, stored.val = state.history.val ++ [values] ∧
        BucketAt nm arena P source budget.val values bucket ∧
        HistoryAt nm arena P source stored.val (appendRead read budget.val bucket) ⦄ := by
  rw [grade_buckets.GradedBuckets.extend_to_loop, loop.eq_def]
  unfold grade_buckets.GradedBuckets.extend_to_loop.body
  have hdo : state.history.len ≤ budget := by change state.history.val.length ≤ budget.val; omega
  simp only [ite_eq_left hdo]
  have hderef : state.history.deref.val = state.history.val := by simp only [Vec.deref, Slice.from_val]
  have hh' : HistoryAt nm state.arena P source state.history.deref.val read := hderef.symm ▸ hh
  have hsize : state.history.deref.val.length = budget.val := by rw [hderef, hweight]
  have hroom' : Room state.arena (bucketBudget (nm none) read state.history.deref.val.length state.graph) :=
    hsize.symm ▸ hroom
  step with calculate_bucket_spec hnm state.arena state.graph state.history.deref hi hg hh' hroom'
    as ⟨pair, hInv, he, ht, bucket, hbucket⟩
  obtain ⟨values, nextArena⟩ := pair
  have hstoredRoom : state.history.val.length < Usize.max := hweight ▸ hmax
  step with Vec.push_spec state.history values hstoredRoom as ⟨stored, hs⟩
  have hskip : budget.val < stored.val.length := by simp [hs, hweight]
  have hskip' : ¬ stored.len ≤ budget := by change ¬ stored.val.length ≤ budget.val; omega
  rw [loop.eq_def]
  simp only [ite_eq_right hskip', bind_ok, WP.spec_ok]
  rw [hsize] at ht hbucket
  refine ⟨hInv, he, ht, values, bucket, hs, hbucket, ?_⟩
  rw [hs, hweight]
  exact (hh.extends he).push (hweight ▸ hbucket)

/-- Extending to the next weight appends exactly one completed bucket and
leaves all previous weights valid at the same indices. -/
theorem extend_to_one_spec (hnm : Function.Injective nm) (state : grade_buckets.GradedBuckets)
    (budget : Usize) {P : Program} {q : Rel} {source : List Rel} {read : Nat → Nat → List Span}
    (hi : Inv state.arena) (hg : GraphAt nm names state.arena P q state.graph source)
    (hh : HistoryAt nm state.arena P source state.history.val read)
    (hweight : budget.val = state.history.val.length) (hcap : budget.val ≤ state.max_budget.val)
    (hmax : budget.val < Usize.max)
    (hroom : Room state.arena (bucketBudget (nm none) read budget.val state.graph)) :
    grade_buckets.GradedBuckets.extend_to state budget ⦃ accepted next =>
      accepted = true ∧ next.graph = state.graph ∧ next.max_budget = state.max_budget ∧
      Inv next.arena ∧ Extends state.arena next.arena ∧
      next.arena.ticks.val ≤ state.arena.ticks.val + bucketBudget (nm none) read budget.val state.graph ∧
      ∃ values bucket, next.history.val = state.history.val ++ [values] ∧
        BucketAt nm next.arena P source budget.val values bucket ∧
        HistoryAt nm next.arena P source next.history.val (appendRead read budget.val bucket) ⦄ := by
  rw [grade_buckets.GradedBuckets.extend_to]
  have hcap' : ¬ budget > state.max_budget := by scalar_tac
  have hmax' : budget ≠ core.num.Usize.MAX := by scalar_tac
  simp only [ite_eq_right hcap', ite_eq_right hmax']
  step with extend_loop_one_spec hnm state budget hi hg hh hweight hmax hroom
    as ⟨arena, stored, hInv, he, ht, values, bucket, hs, hb, hh'⟩
  exact ⟨hInv, he, ht, values, bucket, hs, hb, hh'⟩

end RwLogVerified.GradeBuckets
