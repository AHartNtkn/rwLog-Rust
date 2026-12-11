import RwLogVerified.Memo
import RwLog.Optimized.GradeBuckets

/-!
# Indexed lowering for exact-weight Rust buckets

Every graph row preserves the source expression it represents. Binary and
converse rows reference earlier rows, so the current weight may use their
answers as soon as it reaches the parent.
-/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_core alloc.vec RwLog

namespace RwLogVerified.GradeBuckets

variable {nm : Option Nat → Sym} {names : Nat → Name} {arena : store.Store}

/-- One new row is allocated for every constructor of the executable syntax. -/
def exprNodes : eval.Expr → Nat
  | .Zero | .Span _ | .Call _ => 1
  | .Or a b | .Seq a b | .And a b => exprNodes a + exprNodes b + 1
  | .Conv a => exprNodes a + 1

/-- The graph lowers each definition and then the query into one vector. -/
def lowerGraphSize (definitions : Slice eval.Expr) (query : eval.Expr) : Nat :=
  (definitions.val.map exprNodes).sum + exprNodes query

/-- A row represents an operation applied to the named earlier rows. -/
inductive RowAt (nm : Option Nat → Sym) (names : Nat → Name) (arena : store.Store) (earlier : List Rel) :
    grade_buckets.Expression → Rel → Prop where
  | zero : RowAt nm names arena earlier .Zero .zero
  | span {raw : span.Span} {source : Span} (h : SpanAt nm arena.nodes.val raw source) :
      RowAt nm names arena earlier (.Span raw) (.span source)
  | call (index : Usize) : RowAt nm names arena earlier (.Call index) (.call (names index.val))
  | or {i j : Usize} {a b : Rel} (ha : earlier[i.val]? = some a) (hb : earlier[j.val]? = some b) :
      RowAt nm names arena earlier (.Or i j) (.or a b)
  | seq {i j : Usize} {a b : Rel} (ha : earlier[i.val]? = some a) (hb : earlier[j.val]? = some b) :
      RowAt nm names arena earlier (.Seq i j) (.seq a b)
  | and {i j : Usize} {a b : Rel} (ha : earlier[i.val]? = some a) (hb : earlier[j.val]? = some b) :
      RowAt nm names arena earlier (.And i j) (.and a b)
  | conv {i : Usize} {a : Rel} (ha : earlier[i.val]? = some a) :
      RowAt nm names arena earlier (.Conv i) (.conv a)

/-- The row and source vectors are parallel and grow in topological order. -/
inductive NodesAt (nm : Option Nat → Sym) (names : Nat → Name) (arena : store.Store) :
    List grade_buckets.Expression → List Rel → Prop where
  | nil : NodesAt nm names arena [] []
  | snoc {nodes : List grade_buckets.Expression} {source : List Rel} {node : grade_buckets.Expression} {q : Rel}
      (before : NodesAt nm names arena nodes source) (last : RowAt nm names arena source node q) :
      NodesAt nm names arena (nodes ++ [node]) (source ++ [q])

theorem NodesAt.length_eq {nodes : List grade_buckets.Expression} {source : List Rel}
    (h : NodesAt nm names arena nodes source) : source.length = nodes.length := by
  induction h with
  | nil => rfl
  | snoc _ _ ih => simp [ih]

theorem NodesAt.get_row {nodes : List grade_buckets.Expression} {source : List Rel}
    (h : NodesAt nm names arena nodes source) {i : Nat} {node : grade_buckets.Expression} {q : Rel}
    (hn : nodes[i]? = some node) (hq : source[i]? = some q) : RowAt nm names arena (source.take i) node q := by
  induction h with
  | nil => simp at hn
  | @snoc ns qs row rel hs hrow ih =>
    by_cases hi : i < ns.length
    · have hi' : i < qs.length := hs.length_eq ▸ hi
      rw [List.getElem?_append_left hi] at hn
      rw [List.getElem?_append_left hi'] at hq
      rw [List.take_append_of_le_length hi'.le]
      exact ih hn hq
    · have hb := (List.getElem?_eq_some_iff.mp hn).1
      have he : i = ns.length := by simp at hb; omega
      subst i
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq] at hn
      rw [← hs.length_eq] at hq ⊢
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq] at hq
      subst node q
      simpa using hrow

def children : grade_buckets.Expression → List Usize
  | .Or i j | .Seq i j | .And i j => [i, j]
  | .Conv i => [i]
  | _ => []

private theorem RowAt.children_lt {source : List Rel} {node : grade_buckets.Expression} {q : Rel}
    (h : RowAt nm names arena source node q) (j : Usize) (hj : j ∈ children node) : j.val < source.length := by
  cases h with
  | zero | span | call => simp [children] at hj
  | conv ha =>
    obtain rfl := List.mem_singleton.mp hj
    exact (List.getElem?_eq_some_iff.mp ha).1
  | or ha hb | seq ha hb | and ha hb =>
    simp only [children, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact (List.getElem?_eq_some_iff.mp ha).1
    · exact (List.getElem?_eq_some_iff.mp hb).1

/-- Every stored child index points strictly behind the parent row. -/
theorem NodesAt.children_lt {nodes : List grade_buckets.Expression} {source : List Rel}
    (h : NodesAt nm names arena nodes source) {i : Nat} {node : grade_buckets.Expression}
    (hi : nodes[i]? = some node) (child : Usize) (hc : child ∈ children node) : child.val < i := by
  have hb := (List.getElem?_eq_some_iff.mp hi).1
  have hq : i < source.length := h.length_eq ▸ hb
  have hr := h.get_row hi (List.getElem?_eq_getElem hq)
  simpa [List.length_take, Nat.min_eq_left hq.le] using hr.children_lt child hc

private theorem getElem?_of_prefix {α : Type} {before after : List α} {i : Nat} {a : α}
    (h : before[i]? = some a) (hp : before <+: after) : after[i]? = some a := by
  obtain ⟨suffix, rfl⟩ := hp
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]

def Lowered (nm : Option Nat → Sym) (names : Nat → Name) (arena : store.Store)
    (before : List grade_buckets.Expression) (prior : List Rel) (count : Nat) (q : Rel)
    (root : Usize) (out : Vec grade_buckets.Expression) : Prop :=
  ∃ source, NodesAt nm names arena out.val source ∧ before <+: out.val ∧ prior <+: source ∧
    out.val.length = before.length + count ∧ root.val + 1 = out.val.length ∧ source[root.val]? = some q

private theorem finish_lower_spec (before nodes : Vec grade_buckets.Expression)
    (prior source : List Rel) (count : Nat) (node : grade_buckets.Expression) (q : Rel)
    (hn : NodesAt nm names arena nodes.val source) (hr : RowAt nm names arena source node q)
    (hp : before.val <+: nodes.val) (hs : prior <+: source)
    (hcount : nodes.val.length + 1 = before.val.length + count)
    (hroom : before.val.length + count ≤ Usize.max) :
    (do let out ← Vec.push nodes node; ok (nodes.len, out))
      ⦃ root out => Lowered nm names arena before.val prior count q root out ⦄ := by
  step with Vec.push_spec nodes node (by omega) as ⟨out, hout⟩
  have hlen : source.length = nodes.val.length := hn.length_eq
  refine ⟨source ++ [q], ?_, ?_, hs.trans ⟨[q], rfl⟩, ?_, ?_, ?_⟩
  · rw [hout]
    exact .snoc hn hr
  · rw [hout]
    exact hp.trans ⟨[node], rfl⟩
  · simpa [hout] using hcount
  · simp [hout]
  · simp only [Vec.len_val, Vec.length, ← hlen, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero]

/-- Lowering appends exactly one row per constructor and returns the final
row as the root, preserving all earlier rows and root interpretations. -/
theorem lower_spec (nodes : Vec grade_buckets.Expression) {e : eval.Expr} {q : Rel} {prior : List Rel}
    (hq : ExprAt nm names arena e q) (hn : NodesAt nm names arena nodes.val prior)
    (hroom : nodes.val.length + exprNodes e ≤ Usize.max) :
    grade_buckets.lower nodes e ⦃ root out => Lowered nm names arena nodes.val prior (exprNodes e) q root out ⦄ := by
  induction hq generalizing nodes prior with
  | zero =>
    rw [grade_buckets.lower]
    simp only [bind_ok]
    exact finish_lower_spec nodes nodes prior prior _ _ _ hn .zero (by exact ⟨[], by simp⟩)
      (by exact ⟨[], by simp⟩) rfl hroom
  | span h =>
    rw [grade_buckets.lower]
    simp only [bind_ok]
    exact finish_lower_spec nodes nodes prior prior _ _ _ hn (.span h) (by exact ⟨[], by simp⟩)
      (by exact ⟨[], by simp⟩) rfl hroom
  | call i =>
    rw [grade_buckets.lower]
    simp only [bind_ok]
    exact finish_lower_spec nodes nodes prior prior _ _ _ hn (.call i) (by exact ⟨[], by simp⟩)
      (by exact ⟨[], by simp⟩) rfl hroom
  | @or a b x y hx hy ihA ihB | @seq a b x y hx hy ihA ihB | @and a b x y hx hy ihA ihB =>
    rw [grade_buckets.lower]
    rw [exprNodes] at hroom ⊢
    have hroomA : nodes.val.length + exprNodes a ≤ Usize.max := by omega
    step with ihA nodes hn hroomA as ⟨pair, ha⟩
    obtain ⟨left, afterLeft⟩ := pair
    obtain ⟨ls, hls, hrawL, hsrcL, hlenL, _, hl⟩ := ha
    change afterLeft.val.length = nodes.val.length + exprNodes a at hlenL
    have hroomB : afterLeft.val.length + exprNodes b ≤ Usize.max := by omega
    step with ihB afterLeft hls hroomB as ⟨pairB, hb⟩
    obtain ⟨right, afterRight⟩ := pairB
    obtain ⟨rs, hrs, hrawR, hsrcR, hlenR, _, hr⟩ := hb
    change afterRight.val.length = afterLeft.val.length + exprNodes b at hlenR
    have hl' := getElem?_of_prefix hl hsrcR
    have hlen : afterRight.val.length + 1 = nodes.val.length + (exprNodes a + exprNodes b + 1) := by omega
    change WP.spec (Bind.bind (ok (afterRight, _)) _) _
    rw [bind_tc_ok]
    refine finish_lower_spec nodes afterRight prior rs _ _ _ hrs ?_ (hrawL.trans hrawR) (hsrcL.trans hsrcR)
      hlen hroom
    first | exact .or hl' hr | exact .seq hl' hr | exact .and hl' hr
  | @conv a x hx ih =>
    rw [grade_buckets.lower]
    rw [exprNodes] at hroom ⊢
    have hroomA : nodes.val.length + exprNodes a ≤ Usize.max := by omega
    step with ih nodes hn hroomA as ⟨pair, ha⟩
    obtain ⟨root, afterInner⟩ := pair
    obtain ⟨source, hsource, hraw, hsrc, hlen, _, hr⟩ := ha
    change afterInner.val.length = nodes.val.length + exprNodes a at hlen
    change WP.spec (Bind.bind (ok (afterInner, _)) _) _
    rw [bind_tc_ok]
    exact finish_lower_spec nodes afterInner prior source _ _ _ hsource (.conv hr) hraw hsrc (by omega) hroom

private def remainingNodes (defs : List eval.Expr) (cursor : Nat) : Nat :=
  ((defs.drop cursor).map exprNodes).sum

private def RootsAt (names : Nat → Name) (P : Program) (roots : List Usize) (source : List Rel) : Prop :=
  ∀ i root, roots[i]? = some root → source[root.val]? = some (P.body (names i))

/-- The definition table and query of a lowered graph name the same source
relations as the original program and query. -/
structure GraphAt (nm : Option Nat → Sym) (names : Nat → Name) (arena : store.Store)
    (P : Program) (q : Rel) (graph : grade_buckets.Graph) (source : List Rel) : Prop where
  nodes : NodesAt nm names arena graph.nodes.val source
  definitions : ∀ i : Nat, match graph.definitions.val[i]? with
    | none => P.body (names i) = .zero
    | some root => source[root.val]? = some (P.body (names i))
  query : source[graph.query.val]? = some q

private theorem lower_graph_loop_spec (defs : Slice eval.Expr) (P : Program)
    (hP : ProgramAt nm names arena defs P) (hroom : remainingNodes defs.val 0 ≤ Usize.max) :
    grade_buckets.lower_graph_loop defs (Vec.new _) (Vec.new _) 0#usize ⦃ nodes roots =>
      ∃ source, NodesAt nm names arena nodes.val source ∧ RootsAt names P roots.val source ∧
        nodes.val.length = remainingNodes defs.val 0 ∧ roots.val.length = defs.val.length ⦄ := by
  unfold grade_buckets.lower_graph_loop
  let I (st : Vec grade_buckets.Expression × Vec Usize × Usize) : Prop :=
    ∃ source, NodesAt nm names arena st.1.val source ∧ RootsAt names P st.2.1.val source ∧
      st.2.2.val ≤ defs.val.length ∧ st.2.1.val.length = st.2.2.val ∧
      st.1.val.length + remainingNodes defs.val st.2.2.val = remainingNodes defs.val 0
  apply loop.spec_decr_nat (fun st : Vec grade_buckets.Expression × Vec Usize × Usize =>
    defs.val.length - st.2.2.val) I
  · rintro ⟨nodes, roots, cursor⟩ ⟨source, hnodes, hroots, hcursor, hrootsLen, hsize⟩
    change cursor.val ≤ defs.val.length at hcursor
    change roots.val.length = cursor.val at hrootsLen
    change nodes.val.length + remainingNodes defs.val cursor.val = remainingNodes defs.val 0 at hsize
    unfold grade_buckets.lower_graph_loop.body
    dsimp only
    split
    · have hidx : cursor.val < defs.val.length := by scalar_tac
      step with Slice.index_usize_spec defs cursor hidx as ⟨e, he⟩
      have hq := hP cursor.val
      rw [List.getElem?_eq_getElem hidx, ← he] at hq
      have hcount : remainingNodes defs.val cursor.val = exprNodes e + remainingNodes defs.val (cursor.val + 1) := by
        simp only [remainingNodes, List.drop_eq_getElem_cons hidx, List.map_cons, List.sum_cons, ← he]
      have hnodeRoom : nodes.val.length + exprNodes e ≤ Usize.max := by omega
      step with lower_spec nodes hq hnodes hnodeRoom as ⟨root, next, hnext⟩
      obtain ⟨qs, hqs, _, hprefix, hlen, _, hroot⟩ := hnext
      have hroomRoots : roots.val.length < Usize.max := by rw [hrootsLen]; exact hidx.trans_le defs.length_ineq
      step with Vec.push_spec roots root hroomRoots as ⟨newRoots, hr⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨nextCursor, hnc⟩
      have hcursor' : nextCursor.val = cursor.val + 1 := by scalar_tac
      have hlenR : newRoots.val.length = nextCursor.val := by simp [hr, hrootsLen, hcursor']
      have hsize' : next.val.length + remainingNodes defs.val nextCursor.val = remainingNodes defs.val 0 := by
        rw [hcursor', hlen]
        omega
      have hcursorBound : nextCursor.val ≤ defs.val.length := by omega
      have hdecreases : defs.val.length - nextCursor.val < defs.val.length - cursor.val := by omega
      refine ⟨⟨qs, hqs, ?_, hcursorBound, hlenR, hsize'⟩, hdecreases⟩
      intro i r hit
      rw [hr] at hit
      by_cases hi : i < roots.val.length
      · rw [List.getElem?_append_left hi] at hit
        exact getElem?_of_prefix (hroots i r hit) hprefix
      · have hb := (List.getElem?_eq_some_iff.mp hit).1
        have heq : i = roots.val.length := by simp at hb; omega
        subst i
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq] at hit
        subst r
        simpa only [hrootsLen] using hroot
    · have he : cursor.val = defs.val.length := by scalar_tac
      have hfinal : nodes.val.length = remainingNodes defs.val 0 := by
        simpa [he, remainingNodes] using hsize
      rw [WP.spec_ok]
      exact ⟨source, hnodes, hroots, hfinal, hrootsLen.trans he⟩
  · refine ⟨[], .nil, ?_, by simp, by simp, by simp⟩
    intro i root h
    simp at h

/-- Lowering a represented program and query preserves both root lookups,
validates backward child references, and accounts for every stored row. -/
theorem lower_graph_spec (defs : Slice eval.Expr) (e : eval.Expr) (P : Program) (q : Rel)
    (hP : ProgramAt nm names arena defs P) (hq : ExprAt nm names arena e q)
    (hroom : lowerGraphSize defs e ≤ Usize.max) :
    grade_buckets.lower_graph defs e ⦃ graph => ∃ source, GraphAt nm names arena P q graph source ∧
      graph.nodes.val.length = lowerGraphSize defs e ∧ graph.definitions.val.length = defs.val.length ⦄ := by
  rw [grade_buckets.lower_graph]
  have hsize : remainingNodes defs.val 0 + exprNodes e = lowerGraphSize defs e := by
    simp [remainingNodes, lowerGraphSize]
  have hroomD : remainingNodes defs.val 0 ≤ Usize.max := by omega
  step with lower_graph_loop_spec defs P hP hroomD as ⟨nodes, roots, source, hn, hrs, hlenN, hlenR⟩
  have hroomQ : nodes.val.length + exprNodes e ≤ Usize.max := by omega
  step with lower_spec nodes hq hn hroomQ as ⟨root, out, hresult⟩
  obtain ⟨meanings, hnodes, _, hprev, hlen, _, hquery⟩ := hresult
  refine ⟨meanings, ⟨hnodes, ?_, hquery⟩, by omega, hlenR⟩
  intro i
  cases hr : roots.val[i]? with
  | some j => exact getElem?_of_prefix (hrs i j hr) hprev
  | none =>
    have hb : defs.val.length ≤ i := hlenR ▸ List.getElem?_eq_none_iff.mp hr
    have h := hP i
    rwa [List.getElem?_eq_none hb] at h


theorem RowAt.extends {source : List Rel} {raw : grade_buckets.Expression} {q : Rel} {next : store.Store}
    (h : RowAt nm names arena source raw q) (he : Extends arena next) : RowAt nm names next source raw q := by
  cases h with
  | zero => exact .zero
  | span hspan => exact .span (hspan.extends he)
  | call i => exact .call i
  | or ha hb => exact .or ha hb
  | seq ha hb => exact .seq ha hb
  | and ha hb => exact .and ha hb
  | conv ha => exact .conv ha

theorem NodesAt.extends {raw : List grade_buckets.Expression} {source : List Rel} {next : store.Store}
    (h : NodesAt nm names arena raw source) (he : Extends arena next) : NodesAt nm names next raw source := by
  induction h with
  | nil => exact .nil
  | snoc _ hrow ih => exact .snoc ih (hrow.extends he)

theorem GraphAt.extends {P : Program} {q : Rel} {graph : grade_buckets.Graph} {source : List Rel}
    {next : store.Store} (h : GraphAt nm names arena P q graph source) (he : Extends arena next) :
    GraphAt nm names next P q graph source :=
  ⟨h.nodes.extends he, h.definitions, h.query⟩

/-- Fresh sessions retain the validated graph and start with no completed
weight. Even weight zero has not yet been requested at this point. -/
theorem new_spec (defs : Slice eval.Expr) (e : eval.Expr) (P : Program) (q : Rel) (maxBudget : Usize)
    (hP : ProgramAt nm names arena defs P) (hq : ExprAt nm names arena e q)
    (hroom : lowerGraphSize defs e ≤ Usize.max) :
    grade_buckets.GradedBuckets.new arena defs e maxBudget ⦃ state =>
      state.arena = arena ∧ state.max_budget = maxBudget ∧ state.history.val = [] ∧
      ∃ source, GraphAt nm names arena P q state.graph source ⦄ := by
  rw [grade_buckets.GradedBuckets.new]
  step with lower_graph_spec defs e P q hP hq hroom as ⟨graph, source, hg, _, _⟩
  exact ⟨rfl, source, hg⟩

open RwLog.Optimized (GradedDerives)

/-- A completed bucket has an exact span list at each represented node. -/
structure BucketAt (nm : Option Nat → Sym) (arena : store.Store) (P : Program) (source : List Rel)
    (weight : Nat) (values : Vec eval.Answers) (read : Nat → List Span) : Prop where
  length : values.val.length = source.length
  answers : ∀ i a, values.val[i]? = some a → AnswersAt nm arena a (read i)
  exact_spans : ∀ i q, source[i]? = some q → ∀ s, s ∈ read i ↔ GradedDerives P weight q s

/-- Every physical history row represents its own exact derivation weight. -/
def HistoryAt (nm : Option Nat → Sym) (arena : store.Store) (P : Program) (source : List Rel)
    (history : List (Vec eval.Answers)) (read : Nat → Nat → List Span) : Prop :=
  ∀ w values, history[w]? = some values → BucketAt nm arena P source w values (read w)

theorem BucketAt.extends {P : Program} {source : List Rel} {weight : Nat} {values : Vec eval.Answers}
    {read : Nat → List Span} {next : store.Store} (h : BucketAt nm arena P source weight values read)
    (he : Extends arena next) : BucketAt nm next P source weight values read :=
  ⟨h.length, fun i a ha => (h.answers i a ha).extends he, h.exact_spans⟩

theorem HistoryAt.extends {P : Program} {source : List Rel} {history : List (Vec eval.Answers)}
    {read : Nat → Nat → List Span} {next : store.Store} (h : HistoryAt nm arena P source history read)
    (he : Extends arena next) : HistoryAt nm next P source history read :=
  fun w values hw => (h w values hw).extends he

/-- Reading a completed weight returns its exact query spans. An absent
weight reports separately from a completed bucket with an empty list. -/
theorem at_weight_spec (state : grade_buckets.GradedBuckets) (weight : Usize)
    {P : Program} {q : Rel} {source : List Rel} {read : Nat → Nat → List Span}
    (hg : GraphAt nm names state.arena P q state.graph source)
    (hh : HistoryAt nm state.arena P source state.history.val read) :
    grade_buckets.GradedBuckets.at_weight state weight ⦃ result =>
      match result with
      | none => state.history.val.length ≤ weight.val
      | some answers => weight.val < state.history.val.length ∧
          AnswersAt nm state.arena answers (read weight.val state.graph.query.val) ∧
          ∀ s, s ∈ read weight.val state.graph.query.val ↔ GradedDerives P weight.val q s ⦄ := by
  rw [grade_buckets.GradedBuckets.at_weight]
  split
  · have hweight : weight.val < state.history.val.length := by scalar_tac
    step with Vec.index_usize_spec state.history weight hweight as ⟨values, hv⟩
    have hlook : state.history.val[weight.val]? = some values := by
      rw [List.getElem?_eq_getElem hweight, hv]
    have hvalues := hh weight.val values hlook
    have hidx : state.graph.query.val < values.val.length :=
      hvalues.length.symm ▸ (List.getElem?_eq_some_iff.mp hg.query).1
    step with Vec.index_usize_spec values state.graph.query hidx as ⟨answer, ha⟩
    have hread : values.val[state.graph.query.val]? = some answer := by
      rw [List.getElem?_eq_getElem hidx, ha]
    exact ⟨hweight, hvalues.answers _ _ hread, hvalues.exact_spans _ _ hg.query⟩
  · rw [WP.spec_ok]
    scalar_tac


def ExactAnswersAt (nm : Option Nat → Sym) (arena : store.Store) (P : Program) (weight : Nat)
    (q : Rel) (raw : eval.Answers) : Prop :=
  ∃ spans, AnswersAt nm arena raw spans ∧ ∀ span, span ∈ spans ↔ GradedDerives P weight q span

private theorem call_predecessor {P : Program} {callee : Name} {w : Nat} {q : Rel} {span : Span}
    (h : GradedDerives P w q span) (he : q = .call callee) :
    ∃ k, k + 1 = w ∧ GradedDerives P k (P.body callee) span := by
  cases h <;> cases he
  exact ⟨_, rfl, by assumption⟩

private theorem call_weight_iff (P : Program) (callee : Name) (weight : Nat) (span : Span) :
    GradedDerives P (weight + 1) (.call callee) span ↔ GradedDerives P weight (P.body callee) span := by
  constructor
  · intro h
    obtain ⟨k, hk, hs⟩ := call_predecessor h rfl
    have he : k = weight := by omega
    exact he ▸ hs
  · exact GradedDerives.call

theorem zero_no_derivation {P : Program} {weight : Nat} {span : Span}
    (h : GradedDerives P weight .zero span) : False := by cases h

private theorem span_weight_iff (P : Program) (weight : Nat) (source span : Span) :
    GradedDerives P weight (.span source) span ↔ weight = 1 ∧ span = source := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact .span _

theorem span_at_spec (raw : span.Span) (weight : Usize) {P : Program} {source : Span}
    (hspan : SpanAt nm arena.nodes.val raw source) :
    grade_buckets.span_at raw weight ⦃ answers => ExactAnswersAt nm arena P weight.val (.span source) answers ⦄ := by
  rw [grade_buckets.span_at]
  split
  · have hw : weight.val = 1 := by scalar_tac
    rw [WP.spec_ok, hw]
    exact ⟨[source], .cons hspan .nil, fun span => by simp [span_weight_iff]⟩
  · have hw : weight.val ≠ 1 := by scalar_tac
    rw [WP.spec_ok]
    exact ⟨[], .nil, fun span => by simp [span_weight_iff, hw]⟩

theorem call_at_spec (graph : grade_buckets.Graph) (history : Slice (Vec eval.Answers))
    (weight index : Usize) {P : Program} {q : Rel} {source : List Rel} {read : Nat → Nat → List Span}
    (hg : GraphAt nm names arena P q graph source) (hh : HistoryAt nm arena P source history.val read)
    (hweight : weight.val = history.val.length) :
    grade_buckets.call_at graph history weight index ⦃ answers =>
      ExactAnswersAt nm arena P weight.val (.call (names index.val)) answers ⦄ := by
  rw [grade_buckets.call_at]
  split
  · have hw : weight.val = 0 := by scalar_tac
    rw [WP.spec_ok, hw]
    refine ⟨[], .nil, ?_⟩
    intro span
    simp only [List.not_mem_nil, false_iff]
    intro h
    exact (Nat.lt_irrefl 0 (RwLog.Optimized.GradeBuckets.derive_positive h))
  · have hw : 0 < weight.val := by scalar_tac
    dsimp only
    split
    · have hi : graph.definitions.val.length ≤ index.val := by scalar_tac
      have hbody := hg.definitions index.val
      rw [List.getElem?_eq_none hi] at hbody
      rw [WP.spec_ok]
      refine ⟨[], .nil, ?_⟩
      intro span
      simp only [List.not_mem_nil, false_iff]
      intro h
      have hw' : weight.val = (weight.val - 1) + 1 := by omega
      rw [hw', call_weight_iff, hbody] at h
      exact zero_no_derivation h
    · have hi : index.val < graph.definitions.val.length := by scalar_tac
      step with Vec.index_usize_spec graph.definitions index hi as ⟨root, hroot⟩
      have hbody := hg.definitions index.val
      rw [List.getElem?_eq_getElem hi, ← hroot] at hbody
      step with Usize.sub_spec (x := weight) (y := 1#usize) (by scalar_tac) as ⟨prior, hp⟩
      have hprior : prior.val + 1 = weight.val := by scalar_tac
      have hb : prior.val < history.val.length := by omega
      step with Slice.index_usize_spec history prior hb as ⟨values, hv⟩
      have hlook : history.val[prior.val]? = some values := by rw [List.getElem?_eq_getElem hb, hv]
      have hvalues := hh prior.val values hlook
      have hslot : root.val < values.val.length := hvalues.length.symm ▸ (List.getElem?_eq_some_iff.mp hbody).1
      step with Vec.index_usize_spec values root hslot as ⟨stored, hs⟩
      have hanswer : values.val[root.val]? = some stored := by rw [List.getElem?_eq_getElem hslot, hs]
      step with copy_answers_spec (hvalues.answers _ _ hanswer) as ⟨copied, hc⟩
      refine ⟨_, hc, fun span => ?_⟩
      rw [← hprior, call_weight_iff]
      exact hvalues.exact_spans _ _ hbody span

end RwLogVerified.GradeBuckets
