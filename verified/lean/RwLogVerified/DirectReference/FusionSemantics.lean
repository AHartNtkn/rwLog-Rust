import RwLogVerified.DirectReference.CrossExecution
import RwLogVerified.DirectReference.ReadSpanFinish
import RwLogVerified.DirectReference.ReadBank
import RwLog.SpanLayer.Bridge

/-! Correctness of the native scoped fusion equations and of the span they
select from the solved bank. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result RwLog rwlog_certificate rwlog_certificate.rwlog_term
open Runtime.Term (Node View TermAt EqsSat DecisionAt eq_sat_exact)

private def referenceFusion (meet : Bool) (left right : Span) : Option Span :=
  if meet then left.meet right else left.compose right

private theorem reference_denotation (meet : Bool) (left right : Span) (M : Interp) :
    ((referenceFusion meet left right).map (Span.denAt M)).getD ∅ =
      if meet then left.denAt M ∩ right.denAt M else PRel.comp (left.denAt M) (right.denAt M) := by
  cases meet
  · exact left.compose_denAt M right
  · exact left.meet_denAt M right

/-- A uniformly exact candidate ensures the reference retains the product
and produces a span with the same denotation in every interpretation. -/
private theorem reference_of_exact (meet : Bool) (left right actual : Span)
    (exact : ∀ M, actual.denAt M =
      if meet then left.denAt M ∩ right.denAt M else PRel.comp (left.denAt M) (right.denAt M)) :
    ∃ reference, referenceFusion meet left right = some reference ∧
      ∀ M, actual.denAt M = reference.denAt M := by
  have same (M : Interp) := (exact M).trans (reference_denotation meet left right M).symm
  cases fused : referenceFusion meet left right with
  | none =>
    have impossible : actual.denAt Set.univ = ∅ := by simpa [fused] using same Set.univ
    exact (Set.not_nonempty_empty (impossible ▸ actual.denAt_univ_nonempty)).elim
  | some row =>
    exact ⟨row, rfl, fun M => by simpa [fused] using same M⟩

/-- The reference drops a product exactly when its boundary equations have
no finite-term solution under the unrestricted interpretation. -/
private theorem reference_none_iff (meet : Bool) (left right : Span) :
    referenceFusion meet left right = none ↔
      (if meet then left.denAt Set.univ ∩ right.denAt Set.univ
        else PRel.comp (left.denAt Set.univ) (right.denAt Set.univ)) = ∅ := by
  rw [← reference_denotation meet left right Set.univ]
  cases referenceFusion meet left right with
  | none => simp
  | some row =>
    simp only [Option.some_ne_none, Option.map_some, Option.getD_some, false_iff]
    intro empty
    exact Set.not_nonempty_empty (empty ▸ row.denAt_univ_nonempty)

private theorem RowSpanAt.guard_scoped {nodes : Slice Node} {spell : Nat → Sym} {guards : List Usize}
    {row : machine.Row} {span : Span} (known : RowSpanAt nodes spell guards row span)
    {pat : Pat} (member : pat ∈ span.c) :
    ∀ x ∈ pat.vars, x < row.width.val := by
  obtain ⟨i, atPat⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨_, _, exactTerm⟩ := known.guardAt i pat atPat
  exact exactTerm.variables_lt

private def shift (offset : Nat) (p : Pat) : Pat := p.rename (offset + ·)

private def outerRight (operation : machine.Binary) (offset : Nat) (a b : Span) : Pat :=
  match operation with
  | .Compose => shift offset b.r
  | _ => a.r

private def boundariesAgree {W : Type} (operation : machine.Binary) (offset : Nat)
    (a b : Span) (σ : Nat → Term W) : Prop :=
  match operation with
  | .Compose => a.r.bind σ = (shift offset b.l).bind σ
  | .Meet => a.l.bind σ = (shift offset b.l).bind σ ∧ a.r.bind σ = (shift offset b.r).bind σ
  | .Union => True

private def scopedFusion (operation : machine.Binary) (offset : Nat) (a b : Span) : Span :=
  ⟨a.l, outerRight operation offset a b, a.c ++ b.c.map (shift offset)⟩

private def substitute (span : Span) (θ : Nat → Pat) : Span :=
  ⟨span.l.bind θ, span.r.bind θ, span.c.map (·.bind θ)⟩

def fusionDenotation (operation : machine.Binary) (M : Interp) (a b : Span) : PRel :=
  match operation with
  | .Compose => PRel.comp (a.denAt M) (b.denAt M)
  | .Meet => a.denAt M ∩ b.denAt M
  | .Union => ∅

private theorem width_capacity (width : Usize) : width.val ≤ 2 ^ UScalarTy.Usize.numBits :=
  Nat.le_of_lt width.hmax

private theorem native_equations {nodes : Slice Node} {spell : Nat → Sym}
    {guards : List Usize} {first second : machine.Row} {a b : Span}
    {width : Usize} (widthAt : width.val = first.width.val + second.width.val)
    (left : RowSpanAt nodes spell guards first a) (right : RowSpanAt nodes spell guards second b)
    (operation : machine.Binary) :
    Runtime.Term.InitialEquations nodes spell width (fusionEquations operation first second) ∧
      (∀ {W : Type} (σ : Nat → Term W),
        EqsSat nodes spell width.val σ (fusionEquations operation first second) ↔
          boundariesAgree operation first.width.val a b σ) := by
  have leftFits : first.width.val ≤ width.val := by omega
  have l0 := left.left.widen leftFits (width_capacity width)
  have r0 := left.right.widen leftFits (width_capacity width)
  have l1 : TermAt nodes spell width.val ⟨second.left, first.width⟩ (shift first.width.val b.l) :=
    right.left.relocate first.width first.width.val (by simp) (by omega) (width_capacity width)
  have r1 : TermAt nodes spell width.val ⟨second.right, first.width⟩ (shift first.width.val b.r) :=
    right.right.relocate first.width first.width.val (by simp) (by omega) (width_capacity width)
  refine ⟨?_, ?_⟩
  · intro equation member
    cases operation <;> simp [fusionEquations] at member
    · subst equation
      exact ⟨⟨_, r0⟩, ⟨_, l1⟩⟩
    · rcases member with rfl | rfl
      · exact ⟨⟨_, l0⟩, ⟨_, l1⟩⟩
      · exact ⟨⟨_, r0⟩, ⟨_, r1⟩⟩
  · intro W σ
    cases operation <;> simp [boundariesAgree, fusionEquations, Runtime.Term.EqsSat,
      eq_sat_exact σ l0 l1, eq_sat_exact σ r0 l1, eq_sat_exact σ r0 r1]

/-- No native fusion equation can be malformed when both retained rows
decode in their own widths and the matcher allocated the combined width. -/
theorem fusion_initial_equations {nodes : Slice Node} {spell : Nat → Sym}
    {guards : List Usize} {first second : machine.Row} {a b : Span}
    {width : Usize} (widthAt : width.val = first.width.val + second.width.val)
    (left : RowSpanAt nodes spell guards first a) (right : RowSpanAt nodes spell guards second b)
    (operation : machine.Binary) :
    Runtime.Term.InitialEquations nodes spell width (fusionEquations operation first second) :=
  (native_equations widthAt left right operation).1

private def merge (offset : Nat) (a b : Nat → GTerm) (x : Nat) : GTerm :=
  if x < offset then a x else b (x - offset)

private theorem bind_merge_left {offset : Nat} {p : Pat} {a b : Nat → GTerm}
    (fits : ∀ x ∈ p.vars, x < offset) : p.bind (merge offset a b) = p.bind a := by
  apply Term.bind_congr
  intro x occurs
  simp [merge, fits x occurs]

private theorem bind_shift {W : Type} (offset : Nat) (p : Pat) (σ : Nat → Term W) :
    (shift offset p).bind σ = p.bind (fun x => σ (offset + x)) := by
  simp [shift, Term.rename]

private theorem bind_merge_right (offset : Nat) (p : Pat) (a b : Nat → GTerm) :
    (shift offset p).bind (merge offset a b) = p.bind b := by
  rw [bind_shift]
  show p.bind _ = p.bind _
  apply Term.bind_congr
  intro x _
  have after : ¬ offset + x < offset := by omega
  simp [merge, after]

private theorem scoped_product {nodes : Slice Node} {spell : Nat → Sym} {guards : List Usize}
    {first : machine.Row} {a b : Span}
    (left : RowSpanAt nodes spell guards first a) {operation : machine.Binary}
    (kind : operation ≠ .Union) (M : Interp) (p : GTerm × GTerm) :
    p ∈ fusionDenotation operation M a b ↔
      ∃ σ : Nat → GTerm, boundariesAgree operation first.width.val a b σ ∧
        p.1 = a.l.bind σ ∧ p.2 = (outerRight operation first.width.val a b).bind σ ∧
        ∀ c ∈ (scopedFusion operation first.width.val a b).c, c.bind σ ∈ M := by
  have guardMerge {u v : Nat → GTerm}
      (lc : ∀ c ∈ a.c, c.bind u ∈ M) (rc : ∀ c ∈ b.c, c.bind v ∈ M) :
      ∀ c ∈ (scopedFusion operation first.width.val a b).c, c.bind (merge first.width.val u v) ∈ M := by
    intro c member
    rcases List.mem_append.mp member with l | r
    · rw [bind_merge_left (left.guard_scoped l)]
      exact lc c l
    · obtain ⟨raw, atRaw, rfl⟩ := List.mem_map.mp r
      rw [bind_merge_right]
      exact rc raw atRaw
  have guardLeft {σ : Nat → GTerm}
      (cAt : ∀ c ∈ (scopedFusion operation first.width.val a b).c, c.bind σ ∈ M) :
      ∀ c ∈ a.c, c.bind σ ∈ M := fun c atC => cAt c (List.mem_append_left _ atC)
  have guardRight {σ : Nat → GTerm}
      (cAt : ∀ c ∈ (scopedFusion operation first.width.val a b).c, c.bind σ ∈ M) :
      ∀ c ∈ b.c, c.bind (fun x => σ (first.width.val + x)) ∈ M := by
    intro c atC
    rw [← bind_shift]
    exact cAt _ (List.mem_append_right _ (List.mem_map.mpr ⟨c, atC, rfl⟩))
  cases operation with
  | Union => exact (kind rfl).elim
  | Compose =>
    constructor
    · rintro ⟨m, ⟨u, hl, hm, lc⟩, ⟨v, hm', hr, rc⟩⟩
      refine ⟨merge first.width.val u v, ?_, ?_, ?_, guardMerge lc rc⟩
      · change a.r.bind _ = (shift _ b.l).bind _
        rw [bind_merge_left left.right.variables_lt, bind_merge_right]
        exact hm.symm.trans hm'
      · rw [bind_merge_left left.left.variables_lt]
        exact hl
      · change p.2 = (shift _ b.r).bind _
        rwa [bind_merge_right]
    · rintro ⟨σ, equal, hl, hr, guardsAt⟩
      refine ⟨a.r.bind σ, ⟨σ, hl, rfl, guardLeft guardsAt⟩,
        ⟨fun x => σ (first.width.val + x), ?_, ?_, guardRight guardsAt⟩⟩
      · exact equal.trans (bind_shift _ _ _)
      · exact hr.trans (bind_shift _ _ _)
  | Meet =>
    constructor
    · rintro ⟨⟨u, hl, hr, lc⟩, ⟨v, hl', hr', rc⟩⟩
      refine ⟨merge first.width.val u v, ⟨?_, ?_⟩, ?_, ?_, guardMerge lc rc⟩
      · rw [bind_merge_left left.left.variables_lt, bind_merge_right, ← hl, hl']
      · rw [bind_merge_left left.right.variables_lt, bind_merge_right, ← hr, hr']
      · rwa [bind_merge_left left.left.variables_lt]
      · change p.2 = a.r.bind _
        rwa [bind_merge_left left.right.variables_lt]
    · rintro ⟨σ, ⟨sameL, sameR⟩, hl, hr, guardsAt⟩
      refine ⟨⟨σ, hl, hr, guardLeft guardsAt⟩,
        ⟨fun x => σ (first.width.val + x), ?_, ?_, guardRight guardsAt⟩⟩
      · exact hl.trans (sameL.trans (bind_shift _ _ _))
      · exact hr.trans (sameR.trans (bind_shift _ _ _))

private theorem matches_substitute {operation : machine.Binary} {offset : Nat} {a b : Span}
    {θ : Nat → Pat} (satisfies : boundariesAgree operation offset a b θ) (σ : Nat → GTerm) :
    boundariesAgree operation offset a b (fun x => (θ x).bind σ) := by
  cases operation with
  | Union => trivial
  | Compose =>
    exact (Term.bind_bind θ σ a.r).symm.trans ((congrArg (Term.bind σ) satisfies).trans (Term.bind_bind θ σ _))
  | Meet =>
    exact ⟨(Term.bind_bind θ σ a.l).symm.trans
      ((congrArg (Term.bind σ) satisfies.1).trans (Term.bind_bind θ σ _)),
      (Term.bind_bind θ σ a.r).symm.trans
      ((congrArg (Term.bind σ) satisfies.2).trans (Term.bind_bind θ σ _))⟩

private theorem solved_denotation {nodes : Slice Node} {spell : Nat → Sym} {guards : List Usize}
    {first : machine.Row} {a b : Span} {operation : machine.Binary}
    (left : RowSpanAt nodes spell guards first a) (kind : operation ≠ .Union)
    {θ : Nat → Pat} (satisfies : boundariesAgree operation first.width.val a b θ)
    (factor : ∀ σ : Nat → GTerm, boundariesAgree operation first.width.val a b σ → ∀ x, (θ x).bind σ = σ x)
    (M : Interp) :
    (substitute (scopedFusion operation first.width.val a b) θ).denAt M =
      fusionDenotation operation M a b := by
  ext p
  rw [scoped_product left kind]
  constructor
  · rintro ⟨σ, hl, hr, guardsAt⟩
    refine ⟨fun x => (θ x).bind σ, matches_substitute satisfies σ, ?_, ?_, ?_⟩
    · exact hl.trans (Term.bind_bind θ σ _)
    · exact hr.trans (Term.bind_bind θ σ _)
    · intro c atC
      rw [← Term.bind_bind]
      exact guardsAt _ (List.mem_map.mpr ⟨c, atC, rfl⟩)
  · rintro ⟨σ, matched, hl, hr, guardsAt⟩
    have fixed (c : Pat) : (c.bind θ).bind σ = c.bind σ := by
      rw [Term.bind_bind]
      exact Term.bind_congr (fun x _ => factor σ matched x)
    refine ⟨σ, hl.trans (fixed _).symm, hr.trans (fixed _).symm, ?_⟩
    intro c atC
    obtain ⟨old, atOld, rfl⟩ := List.mem_map.mp atC
    rw [fixed]
    exact guardsAt old atOld

/-- The exact port views and both retained guard intervals selected by the
native reader after a solve, interpreted through its actual binding bank. -/
structure ArenaSolvedFusionAt (input : machine.Input) (nodes : alloc.vec.Vec Node)
    (guards : alloc.vec.Vec Usize) (operation : machine.Binary) (leftRow rightRow : machine.Row)
    (spell : Nat → Sym) (solved : direct.Unifier) (a b : Span) (ctx : ReadContext)
    (original : Span) (first second : List Pat) : Prop where
  scope : ctx.scope = .Solved solved.state.bindings
  source : input.terms.deref = ctx.source
  arena : ctx.base = nodes.deref
  spelling : ctx.spell = spell
  well : ctx.Well
  left : ctx.Input ⟨leftRow.left, 0#usize⟩ original.l
  right : ctx.Input (fusionEndpoint operation leftRow rightRow) original.r
  firstAt : GuardRangeAt ctx input guards.val
    ⟨leftRow.first_guard, leftRow.end_guard, 0#usize⟩ first
  secondAt : GuardRangeAt ctx input guards.val
    ⟨rightRow.first_guard, rightRow.end_guard, leftRow.width⟩ second
  split : original.c = first ++ second
  meaning : ∀ M, original.denAt M = fusionDenotation operation M a b

abbrev SolvedFusionAt (state : machine.Reference) (input : machine.MatchInput) :=
  ArenaSolvedFusionAt state.input state.nodes state.guards input.pair.operation input.first input.second

/-- Every admitted match uses one scope and one most-general substitution for
both endpoints and all guards, preserving the product in every interpretation. -/
theorem match_solved_arena_span (input : machine.Input) (nodes : alloc.vec.Vec Node)
    (guards : alloc.vec.Vec Usize) (operation : machine.Binary) (leftRow rightRow : machine.Row)
    (symbols : Slice String) {spell : Nat → Sym} {a b : Span} {width : Usize} {job : direct.Unifier}
    (widthAt : width.val = leftRow.width.val + rightRow.width.val)
    (left : RowSpanAt nodes.deref spell guards.val leftRow a)
    (right : RowSpanAt nodes.deref spell guards.val rightRow b)
    (kind : operation ≠ .Union)
    (loaded : job.state.bindings.val.length = width.val)
    (accepted : DecisionAt nodes.deref spell width (fusionEquations operation leftRow rightRow) job .Solved) :
    ∃ ctx original first second,
      ArenaSolvedFusionAt input nodes guards operation leftRow rightRow spell job a b ctx original first second := by
  obtain ⟨θ, well, satisfied, factors⟩ :=
    solved_read_context symbols input nodes spell job width _ accepted loaded
  let ctx : ReadContext := ⟨symbols, input.terms.deref, nodes.deref, spell, .Solved job.state.bindings, θ⟩
  let original := substitute (scopedFusion operation leftRow.width.val a b) θ
  have leftFits : leftRow.width.val ≤ job.state.bindings.val.length := by omega
  have rightFits : leftRow.width.val + rightRow.width.val ≤ job.state.bindings.val.length := by omega
  have capacity : job.state.bindings.val.length ≤ 2 ^ UScalarTy.Usize.numBits := loaded.symm ▸ width_capacity width
  have zeroShift (p : Pat) : (p.rename (0 + ·)).bind θ = p.bind θ := by simp [Term.rename]
  have lr : ctx.Input ⟨leftRow.right, 0#usize⟩ (a.r.bind θ) :=
    ⟨a.r, left.right.widen leftFits capacity, rfl⟩
  have rr : ctx.Input ⟨rightRow.right, leftRow.width⟩ ((shift leftRow.width.val b.r).bind θ) :=
    ⟨shift leftRow.width.val b.r,
      right.right.relocate leftRow.width leftRow.width.val (by simp) rightFits capacity, rfl⟩
  refine ⟨ctx, original, a.c.map (·.bind θ), b.c.map fun p => (shift leftRow.width.val p).bind θ,
    ⟨rfl, rfl, rfl, rfl, well, ⟨a.l, left.left.widen leftFits capacity, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  · cases operation with
    | Union => exact (kind rfl).elim
    | Compose => simpa only [fusionEndpoint, original, substitute, scopedFusion, outerRight] using rr
    | Meet => simpa only [fusionEndpoint, original, substitute, scopedFusion, outerRight] using lr
  · simpa only [UScalar.ofNatCore_val_eq, ctx, zeroShift] using
      (solved_guard_range ctx input guards.val job.state.bindings
        ⟨leftRow.first_guard, leftRow.end_guard, 0#usize⟩ a.c leftRow.width.val
        rfl left.guardCount left.guardAt (by simpa using leftFits) capacity)
  · exact solved_guard_range ctx input guards.val job.state.bindings
      ⟨rightRow.first_guard, rightRow.end_guard, leftRow.width⟩ b.c rightRow.width.val
      rfl right.guardCount right.guardAt rightFits capacity
  · simp [original, substitute, scopedFusion, List.map_append, List.map_map, Function.comp_def]
  · exact solved_denotation left kind (((native_equations widthAt left right _).2 θ).mp satisfied)
      fun σ matched => factors σ (((native_equations widthAt left right _).2 σ).mpr matched)

theorem match_solved_span (state : machine.Reference) (input : machine.MatchInput)
    (symbols : Slice String) {spell : Nat → Sym} {a b : Span} {width : Usize} {job : direct.Unifier}
    (widthAt : width.val = input.first.width.val + input.second.width.val)
    (left : RowSpanAt state.nodes.deref spell state.guards.val input.first a)
    (right : RowSpanAt state.nodes.deref spell state.guards.val input.second b)
    (kind : input.pair.operation ≠ .Union)
    (loaded : job.state.bindings.val.length = width.val)
    (accepted : DecisionAt state.nodes.deref spell width
      (fusionEquations input.pair.operation input.first input.second) job .Solved) :
    ∃ ctx original first second, SolvedFusionAt state input spell job a b ctx original first second :=
  match_solved_arena_span state.input state.nodes state.guards input.pair.operation input.first input.second
    symbols widthAt left right kind loaded accepted

private theorem fusion_congr (operation : machine.Binary) (M : Interp)
    {a b pinnedA pinnedB : Span} (left : a.denAt M = pinnedA.denAt M)
    (right : b.denAt M = pinnedB.denAt M) :
    fusionDenotation operation M a b = fusionDenotation operation M pinnedA pinnedB := by
  cases operation <;> simp [fusionDenotation, left, right]

/-- The span reified by this reader can represent the pinned row precisely
because the two have equal denotations for every interpretation. -/
theorem solved_fusion_pinned {state : machine.Reference} {input : machine.MatchInput}
    {spell : Nat → Sym} {job : direct.Unifier} {a b : Span} {ctx : ReadContext}
    {original dense pinnedA pinnedB : Span} {first second : List Pat}
    (kind : input.pair.operation ≠ .Union)
    (matched : SolvedFusionAt state input spell job a b ctx original first second)
    (leftMeaning : ∀ M, a.denAt M = pinnedA.denAt M)
    (rightMeaning : ∀ M, b.denAt M = pinnedB.denAt M)
    (read : ∀ M, dense.denAt M = original.denAt M) :
    ∃ pinned, spanOperation input.pair.operation pinnedA pinnedB = some pinned ∧
      ∀ M, dense.denAt M = pinned.denAt M := by
  have exactFusion (M : Interp) := (read M).trans
    ((matched.meaning M).trans (fusion_congr _ M (leftMeaning M) (rightMeaning M)))
  cases op : input.pair.operation with
  | Union => exact (kind op).elim
  | Compose =>
    exact reference_of_exact false pinnedA pinnedB dense
      (fun M => by simpa [fusionDenotation, op] using exactFusion M)
  | Meet =>
    exact reference_of_exact true pinnedA pinnedB dense
      (fun M => by simpa [fusionDenotation, op] using exactFusion M)

/-- The native reader installed by a successful match finishes the same
solved job, preserves the old buffers, and produces the pinned product up
to the dense representation of its variables and guards. -/
theorem solved_fusion_read_finishes {state : machine.Reference} {input : machine.MatchInput}
    {spell : Nat → Sym} {job : direct.Unifier} {a b pinnedA pinnedB : Span} {ctx : ReadContext}
    {original : Span} {first second : List Pat} {reader : readback.Readback}
    (kind : input.pair.operation ≠ .Union)
    (matched : SolvedFusionAt state input spell job a b ctx original first second)
    (layout : ReaderStart reader (.Solved job.state.bindings) ⟨input.first.left, 0#usize⟩ (fusionRight input)
      ⟨input.first.first_guard, input.first.end_guard, 0#usize⟩
      ⟨input.second.first_guard, input.second.end_guard, input.first.width⟩ state.guards.len)
    (ranked : ∃ model rank, Runtime.Term.RankedMatch state.nodes.deref spell job.state model rank)
    (topo : Topological state.nodes.deref)
    (leftMeaning : ∀ M, a.denAt M = pinnedA.denAt M) (rightMeaning : ∀ M, b.denAt M = pinnedB.denAt M)
    (space : ∀ n current recent written, ReadRun state.input reader state.nodes state.guards n current recent written →
      ReaderRoom current recent written) :
    ∃ n settled built output payload dense ready pinned,
      ReadRun state.input reader state.nodes state.guards n settled built output ∧
      settled.step state.input built output = .ok (.Ready payload, ready, built, output) ∧
      RowSpanAt built.deref spell output.val payload dense ∧
      Keeps state.nodes.deref built.deref ∧ Topological built.deref ∧ state.guards.val <+: output.val ∧
      spanOperation input.pair.operation pinnedA pinnedB = some pinned ∧ ∀ M, dense.denAt M = pinned.denAt M := by
  obtain ⟨model, rank, modeled⟩ := ranked
  have sameBank : ctx.scope = .Solved job.state.bindings := matched.scope
  have modelInContext : Runtime.Term.RankedMatch ctx.base ctx.spell job.state model rank := by
    rw [matched.arena, matched.spelling]
    exact modeled
  obtain ⟨readRank, order⟩ := solved_bank_read_order ctx job.state sameBank matched.well modelInContext
  obtain ⟨n, settled, built, output, payload, dense, ready, run, returned, row, scope, keep, ordered, guards⟩ :=
    read_span_finishes ctx state.input reader state.nodes state.guards _ _ _ _ original first second
      readRank order matched.well matched.source (matched.scope.symm ▸ layout)
      (by rw [matched.arena]; exact Keeps.refl _) topo
      matched.left matched.right matched.firstAt matched.secondAt matched.split space
  obtain ⟨pinned, fused, meaning⟩ :=
    solved_fusion_pinned kind matched leftMeaning rightMeaning (span_scope_denotation scope)
  exact ⟨n, settled, built, output, payload, dense, ready, pinned, run, returned, matched.spelling ▸ row,
    matched.arena ▸ keep, ordered, guards, fused, meaning⟩

theorem fusion_refuted {operation : machine.Binary} {nodes : Slice Node} {guards : List Usize}
    {spell : Nat → Sym} {first second : machine.Row} {a b : Span} {width : Usize} {job : direct.Unifier}
    (widthAt : width.val = first.width.val + second.width.val)
    (left : RowSpanAt nodes spell guards first a) (right : RowSpanAt nodes spell guards second b)
    (rejected : DecisionAt nodes spell width (fusionEquations operation first second) job .NoSolution)
    (kind : operation ≠ .Union) (M : Interp) :
    fusionDenotation operation M a b = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p related
  obtain ⟨σ, matched, _⟩ := (scoped_product left kind M p).mp related
  exact rejected σ (((native_equations widthAt left right _).2 σ).mpr matched)

/-- Refutation of the actual scoped fusion equations prunes precisely the
chosen pinned operation. The unrestricted interpretation detects any match. -/
theorem match_refuted_prunes {state : machine.Reference} {input : machine.MatchInput}
    {spell : Nat → Sym} {a b pinnedA pinnedB : Span} {width : Usize} {job : direct.Unifier}
    (widthAt : width.val = input.first.width.val + input.second.width.val)
    (left : RowSpanAt state.nodes.deref spell state.guards.val input.first a)
    (right : RowSpanAt state.nodes.deref spell state.guards.val input.second b)
    (rejected : DecisionAt state.nodes.deref spell width
      (fusionEquations input.pair.operation input.first input.second) job .NoSolution)
    (kind : input.pair.operation ≠ .Union)
    (leftMeaning : a.denAt Set.univ = pinnedA.denAt Set.univ)
    (rightMeaning : b.denAt Set.univ = pinnedB.denAt Set.univ) :
    spanOperation input.pair.operation pinnedA pinnedB = none := by
  have empty := fusion_refuted (job := job) widthAt left right rejected kind Set.univ
  rw [fusion_congr _ _ leftMeaning rightMeaning] at empty
  cases choose : input.pair.operation with
  | Union => exact (kind choose).elim
  | Compose =>
    exact (reference_none_iff false pinnedA pinnedB).mpr (by simpa [fusionDenotation, choose] using empty)
  | Meet =>
    exact (reference_none_iff true pinnedA pinnedB).mpr (by simpa [fusionDenotation, choose] using empty)

end RwLogVerified.DirectReference
