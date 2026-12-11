import RwLog.Optimized.UnionFactor
import RwLogVerified.ClosureCompile
import RwLogVerified.RevisionReuse
import RwLogVerified.GradeBuckets
import RwLogVerified.SearchFork

/-! Refinement of bounded native factoring over an actual dense source table. -/

open Aeneas Aeneas.Std Result
open rwlog_core alloc.vec RwLog RwLog.Optimized.UnionFactor
open RwLogVerified.RevisionReuse (comparisonCost kept_refl kept_trans same_expr_spec)
open RwLogVerified.GradeBuckets (exprNodes)

namespace RwLogVerified.UnionFactor

open RwLogVerified.SourceValidation
open RwLog.Optimized.ClosureLinearization (replaceBody replaceBody_sorts)

variable {nm : Option Nat → Sym} {names : Nat → Name}

def direction : union_factor.Direction → Direction
  | .Prefix => .prefix
  | .Suffix => .suffix

abbrev RawRows (side : union_factor.Direction) (common : eval.Expr) :=
  Rows eval.Expr.Or (placement eval.Expr.Seq (direction side) common)

def isUnion : eval.Expr → Prop
  | .Or .. => True
  | _ => False

def Eligible (side : union_factor.Direction) (source : eval.Expr) : Prop :=
  isUnion source ∧ ∃ common residual, RawRows side common source residual

private theorem exprNodes_pos (expr : eval.Expr) : 0 < exprNodes expr := by
  cases expr <;> simp [exprNodes]

private def CountAt (nodes : Nat) (cap : Usize) : Option Usize → Prop
  | none => cap.val < nodes
  | some count => count.val = nodes ∧ count.val ≤ cap.val

private theorem count_children (left right : eval.Expr) (cap remaining : Usize)
    (hremaining : remaining.val + 1 = cap.val)
    (hleft : ∀ avail, union_factor.count_nodes left avail ⦃ CountAt (exprNodes left) avail ⦄)
    (hright : ∀ avail, union_factor.count_nodes right avail ⦃ CountAt (exprNodes right) avail ⦄) :
    (do
      let leftProbe ← union_factor.count_nodes left remaining
      match leftProbe with
      | none => ok none
      | some leftCount =>
        let rightRoom ← remaining - leftCount
        let rightProbe ← union_factor.count_nodes right rightRoom
        match rightProbe with
        | none => ok none
        | some rightCount =>
          let partialCount ← 1#usize + leftCount
          let total ← partialCount + rightCount
          ok (some total)) ⦃ CountAt (exprNodes left + exprNodes right + 1) cap ⦄ := by
  step with hleft remaining as ⟨first, ha⟩
  cases first with
  | none =>
    change remaining.val < exprNodes left at ha
    rw [WP.spec_ok]
    change cap.val < exprNodes left + exprNodes right + 1
    omega
  | some l =>
    obtain ⟨hl, hcapl⟩ := ha
    dsimp only
    step with Usize.sub_spec (x := remaining) (y := l) (by scalar_tac) as ⟨avail, hdiff⟩
    step with hright avail as ⟨second, hb⟩
    cases second with
    | none =>
      change avail.val < exprNodes right at hb
      rw [WP.spec_ok]
      change cap.val < exprNodes left + exprNodes right + 1
      omega
    | some r =>
      obtain ⟨hr, hcapr⟩ := hb
      have hsum : 1 + l.val + r.val ≤ cap.val := by omega
      dsimp only
      step with Usize.add_spec (x := 1#usize) (y := l) (by scalar_tac) as ⟨partialCount, hsumleft⟩
      step with Usize.add_spec (x := partialCount) (y := r) (by scalar_tac) as ⟨total, htotal⟩
      exact ⟨by omega, by omega⟩

private theorem count_with_room (nodes : Nat) (cap : Usize) (positive : 0 < nodes)
    (next : Usize → Result (Option Usize))
    (hnext : ∀ remaining, remaining.val + 1 = cap.val → next remaining ⦃ CountAt nodes cap ⦄) :
    (if cap = 0#usize then ok none else do
      let remaining ← cap - 1#usize
      next remaining) ⦃ CountAt nodes cap ⦄ := by
  by_cases hz : cap = 0#usize
  · rw [ite_eq_left hz, WP.spec_ok]
    change cap.val < nodes
    rw [hz]
    exact positive
  · rw [ite_eq_right hz]
    have hp : 0 < cap.val := by scalar_tac
    step with Usize.sub_spec (x := cap) (y := 1#usize) (by scalar_tac) as ⟨remaining, hremaining⟩
    exact hnext remaining (by omega)

theorem count_nodes_spec (expr : eval.Expr) (cap : Usize) :
    union_factor.count_nodes expr cap ⦃ CountAt (exprNodes expr) cap ⦄ := by
  induction expr generalizing cap <;> rw [union_factor.count_nodes.eq_def] <;>
    refine count_with_room _ cap (exprNodes_pos _) _ ?_ <;> intro remaining hremaining
  case Zero | Span | Call =>
    rw [WP.spec_ok]
    exact ⟨rfl, by change 1 ≤ cap.val; omega⟩
  case Or left right ihl ihr | Seq left right ihl ihr | And left right ihl ihr =>
    exact count_children left right cap remaining hremaining ihl ihr
  case Conv child ih =>
    step with ih remaining as ⟨count, hc⟩
    cases count with
    | none =>
      change remaining.val < exprNodes child at hc
      rw [WP.spec_ok]
      dsimp only [CountAt, exprNodes]
      omega
    | some n =>
      obtain ⟨hn, hb⟩ := hc
      dsimp only
      step with Usize.add_spec (x := 1#usize) (y := n) (by scalar_tac) as ⟨out, hout⟩
      exact ⟨by dsimp only [exprNodes]; omega, by omega⟩

def anchor (side : union_factor.Direction) : eval.Expr → Option eval.Expr
  | .Or first _ => anchor side first
  | .Seq left right => some (match side with | .Prefix => left | .Suffix => right)
  | _ => none

theorem first_factor_eq (side : union_factor.Direction) (expression : eval.Expr) :
    union_factor.first_factor expression side = ok (anchor side expression) := by
  induction expression <;> rw [union_factor.first_factor.eq_def] <;>
    first | rfl | assumption | (cases side <;> rfl)

private theorem anchor_of_rows {side : union_factor.Direction} {common source residual : eval.Expr}
    (h : RawRows side common source residual) : anchor side source = some common := by
  induction h with
  | row => cases side <;> rfl
  | union _ _ ih _ => exact ih

private theorem rows_or {side : union_factor.Direction} {common a b output : eval.Expr}
    (h : RawRows side common (.Or a b) output) :
    ∃ l r, output = .Or l r ∧ RawRows side common a l ∧ RawRows side common b r := by
  cases side <;> cases h with
  | union hl hr => exact ⟨_, _, rfl, hl, hr⟩

private theorem rows_prefix {common l r residual : eval.Expr} :
    RawRows .Prefix common (.Seq l r) residual ↔ l = common ∧ r = residual := by
  constructor
  · intro hs
    cases hs with | row => exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact .row _

private theorem rows_suffix {common l r residual : eval.Expr} :
    RawRows .Suffix common (.Seq l r) residual ↔ r = common ∧ l = residual := by
  constructor
  · intro hs
    cases hs with | row => exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact .row _

def KeptWithin (before after : store.Store) (allowance : Nat) : Prop :=
  ∃ spent ≤ allowance, Kept before after spent

private theorem KeptWithin.mono {before after : store.Store} {a b : Nat}
    (h : KeptWithin before after a) (hle : a ≤ b) : KeptWithin before after b := by
  obtain ⟨spent, hspent, hkept⟩ := h
  exact ⟨spent, hspent.trans hle, hkept⟩

private theorem KeptWithin.refl (arena : store.Store) (h : Inv arena) (allowance : Nat) :
    KeptWithin arena arena allowance :=
  ⟨0, Nat.zero_le _, kept_refl _ h⟩

private theorem KeptWithin.trans {before middle after : store.Store} {a b : Nat}
    (h : KeptWithin before middle a) (h' : KeptWithin middle after b) : KeptWithin before after (a + b) := by
  obtain ⟨first, hf, hk⟩ := h
  obtain ⟨second, hs, hk'⟩ := h'
  exact ⟨first + second, by omega, kept_trans hk hk'⟩

theorem KeptWithin.inv {before after : store.Store} {a : Nat}
    (h : KeptWithin before after a) : Inv after := by
  obtain ⟨_, _, hk⟩ := h
  exact hk.inv

theorem KeptWithin.extends {before after : store.Store} {a : Nat}
    (h : KeptWithin before after a) : Extends before after := by
  obtain ⟨_, _, hk⟩ := h
  exact Extends.of_eq hk.nodes

theorem KeptWithin.ticks {before after : store.Store} {a : Nat}
    (h : KeptWithin before after a) : after.ticks.val ≤ before.ticks.val + a := by
  obtain ⟨_, _, hk⟩ := h
  have ht := hk.ticks
  omega

private def ResidualAt (side : union_factor.Direction) (common source : eval.Expr) : Option eval.Expr → Prop
  | none => ∀ rest, ¬ RawRows side common source rest
  | some rest => RawRows side common source rest

private theorem compare_row (arena : store.Store) (selected common rest : eval.Expr)
    (hi : Inv arena) (hr : Room arena (comparisonCost selected)) :
    (do let (same, next) ← revision_reuse.same_expr arena selected common
        if same then
          let copy ← eval.copy_expr rest
          ok (some copy, next)
        else ok (none, next)) ⦃ out after =>
      (match out with | some copy => selected = common ∧ rest = copy | none => selected ≠ common) ∧
      KeptWithin arena after (comparisonCost selected) ⦄ := by
  step with same_expr_spec arena selected common hi hr as ⟨same, next, hcompare⟩
  obtain ⟨hsame, hkept⟩ := hcompare
  cases same with
  | false =>
    rw [ite_eq_right (by decide : false ≠ true), WP.spec_ok]
    exact ⟨fun h => Bool.noConfusion (hsame.mpr h), hkept⟩
  | true =>
    rw [ite_eq_left rfl]
    apply WP.spec_bind (copy_expr_spec rest)
    intro copy hcopy
    rw [WP.spec_ok]
    exact ⟨⟨hsame.mp rfl, hcopy.symm⟩, hkept⟩

/-- The first input to the native comparator is the row's own operand.
Comparisons therefore charge disjoint subtrees within the original body. -/
theorem residual_spec (arena : store.Store) (source common : eval.Expr) (side : union_factor.Direction)
    (hi : Inv arena) (hr : Room arena (comparisonCost source)) :
    union_factor.residual arena source common side ⦃ out after =>
      ResidualAt side common source out ∧ KeptWithin arena after (comparisonCost source) ⦄ := by
  induction source generalizing arena with
  | Zero | Span | Call | Conv | And =>
    rw [union_factor.residual.eq_def, WP.spec_ok]
    refine ⟨?_, KeptWithin.refl _ hi _⟩
    intro rest h
    cases side <;> cases h
  | Or left right ihl ihr =>
    rw [union_factor.residual.eq_def]
    have hleft : Room arena (comparisonCost left) := hr.mono (Nat.le_add_right ..)
    step with ihl arena hi hleft as ⟨first, middle, hf, hfirst⟩
    cases first with
    | none =>
      rw [WP.spec_ok]
      exact ⟨fun _ h => by obtain ⟨l, _, _, hl, _⟩ := rows_or h; exact hf l hl,
        hfirst.mono (Nat.le_add_right ..)⟩
    | some first =>
      have hr' : Room middle (comparisonCost right) := by
        have ht := hfirst.ticks
        unfold Room at hr ⊢
        simp only [comparisonCost] at hr
        omega
      dsimp only
      step with ihr middle hfirst.inv hr' as ⟨second, after, hs, hsecond⟩
      cases second with
      | none =>
        rw [WP.spec_ok]
        exact ⟨fun _ h => by obtain ⟨_, r, _, _, hr⟩ := rows_or h; exact hs r hr, hfirst.trans hsecond⟩
      | some second =>
        rw [WP.spec_ok]
        exact ⟨.union hf hs, hfirst.trans hsecond⟩
  | Seq left right =>
    rw [union_factor.residual.eq_def]
    cases side
    · simp only [bind_ok]
      refine WP.spec_mono (compare_row arena left common right hi (hr.mono (Nat.le_add_right ..))) ?_
      rintro ⟨out, after⟩ ⟨h, hk⟩
      refine ⟨?_, hk.mono (Nat.le_add_right ..)⟩
      cases out with
      | none => exact fun _ hrows => h (rows_prefix.mp hrows).1
      | some => exact rows_prefix.mpr h
    · simp only [bind_ok]
      refine WP.spec_mono (compare_row arena right common left hi (hr.mono (Nat.le_add_left ..))) ?_
      rintro ⟨out, after⟩ ⟨h, hk⟩
      refine ⟨?_, hk.mono (Nat.le_add_left ..)⟩
      cases out with
      | none => exact fun _ hrows => h (rows_suffix.mp hrows).1
      | some => exact rows_suffix.mpr h

private def AttemptAt (arena : store.Store) (source : eval.Expr) (side : union_factor.Direction) (cap : Usize)
    (after : store.Store) : union_factor.Attempt → Prop
  | .WorkLimit => cap.val < exprNodes source ∧ after = arena
  | .Unsupported checked => checked.val = exprNodes source ∧ checked.val ≤ cap.val ∧ ¬ Eligible side source
  | .Candidate body checked => checked.val = exprNodes source ∧ checked.val ≤ cap.val ∧ isUnion source ∧
      ∃ common rest, body = placement eval.Expr.Seq (direction side) common rest ∧ RawRows side common source rest

private theorem try_body_spec (arena : store.Store) (source : eval.Expr) (side : union_factor.Direction) (cap : Usize)
    (hi : Inv arena) (hroom : exprNodes source ≤ cap.val → Room arena (comparisonCost source)) :
    union_factor.try_body arena source side cap ⦃ out after =>
      AttemptAt arena source side cap after out ∧ KeptWithin arena after (comparisonCost source) ⦄ := by
  unfold union_factor.try_body
  step with count_nodes_spec source cap as ⟨found, hf⟩
  cases found with
  | none =>
    rw [WP.spec_ok]
    exact ⟨⟨hf, rfl⟩, KeptWithin.refl _ hi _⟩
  | some checked =>
    obtain ⟨hcount, hcap⟩ := hf
    have hr := hroom (hcount ▸ hcap)
    cases source <;> simp only [bind_ok, Bool.false_eq_true, ite_false, ite_true]
    all_goals try solve
      | rw [WP.spec_ok]
        exact ⟨⟨hcount, hcap, fun h => h.1⟩, KeptWithin.refl _ hi _⟩
    rename_i left right
    rw [first_factor_eq, bind_ok]
    cases ha : anchor side (.Or left right) with
    | none =>
      rw [WP.spec_ok]
      refine ⟨⟨hcount, hcap, ?_⟩, KeptWithin.refl _ hi _⟩
      rintro ⟨_, common, rest, hrows⟩
      have he : (none : Option eval.Expr) = some common := ha.symm.trans (anchor_of_rows hrows)
      cases he
    | some common =>
      dsimp only
      step with residual_spec arena (.Or left right) common side hi hr as ⟨found, after, hfit, hkept⟩
      cases found with
      | none =>
        rw [WP.spec_ok]
        refine ⟨⟨hcount, hcap, ?_⟩, hkept⟩
        rintro ⟨_, other, rest, hrows⟩
        obtain rfl : other = common := Option.some.inj ((anchor_of_rows hrows).symm.trans ha)
        exact hfit rest hrows
      | some rest =>
        dsimp only
        step with copy_expr_spec common as ⟨copied, hcopied⟩
        cases side <;> rw [WP.spec_ok]
        all_goals exact ⟨⟨hcount, hcap, trivial, common, rest, by rw [hcopied]; rfl, hfit⟩, hkept⟩

def rowCount : eval.Expr → Nat
  | .Or left right => rowCount left + rowCount right
  | _ => 1

private theorem rowCount_pos (expr : eval.Expr) : 0 < rowCount expr := by
  induction expr <;> simp_all [rowCount]

private theorem raw_rows_size {side : union_factor.Direction} {common source residual : eval.Expr}
    (h : RawRows side common source residual) :
    exprNodes source = exprNodes residual + rowCount source * (exprNodes common + 1) := by
  induction h with
  | row =>
    cases side <;> simp only [direction, placement, rowCount, exprNodes, Nat.one_mul] <;> omega
  | @union left right left' right' _ _ hl hr =>
    simp only [exprNodes, rowCount, Nat.add_mul, hl, hr]
    omega

/-- Every accepted root union strictly decreases its encoded constructor
count. Applying the rule repeatedly to a fixed body cannot cycle. -/
theorem factoring_shrinks {side : union_factor.Direction} {common source residual : eval.Expr}
    (hroot : isUnion source) (h : RawRows side common source residual) :
    exprNodes (placement eval.Expr.Seq (direction side) common residual) < exprNodes source := by
  have hs := raw_rows_size h
  have hrows : 2 ≤ rowCount source := by
    cases source <;> try exact hroot.elim
    rename_i left right
    have hl := rowCount_pos left
    have hr := rowCount_pos right
    simp only [rowCount]
    omega
  have hcopies := Nat.mul_le_mul_right (exprNodes common + 1) hrows
  rw [Nat.two_mul] at hcopies
  cases side <;> simp only [direction, placement, exprNodes] <;> omega

theorem comparisonCost_le (expr : eval.Expr) : comparisonCost expr ≤ 3 * exprNodes expr := by
  induction expr <;> simp only [comparisonCost, exprNodes] <;> omega

private theorem anchor_at {arena : store.Store} {expr : eval.Expr} {r : Rel}
    (h : ExprAt nm names arena expr r) (side : union_factor.Direction) {common : eval.Expr}
    (ha : anchor side expr = some common) : ∃ b, ExprAt nm names arena common b := by
  induction h with
  | zero | span | call | conv | and => simp [anchor] at ha
  | or _ _ ih _ => exact ih ha
  | seq left right =>
    cases side
    · simp only [anchor, Option.some.injEq] at ha
      exact ⟨_, ha ▸ left⟩
    · simp only [anchor, Option.some.injEq] at ha
      exact ⟨_, ha ▸ right⟩

private theorem rows_at {arena : store.Store} {side : union_factor.Direction} {common source residual : eval.Expr}
    (h : RawRows side common source residual) {original component : Rel}
    (hs : ExprAt nm names arena source original) (hc : ExprAt nm names arena common component) :
    ∃ rest, ExprAt nm names arena residual rest ∧ SourceRows (direction side) component original rest := by
  induction h generalizing original with
  | row =>
    cases side
    · cases hs with
      | seq left right =>
        cases RevisionReuse.exprAt_unique left hc
        exact ⟨_, right, .row _⟩
    · cases hs with
      | seq left right =>
        cases RevisionReuse.exprAt_unique right hc
        exact ⟨_, left, .row _⟩
  | union _ _ iha ihb =>
    cases hs with
    | or ha hb =>
      obtain ⟨left, hleft, hla⟩ := iha ha
      obtain ⟨right, hright, hrb⟩ := ihb hb
      exact ⟨.or left right, .or hleft hright, .union hla hrb⟩

private theorem placement_at {arena : store.Store} {side : union_factor.Direction}
    {common residual : eval.Expr} {factor rest : Rel}
    (hc : ExprAt nm names arena common factor) (hr : ExprAt nm names arena residual rest) :
    ExprAt nm names arena (placement eval.Expr.Seq (direction side) common residual)
      (placement RelOf.seq (direction side) factor rest) := by
  cases side
  · exact .seq hc hr
  · exact .seq hr hc

/-- There is no comparison charge before the cap admits the entire body. -/
def budget (definitions : Vec eval.Expr) (index : Nat) (cap : Nat) : Nat :=
  match definitions.val[index]? with
  | none => 0
  | some body => if exprNodes body ≤ cap then comparisonCost body else 0

def FactorAt (nm : Option Nat → Sym) (names : Nat → Name) (arena after : store.Store)
    (definitions next : Vec eval.Expr) (index : Usize) (side : union_factor.Direction) (cap : Usize)
    (P : Program) : union_factor.Report → Prop
  | .InvalidIndex => definitions.val.length ≤ index.val ∧ next = definitions ∧ after = arena
  | .WorkLimit checked => next = definitions ∧ after = arena ∧ checked = cap ∧
      ∃ body, definitions.val[index.val]? = some body ∧ cap.val < exprNodes body
  | .Unsupported checked => next = definitions ∧
      ∃ body, definitions.val[index.val]? = some body ∧
        checked.val = exprNodes body ∧ checked.val ≤ cap.val ∧ ¬ Eligible side body
  | .Changed checked => ∃ before newBody : eval.Expr, ∃ compiled : Program,
      definitions.val[index.val]? = some before ∧ next = definitions.set index newBody ∧
      checked.val = exprNodes before ∧ checked.val ≤ cap.val ∧
      exprNodes newBody < exprNodes before ∧ Eligible side before ∧
      DenseProgramAt nm names after next.slice compiled ∧ compiled.sorts = P.sorts ∧
      ∀ query, compiled.pairs query = P.pairs query ∧ (P.WellFormed query → compiled.WellFormed query)

/-- The checked native edit changes exactly one definition, preserves every
source query in fixed sorts, and does not grow or replace the arena's terms.
The three refusal routes distinguish an invalid index, a cap, and a mismatch. -/
theorem factor_spec (arena : store.Store) (definitions : Vec eval.Expr)
    (index : Usize) (side : union_factor.Direction) (cap : Usize) (P : Program)
    (hi : Inv arena) (hd : DenseProgramAt nm names arena definitions.slice P)
    (hr : Room arena (budget definitions index.val cap.val)) :
    union_factor.factor arena definitions index side cap ⦃ report after next =>
      KeptWithin arena after (budget definitions index.val cap.val) ∧
      FactorAt nm names arena after definitions next index side cap P report ⦄ := by
  unfold union_factor.factor
  dsimp only
  split
  · rename_i hindex
    rw [WP.spec_ok]
    exact ⟨KeptWithin.refl _ hi _, by exact ⟨(by scalar_tac), rfl, rfl⟩⟩
  · rename_i hindex
    have hb : index.val < definitions.val.length := by scalar_tac
    simp only [Vec.index_slice_index, Vec.index_mut_slice_index]
    step with Vec.index_usize_spec definitions index hb as ⟨body, hbody⟩
    have hread : definitions.val[index.val]? = some body := by
      rw [List.getElem?_eq_getElem hb]
      exact congrArg some hbody.symm
    have hroom : exprNodes body ≤ cap.val → Room arena (comparisonCost body) := by
      intro hcap
      simpa only [budget, hread, ite_eq_left hcap] using hr
    step with try_body_spec arena body side cap hi hroom as ⟨attempt, after, ha, hkeep⟩
    cases attempt with
    | WorkLimit =>
      obtain ⟨hcap, hsame⟩ := ha
      rw [WP.spec_ok]
      exact ⟨hsame ▸ KeptWithin.refl _ hi _, rfl, hsame, rfl, body, hread, hcap⟩
    | Unsupported checked =>
      obtain ⟨hsize, hcap, hnone⟩ := ha
      have hb : exprNodes body ≤ cap.val := hsize ▸ hcap
      rw [WP.spec_ok]
      exact ⟨by simpa only [budget, hread, ite_eq_left hb] using hkeep, rfl, body, hread, hsize, hcap, hnone⟩
    | Candidate rewritten checked =>
      obtain ⟨hsize, hcap, hroot, common, rest, hnew, hrows⟩ := ha
      have hallowed : exprNodes body ≤ cap.val := hsize ▸ hcap
      step with Vec.index_mut_usize_spec definitions index hb as ⟨old, write, _, hwrite⟩
      have hrep := hd.programAt index.val
      have hread' : definitions.slice.val[index.val]? = some body := hread
      rw [hread'] at hrep
      obtain ⟨component, hc⟩ := anchor_at hrep side (anchor_of_rows hrows)
      obtain ⟨remaining, hremaining, hfactor⟩ := rows_at hrows hrep hc
      let newSource := placement RelOf.seq (direction side) component remaining
      let compiled := replaceBody P (names index.val) newSource
      refine ⟨by simpa only [budget, hread, ite_eq_left hallowed] using hkeep, body, rewritten, compiled, hread,
        congrArg (fun f => f rewritten) hwrite, hsize, hcap, hnew.symm ▸ factoring_shrinks hroot hrows,
        ⟨hroot, common, rest, hrows⟩, ?_, rfl, ?_⟩
      · rw [hwrite, hnew]
        exact ClosureCompile.dense_replace (hd.extends hkeep.extends) index _ _
          ((placement_at hc hremaining).extends hkeep.extends)
      · intro query
        exact ⟨replace_pairs_eq P _ query ((hd.mem_names index.val).2 hb) hfactor, replace_wellFormed hfactor⟩

/-- Every supported ordered union makes progress once the body cap admits
its size. The check never needs to establish general semantic equivalence of
two different candidate factors. -/
theorem eligible_progress (arena : store.Store) (definitions : Vec eval.Expr)
    (index : Usize) (side : union_factor.Direction) (cap : Usize) (P : Program)
    (hi : Inv arena) (hd : DenseProgramAt nm names arena definitions.slice P)
    (hr : Room arena (budget definitions index.val cap.val))
    {body : eval.Expr} (hbody : definitions.val[index.val]? = some body)
    (hcap : exprNodes body ≤ cap.val) (heligible : Eligible side body) :
    union_factor.factor arena definitions index side cap ⦃ report _after _next =>
      ∃ checked : Usize, report = .Changed checked ∧ checked.val = exprNodes body ⦄ := by
  refine WP.spec_mono (factor_spec arena definitions index side cap P hi hd hr) ?_
  rintro ⟨report, after, next⟩ ⟨_, hreport⟩
  cases report with
  | InvalidIndex =>
    have hnone := List.getElem?_eq_none hreport.1
    rw [hbody] at hnone
    cases hnone
  | WorkLimit checked =>
    obtain ⟨_, _, _, original, horiginal, hlt⟩ := hreport
    obtain rfl : original = body := Option.some.inj (horiginal.symm.trans hbody)
    exact (Nat.not_lt_of_ge hcap hlt).elim
  | Unsupported checked =>
    obtain ⟨_, original, horiginal, _, _, hnone⟩ := hreport
    obtain rfl : original = body := Option.some.inj (horiginal.symm.trans hbody)
    exact (hnone heligible).elim
  | Changed checked =>
    obtain ⟨original, _, _, horiginal, _, hsize, _⟩ := hreport
    obtain rfl : original = body := Option.some.inj (horiginal.symm.trans hbody)
    exact ⟨checked, rfl, hsize⟩

end RwLogVerified.UnionFactor
