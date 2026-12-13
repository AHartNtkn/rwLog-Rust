import RwLogVerified.DirectReference.CrossProducts
import RwLogVerified.DirectTerm.Unifier

/-! Native pair selection and commit at the protected reference cursor. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result rwlog_certificate RwLog
open RwLog.Optimized.EpochNormalize

/-- The pending frame and the actual retained inputs at its two indices. -/
structure PairAt (before : machine.Reference) (outer : List machine.Frame) (pair : machine.Cross)
    (left right : machine.Product) : Prop where
  top : before.frames.val = outer ++ [.Cross pair]
  leftIn : pair.left.val < pair.left_end.val
  rightIn : pair.right.val < pair.right_end.val
  rightFrom : pair.right_start.val ≤ pair.right.val
  readLeft : before.products.val[pair.left.val]? = some left
  readRight : before.products.val[pair.right.val]? = some right

private theorem index_product {before : machine.Reference} {i : Usize} {product : machine.Product}
    (found : before.products.val[i.val]? = some product) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice machine.Product) before.products i =
      .ok product := by
  obtain ⟨inside, exactRead⟩ := List.getElem?_eq_some_iff.mp found
  rw [alloc.vec.Vec.index_slice_index]
  simp [alloc.vec.Vec.index_usize, inside, exactRead]

private theorem index_product_usize {before : machine.Reference} {i : Usize} {product : machine.Product}
    (found : before.products.val[i.val]? = some product) :
    before.products.index_usize i = .ok product := by
  rw [← alloc.vec.Vec.index_slice_index]
  exact index_product found

private theorem PairAt.not_left_end {before outer pair left right} (known : PairAt before outer pair left right) :
    pair.left ≠ pair.left_end := by
  intro same
  exact (Nat.ne_of_lt known.leftIn) (congrArg (fun i : Usize => i.val) same)

private theorem PairAt.not_empty_right {before outer pair left right} (known : PairAt before outer pair left right) :
    pair.right_start ≠ pair.right_end := by
  intro same
  exact (Nat.ne_of_lt (Nat.lt_of_le_of_lt known.rightFrom known.rightIn))
    (congrArg (fun i : Usize => i.val) same)

/-- The exact advancement and appended survivor of a native pair commit. -/
structure CommittedPair (before : machine.Reference) (outer : List machine.Frame) (pair : machine.Cross)
    (product : Option machine.Product) (after : machine.Reference) : Prop where
  products : after.products.val = before.products.val ++ product.toList
  fields : after = { before with frames := after.frames, products := after.products }
  cursor : ∃ next, after.frames.val = outer ++ [.Cross next] ∧
    PairAdvance pair next ∧ pendingPairs pair = (pair.left.val, pair.right.val) :: pendingPairs next

theorem commit_pair_spec {before outer pair left right} (known : PairAt before outer pair left right)
    (product : Option machine.Product) (room : product.isSome = true → before.products.val.length < Usize.max) :
    before.commit pair product ⦃ event after => event = .Pending ∧ CommittedPair before outer pair product after ⦄ := by
  apply WP.spec_mono (commit_advance_spec before pair product known.leftIn known.rightIn known.rightFrom
    (by simp [known.top]) room)
  rintro ⟨event, after⟩ ⟨pending, products, same, next, frames, cursor, advanced⟩
  refine ⟨pending, products, same, next, ?_, cursor, advanced⟩
  simpa [known.top, List.set_append_right] using frames

/-- Exact native routing when there is no adjacent pair of spans. -/
theorem cross_compose_keep {before outer pair left right} (known : PairAt before outer pair left right)
    (operation : pair.operation = .Compose) {first last : Option Usize}
    (readFirst : left.first = .ok first) (readLast : right.last = .ok last)
    (blocked : left.last = .ok none ∨ right.first = .ok none) :
    before.cross pair = before.commit pair (some (.Open first last)) := by
  unfold machine.Reference.cross
  simp only [known.not_left_end, known.not_empty_right, ite_false, index_product known.readLeft,
    index_product known.readRight, bind_ok, operation]
  have keep : (do
      let innerFirst ← left.first
      let innerLast ← right.last
      before.commit pair (some (machine.Product.Open innerFirst innerLast))) =
        before.commit pair (some (.Open first last)) := by
    rw [readFirst, bind_ok, readLast, bind_ok]
  rcases blocked with leftMissing | rightMissing
  · obtain ⟨selected, read⟩ : ∃ selected, right.first = .ok selected := by cases right <;> exact ⟨_, rfl⟩
    rw [leftMissing, bind_ok, read, bind_ok]
    exact keep
  · obtain ⟨selected, read⟩ : ∃ selected, left.last = .ok selected := by cases left <;> exact ⟨_, rfl⟩
    rw [read, bind_ok, rightMissing, bind_ok]
    cases selected <;> exact keep

/-- Exact native routing for a nonsingleton meet product. -/
theorem cross_meet_keep {before outer pair left right} (known : PairAt before outer pair left right)
    (operation : pair.operation = .Meet)
    (blocked : (∃ a b, left = .Open a b) ∨ (∃ a b, right = .Open a b)) :
    before.cross pair = before.commit pair (some (.Open none none)) := by
  unfold machine.Reference.cross
  simp only [known.not_left_end, known.not_empty_right, ite_false, index_product known.readLeft,
    index_product known.readRight, bind_ok, operation]
  rcases blocked with ⟨a,b,rfl⟩ | ⟨a,b,rfl⟩
  · rfl
  · cases left <;> rfl

/-- One actual public protected step commits a structural composition and
keeps the exact normalized product. -/
theorem step_compose_keep {row : Usize → Span → Prop} {before outer pair left right}
    (known : PairAt before outer pair left right) (phase : before.phase = .Normalize)
    (operation : pair.operation = .Compose) {p q : Chain} (l : ProductAt row left p) (r : ProductAt row right q)
    {first last : Option Usize} (getFirst : left.first = .ok first) (getLast : right.last = .ok last)
    (blocked : left.last = .ok none ∨ right.first = .ok none)
    (room : before.products.val.length < Usize.max) :
    before.step ⦃ event after => event = .Pending ∧
      CommittedPair before outer pair (some (.Open first last)) after ∧
      PairResultAt row (some (.Open first last)) (pairProduct pair.operation p q) ⦄ := by
  apply step_top_pending_spec before outer (.Cross pair) known.top phase
  change before.cross pair ⦃ event after => event = .Pending ∧ _ ⦄
  rw [cross_compose_keep known operation getFirst getLast blocked]
  apply WP.spec_mono (commit_pair_spec known _ (fun _ => room))
  rintro ⟨_, _⟩ ⟨pending, applied⟩
  exact ⟨pending, applied, by rw [operation]; exact compose_without_fusion l r getFirst getLast blocked⟩

/-- One actual public protected step commits the opaque meet product. -/
theorem step_meet_keep {row : Usize → Span → Prop} {before outer pair left right}
    (known : PairAt before outer pair left right) (phase : before.phase = .Normalize)
    (operation : pair.operation = .Meet) {p q : Chain} (l : ProductAt row left p) (r : ProductAt row right q)
    (blocked : (∃ a b, left = .Open a b) ∨ (∃ a b, right = .Open a b))
    (room : before.products.val.length < Usize.max) :
    before.step ⦃ event after => event = .Pending ∧
      CommittedPair before outer pair (some (.Open none none)) after ∧
      PairResultAt row (some (.Open none none)) (pairProduct pair.operation p q) ⦄ := by
  apply step_top_pending_spec before outer (.Cross pair) known.top phase
  change before.cross pair ⦃ event after => event = .Pending ∧ _ ⦄
  rw [cross_meet_keep known operation blocked]
  apply WP.spec_mono (commit_pair_spec known _ (fun _ => room))
  rintro ⟨_, _⟩ ⟨pending, applied⟩
  exact ⟨pending, applied, by rw [operation]; exact meet_without_fusion l r blocked⟩

/-- The native append operation retains the real constructed row and packs
its ID only at the boundaries selected by the actual pair. -/
theorem append_fused_spec {before outer pair left right} (known : PairAt before outer pair left right)
    (row : machine.Row) (rowRoom : before.rows.val.length < Usize.max)
    (productRoom : before.products.val.length < Usize.max) :
    before.append_row (.Fuse pair) row ⦃ event after => event = .Pending ∧
      after.rows.val = before.rows.val ++ [row] ∧
      ∃ product, FusedPack before.rows.len left right product ∧
        CommittedPair { before with rows := after.rows } outer pair (some product) after ⦄ := by
  unfold machine.Reference.append_row
  step with alloc.vec.Vec.push_spec before.rows row rowRoom as ⟨appended, stored⟩
  simp only [index_product_usize known.readLeft, bind_ok, index_product_usize known.readRight]
  have applyPack (product : machine.Product) (shape : FusedPack before.rows.len left right product) :
      ({ before with rows := appended } : machine.Reference).commit pair (some product)
        ⦃ event after => event = .Pending ∧ after.rows.val = before.rows.val ++ [row] ∧
          ∃ product, FusedPack before.rows.len left right product ∧
            CommittedPair { before with rows := after.rows } outer pair (some product) after ⦄ := by
    have input : PairAt { before with rows := appended } outer pair left right :=
      ⟨known.top, known.leftIn, known.rightIn, known.rightFrom, known.readLeft, known.readRight⟩
    apply WP.spec_mono (commit_pair_spec input (some product) (fun _ => productRoom))
    rintro ⟨event, after⟩ ⟨pending, advanced⟩
    have same : after.rows = appended := by rw [advanced.fields]
    refine ⟨pending, same ▸ stored, product, shape, ?_⟩
    rw [same]
    exact advanced
  cases left with
  | Closed leftId =>
    cases right with
    | Closed rightId =>
      simp only [bind_ok]
      exact applyPack (.Closed before.rows.len) .closed
    | Open first last =>
      simp only [machine.Product.last, bind_ok]
      exact applyPack (.Open (some before.rows.len) last) .first
  | Open first last =>
    cases right with
    | Closed rightId =>
      simp only [machine.Product.first, bind_ok]
      refine WP.spec_bind (Pₘ := fun product : machine.Product => product = .Open first (some before.rows.len)) ?_ ?_
      · exact (WP.spec_ok _).mpr rfl
      · rintro _ rfl
        exact applyPack (.Open first (some before.rows.len)) .last
    | Open rightFirst rightLast =>
      simp only [machine.Product.first, machine.Product.last, bind_ok]
      refine WP.spec_bind (Pₘ := fun product : machine.Product => product = .Open first rightLast) ?_ ?_
      · exact (WP.spec_ok _).mpr rfl
      · rintro _ rfl
        exact applyPack (.Open first rightLast) .middle

/-- The live success branch realizes the chosen pinned pair and publishes
exactly the constructed row's packed occurrence, under the scoped solver
and readback premise for that row. -/
theorem fused_append_result {row : Usize → Span → Prop} {before outer pair left right}
    (known : PairAt before outer pair left right) (payload : machine.Row)
    {p q : Chain} {leftId rightId : Usize} {a b : Span}
    (l : ProductAt row left p) (r : ProductAt row right q)
    (operands : FusionOperands row pair.operation left right p q leftId rightId a b)
    (exactFusion : BoundaryAt row (some before.rows.len) (spanOperation pair.operation a b))
    (rowRoom : before.rows.val.length < Usize.max) (productRoom : before.products.val.length < Usize.max) :
    before.append_row (.Fuse pair) payload ⦃ event after => event = .Pending ∧
      after.rows.val = before.rows.val ++ [payload] ∧
      ∃ product, CommittedPair { before with rows := after.rows } outer pair (some product) after ∧
        PairResultAt row (some product) (pairProduct pair.operation p q) ⦄ := by
  apply WP.spec_mono (append_fused_spec known payload rowRoom productRoom)
  rintro ⟨_, _⟩ ⟨pending, retained, product, packed, advanced⟩
  exact ⟨pending, retained, product, advanced, fusion_result l r operands (fused := some before.rows.len) ⟨product, rfl, packed⟩ exactFusion⟩

/-- The actual unifier's NoSolution branch removes the current pair even if
its operands contain pending calls. No row or product is installed. -/
theorem match_refuted_result {row : Usize → Span → Prop} {before outer pair left right}
    (known : PairAt before outer pair left right) (job : rwlog_term.direct.Unifier) (input : machine.MatchInput)
    (pairAt : input.pair = pair) {refuted : rwlog_term.direct.Unifier}
    (ran : job.step before.nodes.deref = .ok (.NoSolution, refuted))
    {p q : Chain} {leftId rightId : Usize} {a b : Span}
    (l : ProductAt row left p) (r : ProductAt row right q)
    (operands : FusionOperands row pair.operation left right p q leftId rightId a b)
    (exactFusion : BoundaryAt row none (spanOperation pair.operation a b)) :
    before.match_step job input ⦃ event after => event = .Pending ∧
      CommittedPair before outer pair none after ∧ PairResultAt row none (pairProduct pair.operation p q) ⦄ := by
  unfold machine.Reference.match_step
  simp (config := { zetaHave := true }) only [ran, bind_ok, pairAt]
  apply WP.spec_mono (commit_pair_spec known none (by simp))
  rintro ⟨_, _⟩ ⟨pending, advanced⟩
  exact ⟨pending, advanced, fusion_result l r operands (fused := none) rfl exactFusion⟩


/-- These are the exact equations passed to the extracted unifier. The
right row always occupies the disjoint scope after the left row. -/
def fusionEquations (operation : machine.Binary) (first second : machine.Row) :
    List Runtime.Term.Equation :=
  match operation with
  | .Compose => [(⟨first.right, 0#usize⟩, ⟨second.left, first.width⟩)]
  | .Meet => [(⟨first.left, 0#usize⟩, ⟨second.left, first.width⟩),
      (⟨first.right, 0#usize⟩, ⟨second.right, first.width⟩)]
  | .Union => []

def FusionBoot (before : machine.Reference) (pair : machine.Cross) (first second : machine.Row)
    (after : machine.Reference) : Prop :=
  ∃ job width, width.val = first.width.val + second.width.val ∧
    Runtime.Term.BootAt (fusionEquations pair.operation first second) width job ∧
    after = { before with phase := .Matching job ⟨first, second, pair⟩ }

private theorem add_widths {first second : Usize} (room : first.val + second.val ≤ Usize.max) :
    ∃ width, Usize.checked_add first second = some width ∧ width.val = first.val + second.val := by
  have correct := Usize.checked_add_bv_spec first second
  cases added : Usize.checked_add first second with
  | none => rw [added] at correct; omega
  | some width => rw [added] at correct; exact ⟨width, rfl, correct.2.1⟩

/-- The shared constructor starts the same scoped equations for each
composition or intersection, independently of the scheduling path. -/
theorem begin_fusion_spec (operation : machine.Binary) (l r : machine.Row)
    (supported : operation ≠ .Union) (widthRoom : l.width.val + r.width.val ≤ Usize.max) :
    machine.begin_fusion operation l r ⦃ result => ∃ job width, result = some job ∧
      width.val = l.width.val + r.width.val ∧
      Runtime.Term.BootAt (fusionEquations operation l r) width job ⦄ := by
  obtain ⟨width, computed, widthAt⟩ := add_widths widthRoom
  cases operation with
  | Union => exact (supported rfl).elim
  | Compose =>
    simp only [machine.begin_fusion, bind_ok, lift, computed, machine.port]
    step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new Runtime.Term.Equation)
      (⟨l.right, 0#usize⟩, ⟨r.left, l.width⟩) (by change 0 < Usize.max; scalar_tac) as ⟨equations, appended⟩
    step with Runtime.Term.new_spec width equations as ⟨job, ready⟩
    exact ⟨job, width, rfl, widthAt, by simpa [fusionEquations, appended, alloc.vec.Vec.new] using ready⟩
  | Meet =>
    simp only [machine.begin_fusion, bind_ok, lift, computed, machine.port]
    step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new Runtime.Term.Equation)
      (⟨l.left, 0#usize⟩, ⟨r.left, l.width⟩) (by change 0 < Usize.max; scalar_tac) as ⟨equations, leftEq⟩
    have room : equations.val.length < Usize.max := by rw [leftEq]; change 1 < Usize.max; scalar_tac
    step with alloc.vec.Vec.push_spec equations (⟨l.right, 0#usize⟩, ⟨r.right, l.width⟩) room as ⟨both, rightEq⟩
    step with Runtime.Term.new_spec width both as ⟨job, ready⟩
    exact ⟨job, width, rfl, widthAt, by simpa [fusionEquations, leftEq, rightEq, alloc.vec.Vec.new] using ready⟩

/-- An actual successful request witnesses a supported operation and a
combined scope width that fits the native word. -/
theorem begin_fusion_exact {operation : machine.Binary} {l r : machine.Row}
    {job : rwlog_term.direct.Unifier}
    (returned : machine.begin_fusion operation l r = .ok (some job)) :
    operation ≠ .Union ∧ ∃ width, width.val = l.width.val + r.width.val ∧
      Runtime.Term.BootAt (fusionEquations operation l r) width job := by
  cases computed : Usize.checked_add l.width r.width with
  | none => simp [machine.begin_fusion, lift, computed, bind_ok] at returned
  | some width =>
    have supported : operation ≠ .Union := by
      intro union
      simp [machine.begin_fusion, lift, computed, bind_ok, union] at returned
    have exactWidth := Usize.checked_add_bv_spec l.width r.width
    rw [computed] at exactWidth
    have room : l.width.val + r.width.val ≤ Usize.max := by
      rw [← exactWidth.2.1]
      scalar_tac
    have observed := begin_fusion_spec operation l r supported room
    rw [returned, WP.spec_ok] at observed
    obtain ⟨actual, width, selected, exactWidth, ready⟩ := observed
    exact ⟨supported, width, exactWidth, Option.some.inj selected ▸ ready⟩

/-- The actual sequence Cartesian step starts the exact shared-middle
unification job when both boundary spans are present. -/
theorem step_cross_compose_boot {before outer pair left right} (known : PairAt before outer pair left right)
    (phase : before.phase = .Normalize) (operation : pair.operation = .Compose)
    {leftId rightId : Usize} (last : left.last = .ok (some leftId))
    (first : right.first = .ok (some rightId)) {l r : machine.Row}
    (readLeft : before.row leftId = .ok (some l)) (readRight : before.row rightId = .ok (some r))
    (widthRoom : l.width.val + r.width.val ≤ Usize.max) :
    before.step ⦃ event after => event = .Pending ∧ FusionBoot before pair l r after ⦄ := by
  apply step_top_pending_spec before outer (.Cross pair) known.top phase
  change before.cross pair ⦃ event after => event = .Pending ∧ FusionBoot before pair l r after ⦄
  simp only [machine.Reference.cross, known.not_left_end, known.not_empty_right, ite_false,
    index_product known.readLeft, index_product known.readRight, bind_ok, operation, last, first,
    readLeft, readRight]
  step with begin_fusion_spec .Compose l r (by simp) widthRoom as ⟨result, job, width, selected, widthAt, ready⟩
  subst result
  simp only [WP.spec_ok]
  exact ⟨rfl, job, width, widthAt, by simpa [operation] using ready, rfl⟩

/-- A native meet starts exactly the two common-endpoint equations and no
other matching work. -/
theorem step_cross_meet_boot {before outer pair leftId rightId}
    (known : PairAt before outer pair (.Closed leftId) (.Closed rightId))
    (phase : before.phase = .Normalize) (operation : pair.operation = .Meet) {l r : machine.Row}
    (readLeft : before.row leftId = .ok (some l)) (readRight : before.row rightId = .ok (some r))
    (widthRoom : l.width.val + r.width.val ≤ Usize.max) :
    before.step ⦃ event after => event = .Pending ∧ FusionBoot before pair l r after ⦄ := by
  apply step_top_pending_spec before outer (.Cross pair) known.top phase
  change before.cross pair ⦃ event after => event = .Pending ∧ FusionBoot before pair l r after ⦄
  simp only [machine.Reference.cross, known.not_left_end, known.not_empty_right, ite_false,
    index_product known.readLeft, index_product known.readRight, bind_ok, operation,
    readLeft, readRight]
  step with begin_fusion_spec .Meet l r (by simp) widthRoom as ⟨result, job, width, selected, widthAt, ready⟩
  subst result
  simp only [WP.spec_ok]
  exact ⟨rfl, job, width, widthAt, by simpa [operation] using ready, rfl⟩

end RwLogVerified.DirectReference
