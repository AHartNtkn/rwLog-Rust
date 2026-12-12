import RwLogVerified.DirectReference.CrossExecution

/-! Lift exact fusion decisions through the real protected step dispatch. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result RwLog rwlog_certificate

/-- The actual protected step retires a refuted pair. A checked span
refutation is the only semantic premise concerning the fusion's result. -/
theorem step_match_refuted {row : Usize → Span → Prop} {before outer pair left right}
    (known : PairAt before outer pair left right) (job : rwlog_term.direct.Unifier) (input : machine.MatchInput)
    (phase : before.phase = .Matching job input) (pairAt : input.pair = pair)
    {refuted : rwlog_term.direct.Unifier} (ran : job.step before.nodes.deref = .ok (.NoSolution, refuted))
    {p q : Chain} {leftId rightId : Usize} {a b : Span}
    (l : ProductAt row left p) (r : ProductAt row right q)
    (operands : FusionOperands row pair.operation left right p q leftId rightId a b)
    (exactFusion : BoundaryAt row none (spanOperation pair.operation a b)) :
    before.step ⦃ event after => event = .Pending ∧
      CommittedPair { before with phase := .Normalize } outer pair none after ∧
      PairResultAt row none (pairProduct pair.operation p q) ⦄ := by
  let base : machine.Reference := { before with phase := .Normalize }
  let post := fun after => CommittedPair base outer pair none after ∧
    PairResultAt row none (pairProduct pair.operation p q)
  have atBase : PairAt base outer pair left right :=
    ⟨known.top, known.leftIn, known.rightIn, known.rightFrom, known.readLeft, known.readRight⟩
  have called := match_refuted_result atBase job input pairAt ran l r operands exactFusion
  unfold machine.Reference.step
  simp only [phase, core.mem.replace]
  refine WP.spec_bind (Pₘ := fun out : machine.Reference × machine.Step => out.2 = .Pending ∧ post out.1) ?_ ?_
  · change (do let (event, after) ← base.match_step job input; ok (after, event)) ⦃
      after event => event = .Pending ∧ post after ⦄
    refine WP.spec_bind called ?_
    rintro ⟨_, _⟩ receipt
    exact (WP.spec_ok _).mpr receipt
  · rintro ⟨_, event⟩ ⟨rfl, receipt⟩
    simpa [WP.spec_ok, post] using receipt

/-- When the same native Readback.step returns a row, the public protected
step commits it at the exact fresh ID with the correct packed boundaries. -/
theorem step_fuse_read_ready {row : Usize → Span → Prop} {before outer pair left right}
    (known : PairAt before outer pair left right) {reader updated : readback.Readback}
    (phase : before.phase = .Reading reader (.Fuse pair)) {payload : machine.Row}
    {nodes : alloc.vec.Vec rwlog_term.view.Node} {guards : alloc.vec.Vec Usize}
    (ran : reader.step before.input before.nodes before.guards = .ok (.Ready payload, updated, nodes, guards))
    {p q : Chain} {leftId rightId : Usize} {a b : Span}
    (l : ProductAt row left p) (r : ProductAt row right q)
    (operands : FusionOperands row pair.operation left right p q leftId rightId a b)
    (exactFusion : BoundaryAt row (some before.rows.len) (spanOperation pair.operation a b))
    (rowRoom : before.rows.val.length < Usize.max) (productRoom : before.products.val.length < Usize.max) :
    before.step ⦃ event after => event = .Pending ∧ after.rows.val = before.rows.val ++ [payload] ∧
      ∃ product, CommittedPair
        { before with phase := .Normalize, nodes, guards, rows := after.rows } outer pair (some product) after ∧
        PairResultAt row (some product) (pairProduct pair.operation p q) ⦄ := by
  let base : machine.Reference := { before with phase := .Normalize }
  let read : machine.Reference := { base with nodes, guards }
  let post := fun after : machine.Reference => after.rows.val = before.rows.val ++ [payload] ∧
    ∃ product, CommittedPair { read with rows := after.rows } outer pair (some product) after ∧
      PairResultAt row (some product) (pairProduct pair.operation p q)
  have atRead : PairAt read outer pair left right :=
    ⟨known.top, known.leftIn, known.rightIn, known.rightFrom, known.readLeft, known.readRight⟩
  have appended := fused_append_result atRead payload l r operands exactFusion rowRoom productRoom
  have inputRun : base.read_step reader (.Fuse pair) ⦃ event after => event = .Pending ∧ post after ⦄ := by
    unfold machine.Reference.read_step
    have runBase : reader.step base.input base.nodes base.guards = .ok (.Ready payload, updated, nodes, guards) := ran
    rw [runBase, bind_ok]
    exact appended
  unfold machine.Reference.step
  simp only [phase, core.mem.replace]
  refine WP.spec_bind (Pₘ := fun out : machine.Reference × machine.Step => out.2 = .Pending ∧ post out.1) ?_ ?_
  · change (do let (event, after) ← base.read_step reader (.Fuse pair); ok (after, event)) ⦃
      after event => event = .Pending ∧ post after ⦄
    refine WP.spec_bind inputRun ?_
    rintro ⟨_, _⟩ receipt
    exact (WP.spec_ok _).mpr receipt
  · rintro ⟨_, event⟩ ⟨rfl, receipt⟩
    simpa [WP.spec_ok, post, read, base] using receipt

end RwLogVerified.DirectReference
