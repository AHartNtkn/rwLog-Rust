import RwLogVerified.GraphOpenCalls

/-! Scoped finite unfold layers retain both their ordinary relation and the
branches that can use a call left open at the edge of the layer. -/

namespace RwLogVerified.GraphCompletionLayers

open RwLog RwLog.Optimized RwLog.Runtime GraphOpenCalls EpochNormalize
open OpenCalls (Possible possible_choice possible_both possible_hide)
open Aeneas Aeneas.Std Result rwlog_graph

structure SameCut (M : Interp) (first second : Graph) : Prop where
  ordinary : ∀ env σ, first.holds M env σ ↔ second.holds M env σ
  marked : ∀ σ, Possible M first σ ↔ Possible M second σ

namespace SameCut

theorem refl (M : Interp) (g : Graph) : SameCut M g g := ⟨fun _ _ => Iff.rfl, fun _ => Iff.rfl⟩

theorem trans {M : Interp} {a b c : Graph} (first : SameCut M a b) (second : SameCut M b c) : SameCut M a c :=
  ⟨fun env σ => (first.ordinary env σ).trans (second.ordinary env σ),
    fun σ => (first.marked σ).trans (second.marked σ)⟩

theorem choice {M : Interp} {a b c d : Graph} (L : SameCut M a c) (R : SameCut M b d) :
    SameCut M (.choice a b) (.choice c d) :=
  ⟨fun env σ => by simp only [Graph.holds, L.ordinary env σ, R.ordinary env σ],
    fun σ => by simp only [possible_choice, L.marked σ, R.marked σ]⟩

theorem both {M : Interp} {a b c d : Graph} (L : SameCut M a c) (R : SameCut M b d) :
    SameCut M (.both a b) (.both c d) :=
  ⟨fun env σ => by simp only [Graph.holds, L.ordinary env σ, R.ordinary env σ],
    fun σ => by simp only [possible_both, L.marked σ, R.marked σ, L.ordinary ⊤ σ, R.ordinary ⊤ σ]⟩

theorem hide {M : Interp} {a b : Graph} (count : Nat) (body : SameCut M a b) :
    SameCut M (.hide count a) (.hide count b) :=
  ⟨fun env σ => exists_congr fun χ => body.ordinary env (σ.enter χ),
    fun σ => by simp only [possible_hide, body.marked]⟩

theorem call_scope {M : Interp} {a b : Graph} (left right : Nat) (body : SameCut M a b) :
    SameCut M (callScope left right a) (callScope left right b) :=
  .hide 2 (.both (.refl _ _) body)

end SameCut

private theorem equation_cannot_call (M : Interp) (l r : Pat) (σ : Assignment) :
    ¬ Possible M (.equation l r) σ := by
  intro proof
  cases proof

private theorem scoped_call_compile (M : Interp) (q : Rel) (left right : Nat) :
    SameCut M (callScope left right (compileGraph q)) (compileWith left right q) := by
  constructor
  · intro env σ
    simp only [callScope, Graph.holds, Term.bind, Assignment.enter_outer, compileGraph, compileWith_holds]
    exact (exists_congr fun _ => and_assoc).trans (GraphOpenCalls.linked_ports_exact _ left right σ)
  · intro σ
    simp only [callScope, possible_hide, possible_both, equation_cannot_call, false_and, and_false, false_or,
      Graph.holds, Term.bind, Assignment.enter_outer, compileGraph, OpenCalls.possible_compile_pairs]
    exact (exists_congr fun _ => and_assoc).trans (GraphOpenCalls.linked_ports_exact _ left right σ)

/-- Each structural edge stays at the same unfold depth. Only a named call
passes to the preceding layer and introduces the two-port scope link. -/
inductive UniformGraft (P : Program) : Nat → Nat → Nat → Rel → Graph → Prop where
  | zero {depth l r : Nat} : UniformGraft P depth l r .zero .empty
  | span {depth l r : Nat} (s : Span) : UniformGraft P depth l r (.span s) (compileWith l r (.span s))
  | choice {depth l r : Nat} {a b : Rel} {ga gb : Graph} :
      UniformGraft P depth l r a ga → UniformGraft P depth l r b gb →
      UniformGraft P depth l r (.or a b) (.choice ga gb)
  | both {depth l r : Nat} {a b : Rel} {ga gb : Graph} :
      UniformGraft P depth l r a ga → UniformGraft P depth l r b gb →
      UniformGraft P depth l r (.and a b) (.both ga gb)
  | seq {depth l r : Nat} {a b : Rel} {ga gb : Graph} :
      UniformGraft P depth (l + 1) 0 a ga → UniformGraft P depth 0 (r + 1) b gb →
      UniformGraft P depth l r (.seq a b) (.hide 1 (.both ga gb))
  | conv {depth l r : Nat} {q : Rel} {g : Graph} :
      UniformGraft P depth r l q g → UniformGraft P depth l r (.conv q) g
  | openCall (l r : Nat) (decl : Name) : UniformGraft P 0 l r (.call decl) (.call decl l r)
  | enteredCall (l r : Nat) (decl : Name) {depth : Nat} {g : Graph} :
      UniformGraft P depth 0 1 (P.body decl) g →
      UniformGraft P (depth + 1) l r (.call decl) (callScope l r g)

theorem UniformGraft.same_cut {P : Program} {depth l r : Nat} {q : Rel} {g : Graph}
    (graft : UniformGraft P depth l r q g) (M : Interp) :
    SameCut M g (compileWith l r (unfoldN P depth q)) := by
  induction graft with
  | zero => simpa only [unfoldN_zero, compileWith] using SameCut.refl M .empty
  | span s => simp only [unfoldN_span]; exact .refl _ _
  | choice _ _ left right => simpa only [unfoldN_or, compileWith] using left.choice right
  | both _ _ left right => simpa only [unfoldN_and, compileWith] using left.both right
  | seq _ _ left right => simpa only [unfoldN_seq, compileWith] using (left.both right).hide 1
  | conv _ body => simpa only [unfoldN_conv, compileWith] using body
  | openCall l r decl => exact .refl M (.call decl l r)
  | enteredCall l r decl _ body =>
    rw [unfoldN_call]
    exact (body.call_scope l r).trans (scoped_call_compile M _ l r)

/-- The layers built at a final reference round have no remaining branch to
observe and their finite retained producer denotes the original query. -/
theorem UniformGraft.reference_final {P : Program} {depth l r : Nat} {q : Rel} {g : Graph}
    (graft : UniformGraft P depth l r q g) (M : Interp)
    (final : Epoch1.Reference.roundFinal (Epoch1.ofProgram P) (Epoch1.ofRel q) depth = true) (σ : Assignment) :
    (¬ Possible M g σ) ∧ (g.holds M ⊥ σ ↔ (compileWith l r q).holds M (P.meaningAt M) σ) :=
  ⟨fun marked => OpenCalls.reference_final_refutes P q depth M l r σ final (((graft.same_cut M).marked σ).mp marked),
    ((graft.same_cut M).ordinary ⊥ σ).trans (OpenCalls.reference_final_exact P q depth M l r σ final)⟩

/-- Rotate a finished layer without changing its retained split addresses. -/
theorem finish_layer_spec (current previous : alloc.vec.Vec open_calls.Split) (root : Usize)
    (inside : root.val < current.val.length) :
    open_calls.finish_layer current previous root ⦃ (probe, next, retained) =>
      next.val = [] ∧ retained = current ∧
        ∃ split, current.val[root.val]? = some split ∧
          probe.without_calls = split.without_calls ∧ probe.with_call = split.with_call ⦄ := by
  unfold open_calls.finish_layer
  step with alloc.vec.Vec.index_usize_spec current root inside as ⟨split, loaded⟩
  exact ⟨rfl, split, List.getElem?_eq_some_iff.mpr ⟨inside, loaded.symm⟩, rfl, rfl⟩

def PortTerms (term : Usize → Pat) (ports : cut_scope.Ports) (left right : Nat) : Prop :=
  term ports.inner_left = .var 0 ∧ term ports.outer_left = .var (left + 2) ∧
    term ports.inner_right = .var 1 ∧ term ports.outer_right = .var (right + 2)

private def Lifted (term : Usize → Pat) (M : Interp) (left right : Nat) (before after : List Instruction)
    (body linked : Usize) : Prop :=
  ∀ meaning, At term M before body meaning → At term M after linked (throughPorts left right meaning)

private theorem lift_variant_spec (nodes : alloc.vec.Vec Instruction) (term : Usize → Pat)
    (M : Interp) (ports : cut_scope.Ports) (left right : Nat) (body : Usize)
    (decoded : PortTerms term ports left right) (room : nodes.val.length + 5 ≤ Usize.max)
    (empty : At term M nodes.val open_calls.EMPTY (fun _ => False)) :
    open_calls.lift_variant nodes ports body ⦃ (linked, after) =>
      nodes.val <+: after.val ∧ after.val.length ≤ nodes.val.length + 5 ∧
        Lifted term M left right nodes.val after.val body linked ⦄ := by
  unfold open_calls.lift_variant
  split
  · rename_i absent
    subst body
    rw [WP.spec_ok]
    refine ⟨List.prefix_refl _, by omega, ?_⟩
    intro meaning known plan reads depth σ
    refine ⟨fun found => ((empty plan reads depth σ).mp found).elim, ?_⟩
    rintro ⟨χ, _, _, witness⟩
    exact ((empty plan reads depth _).mp ((known plan reads depth _).mpr witness)).elim
  · unfold cut_scope.Ports.link
    step with link_spec nodes ports.inner_left ports.outer_left ports.inner_right ports.outer_right body room
      as ⟨linked, after, receipt⟩
    exact ⟨receipt.keeps, receipt.size.le, fun meaning bodyAt => receipt.meaning term M left right meaning decoded bodyAt⟩

private theorem lift_or_share_spec {before : List Instruction} (nodes : alloc.vec.Vec Instruction)
    (term : Usize → Pat) (M : Interp) (ports : cut_scope.Ports) (left right : Nat) (same other reused : Usize)
    (decoded : PortTerms term ports left right) (room : nodes.val.length + 5 ≤ Usize.max)
    (kept : before <+: nodes.val) (empty : At term M before open_calls.EMPTY (fun _ => False))
    (previous : Lifted term M left right before nodes.val same reused) :
    (if other = same then ok (nodes, reused) else do
      let (linked, after) ← open_calls.lift_variant nodes ports other
      ok (after, linked)) ⦃ (after, linked) =>
        nodes.val <+: after.val ∧ after.val.length ≤ nodes.val.length + 5 ∧
          Lifted term M left right before after.val other linked ⦄ := by
  split
  · rename_i equal
    subst other
    exact (WP.spec_ok _).mpr ⟨List.prefix_refl _, by omega, previous⟩
  · step with lift_variant_spec nodes term M ports left right other decoded room (empty.extend kept)
      as ⟨linked, after, grew, size, lifted⟩
    exact ⟨grew, size, fun meaning input => lifted meaning (input.extend kept)⟩

private theorem through_ports_holds (M : Interp) (env : Name → PRel) (left right : Nat) (g : Graph) (σ : Assignment) :
    throughPorts left right (g.holds M env) σ ↔ (callScope left right g).holds M env σ := by
  simp only [throughPorts, callScope, Graph.holds, Term.bind, Assignment.enter_outer]
  exact exists_congr fun _ => and_assoc.symm

private theorem through_ports_possible (M : Interp) (left right : Nat) (g : Graph) (σ : Assignment) :
    throughPorts left right (Possible M g) σ ↔ Possible M (callScope left right g) σ := by
  simp only [throughPorts, callScope, possible_hide, possible_both, equation_cannot_call, false_and, and_false, false_or,
    Graph.holds, Term.bind, Assignment.enter_outer]
  exact exists_congr fun _ => and_assoc.symm

/-- Cross one native call edge using the previous layer's three exact variants. -/
theorem lift_split_spec (nodes : alloc.vec.Vec Instruction) (term : Usize → Pat) (M : Interp)
    (ports : cut_scope.Ports) (left right : Nat) (previous : open_calls.Split) (g : Graph)
    (decoded : PortTerms term ports left right) (room : nodes.val.length + 15 ≤ Usize.max)
    (empty : At term M nodes.val open_calls.EMPTY (fun _ => False))
    (known : SplitAt term M nodes.val g previous) :
    open_calls.lift_split nodes ports previous ⦃ (split, after) =>
      nodes.val <+: after.val ∧ after.val.length ≤ nodes.val.length + 15 ∧
        SplitAt term M after.val (callScope left right g) split ⦄ := by
  unfold open_calls.lift_split
  step with lift_variant_spec nodes term M ports left right previous.all decoded (by omega) empty
    as ⟨all, first, prefixOne, sizeOne, allLifted⟩
  step with lift_or_share_spec first term M ports left right previous.all previous.without_calls all decoded
    (by omega) prefixOne empty allLifted as ⟨second, clean, prefixTwo, sizeTwo, cleanLifted⟩
  have preserved := prefixOne.trans prefixTwo
  have close {after : List Instruction} {openPart : Usize} (keep : second.val <+: after)
      (marked : At term M after openPart (throughPorts left right (Possible M g))) :
      SplitAt term M after (callScope left right g) ⟨all, clean, openPart⟩ := by
    have upper := (allLifted _ known.all).extend (prefixTwo.trans keep)
    have finite := (cleanLifted _ known.withoutCalls).extend keep
    exact ⟨fun plan reads depth σ => (upper plan reads depth σ).trans (through_ports_holds M ⊤ left right g σ),
      fun plan reads depth σ => (finite plan reads depth σ).trans (through_ports_holds M ⊥ left right g σ),
      fun plan reads depth σ => (marked plan reads depth σ).trans (through_ports_possible M left right g σ)⟩
  split
  · rename_i equal
    have marked := allLifted (Possible M g) (by simpa only [equal] using known.withCall)
    exact (WP.spec_ok _).mpr ⟨preserved, by omega, close (List.prefix_refl _) (marked.extend prefixTwo)⟩
  · step with lift_variant_spec second term M ports left right previous.with_call decoded (by omega)
      (empty.extend preserved) as ⟨openPart, after, prefixThree, sizeThree, marked⟩
    exact ⟨preserved.trans prefixThree, by omega, close prefixThree (marked _ (known.withCall.extend preserved))⟩

end RwLogVerified.GraphCompletionLayers
