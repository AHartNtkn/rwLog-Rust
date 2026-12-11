import RwLog.Optimized.MsoTree.Quantification
import Mathlib.Logic.Equiv.Fin.Basic

/-! Pull back output formulas through a finite-copy MSO interpretation. -/

namespace RwLog.Optimized.MsoTree

structure Interprets {Symbol : Type} {labels copies slots size : Nat}
    (spec : Interpretation Symbol labels copies slots) (input : Input Symbol size)
    (output : Relations labels copies slots size) : Prop where
  labeled : ∀ c x label, output.label (c, x) label = true ↔
    (spec.label c label).Holds input (Fin.cons x Fin.elim0) Fin.elim0
  child : ∀ c d slot x y, output.child slot (c, x) (d, y) = true ↔
    (spec.child c d slot).Holds input (Fin.cons x (Fin.cons y Fin.elim0)) Fin.elim0

theorem Interpretation.interprets_of_evaluate {Symbol : Type} [DecidableEq Symbol] {labels copies slots size : Nat}
    (spec : Interpretation Symbol labels copies slots) (input : Input Symbol size)
    {output : Relations labels copies slots size} (result : spec.evaluate input = some output) :
    Interprets spec input output := by
  have checked := spec.evaluate_spec input
  rw [result] at checked
  exact ⟨checked.2.1, checked.2.2⟩

def setSlot {copies sets : Nat} (set : Fin sets) (copy : Fin copies) : Fin (copies * sets) :=
  ⟨copies * set.val + copy.val, by
    have next := Nat.mul_le_mul_left copies (Nat.succ_le_of_lt set.isLt)
    have within := copy.isLt
    rw [Nat.mul_succ] at next
    omega⟩

def masksOn {copies sets size : Nat} (masks : Fin (copies * sets) → Fin size → Bool) :
    Fin sets → Vertex copies size → Bool := fun set (copy, node) => masks (setSlot set copy) node

theorem masksOn_prepend {copies sets size : Nat} (new : Fin copies → Fin size → Bool)
    (old : Fin (copies * sets) → Fin size → Bool) :
    masksOn (fun i : Fin (copies * (sets + 1)) => prepend copies new old (i.cast (Nat.mul_succ copies sets))) =
      Fin.cons (fun p : Vertex copies size => new p.1 p.2) (masksOn old) := by
  funext set vertex
  rcases vertex with ⟨copy, node⟩
  refine Fin.cases ?_ (fun i => ?_) set
  · have slot : (setSlot (0 : Fin (sets + 1)) copy).cast (Nat.mul_succ copies sets) = firstIndex copy := by
      apply Fin.ext
      simp [setSlot, firstIndex]
    change prepend copies new old ((setSlot (0 : Fin (sets + 1)) copy).cast _) node = _
    rw [slot, prepend_first, Fin.cons_zero]
  · have slot : (setSlot i.succ copy).cast (Nat.mul_succ copies sets) = restIndex copies (setSlot i copy) := by
      apply Fin.ext
      simp only [setSlot, restIndex, Fin.val_cast, Fin.val_succ, Nat.mul_succ]
      omega
    change prepend copies new old ((setSlot i.succ copy).cast _) node = _
    rw [slot, prepend_rest, Fin.cons_succ]
    rfl

private def labelOn {Symbol : Type} {labels copies slots nodes sets : Nat}
    (spec : Interpretation Symbol labels copies slots) (copy : Fin copies) (node : Fin nodes) (label : Fin labels) :
    Formula Symbol nodes sets := (spec.label copy label).rename (fun _ => node) Fin.elim0

private def activeOn {Symbol : Type} {labels copies slots nodes sets : Nat}
    (spec : Interpretation Symbol labels copies slots) (copy : Fin copies) (node : Fin nodes) :
    Formula Symbol nodes sets := Formula.anyOf ((List.finRange labels).map (labelOn spec copy node))

private def childOn {Symbol : Type} {labels copies slots nodes sets : Nat}
    (spec : Interpretation Symbol labels copies slots) (first second : Fin copies) (position : Fin slots)
    (parent child : Fin nodes) : Formula Symbol nodes sets :=
  (spec.child first second position).rename (Fin.cons parent (Fin.cons child Fin.elim0)) Fin.elim0

def Interpretation.pullback {Symbol : Type} {labels copies slots : Nat} (spec : Interpretation Symbol labels copies slots) :
    {nodes sets : Nat} → Formula (Fin labels) nodes sets → (Fin nodes → Fin copies) → Formula Symbol nodes (copies * sets)
  | _, _, .truth, _ => .truth
  | _, _, .labeled label node, chosen => labelOn spec (chosen node) node label
  | _, _, .child position parent child, chosen =>
    if h : position < slots then childOn spec (chosen parent) (chosen child) ⟨position, h⟩ parent child else .negate .truth
  | _, _, .same left right, chosen => if chosen left = chosen right then .same left right else .negate .truth
  | _, _, .member node set, chosen => .member node (setSlot set (chosen node))
  | _, _, .negate body, chosen => .negate (pullback spec body chosen)
  | _, _, .both left right, chosen => .both (pullback spec left chosen) (pullback spec right chosen)
  | _, _, .chooseNode body, chosen => Formula.anyOf ((List.finRange copies).map fun copy =>
      .chooseNode (.both (activeOn spec copy 0) (pullback spec body (Fin.cons copy chosen))))
  | _, sets, .chooseSet body, chosen => Formula.chooseSets copies
      ((pullback spec body chosen).rename id (Fin.cast (Nat.mul_succ copies sets)))

section

variable {Symbol : Type} {labels copies slots size nodes sets : Nat}
variable {spec : Interpretation Symbol labels copies slots} {input : Input Symbol size}
variable {output : Relations labels copies slots size} (exactFormulas : Interprets spec input output)
variable (values : Fin nodes → Fin size) (masks : Fin sets → Fin size → Bool)

include exactFormulas in
private theorem labelOn_exact (copy : Fin copies) (node : Fin nodes) (label : Fin labels) :
    (labelOn spec copy node label).HoldsOn input.structure values masks ↔ output.label (copy, values node) label = true := by
  unfold labelOn
  rw [Formula.holdsOn_rename, Formula.holdsOn_input, exactFormulas.labeled]
  have envEq : values ∘ (fun _ : Fin 1 => node) = Fin.cons (values node) Fin.elim0 := by
    funext index
    refine Fin.cases ?_ (fun empty => empty.elim0) index
    rfl
  have maskEq : masks ∘ Fin.elim0 = Fin.elim0 := funext fun empty => empty.elim0
  rw [envEq, maskEq]

include exactFormulas in
private theorem activeOn_exact (copy : Fin copies) (node : Fin nodes) :
    (activeOn spec copy node).HoldsOn input.structure values masks ↔ output.Active (copy, values node) := by
  rw [activeOn, Formula.holdsOn_anyOf]
  simp only [List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨_, ⟨label, rfl⟩, holds⟩
    exact ⟨label, (labelOn_exact exactFormulas values masks copy node label).mp holds⟩
  · rintro ⟨label, holds⟩
    exact ⟨_, ⟨label, rfl⟩, (labelOn_exact exactFormulas values masks copy node label).mpr holds⟩

include exactFormulas in
private theorem childOn_exact (first second : Fin copies) (slot : Fin slots) (parent child : Fin nodes) :
    (childOn spec first second slot parent child).HoldsOn input.structure values masks ↔
      output.child slot (first, values parent) (second, values child) = true := by
  unfold childOn
  rw [Formula.holdsOn_rename, Formula.holdsOn_input, exactFormulas.child]
  have envEq : values ∘ Fin.cons parent (Fin.cons child Fin.elim0) =
      Fin.cons (values parent) (Fin.cons (values child) Fin.elim0) := by
    funext index
    refine Fin.cases rfl (fun tail => Fin.cases rfl (fun empty => empty.elim0) tail) index
  have maskEq : masks ∘ Fin.elim0 = Fin.elim0 := funext fun empty => empty.elim0
  rw [envEq, maskEq]

private theorem cons_vertices (copiesAt : Fin nodes → Fin copies) (values : Fin nodes → Fin size)
    (copy : Fin copies) (node : Fin size) :
    (fun i : Fin (nodes + 1) => (Fin.cons (α := fun _ => Fin copies) copy copiesAt i,
      Fin.cons (α := fun _ => Fin size) node values i)) =
      Fin.cons (α := fun _ => Vertex copies size) (copy, node) (fun i => (copiesAt i, values i)) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp

include exactFormulas in
theorem Interpretation.pullback_exact (formula : Formula (Fin labels) nodes sets) (copiesAt : Fin nodes → Fin copies)
    (values : Fin nodes → Fin size) (masks : Fin (copies * sets) → Fin size → Bool) :
    (spec.pullback formula copiesAt).HoldsOn input.structure values masks ↔
      formula.HoldsOn output.structure (fun i => (copiesAt i, values i)) (masksOn masks) := by
  induction formula with
  | truth => rfl
  | labeled name node => exact labelOn_exact exactFormulas values masks (copiesAt node) node name
  | child position first second =>
    rw [pullback]
    split
    · rename_i within
      rw [childOn_exact exactFormulas]
      change _ ↔ ∃ slot : Fin slots, slot.val = position ∧ output.child slot _ _ = true
      constructor
      · exact fun edge => ⟨⟨position, within⟩, rfl, edge⟩
      · rintro ⟨slot, index, edge⟩
        obtain rfl : slot = ⟨position, within⟩ := Fin.ext index
        exact edge
    · rename_i outside
      change (¬ True) ↔ ∃ slot : Fin slots, slot.val = position ∧ _
      exact ⟨fun impossible => (impossible trivial).elim, fun ⟨slot, index, _⟩ _ => outside (index ▸ slot.isLt)⟩
  | same left right =>
    by_cases copyAt : copiesAt left = copiesAt right <;> simp [pullback, copyAt, Formula.HoldsOn, Prod.mk.injEq]
  | member => rfl
  | negate _ ih => simp only [pullback, Formula.HoldsOn, ih]
  | both _ _ ihLeft ihRight => simp only [pullback, Formula.HoldsOn, ihLeft, ihRight]
  | chooseNode body ih =>
    rw [pullback, Formula.holdsOn_anyOf]
    simp only [List.mem_map, List.mem_finRange, true_and, Formula.HoldsOn, Input.structure, Relations.structure]
    constructor
    · rintro ⟨_, ⟨copy, rfl⟩, node, _, active, holds⟩
      refine ⟨(copy, node), ?_, ?_⟩
      · exact (activeOn_exact exactFormulas (Fin.cons node values) masks copy 0).mp active
      · rw [← cons_vertices]
        exact (ih _ _ _).mp holds
    · rintro ⟨⟨copy, node⟩, active, holds⟩
      refine ⟨_, ⟨copy, rfl⟩, node, trivial, ?_, ?_⟩
      · exact (activeOn_exact exactFormulas (Fin.cons node values) masks copy 0).mpr active
      · rw [← cons_vertices] at holds
        exact (ih _ _ _).mpr holds
  | chooseSet body ih =>
    rw [pullback, Formula.holdsOn_chooseSets]
    simp only [Formula.holdsOn_rename, Function.comp_def, ih, masksOn_prepend, Formula.HoldsOn]
    exact ⟨fun ⟨new, holds⟩ => ⟨fun vertex => new vertex.1 vertex.2, holds⟩,
      fun ⟨new, holds⟩ => ⟨fun copy vertex => new (copy, vertex), holds⟩⟩

end

theorem Interpretation.pullback_holds {Symbol : Type} {labels copies slots size nodes : Nat}
    {spec : Interpretation Symbol labels copies slots} {input : Input Symbol size} {output : Relations labels copies slots size}
    (exactFormulas : Interprets spec input output) (formula : Formula (Fin labels) nodes 0)
    (copiesAt : Fin nodes → Fin copies) (values : Fin nodes → Fin size) :
    (spec.pullback formula copiesAt).Holds input values Fin.elim0 ↔
      formula.HoldsOn output.structure (fun i => (copiesAt i, values i)) Fin.elim0 := by
  rw [← Formula.holdsOn_input, spec.pullback_exact exactFormulas]
  have maskEq : masksOn (copies := copies) (sets := 0) (Fin.elim0 : Fin (copies * 0) → Fin size → Bool) =
      Fin.elim0 := funext fun i => i.elim0
  rw [maskEq]

def Interpretation.compose {Symbol : Type} {middleLabels upstreamCopies middleSlots labels downstreamCopies slots : Nat}
    (upstream : Interpretation Symbol middleLabels upstreamCopies middleSlots)
    (downstream : Interpretation (Fin middleLabels) labels downstreamCopies slots) :
    Interpretation Symbol labels (downstreamCopies * upstreamCopies) slots where
  domain := .both upstream.domain (upstream.pullback downstream.domain Fin.elim0)
  label copy label :=
    let (down, up) := finProdFinEquiv.symm copy
    .both (activeOn upstream up 0) (upstream.pullback (downstream.label down label) (fun _ => up))
  child first second slot :=
    let (firstDown, firstUp) := finProdFinEquiv.symm first
    let (secondDown, secondUp) := finProdFinEquiv.symm second
    .both (activeOn upstream firstUp 0) (.both (activeOn upstream secondUp 1)
      (upstream.pullback (downstream.child firstDown secondDown slot) (Fin.cons firstUp (Fin.cons secondUp Fin.elim0))))

theorem Interpretation.compose_domain {Symbol : Type} [DecidableEq Symbol]
    {middleLabels upstreamCopies middleSlots labels downstreamCopies slots size : Nat}
    (upstream : Interpretation Symbol middleLabels upstreamCopies middleSlots)
    (downstream : Interpretation (Fin middleLabels) labels downstreamCopies slots)
    (input : Input Symbol size) {middle : Relations middleLabels upstreamCopies middleSlots size}
    (first : upstream.evaluate input = some middle) :
    (upstream.compose downstream).domain.Holds input Fin.elim0 Fin.elim0 ↔
      downstream.domain.HoldsOn middle.structure Fin.elim0 Fin.elim0 := by
  have firstExact := upstream.evaluate_spec input
  rw [first] at firstExact
  have allowed : upstream.domain.Holds input Fin.elim0 Fin.elim0 := firstExact.1
  change upstream.domain.Holds input Fin.elim0 Fin.elim0 ∧
    (upstream.pullback downstream.domain Fin.elim0).Holds input Fin.elim0 Fin.elim0 ↔ _
  have envEq : (fun i : Fin 0 => (Fin.elim0 i, Fin.elim0 i) : Fin 0 → Vertex upstreamCopies size) = Fin.elim0 :=
    funext fun i => i.elim0
  rw [upstream.pullback_holds (upstream.interprets_of_evaluate input first), envEq]
  exact ⟨And.right, fun holds => ⟨allowed, holds⟩⟩

theorem Interpretation.compose_labels {Symbol : Type} [DecidableEq Symbol]
    {middleLabels upstreamCopies middleSlots labels downstreamCopies slots size : Nat}
    (upstream : Interpretation Symbol middleLabels upstreamCopies middleSlots)
    (downstream : Interpretation (Fin middleLabels) labels downstreamCopies slots)
    (input : Input Symbol size) {middle : Relations middleLabels upstreamCopies middleSlots size}
    {final : Relations labels (downstreamCopies * upstreamCopies) slots size}
    (first : upstream.evaluate input = some middle) (combined : (upstream.compose downstream).evaluate input = some final)
    (up : Fin upstreamCopies) (down : Fin downstreamCopies) (node : Fin size) (label : Fin labels) :
    final.label (finProdFinEquiv (down, up), node) label = true ↔
      middle.Active (up, node) ∧ (downstream.label down label).HoldsOn middle.structure (Fin.cons (up, node) Fin.elim0) Fin.elim0 := by
  have exactMiddle := upstream.interprets_of_evaluate input first
  rw [((upstream.compose downstream).interprets_of_evaluate input combined).labeled]
  simp only [compose, Equiv.symm_apply_apply, Formula.Holds]
  rw [← Formula.holdsOn_input input (activeOn upstream up 0), activeOn_exact exactMiddle,
    upstream.pullback_holds exactMiddle]
  have valuesEq : (fun i : Fin 1 => (up, Fin.cons (α := fun _ => Fin size) node Fin.elim0 i) :
        Fin 1 → Vertex upstreamCopies size) =
      Fin.cons (α := fun _ => Vertex upstreamCopies size) (up, node) Fin.elim0 := by
    funext i
    exact Fin.cases rfl (fun j => j.elim0) i
  rw [valuesEq, Fin.cons_zero]

theorem Interpretation.compose_children {Symbol : Type} [DecidableEq Symbol]
    {middleLabels upstreamCopies middleSlots labels downstreamCopies slots size : Nat}
    (upstream : Interpretation Symbol middleLabels upstreamCopies middleSlots)
    (downstream : Interpretation (Fin middleLabels) labels downstreamCopies slots)
    (input : Input Symbol size) {middle : Relations middleLabels upstreamCopies middleSlots size}
    {final : Relations labels (downstreamCopies * upstreamCopies) slots size}
    (first : upstream.evaluate input = some middle) (combined : (upstream.compose downstream).evaluate input = some final)
    (firstUp secondUp : Fin upstreamCopies) (firstDown secondDown : Fin downstreamCopies)
    (parent child : Fin size) (slot : Fin slots) :
    final.child slot (finProdFinEquiv (firstDown, firstUp), parent) (finProdFinEquiv (secondDown, secondUp), child) = true ↔
      middle.Active (firstUp, parent) ∧ middle.Active (secondUp, child) ∧
      (downstream.child firstDown secondDown slot).HoldsOn middle.structure
        (Fin.cons (firstUp, parent) (Fin.cons (secondUp, child) Fin.elim0)) Fin.elim0 := by
  have exactMiddle := upstream.interprets_of_evaluate input first
  rw [((upstream.compose downstream).interprets_of_evaluate input combined).child]
  simp only [compose, Equiv.symm_apply_apply, Formula.Holds]
  rw [← Formula.holdsOn_input input (activeOn upstream firstUp 0), activeOn_exact exactMiddle,
    ← Formula.holdsOn_input input (activeOn upstream secondUp 1), activeOn_exact exactMiddle,
    upstream.pullback_holds exactMiddle]
  let copyValues : Fin 2 → Fin upstreamCopies := Fin.cons firstUp (Fin.cons secondUp Fin.elim0)
  let nodeValues : Fin 2 → Fin size := Fin.cons parent (Fin.cons child Fin.elim0)
  have valuesEq : (fun i : Fin 2 => (copyValues i, nodeValues i) : Fin 2 → Vertex upstreamCopies size) =
      Fin.cons (α := fun _ => Vertex upstreamCopies size) (firstUp, parent)
        (Fin.cons (secondUp, child) Fin.elim0) := by
    funext i
    exact Fin.cases rfl (fun tail => Fin.cases rfl (fun j => j.elim0) tail) i
  change (middle.Active (firstUp, parent) ∧ middle.Active (secondUp, child) ∧
    (downstream.child firstDown secondDown slot).HoldsOn middle.structure _ Fin.elim0) ↔ _
  change _ ∧ _ ∧ (downstream.child firstDown secondDown slot).HoldsOn middle.structure
    (fun i => (copyValues i, nodeValues i)) Fin.elim0 ↔ _
  rw [valuesEq]

theorem Interpretation.compose_outside {Symbol : Type} [DecidableEq Symbol]
    {middleLabels upstreamCopies middleSlots labels downstreamCopies slots size : Nat}
    (upstream : Interpretation Symbol middleLabels upstreamCopies middleSlots)
    (downstream : Interpretation (Fin middleLabels) labels downstreamCopies slots) (input : Input Symbol size)
    (outside : upstream.evaluate input = none) : (upstream.compose downstream).evaluate input = none := by
  have firstExact := upstream.evaluate_spec input
  rw [outside] at firstExact
  unfold evaluate
  split
  · rename_i admitted
    have combined := ((upstream.compose downstream).domain.evaluate_iff input _ _).mp admitted
    exact (firstExact combined.1).elim
  · rfl

private def middleSelect : Interpretation Bool 1 1 0 where
  domain := .truth
  label _ _ := .labeled true 0
  child _ _ slot := slot.elim0

private def finalCopy : Interpretation (Fin 1) 1 2 0 where
  domain := .chooseSet (.chooseNode (.member 0 0))
  label copy _ := if copy = 0 then .truth else .negate .truth
  child _ _ slot := slot.elim0

private def oneActiveInput : Input Bool 2 where
  label node := node == 1
  child _ _ _ := false

#guard match (middleSelect.compose finalCopy).evaluate oneActiveInput with
  | none => false
  | some graph => graph.label (finProdFinEquiv (0, 0), 1) 0 &&
    !(graph.label (finProdFinEquiv (0, 0), 0) 0) && !(graph.label (finProdFinEquiv (1, 0), 1) 0)

#guard ((middleSelect.compose { finalCopy with domain := .chooseNode (.negate (.labeled 0 0)) }).evaluate oneActiveInput).isNone

end RwLog.Optimized.MsoTree
