import RwLog.Optimized.MsoTree.AcceptanceFormula

/-! A ranked output sentence for finite labeled-copy graphs. -/

namespace RwLog.Optimized.MsoTree

namespace Formula

def everyFin {Symbol : Type} {nodes sets : Nat} (count : Nat)
    (body : Fin count → Formula Symbol nodes sets) : Formula Symbol nodes sets :=
  allOf ((List.finRange count).map body)

theorem holdsOn_everyFin {Symbol Node : Type} {nodes sets count : Nat}
    (graph : RelationalStructure Symbol Node) (body : Fin count → Formula Symbol nodes sets)
    (values : Fin nodes → Node) (masks : Fin sets → Node → Bool) :
    (everyFin count body).HoldsOn graph values masks ↔ ∀ index, (body index).HoldsOn graph values masks := by
  rw [everyFin, holdsOn_allOf]
  simp only [List.mem_map, List.mem_finRange, true_and]
  constructor
  · exact fun all index => all _ ⟨index, rfl⟩
  · rintro all _ ⟨i, rfl⟩
    exact all i

private def everySet {Symbol : Type} {nodes sets : Nat} (body : Formula Symbol nodes (sets + 1)) :
    Formula Symbol nodes sets := .negate (.chooseSet (.negate body))

private theorem holdsOn_everySet {Symbol Node : Type} {nodes sets : Nat} (graph : RelationalStructure Symbol Node)
    (body : Formula Symbol nodes (sets + 1)) (values : Fin nodes → Node) (masks : Fin sets → Node → Bool) :
    (everySet body).HoldsOn graph values masks ↔ ∀ mask, body.HoldsOn graph values (Fin.cons mask masks) := by
  classical
  simp [everySet, HoldsOn]

private def guard {Symbol : Type} {nodes sets : Nat} (test : Prop) [Decidable test] : Formula Symbol nodes sets :=
  if test then .truth else .negate .truth

private theorem holdsOn_guard {Symbol Node : Type} {nodes sets : Nat} (graph : RelationalStructure Symbol Node)
    (test : Prop) [Decidable test] (values : Fin nodes → Node) (masks : Fin sets → Node → Bool) :
    (guard test).HoldsOn graph values masks ↔ test := by
  by_cases condition : test <;> simp [guard, condition, HoldsOn]

end Formula

open Formula

private def labelsUnique (labels : Nat) : Formula (Fin labels) 0 0 :=
  everyNode (everyFin labels fun a => everyFin labels fun b =>
    implies (.both (.labeled a 0) (.labeled b 0)) (guard (a = b)))

private def slotsExact {labels : Nat} (arity : Fin labels → Nat) (slots : Nat) : Formula (Fin labels) 0 0 :=
  everyNode (everyFin labels fun a => implies (.labeled a 0) (.both (guard (arity a ≤ slots))
    (everyFin slots fun slot => if slot.val < arity a then .chooseNode (.child slot.val 1 0)
      else .negate (.chooseNode (.child slot.val 1 0)))))

private def childrenUnique (labels slots : Nat) : Formula (Fin labels) 0 0 :=
  everyNode (everyNode (everyNode (everyFin slots fun slot =>
    implies (.both (.child slot.val 2 1) (.child slot.val 2 0)) (.same 1 0))))

private def parentsUnique (labels slots : Nat) : Formula (Fin labels) 0 0 :=
  everyNode (everyNode (everyNode (everyFin slots fun a => everyFin slots fun b =>
    implies (.both (.child a.val 2 0) (.child b.val 1 0)) (.both (.same 2 1) (guard (a = b))))))

private def noIncoming (labels slots : Nat) : Formula (Fin labels) 1 0 :=
  everyNode (everyFin slots fun slot => .negate (.child slot.val 0 1))

private def closedEdges (labels slots : Nat) : Formula (Fin labels) 1 1 :=
  everyNode (everyNode (everyFin slots fun slot =>
    implies (.both (.member 1 0) (.child slot.val 1 0)) (.member 0 0)))

private def rooted (labels slots : Nat) : Formula (Fin labels) 0 0 :=
  .chooseNode (.both (noIncoming labels slots)
    (everySet (implies (.both (.member 0 0) (closedEdges labels slots)) (everyNode (.member 0 0)))))

/-- Recognize graphs with unique ranked labels and ordered children, one parent per node other than the root,
    and all active nodes reachable from the root. Quantifiers range over active vertices. -/
def rankedSentence {labels : Nat} (arity : Fin labels → Nat) (slots : Nat) : Formula (Fin labels) 0 0 :=
  allOf [labelsUnique labels, slotsExact arity slots, childrenUnique labels slots, parentsUnique labels slots, rooted labels slots]

namespace Relations

variable {labels copies slots size : Nat} (graph : Relations labels copies slots size)

private theorem structure_active (node : Vertex copies size) :
    graph.structure.active node ↔ graph.Active node := Iff.rfl

private theorem structure_labeled (label : Fin labels) (node : Vertex copies size) :
    graph.structure.labeled label node ↔ graph.label node label = true := Iff.rfl

theorem child_exact (slot : Fin slots) (parent child : Vertex copies size) :
    graph.structure.child slot.val parent child ↔ graph.child slot parent child = true := by
  constructor
  · rintro ⟨other, same, present⟩
    have : other = slot := Fin.ext same
    simpa only [this] using present
  · exact fun present => ⟨slot, rfl, present⟩

private theorem labelsUnique_exact : (labelsUnique labels).HoldsOn graph.structure Fin.elim0 Fin.elim0 ↔
    ∀ x a b, graph.label x a = true → graph.label x b = true → a = b := by
  simp only [labelsUnique, holdsOn_everyNode, holdsOn_everyFin, holdsOn_implies, holdsOn_guard, HoldsOn,
    graph.structure_active, graph.structure_labeled, Fin.cons_zero, and_imp]
  exact ⟨fun h x a b ha hb => h x ⟨a, ha⟩ a b ha hb, fun h x _ => h x⟩

private theorem slotsExact_exact (arity : Fin labels → Nat) :
    (slotsExact arity slots).HoldsOn graph.structure Fin.elim0 Fin.elim0 ↔
      ∀ x a, graph.label x a = true → arity a ≤ slots ∧
        ∀ slot : Fin slots, slot.val < arity a ↔ ∃ y, graph.Active y ∧ graph.child slot x y = true := by
  simp only [slotsExact, holdsOn_everyNode, holdsOn_everyFin, holdsOn_implies, HoldsOn, graph.structure_active, graph.structure_labeled, Fin.cons_zero]
  have atSlot (x : Vertex copies size) (a : Fin labels) (slot : Fin slots) :
      (if slot.val < arity a then chooseNode (Formula.child slot.val 1 0) else negate (chooseNode (Formula.child slot.val 1 0))).HoldsOn
        graph.structure (Fin.cons x Fin.elim0) Fin.elim0 ↔
      (slot.val < arity a ↔ ∃ y, graph.Active y ∧ graph.child slot x y = true) := by
    by_cases within : slot.val < arity a
    · rw [ite_eq_left within]
      simp only [within, HoldsOn, graph.structure_active, graph.child_exact, Fin.cons_zero,
        show (1 : Fin 2) = (0 : Fin 1).succ from rfl, Fin.cons_succ, true_iff]
    · rw [ite_eq_right within]
      simp only [within, HoldsOn, graph.structure_active, graph.child_exact, Fin.cons_zero,
        show (1 : Fin 2) = (0 : Fin 1).succ from rfl, Fin.cons_succ, false_iff]
  constructor
  · intro h x a labeled
    obtain ⟨bound, each⟩ := h x ⟨a, labeled⟩ a labeled
    exact ⟨(holdsOn_guard _ _ _ _).mp bound, fun slot => (atSlot x a slot).mp (each slot)⟩
  · intro h x _ a labeled
    obtain ⟨bound, each⟩ := h x a labeled
    exact ⟨(holdsOn_guard _ _ _ _).mpr bound, fun slot => (atSlot x a slot).mpr (each slot)⟩

private theorem childrenUnique_exact : (childrenUnique labels slots).HoldsOn graph.structure Fin.elim0 Fin.elim0 ↔
    ∀ x, graph.Active x → ∀ y, graph.Active y → ∀ z, graph.Active z → ∀ slot,
      graph.child slot x y = true → graph.child slot x z = true → y = z := by
  simp only [childrenUnique, holdsOn_everyNode, holdsOn_everyFin, holdsOn_implies, HoldsOn, and_imp,
    Fin.cons_zero, Fin.cons_succ, show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
    show (1 : Fin 3) = (0 : Fin 2).succ from rfl, show (1 : Fin 2) = (0 : Fin 1).succ from rfl,
    graph.child_exact, graph.structure_active]

private theorem parentsUnique_exact : (parentsUnique labels slots).HoldsOn graph.structure Fin.elim0 Fin.elim0 ↔
    ∀ x, graph.Active x → ∀ y, graph.Active y → ∀ z, graph.Active z → ∀ a b,
      graph.child a x z = true → graph.child b y z = true → x = y ∧ a = b := by
  simp only [parentsUnique, holdsOn_everyNode, holdsOn_everyFin, holdsOn_implies, HoldsOn, and_imp,
    Fin.cons_zero, Fin.cons_succ, show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
    show (1 : Fin 3) = (0 : Fin 2).succ from rfl, show (1 : Fin 2) = (0 : Fin 1).succ from rfl,
    graph.child_exact, holdsOn_guard, graph.structure_active]

private theorem noIncoming_exact (root : Vertex copies size) :
    (noIncoming labels slots).HoldsOn graph.structure (Fin.cons root Fin.elim0) Fin.elim0 ↔
      ∀ parent, graph.Active parent → ∀ slot, graph.child slot parent root = false := by
  simp only [noIncoming, holdsOn_everyNode, holdsOn_everyFin, HoldsOn, Fin.cons_zero, Fin.cons_succ,
    show (1 : Fin 2) = (0 : Fin 1).succ from rfl, graph.child_exact, Bool.not_eq_true, graph.structure_active]

private theorem closedEdges_exact (root : Vertex copies size) (mask : Vertex copies size → Bool) :
    (closedEdges labels slots).HoldsOn graph.structure (Fin.cons root Fin.elim0) (Fin.cons mask Fin.elim0) ↔
      ∀ parent, graph.Active parent → ∀ node, graph.Active node → ∀ slot,
        mask parent = true → graph.child slot parent node = true → mask node = true := by
  simp only [closedEdges, holdsOn_everyNode, holdsOn_everyFin, holdsOn_implies, HoldsOn, and_imp,
    Fin.cons_zero, Fin.cons_succ, show (1 : Fin 3) = (0 : Fin 2).succ from rfl, graph.child_exact, graph.structure_active]

private theorem rooted_exact (endpoints : ∀ slot x y, graph.child slot x y = true → graph.Active x ∧ graph.Active y) :
    (rooted labels slots).HoldsOn graph.structure Fin.elim0 Fin.elim0 ↔
      ∃ root, graph.Root root ∧ ∀ x, graph.Active x → graph.Reach root x := by
  change (∃ root, graph.Active root ∧
      (noIncoming labels slots).HoldsOn graph.structure (Fin.cons root Fin.elim0) Fin.elim0 ∧
      (everySet (implies (.both (.member 0 0) (closedEdges labels slots)) (everyNode (.member 0 0)))).HoldsOn
        graph.structure (Fin.cons root Fin.elim0) Fin.elim0) ↔ _
  simp only [holdsOn_everySet, holdsOn_implies, graph.noIncoming_exact]
  change (∃ root, graph.Active root ∧ (∀ parent, graph.Active parent → ∀ slot, graph.child slot parent root = false) ∧
      ∀ mask, (mask root = true ∧
        (closedEdges labels slots).HoldsOn graph.structure (Fin.cons root Fin.elim0) (Fin.cons mask Fin.elim0)) →
        (everyNode (.member 0 0) : Formula (Fin labels) 1 1).HoldsOn graph.structure
          (Fin.cons root Fin.elim0) (Fin.cons mask Fin.elim0)) ↔ _
  simp only [graph.closedEdges_exact, holdsOn_everyNode, graph.structure_active, and_imp]
  change (∃ root, graph.Active root ∧ (∀ parent, graph.Active parent → ∀ slot, graph.child slot parent root = false) ∧
      ∀ (mask : Vertex copies size → Bool), mask root = true → (∀ parent, graph.Active parent → ∀ node, graph.Active node → ∀ slot,
        mask parent = true → graph.child slot parent node = true → mask node = true) →
        ∀ node, graph.Active node → mask node = true) ↔ _
  constructor
  · rintro ⟨root, active, noParent, everyMask⟩
    have rootRules : graph.Root root := ⟨active, fun parent slot => by
      cases found : graph.child slot parent root with
      | false => rfl
      | true => simpa only [found] using noParent parent (endpoints _ _ _ found).1 slot⟩
    refine ⟨root, rootRules, fun x present => (graph.mem_reachable root x).mp ?_⟩
    let seen := fun node => decide (node ∈ graph.reachable root)
    have initial : seen root = true := decide_eq_true ((graph.mem_reachable root root).mpr .start)
    have closed : ∀ parent, graph.Active parent → ∀ node, graph.Active node → ∀ slot,
        seen parent = true → graph.child slot parent node = true → seen node = true := by
      intro parent _ node _ slot known edge
      exact decide_eq_true ((graph.mem_reachable root node).mpr (.extend
        ((graph.mem_reachable root parent).mp (of_decide_eq_true known)) ⟨slot, edge⟩))
    exact of_decide_eq_true (everyMask seen initial closed x present)
  · rintro ⟨root, ⟨active, noParent⟩, connected⟩
    refine ⟨root, active, fun parent _ slot => noParent parent slot, ?_⟩
    intro mask initial closed x present
    have path := connected x present
    induction path with
    | start => exact initial
    | @extend parent child _ edge ih =>
      obtain ⟨slot, found⟩ := edge
      obtain ⟨parentActive, childActive⟩ := endpoints slot parent child found
      exact closed parent parentActive child childActive slot (ih parentActive) found

theorem rankedSentence_exact (arity : Fin labels → Nat)
    (endpoints : ∀ slot x y, graph.child slot x y = true → graph.Active x ∧ graph.Active y) :
    (rankedSentence arity slots).HoldsOn graph.structure Fin.elim0 Fin.elim0 ↔ ∃ root, graph.Ranked arity root := by
  rw [rankedSentence, holdsOn_allOf]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, graph.labelsUnique_exact, graph.slotsExact_exact,
    graph.childrenUnique_exact, graph.parentsUnique_exact, graph.rooted_exact endpoints]
  constructor
  · rintro ⟨unique, slotsFor, childUnique, parentUnique, root, isRoot, connected⟩
    refine ⟨root, ⟨unique, ?_, ?_, ?_, ?_⟩, isRoot, connected⟩
    · intro x label found
      obtain ⟨bounds, each⟩ := slotsFor x label found
      exact ⟨bounds, fun slot within => let ⟨y, _, edge⟩ := (each slot).mp within; ⟨y, edge⟩⟩
    · intro slot x y present
      obtain ⟨activeX, activeY⟩ := endpoints slot x y present
      exact ⟨activeX, activeY, fun label found => ((slotsFor x label found).2 slot).mpr ⟨y, activeY, present⟩⟩
    · intro slot x y z first second
      obtain ⟨activeX, activeY⟩ := endpoints slot x y first
      exact childUnique x activeX y activeY z (endpoints slot x z second).2 slot first second
    · intro a b x y z first second
      obtain ⟨activeX, activeZ⟩ := endpoints a x z first
      exact parentUnique x activeX y (endpoints b y z second).1 z activeZ a b first second
  · rintro ⟨root, ranked⟩
    obtain ⟨unique, full, valid, childUnique, parentUnique⟩ := ranked.localRules
    refine ⟨unique, ?_, fun x _ y _ z _ slot => childUnique slot x y z,
      fun x _ y _ z _ a b => parentUnique a b x y z, ⟨root, ranked.rootRules, ranked.connected⟩⟩
    intro x a labeled
    obtain ⟨bounds, present⟩ := full x a labeled
    refine ⟨bounds, fun slot => ⟨?_, ?_⟩⟩
    · intro within
      obtain ⟨y, edge⟩ := present slot within
      exact ⟨y, (endpoints slot x y edge).2, edge⟩
    · rintro ⟨y, _, edge⟩
      exact (valid slot x y edge).2.2 a labeled

end Relations

end RwLog.Optimized.MsoTree
