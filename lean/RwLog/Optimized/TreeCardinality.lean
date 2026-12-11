import RwLog.Optimized.TreeAutomata
import Mathlib.Logic.Relation

/-!
# Infinitude of open-signature regular tree languages

A productive state can reach a parent state by filling one side of an
application with a witness for a reachable sibling. An accepting path
from the default symbol class gives infinitely many symbols. An accepting
path from a productive cycle gives trees of unbounded size.
-/

namespace RwLog.Optimized.TreeAutomata.Cardinality

open Relation

/-- One hole in a binary source tree. -/
inductive Context where
  | hole
  | left (inner : Context) (right : GTerm)
  | right (left : GTerm) (inner : Context)

def Context.fill : Context → GTerm → GTerm
  | .hole, term => term
  | .left inner sibling, term => .app (inner.fill term) sibling
  | .right sibling inner, term => .app sibling (inner.fill term)

def Context.cost : Context → Nat
  | .hole => 0
  | .left inner sibling | .right sibling inner => inner.cost + sibling.size + 1

theorem Context.fill_size (context : Context) (term : GTerm) :
    (context.fill term).size = term.size + context.cost := by
  induction context <;> simp [Context.fill, Context.cost, Term.size, *, Nat.add_left_comm,
    Nat.add_comm]

theorem Context.fill_injective (context : Context) : Function.Injective context.fill := by
  induction context with
  | hole => exact fun _ _ h => h
  | left inner sibling ih =>
    intro a b h
    exact ih (Term.app.inj h).1
  | right sibling inner ih =>
    intro a b h
    exact ih (Term.app.inj h).2

variable {State : Type} (machine : Automaton State)

def Context.run (machine : Automaton State) : Context → State → State
  | .hole, state => state
  | .left inner sibling, state => machine.apply (inner.run machine state) (machine.run sibling)
  | .right sibling inner, state => machine.apply (machine.run sibling) (inner.run machine state)

@[simp] theorem run_fill (context : Context) (term : GTerm) :
    machine.run (context.fill term) = context.run machine (machine.run term) := by
  induction context <;> simp [Context.fill, Context.run, Automaton.run, *]

def Context.attach : Context → Context → Context
  | .hole, child => child
  | .left inner sibling, child => .left (inner.attach child) sibling
  | .right sibling inner, child => .right sibling (inner.attach child)

@[simp] theorem Context.run_attach (outer inner : Context) (state : State) :
    (outer.attach inner).run machine state = outer.run machine (inner.run machine state) := by
  induction outer <;> simp [Context.attach, Context.run, *]

variable [DecidableEq State] [Fintype State]

def parentsFrom (productive : Finset State) (child : State) : Finset State :=
  (productive.image (machine.apply child)) ∪
    (productive.image fun sibling => machine.apply sibling child)

def parents (child : State) : Finset State :=
  parentsFrom machine machine.reachable child

def Parent (child parent : State) : Prop :=
  parent ∈ parents machine child

theorem left_parent (left right : GTerm) :
    Parent machine (machine.run left) (machine.run (.app left right)) :=
  Finset.mem_union_left _ (Finset.mem_image.mpr
    ⟨machine.run right, (machine.mem_reachable _).mpr ⟨right, rfl⟩, rfl⟩)

theorem right_parent (left right : GTerm) :
    Parent machine (machine.run right) (machine.run (.app left right)) :=
  Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨machine.run left, (machine.mem_reachable _).mpr ⟨left, rfl⟩, rfl⟩)

private theorem parent_context {child parent : State} (h : Parent machine child parent) :
    ∃ context : Context,
      context.run machine child = parent ∧ ∀ inside, 0 < (context.attach inside).cost := by
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨state, hs, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨sibling, rfl⟩ := (machine.mem_reachable _).mp hs
    exact ⟨.left .hole sibling, rfl, fun _ => by simp [Context.attach, Context.cost]⟩
  · obtain ⟨state, hs, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨sibling, rfl⟩ := (machine.mem_reachable _).mp hs
    exact ⟨.right sibling .hole, rfl, fun _ => by simp [Context.attach, Context.cost]⟩

theorem up_context {child parent : State} (h : ReflTransGen (Parent machine) child parent) :
    ∃ context : Context, context.run machine child = parent := by
  induction h with
  | refl => exact ⟨.hole, rfl⟩
  | tail _ edge ih =>
    obtain ⟨inside, hinside⟩ := ih
    obtain ⟨outside, houtside, _⟩ := parent_context machine edge
    exact ⟨outside.attach inside, by simp [hinside, houtside]⟩

theorem up_context_positive {child parent : State} (h : TransGen (Parent machine) child parent) :
    ∃ context : Context, context.run machine child = parent ∧ 0 < context.cost := by
  obtain ⟨next, earlier, edge⟩ := TransGen.tail'_iff.mp h
  obtain ⟨inside, hinside⟩ := up_context machine earlier
  obtain ⟨outside, houtside, hgrows⟩ := parent_context machine edge
  exact ⟨outside.attach inside, by simp [hinside, houtside], hgrows inside⟩

/-- Reflexive upward closure. The transition reads the exact productive
sibling set from the bottom-up saturation. -/
def upFrom (productive : Finset State) (child : State) : Finset State :=
  (Table.saturate (SemiNaive.unary (parentsFrom machine productive)) {child} Finset.univ).known

def up (child : State) : Finset State :=
  upFrom machine machine.reachable child

theorem mem_up (child parent : State) :
    parent ∈ up machine child ↔ ReflTransGen (Parent machine) child parent := by
  have closed : Table.Closed (SemiNaive.unary (parents machine)) {child} Finset.univ := by
    simp [Table.Closed]
  change parent ∈ (Table.saturate (SemiNaive.unary (parents machine)) {child} Finset.univ).known ↔ _
  rw [SemiNaive.unary_saturate_iff_reach closed]
  constructor
  · intro h
    induction h with
    | seed hm => rw [Finset.mem_singleton.mp hm]
    | step _ edge ih => exact ih.tail edge
  · intro h
    induction h with
    | refl => exact .seed (Finset.mem_singleton_self _)
    | tail _ edge ih => exact .step ih edge

def upwardAcceptsFrom (productive : Finset State) (state : State) : Bool :=
  decide (∃ parent ∈ upFrom machine productive state, machine.accepting parent = true)

def upwardAccepts (state : State) : Bool :=
  upwardAcceptsFrom machine machine.reachable state

theorem upwardAccepts_iff (state : State) :
    upwardAccepts machine state = true ↔
      ∃ parent, machine.accepting parent = true ∧ ReflTransGen (Parent machine) state parent := by
  change decide (∃ parent ∈ up machine state, machine.accepting parent = true) = true ↔ _
  simp only [decide_eq_true_eq, mem_up]
  exact ⟨fun ⟨parent, path, accepted⟩ => ⟨parent, accepted, path⟩,
    fun ⟨parent, accepted, path⟩ => ⟨parent, path, accepted⟩⟩

def cyclesFrom (productive : Finset State) (state : State) : Bool :=
  decide (∃ next ∈ parentsFrom machine productive state, state ∈ upFrom machine productive next)

def cycles (state : State) : Bool :=
  cyclesFrom machine machine.reachable state

theorem cycles_iff (state : State) :
    cycles machine state = true ↔ TransGen (Parent machine) state state := by
  change decide (∃ next ∈ parents machine state, state ∈ up machine next) = true ↔ _
  simp only [decide_eq_true_eq, mem_up]
  constructor
  · rintro ⟨next, edge, path⟩
    exact TransGen.head' edge path
  · intro path
    exact TransGen.head'_iff.mp path

/-- No enumeration of accepted source terms. The two tests detect an
accepting use of the default class and a productive accepting cycle. -/
def isInfiniteFrom (productive : Finset State) : Bool :=
  upwardAcceptsFrom machine productive (machine.atom none) ||
    decide (∃ state ∈ productive,
      cyclesFrom machine productive state = true ∧ upwardAcceptsFrom machine productive state = true)

def isInfinite : Bool := isInfiniteFrom machine machine.reachable

private theorem isInfinite_eq :
    isInfinite machine = (upwardAccepts machine (machine.atom none) ||
      decide (∃ state ∈ machine.reachable,
        cycles machine state = true ∧ upwardAccepts machine state = true)) := rfl

private def longSymbol (tracked : Finset Sym) (index : Nat) : Sym :=
  String.ofList (List.replicate (tracked.sup String.length + 1 + index) 'x')

private theorem longSymbol_length (tracked : Finset Sym) (index : Nat) :
    (longSymbol tracked index).length = tracked.sup String.length + 1 + index := by
  simp [longSymbol]

private theorem longSymbol_untracked (tracked : Finset Sym) (index : Nat) :
    longSymbol tracked index ∉ tracked := by
  intro h
  have hle : (longSymbol tracked index).length ≤ tracked.sup String.length := Finset.le_sup h
  rw [longSymbol_length] at hle
  omega

theorem untracked_infinite (h : upwardAccepts machine (machine.atom none) = true) :
    machine.language.Infinite := by
  obtain ⟨state, accepted, path⟩ := (upwardAccepts_iff machine _).mp h
  obtain ⟨context, hrun⟩ := up_context machine path
  let witness := fun index => context.fill (.sym (longSymbol machine.tracked index))
  have hinj : Function.Injective witness := by
    intro left right he
    have hs := Term.sym.inj (context.fill_injective he)
    have hl := congrArg String.length hs
    simp only [longSymbol_length] at hl
    omega
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨index, rfl⟩
  change machine.accepting (machine.run (context.fill (.sym (longSymbol machine.tracked index)))) = true
  rw [run_fill, Automaton.run, machine.symbol_untracked (longSymbol_untracked _ _), hrun]
  exact accepted

private def iteratePump (context : Context) (base : GTerm) : Nat → GTerm
  | 0 => base
  | n + 1 => context.fill (iteratePump context base n)

theorem cycle_infinite {state : State} (productive : state ∈ machine.reachable)
    (cycle : TransGen (Parent machine) state state) (h : upwardAccepts machine state = true) :
    machine.language.Infinite := by
  obtain ⟨base, hbase⟩ := (machine.mem_reachable _).mp productive
  obtain ⟨pump, hpump, positive⟩ := up_context_positive machine cycle
  obtain ⟨accept, haccept, path⟩ := (upwardAccepts_iff machine _).mp h
  obtain ⟨outer, houter⟩ := up_context machine path
  have hstate : ∀ n, machine.run (iteratePump pump base n) = state := by
    intro n
    induction n with
    | zero => exact hbase
    | succ n ih => rw [iteratePump, run_fill, ih, hpump]
  let witness := fun n => outer.fill (iteratePump pump base n)
  have grows : StrictMono (fun n => (witness n).size) := by
    apply strictMono_nat_of_lt_succ
    intro n
    simp only [witness, iteratePump, Context.fill_size]
    omega
  have hinj : Function.Injective witness := fun _ _ he => grows.injective (congrArg Term.size he)
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨index, rfl⟩
  change machine.accepting (machine.run (outer.fill (iteratePump pump base index))) = true
  rwa [run_fill, hstate, houter]

theorem infinite_of_check (h : isInfinite machine = true) : machine.language.Infinite := by
  rw [isInfinite_eq, Bool.or_eq_true] at h
  rcases h with hdefault | hcycle
  · exact untracked_infinite machine hdefault
  · obtain ⟨state, productive, cycle, accepted⟩ := of_decide_eq_true hcycle
    exact cycle_infinite machine productive ((cycles_iff machine state).mp cycle) accepted

/-- Height counts applications on a longest root-to-leaf path. -/
def height : GTerm → Nat
  | .var impossible => nomatch impossible
  | .sym _ => 0
  | .app left right => max (height left) (height right) + 1

/-- One deepest path suffices for the bound. Equal heights choose the left
child, and the list starts with the state of the whole tree. -/
def trace : GTerm → List State
  | .var impossible => nomatch impossible
  | .sym symbol => [machine.symbol symbol]
  | .app left right => machine.run (.app left right) ::
      if height right ≤ height left then trace left else trace right

omit [DecidableEq State] [Fintype State] in
theorem trace_length (term : GTerm) : (trace machine term).length = height term + 1 := by
  induction term with
  | var impossible => nomatch impossible
  | sym symbol => rfl
  | app left right hl hr =>
    by_cases h : height right ≤ height left
    · simp [trace, height, h, hl]
    · have h' := Nat.le_of_not_ge h
      simp [trace, height, h, max_eq_right h', hr]

theorem trace_member (term : GTerm) {state : State} (h : state ∈ trace machine term) :
    state ∈ machine.reachable ∧ ReflTransGen (Parent machine) state (machine.run term) := by
  induction term with
  | var impossible => nomatch impossible
  | sym symbol =>
    have he : state = machine.run (.sym symbol) := by simpa [trace, Automaton.run] using h
    subst state
    exact ⟨(machine.mem_reachable _).mpr ⟨.sym symbol, rfl⟩, .refl⟩
  | app left right hl hr =>
    rw [trace, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨(machine.mem_reachable _).mpr ⟨.app left right, rfl⟩, .refl⟩
    · by_cases hchild : height right ≤ height left
      · obtain ⟨productive, path⟩ := hl (by simpa [hchild] using h)
        exact ⟨productive, path.tail (left_parent machine left right)⟩
      · obtain ⟨productive, path⟩ := hr (by simpa [hchild] using h)
        exact ⟨productive, path.tail (right_parent machine left right)⟩

theorem trace_nodup (term : GTerm)
    (acyclic : ∀ state ∈ trace machine term, ¬TransGen (Parent machine) state state) :
    (trace machine term).Nodup := by
  induction term with
  | var impossible => nomatch impossible
  | sym symbol => simp [trace]
  | app left right hl hr =>
    by_cases hc : height right ≤ height left
    · rw [trace, ite_eq_left hc, List.nodup_cons]
      constructor
      · intro repeat_parent
        have hpath := (trace_member machine left repeat_parent).2
        exact acyclic _ (by simp [trace])
          (TransGen.tail' hpath (left_parent machine left right))
      · exact hl (fun state hs => acyclic state (by simp [trace, hc, hs]))
    · rw [trace, ite_eq_right hc, List.nodup_cons]
      constructor
      · intro repeat_parent
        have hpath := (trace_member machine right repeat_parent).2
        exact acyclic _ (by simp [trace])
          (TransGen.tail' hpath (right_parent machine left right))
      · exact hr (fun state hs => acyclic state (by simp [trace, hc, hs]))

private theorem accepted_has_bound (h : isInfinite machine = false) {term : GTerm}
    (accepted : term ∈ machine.language) : height term < machine.reachable.card := by
  have hcycles : ¬ ∃ state ∈ machine.reachable,
      cycles machine state = true ∧ upwardAccepts machine state = true := by
    exact of_decide_eq_false (Bool.or_eq_false_iff.mp h).2
  have acyclic : ∀ state ∈ trace machine term, ¬TransGen (Parent machine) state state := by
    intro state hs cycle
    obtain ⟨productive, path⟩ := trace_member machine term hs
    exact hcycles ⟨state, productive, (cycles_iff machine state).mpr cycle,
      (upwardAccepts_iff machine state).mpr ⟨machine.run term, accepted, path⟩⟩
  have hsubset : (trace machine term).toFinset ⊆ machine.reachable := by
    intro state hs
    exact (trace_member machine term (List.mem_toFinset.mp hs)).1
  have hcard := Finset.card_le_card hsubset
  rw [List.toFinset_card_of_nodup (trace_nodup machine term acyclic), trace_length] at hcard
  omega

def Tracked (names : Finset Sym) : GTerm → Prop
  | .var impossible => nomatch impossible
  | .sym symbol => symbol ∈ names
  | .app left right => Tracked names left ∧ Tracked names right

private theorem default_below (term : GTerm) (h : ¬Tracked machine.tracked term) :
    ReflTransGen (Parent machine) (machine.atom none) (machine.run term) := by
  classical
  induction term with
  | var impossible => nomatch impossible
  | sym symbol =>
    change symbol ∉ machine.tracked at h
    rw [Automaton.run, machine.symbol_untracked h]
  | app left right hl hr =>
    change ¬(Tracked machine.tracked left ∧ Tracked machine.tracked right) at h
    rcases not_and_or.mp h with h | h
    · exact (hl h).tail (left_parent machine left right)
    · exact (hr h).tail (right_parent machine left right)

theorem accepted_tracked (h : isInfinite machine = false) {term : GTerm}
    (accepted : term ∈ machine.language) : Tracked machine.tracked term := by
  by_contra hn
  have hfalse : upwardAccepts machine (machine.atom none) = false := (Bool.or_eq_false_iff.mp h).1
  have htrue := (upwardAccepts_iff machine _).mpr ⟨machine.run term, accepted, default_below machine term hn⟩
  simp [hfalse] at htrue

/-- A finite set witnessing the consequence of a negative infinity check.
The decision itself never constructs this set. -/
private def shallowTrees (names : Finset Sym) : Nat → Finset GTerm
  | 0 => names.image Term.sym
  | n + 1 => names.image Term.sym ∪ ((shallowTrees names n) ×ˢ (shallowTrees names n)).image
      (fun pair => .app pair.1 pair.2)

private theorem mem_shallowTrees {names : Finset Sym} (depth : Nat) {term : GTerm}
    (tracked : Tracked names term) (bound : height term ≤ depth) :
    term ∈ shallowTrees names depth := by
  induction depth generalizing term with
  | zero =>
    cases term with
    | var impossible => nomatch impossible
    | sym symbol => exact Finset.mem_image.mpr ⟨symbol, tracked, rfl⟩
    | app left right => simp [height] at bound
  | succ depth ih =>
    cases term with
    | var impossible => nomatch impossible
    | sym symbol =>
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨symbol, tracked, rfl⟩)
    | app left right =>
      have hmax : max (height left) (height right) ≤ depth := Nat.le_of_succ_le_succ bound
      have hl := ih tracked.1 ((le_max_left _ _).trans hmax)
      have hr := ih tracked.2 ((le_max_right _ _).trans hmax)
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(left, right), Finset.mem_product.mpr ⟨hl, hr⟩, rfl⟩)

theorem finite_of_check (h : isInfinite machine = false) : machine.language.Finite := by
  refine (shallowTrees machine.tracked machine.reachable.card).finite_toSet.subset ?_
  intro term accepted
  exact mem_shallowTrees _ (accepted_tracked machine h accepted)
    (Nat.le_of_lt (accepted_has_bound machine h accepted))

theorem isInfinite_iff : isInfinite machine = true ↔ machine.language.Infinite := by
  refine ⟨infinite_of_check machine, fun infinite => ?_⟩
  cases h : isInfinite machine with
  | false => exact (infinite (finite_of_check machine h)).elim
  | true => rfl


/-- A production records the immediate constructor and child states.
Different productions yield different trees. The default production
also has infinitely many distinct nullary witnesses. -/
inductive Production (State : Type) where
  | symbol (name : Option Sym)
  | application (left right : State)
  deriving DecidableEq

def symbolKey (name : Sym) : Option Sym :=
  if name ∈ machine.tracked then some name else none

def production : GTerm → Production State
  | .var impossible => nomatch impossible
  | .sym name => .symbol (symbolKey machine name)
  | .app left right => .application (machine.run left) (machine.run right)

def productionTarget : Production State → State
  | .symbol none => machine.atom none
  | .symbol (some name) => machine.symbol name
  | .application left right => machine.apply left right

def productionsFrom (productive : Finset State) : Finset (Production State) :=
  insert (.symbol none) (machine.tracked.image fun name => .symbol (some name)) ∪
    (productive ×ˢ productive).image fun pair => .application pair.1 pair.2

def productions : Finset (Production State) :=
  productionsFrom machine machine.reachable

omit [DecidableEq State] [Fintype State] in
theorem target_production (term : GTerm) :
    productionTarget machine (production machine term) = machine.run term := by
  cases term with
  | var impossible => nomatch impossible
  | app left right => rfl
  | sym name =>
    by_cases hx : name ∈ machine.tracked
    · simp [productionTarget, production, symbolKey, Automaton.run, hx]
    · rw [production, symbolKey, ite_eq_right hx, productionTarget, Automaton.run,
        machine.symbol_untracked hx]

theorem production_mem (term : GTerm) : production machine term ∈ productions machine := by
  cases term with
  | var impossible => nomatch impossible
  | sym name =>
    change Production.symbol (symbolKey machine name) ∈ productions machine
    by_cases hn : name ∈ machine.tracked
    · rw [symbolKey, ite_eq_left hn]
      exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨name, hn, rfl⟩))
    · rw [symbolKey, ite_eq_right hn]
      exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  | app left right =>
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(machine.run left, machine.run right),
      Finset.mem_product.mpr ⟨(machine.mem_reachable _).mpr ⟨left, rfl⟩,
        (machine.mem_reachable _).mpr ⟨right, rfl⟩⟩, rfl⟩)

theorem production_realized {choice : Production State} (h : choice ∈ productions machine) :
    ∃ term, production machine term = choice := by
  rcases Finset.mem_union.mp h with hs | ha
  · rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨.sym (freshSymbol machine.tracked), by simp [production, symbolKey]⟩
    · obtain ⟨name, hn, rfl⟩ := Finset.mem_image.mp hs
      exact ⟨.sym name, by simp [production, symbolKey, hn]⟩
  · obtain ⟨⟨left, right⟩, hp, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hl, hr⟩ := Finset.mem_product.mp hp
    obtain ⟨leftTree, hlo⟩ := (machine.mem_reachable _).mp hl
    obtain ⟨rightTree, hro⟩ := (machine.mem_reachable _).mp hr
    exact ⟨.app leftTree rightTree, by simp [production, hlo, hro]⟩

def predecessorsFrom (rows : Finset (Production State)) (state : State) : Finset (Production State) :=
  rows.filter (fun choice => productionTarget machine choice = state)

def predecessors (state : State) : Finset (Production State) :=
  predecessorsFrom machine (productions machine) state

theorem mem_predecessors (term : GTerm) :
    production machine term ∈ predecessors machine (machine.run term) :=
  Finset.mem_filter.mpr ⟨production_mem machine term, target_production machine term⟩

def ambiguitySeedsFrom (productive : Finset State) : Finset State :=
  let rows := productionsFrom machine productive
  insert (machine.atom none) (productive.filter fun state =>
    1 < (predecessorsFrom machine rows state).card)

def ambiguitySeeds : Finset State :=
  ambiguitySeedsFrom machine machine.reachable

def Ambiguous (state : State) : Prop :=
  ∃ left right, left ≠ right ∧ machine.run left = state ∧ machine.run right = state

theorem ambiguous_seed {state : State} (h : state ∈ ambiguitySeeds machine) :
    Ambiguous machine state := by
  rcases Finset.mem_insert.mp h with rfl | hs
  · have hash : (longSymbol machine.tracked 0).length ≠ (longSymbol machine.tracked 1).length := by
      simp only [longSymbol_length]
      omega
    exact ⟨.sym (longSymbol machine.tracked 0), .sym (longSymbol machine.tracked 1),
      fun he => hash (congrArg String.length (Term.sym.inj he)),
      machine.symbol_untracked (longSymbol_untracked _ _),
      machine.symbol_untracked (longSymbol_untracked _ _)⟩
  · have htwo := (Finset.mem_filter.mp hs).2
    obtain ⟨left, hl, right, hr, distinct⟩ := Finset.one_lt_card.mp htwo
    obtain ⟨leftTree, hlt⟩ := production_realized machine (Finset.mem_filter.mp hl).1
    obtain ⟨rightTree, hrt⟩ := production_realized machine (Finset.mem_filter.mp hr).1
    refine ⟨leftTree, rightTree, fun he => distinct (hlt.symm.trans (he ▸ hrt)), ?_, ?_⟩
    · rw [← target_production machine leftTree, hlt]
      exact (Finset.mem_filter.mp hl).2
    · rw [← target_production machine rightTree, hrt]
      exact (Finset.mem_filter.mp hr).2

def ambiguousStatesFrom (productive : Finset State) : Finset State :=
  (Table.saturate (SemiNaive.unary (parentsFrom machine productive))
    (ambiguitySeedsFrom machine productive) Finset.univ).known

def ambiguousStates : Finset State :=
  ambiguousStatesFrom machine machine.reachable

private theorem mem_ambiguousStates_reach (state : State) :
    state ∈ ambiguousStates machine ↔
      SemiNaive.Reach (parents machine) (ambiguitySeeds machine) state := by
  have closed : Table.Closed (SemiNaive.unary (parents machine)) (ambiguitySeeds machine) Finset.univ := by
    simp [Table.Closed]
  exact SemiNaive.unary_saturate_iff_reach closed state

theorem ambiguousStates_sound {state : State} (hm : state ∈ ambiguousStates machine) :
    Ambiguous machine state := by
  have h := (mem_ambiguousStates_reach machine state).mp hm
  clear hm
  induction h with
  | seed h => exact ambiguous_seed machine h
  | step _ edge ih =>
    obtain ⟨left, right, hne, hl, hr⟩ := ih
    obtain ⟨context, hrun, _⟩ := parent_context machine edge
    exact ⟨context.fill left, context.fill right,
      fun he => hne (context.fill_injective he),
      by rw [run_fill, hl, hrun], by rw [run_fill, hr, hrun]⟩

private theorem ambiguous_states_at_distinct_productions {left right : GTerm}
    (eq : machine.run left = machine.run right) (different : production machine left ≠ production machine right) :
    machine.run left ∈ ambiguousStates machine := by
  apply (mem_ambiguousStates_reach machine _).mpr
  apply SemiNaive.Reach.seed
  apply Finset.mem_insert_of_mem
  refine Finset.mem_filter.mpr ⟨(machine.mem_reachable _).mpr ⟨left, rfl⟩, ?_⟩
  exact Finset.one_lt_card.mpr ⟨_, mem_predecessors machine left,
    _, eq ▸ mem_predecessors machine right, different⟩

private theorem propagate_ambiguity {child parent : State}
    (known : child ∈ ambiguousStates machine) (edge : Parent machine child parent) :
    parent ∈ ambiguousStates machine :=
  (mem_ambiguousStates_reach machine parent).mpr
    (.step ((mem_ambiguousStates_reach machine child).mp known) edge)

private theorem two_trees_ambiguous {tree other : GTerm}
    (different : tree ≠ other) (eq : machine.run tree = machine.run other) :
    machine.run tree ∈ ambiguousStates machine := by
  induction tree generalizing other with
  | var impossible => nomatch impossible
  | sym name =>
    by_cases same : production machine (.sym name) = production machine other
    · cases other with
      | var impossible => nomatch impossible
      | app left right => cases same
      | sym otherName =>
        by_cases hn : name ∈ machine.tracked
        · have hkey : symbolKey machine name = symbolKey machine otherName := Production.symbol.inj same
          simp only [symbolKey, hn, ite_true] at hkey
          split at hkey
          · exact False.elim (different (congrArg Term.sym (Option.some.inj hkey)))
          · cases hkey
        · rw [Automaton.run, machine.symbol_untracked hn]
          exact (mem_ambiguousStates_reach machine _).mpr
            (.seed (Finset.mem_insert_self _ _))
    · exact ambiguous_states_at_distinct_productions machine eq same
  | app left right hl hr =>
    by_cases same : production machine (.app left right) = production machine other
    · cases other with
      | var impossible => nomatch impossible
      | sym name => cases same
      | app otherLeft otherRight =>
        have ⟨hle, hre⟩ := Production.application.inj same
        by_cases sameLeft : left = otherLeft
        · have differentRight : right ≠ otherRight :=
            fun he => different (congrArg₂ Term.app sameLeft he)
          exact propagate_ambiguity machine (hr differentRight hre) (right_parent machine left right)
        · exact propagate_ambiguity machine (hl sameLeft hle) (left_parent machine left right)
    · exact ambiguous_states_at_distinct_productions machine eq same

theorem mem_ambiguousStates (state : State) :
    state ∈ ambiguousStates machine ↔ Ambiguous machine state := by
  refine ⟨ambiguousStates_sound machine, ?_⟩
  rintro ⟨left, right, different, rfl, he⟩
  exact two_trees_ambiguous machine different he.symm

def acceptingStatesFrom (productive : Finset State) : Finset State :=
  productive.filter fun state => machine.accepting state = true

def acceptingStates : Finset State := acceptingStatesFrom machine machine.reachable

def hasTwoFrom (productive : Finset State) : Bool :=
  let accepting := acceptingStatesFrom machine productive
  decide (1 < accepting.card) ||
    (let ambiguous := ambiguousStatesFrom machine productive
     decide (∃ state ∈ accepting, state ∈ ambiguous))

def hasTwo : Bool := hasTwoFrom machine machine.reachable

private theorem hasTwo_true :
    hasTwo machine = true ↔ 1 < (acceptingStates machine).card ∨
      ∃ state ∈ acceptingStates machine, state ∈ ambiguousStates machine := by
  unfold hasTwo hasTwoFrom
  simp only [Bool.or_eq_true, decide_eq_true_eq, acceptingStates, ambiguousStates]

theorem hasTwo_iff :
    hasTwo machine = true ↔ ∃ left ∈ machine.language, ∃ right ∈ machine.language, left ≠ right := by
  rw [hasTwo_true]
  constructor
  · rintro (h | ⟨state, haccepted, hambiguous⟩)
    · obtain ⟨left, hl, right, hr, different⟩ := Finset.one_lt_card.mp h
      obtain ⟨lt, hlt⟩ := (machine.mem_reachable _).mp (Finset.mem_filter.mp hl).1
      obtain ⟨rt, hrt⟩ := (machine.mem_reachable _).mp (Finset.mem_filter.mp hr).1
      exact ⟨lt, by simpa [Automaton.language, Automaton.accepts, hlt] using (Finset.mem_filter.mp hl).2,
        rt, by simpa [Automaton.language, Automaton.accepts, hrt] using (Finset.mem_filter.mp hr).2,
        fun he => different (hlt.symm.trans (he ▸ hrt))⟩
    · obtain ⟨left, right, different, hl, hr⟩ := (mem_ambiguousStates machine _).mp hambiguous
      exact ⟨left, by simpa [Automaton.language, Automaton.accepts, hl] using (Finset.mem_filter.mp haccepted).2,
        right, by simpa [Automaton.language, Automaton.accepts, hr] using (Finset.mem_filter.mp haccepted).2,
        different⟩
  · rintro ⟨left, hl, right, hr, different⟩
    have ha : machine.run left ∈ acceptingStates machine :=
      Finset.mem_filter.mpr ⟨(machine.mem_reachable _).mpr ⟨left, rfl⟩, hl⟩
    have hb : machine.run right ∈ acceptingStates machine :=
      Finset.mem_filter.mpr ⟨(machine.mem_reachable _).mpr ⟨right, rfl⟩, hr⟩
    by_cases same : machine.run left = machine.run right
    · exact .inr ⟨machine.run left, ha, two_trees_ambiguous machine different same⟩
    · exact .inl (Finset.one_lt_card.mpr ⟨_, ha, _, hb, same⟩)


/-- The source sort condition admits empty and singleton languages and all
infinite languages. Only finite languages with two members fail. -/
def admissibleFrom (productive : Finset State) : Bool :=
  !hasTwoFrom machine productive || isInfiniteFrom machine productive

def admissible : Bool := admissibleFrom machine machine.reachable

private theorem admissible_eq : admissible machine = (!hasTwo machine || isInfinite machine) := rfl

theorem admissible_iff :
    admissible machine = true ↔ machine.language = ∅ ∨
      (∃ term, machine.language = {term}) ∨ machine.language.Infinite := by
  classical
  simp only [admissible_eq, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · rintro (h | h)
    · by_cases nonempty : machine.language.Nonempty
      · obtain ⟨term, member⟩ := nonempty
        refine .inr (.inl ⟨term, ?_⟩)
        ext other
        constructor
        · intro hm
          have he : other = term := by
            by_contra different
            have ht := (hasTwo_iff machine).mpr ⟨other, hm, term, member, different⟩
            simp [h] at ht
          exact Set.mem_singleton_iff.mpr he
        · rintro rfl
          exact member
      · exact .inl (Set.not_nonempty_iff_eq_empty.mp nonempty)
    · exact .inr (.inr ((isInfinite_iff machine).mp h))
  · rintro (hempty | ⟨term, hsingle⟩ | infinite)
    · refine .inl (Bool.eq_false_iff.mpr ?_)
      intro h
      obtain ⟨left, hl, _, _, _⟩ := (hasTwo_iff machine).mp h
      rw [hempty] at hl
      exact hl
    · refine .inl (Bool.eq_false_iff.mpr ?_)
      intro h
      obtain ⟨left, hl, right, hr, different⟩ := (hasTwo_iff machine).mp h
      rw [hsingle] at hl hr
      exact different ((Set.mem_singleton_iff.mp hl).trans (Set.mem_singleton_iff.mp hr).symm)
    · exact .inr ((isInfinite_iff machine).mpr infinite)

namespace Examples

private def symbolOnly (names : Finset Sym) (outside : Bool) : Automaton Bool where
  tracked := names
  atom name := name.isSome || outside
  apply _ _ := false
  accepting := id

private def sameLeafTree : Automaton Bool :=
  { symbolOnly {"z"} false with apply := Bool.and }

#guard admissible (symbolOnly ∅ false)
#guard admissible (symbolOnly {"z"} false)
#guard !(admissible (symbolOnly {"a", "b"} false))
#guard isInfinite (symbolOnly ∅ true)
#guard isInfinite sameLeafTree

end Examples


end RwLog.Optimized.TreeAutomata.Cardinality
