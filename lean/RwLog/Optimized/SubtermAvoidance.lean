import RwLog.Trusted.Semantics
import Mathlib.Data.Finset.Prod

/-!
# Finite forbidden-subterm constraints

A state remembers whether the current tree matches a relevant subtree and
whether a forbidden term has already occurred. An unlisted symbol uses
the overflow state, preserving the open source signature.
-/

namespace RwLog.Optimized.SubtermAvoidance

def subterms : GTerm → Finset GTerm
  | .var impossible => nomatch impossible
  | .sym name => {.sym name}
  | .app left right => insert (.app left right) (subterms left ∪ subterms right)

theorem self_mem_subterms (term : GTerm) : term ∈ subterms term := by
  cases term with
  | var impossible => nomatch impossible
  | sym name => simp [subterms]
  | app left right => simp [subterms]

theorem subterms_closed {term target : GTerm} (h : target ∈ subterms term) :
    subterms target ⊆ subterms term := by
  induction term with
  | var impossible => nomatch impossible
  | sym name =>
    simp only [subterms, Finset.mem_singleton] at h
    subst target
    exact Finset.Subset.rfl
  | app left right hl hr =>
    simp only [subterms, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.rfl
    · intro subtree hs
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hl h hs))
    · intro subtree hs
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (hr h hs))

/-- The catalogue is closed under taking children. -/
def catalogue (forbidden : Finset GTerm) : Finset GTerm :=
  forbidden.biUnion subterms

theorem forbidden_in_catalogue {forbidden : Finset GTerm} {term : GTerm}
    (h : term ∈ forbidden) : term ∈ catalogue forbidden :=
  Finset.mem_biUnion.mpr ⟨term, h, self_mem_subterms term⟩

theorem app_in_catalogue {forbidden : Finset GTerm} {left right : GTerm}
    (h : Term.app left right ∈ catalogue forbidden) :
    left ∈ catalogue forbidden ∧ right ∈ catalogue forbidden := by
  obtain ⟨root, hroot, hmem⟩ := Finset.mem_biUnion.mp h
  have hsub := subterms_closed hmem
  have hl : left ∈ subterms (Term.app left right) := by simp [subterms, self_mem_subterms]
  have hr : right ∈ subterms (Term.app left right) := by simp [subterms, self_mem_subterms]
  exact ⟨Finset.mem_biUnion.mpr ⟨root, hroot, hsub hl⟩, Finset.mem_biUnion.mpr ⟨root, hroot, hsub hr⟩⟩

abbrev State := Option GTerm × Bool

def remember (known : Finset GTerm) (term : GTerm) : Option GTerm :=
  if term ∈ known then some term else none

def isForbidden (forbidden : Finset GTerm) : Option GTerm → Bool
  | none => false
  | some term => decide (term ∈ forbidden)

structure Machine where
  forbidden : Finset GTerm
  known : Finset GTerm
  known_exact : known = catalogue forbidden

def compile (forbidden : Finset GTerm) : Machine :=
  ⟨forbidden, catalogue forbidden, rfl⟩

def Machine.atom (machine : Machine) (name : Sym) : State :=
  let key := remember machine.known (.sym name)
  (key, isForbidden machine.forbidden key)

def Machine.application (machine : Machine) (left right : State) : State :=
  let key := match left.1, right.1 with
    | some a, some b => remember machine.known (.app a b)
    | _, _ => none
  (key, left.2 || right.2 || isForbidden machine.forbidden key)

def Machine.evaluate (machine : Machine) : GTerm → State
  | .var impossible => nomatch impossible
  | .sym name => machine.atom name
  | .app a b => machine.application (machine.evaluate a) (machine.evaluate b)

def Machine.accepts (machine : Machine) (term : GTerm) : Bool :=
  !(machine.evaluate term).2

def Avoids (forbidden : Finset GTerm) (term : GTerm) : Prop :=
  ∀ subtree ∈ subterms term, subtree ∉ forbidden

private theorem isForbidden_remember (machine : Machine) (term : GTerm) :
    isForbidden machine.forbidden (remember machine.known term) = true ↔ term ∈ machine.forbidden := by
  have hin : term ∈ machine.forbidden → term ∈ machine.known := fun h =>
    machine.known_exact ▸ forbidden_in_catalogue h
  unfold remember
  split
  · simp [isForbidden]
  · have hnot : term ∉ machine.forbidden := fun h => ‹term ∉ machine.known› (hin h)
    simp [isForbidden, hnot]

private theorem application_remember (machine : Machine) (left right : GTerm) (a b : Bool) :
    (machine.application (remember machine.known left, a) (remember machine.known right, b)).1 =
      remember machine.known (.app left right) := by
  by_cases hp : Term.app left right ∈ machine.known
  · have hpair := app_in_catalogue (machine.known_exact ▸ hp)
    have hl : left ∈ machine.known := machine.known_exact ▸ hpair.1
    have hr : right ∈ machine.known := machine.known_exact ▸ hpair.2
    simp [Machine.application, remember, hl, hr]
  · by_cases hl : left ∈ machine.known <;> by_cases hr : right ∈ machine.known <;>
      simp [Machine.application, remember, hl, hr, hp]

theorem Machine.evaluate_key (machine : Machine) (term : GTerm) :
    (machine.evaluate term).1 = remember machine.known term := by
  induction term with
  | var impossible => nomatch impossible
  | sym _ => rfl
  | app left right hl hr =>
    change (machine.application (machine.evaluate left) (machine.evaluate right)).1 = _
    generalize machine.evaluate left = leftState at hl ⊢
    generalize machine.evaluate right = rightState at hr ⊢
    obtain ⟨leftKey, leftFlag⟩ := leftState
    obtain ⟨rightKey, rightFlag⟩ := rightState
    change leftKey = _ at hl
    change rightKey = _ at hr
    rw [hl, hr]
    exact application_remember machine left right leftFlag rightFlag

theorem Machine.evaluate_forbidden (machine : Machine) (term : GTerm) :
    (machine.evaluate term).2 = true ↔ ∃ subtree ∈ subterms term, subtree ∈ machine.forbidden := by
  induction term with
  | var impossible => nomatch impossible
  | sym name => simpa [Machine.evaluate, Machine.atom, subterms] using
      isForbidden_remember machine (.sym name)
  | app left right hl hr =>
    have key : (machine.application (machine.evaluate left) (machine.evaluate right)).1 =
        remember machine.known (.app left right) := machine.evaluate_key (.app left right)
    change ((machine.evaluate left).2 || (machine.evaluate right).2 ||
      isForbidden machine.forbidden
        (machine.application (machine.evaluate left) (machine.evaluate right)).1) = true ↔ _
    rw [key]
    simp only [Bool.or_eq_true, hl, hr, isForbidden_remember, subterms, Finset.mem_insert, Finset.mem_union]
    aesop

theorem Machine.accepts_exact (machine : Machine) (term : GTerm) :
    machine.accepts term = true ↔ Avoids machine.forbidden term := by
  have he := machine.evaluate_forbidden term
  cases h : (machine.evaluate term).2 <;> simp_all [Machine.accepts, Avoids]

/-- A pattern folds through the same transitions. Assignments supply the
states of the actual ground values at variable occurrences. -/
def Machine.evaluatePattern (machine : Machine) (assignment : Nat → State) : Pat → State
  | .var index => assignment index
  | .sym name => machine.atom name
  | .app left right => machine.application
    (machine.evaluatePattern assignment left) (machine.evaluatePattern assignment right)

theorem Machine.evaluatePattern_bind (machine : Machine) (pattern : Pat) (assignment : Nat → GTerm) :
    machine.evaluatePattern (fun i => machine.evaluate (assignment i)) pattern =
      machine.evaluate (pattern.bind assignment) := by
  induction pattern with
  | var _ | sym _ => rfl
  | app left right hl hr => simp [Machine.evaluatePattern, Machine.evaluate, Term.bind_app, hl, hr]

theorem Machine.pattern_exact (machine : Machine) (pattern : Pat) (assignment : Nat → GTerm) :
    !(machine.evaluatePattern (fun i => machine.evaluate (assignment i)) pattern).2 = true ↔
      Avoids machine.forbidden (pattern.bind assignment) := by
  rw [machine.evaluatePattern_bind]
  exact machine.accepts_exact _

def patternSlots : Pat → Finset Nat
  | .var index => {index}
  | .sym _ => ∅
  | .app left right => patternSlots left ∪ patternSlots right

theorem Machine.evaluatePattern_congr (machine : Machine) (pattern : Pat) {a b : Nat → State}
    (same : ∀ index ∈ patternSlots pattern, a index = b index) :
    machine.evaluatePattern a pattern = machine.evaluatePattern b pattern := by
  induction pattern with
  | var index => exact same index (by simp [patternSlots])
  | sym _ => rfl
  | app left right hl hr =>
    change machine.application (machine.evaluatePattern a left) (machine.evaluatePattern a right) = _
    rw [hl (fun i hi => same i (Finset.mem_union_left _ hi)),
      hr (fun i hi => same i (Finset.mem_union_right _ hi))]
    rfl

/-- Reevaluate a pattern only when it mentions the variable being bound. -/
def Machine.wake (machine : Machine) (pattern : Pat) (prior : State)
    (assignment : Nat → State) (index : Nat) (value : State) : State :=
  if index ∈ patternSlots pattern
  then machine.evaluatePattern (Function.update assignment index value) pattern
  else prior

theorem Machine.wake_exact (machine : Machine) (pattern : Pat) (assignment : Nat → State)
    (index : Nat) (value : State) :
    machine.wake pattern (machine.evaluatePattern assignment pattern) assignment index value =
      machine.evaluatePattern (Function.update assignment index value) pattern := by
  unfold Machine.wake
  split
  · rfl
  · apply machine.evaluatePattern_congr
    intro i hi
    have hne : i ≠ index := fun he => ‹index ∉ patternSlots pattern› (he ▸ hi)
    exact (Function.update_of_ne hne value assignment).symm

def Machine.states (machine : Machine) : Finset State :=
  (insert none (machine.known.image some)) ×ˢ ({false, true} : Finset Bool)

theorem Machine.evaluate_mem_states (machine : Machine) (term : GTerm) :
    machine.evaluate term ∈ machine.states := by
  rw [Machine.states, Finset.mem_product, machine.evaluate_key]
  constructor
  · by_cases h : term ∈ machine.known <;> simp [remember, h]
  · generalize (machine.evaluate term).2 = bit
    cases bit <;> simp

theorem Machine.states_card (machine : Machine) :
    machine.states.card = 2 * (machine.known.card + 1) := by
  have himage : (machine.known.image some).card = machine.known.card :=
    Finset.card_image_of_injective _ (Option.some_injective _)
  have hnone : none ∉ machine.known.image some := by simp
  simp [Machine.states, Finset.card_insert_of_notMem hnone, himage, Nat.mul_comm]

private def fixture : Machine := compile {.app (.sym "blocked") (.sym "leaf")}

#guard !(fixture.accepts (.app (.sym "blocked") (.sym "leaf")))
#guard !(fixture.accepts (.app (.sym "fresh") (.app (.sym "blocked") (.sym "leaf"))))
#guard fixture.accepts (.app (.sym "fresh") (.sym "blocked"))
#guard fixture.states.card == 8
#guard (fixture.wake (.var 0) (fixture.evaluate (.sym "fresh"))
  (fun _ => fixture.evaluate (.sym "fresh")) 0
  (fixture.evaluate (.app (.sym "blocked") (.sym "leaf")))).2

end RwLog.Optimized.SubtermAvoidance
