import RwLog.Optimized.EpochTrace
import RwLog.Optimized.Portfolio

/-!
# Reserved completion service for an immutable query

Policy zero advances the required runtime. The remaining dyadic slots
advance a planner with its own continuation. Each step is one transition
of the supplied runtime or planner. A transition's cost is supplied by its
implementation, so a whole reference round need not have unit cost.
-/

namespace RwLog.Optimized.RequiredSchedule

/-- A resumable speculative computation. It receives the original program
and query at each visit, and may use the selected lane to choose work. -/
structure Planner where
  State : Type
  start : Program → Rel → State
  advance : Nat → Program → Rel → State → State

/-- Both lanes retain independent state and share only the immutable query. -/
structure Cursor (required : Runtime) (planner : Planner) where
  program : Program
  query : Rel
  continuation : required.State
  speculative : planner.State
  slot : Nat

def Cursor.start (required : Runtime) (planner : Planner) (P : Program) (q : Rel) :
    Cursor required planner :=
  ⟨P, q, required.init P q, planner.start P q, 0⟩

private def owner (slot : Nat) : Nat := (Portfolio.select slot).1

/-- The only completion event is a final report from the required runtime. -/
def step {required : Runtime} {planner : Planner} (state : Cursor required planner) :
    StepOf required.Ans (Cursor required planner) :=
  let policy := owner state.slot
  if policy = 0 then
    match required.step state.continuation with
    | .emit answers next =>
      .emit answers { state with continuation := next, slot := state.slot + 1 }
    | .done report => .done report
  else
    .emit [] { state with
      speculative := planner.advance policy state.program state.query state.speculative
      slot := state.slot + 1 }

abbrev runtime (required : Runtime) (planner : Planner) : Runtime where
  Ans := required.Ans
  answer := required.answer
  State := Cursor required planner
  init := Cursor.start required planner
  step := step

theorem step_preserves_snapshot {required : Runtime} {planner : Planner}
    {state next : Cursor required planner} {answers : List required.Ans}
    (h : step state = .emit answers next) :
    next.program = state.program ∧ next.query = state.query ∧ next.slot = state.slot + 1 := by
  unfold step at h
  dsimp only at h
  split at h
  · cases hr : required.step state.continuation with
    | done result => rw [hr] at h; cases h
    | emit result nextRequired =>
      rw [hr] at h
      obtain ⟨_, rfl⟩ := StepOf.emit.inj h
      exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, rfl⟩ := StepOf.emit.inj h
    exact ⟨rfl, rfl, rfl⟩

/-- The number of required services in a consecutive interval of slots. -/
def requiredVisits (slot : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (if owner slot = 0 then 1 else 0) + requiredVisits (slot + 1) n

private theorem owner_zero_iff (slot : Nat) : owner slot = 0 ↔ slot % 2 = 0 := by
  change (Portfolio.select slot).1 = 0 ↔ _
  rw [Portfolio.select_owner_iff]
  constructor
  · rintro ⟨i, rfl⟩
    simp [Portfolio.reserved_zero]
  · intro h
    exact ⟨slot / 2, by rw [Portfolio.reserved_zero]; omega⟩

/-- Speculation leaves the private required continuation intact. -/
theorem spare_step {required : Runtime} {planner : Planner} (state : Cursor required planner)
    (h : state.slot % 2 ≠ 0) :
    ∃ next, step state = .emit [] next ∧ next.continuation = state.continuation ∧
      next.speculative = planner.advance (Portfolio.select state.slot).1
        state.program state.query state.speculative := by
  have ho : owner state.slot ≠ 0 := mt (owner_zero_iff _).mp h
  let next := { state with
    speculative := planner.advance (Portfolio.select state.slot).1 state.program state.query state.speculative
    slot := state.slot + 1 }
  refine ⟨next, ?_, rfl, rfl⟩
  simp [step, ho, next]
  rfl

/-- A reserved step preserves the speculative continuation and delivers the
required runtime's observation without altering its private transition. -/
theorem reserved_step {required : Runtime} {planner : Planner} (state : Cursor required planner)
    (h : state.slot % 2 = 0) :
    match required.step state.continuation with
    | .emit answers continuation =>
      ∃ next, step state = .emit answers next ∧ next.continuation = continuation ∧
        next.speculative = state.speculative
    | .done report => step state = .done report := by
  have ho : owner state.slot = 0 := (owner_zero_iff _).mpr h
  cases hr : required.step state.continuation with
  | emit answers continuation =>
    let next := { state with continuation, slot := state.slot + 1 }
    exact ⟨next, by simp [step, ho, hr, next], rfl, rfl⟩
  | done report => simp [step, ho, hr]

theorem requiredVisits_count (slot n : Nat) :
    requiredVisits slot n + (slot + 1) / 2 = (slot + n + 1) / 2 := by
  induction n generalizing slot with
  | zero => simp [requiredVisits]
  | succ n ih =>
    have hs := ih (slot + 1)
    by_cases he : slot % 2 = 0 <;> simp [requiredVisits, owner_zero_iff, he] <;> omega

theorem requiredVisits_even (n : Nat) : requiredVisits 0 (2 * n) = n := by
  have h := requiredVisits_count 0 (2 * n)
  omega

theorem requiredVisits_two (slot : Nat) : requiredVisits slot 2 = 1 := by
  have h := requiredVisits_count slot 2
  omega

theorem requiredVisits_le (slot n : Nat) : requiredVisits slot n ≤ n := by
  induction n generalizing slot with
  | zero => rfl
  | succ n ih =>
    rw [requiredVisits]
    have h := ih (slot + 1)
    split <;> omega

/-- The emitted answers and final report are unchanged by speculative visits.
This theorem applies to any continuation, not just the initial state. -/
theorem run_eq {required : Runtime} {planner : Planner}
    (state : Cursor required planner) (n : Nat) :
    (runtime required planner).run state n =
      required.run state.continuation (requiredVisits state.slot n) := by
  induction n generalizing state with
  | zero => rfl
  | succ n ih =>
    by_cases h : owner state.slot = 0
    · have hcount : requiredVisits state.slot (n + 1) =
          requiredVisits (state.slot + 1) n + 1 := by simp [requiredVisits, h, Nat.add_comm]
      rw [hcount]
      simp only [Runtime.run]
      cases hr : required.step state.continuation <;> simp [step, h, hr, ih]
    · have hcount : requiredVisits state.slot (n + 1) =
          requiredVisits (state.slot + 1) n := by simp [requiredVisits, h]
      rw [hcount]
      simp only [Runtime.run]
      simp [step, h, ih]

/-- A prefix of twice the required step count preserves the entire report. -/
theorem run_double (required : Runtime) (planner : Planner) (P : Program) (q : Rel) (n : Nat) :
    (runtime required planner).run ((runtime required planner).init P q) (2 * n) =
      required.run (required.init P q) n := by
  rw [run_eq]
  change required.run (required.init P q) (requiredVisits 0 (2 * n)) = _
  rw [requiredVisits_even]

theorem completed_prefix (required : Runtime) (planner : Planner) (P : Program) (q : Rel)
    {n : Nat} {report : List required.Ans} (h : required.final (required.init P q) n = some report) :
    (runtime required planner).final ((runtime required planner).init P q) (2 * n) = some report := by
  rw [Runtime.final, run_double]
  exact h

theorem preserves_completion (required : Runtime) (planner : Planner) {P : Program} {q : Rel}
    (h : required.Terminates P q) : (runtime required planner).Terminates P q := by
  obtain ⟨n, hn⟩ := h
  refine ⟨2 * n, ?_⟩
  change ((runtime required planner).run ((runtime required planner).init P q) (2 * n)).2.isSome = true
  rw [run_double required planner P q n]
  exact hn

/-- Waiting for the required runtime preserves exact completion of the
current naive reference, including the actual final report. -/
theorem reference_completion (planner : Planner) {P : Program} {q : Rel}
    {n : Nat} {report : List Span} (h : Naive.runtime.final (Naive.runtime.init P q) n = some report) :
    (runtime Naive.runtime planner).final ((runtime Naive.runtime planner).init P q) (2 * n) = some report ∧
      Answer.pairs P.sorts.interp report = P.pairs q :=
  ⟨completed_prefix Naive.runtime planner P q h, Naive.final_pairs_eq_pairs h⟩

/-- Policy zero can run the pinned epoch-1 queue without a translation of
states or observations at the scheduler boundary. -/
def pinnedRuntime (planner : Planner) : Runtime :=
  runtime EpochTrace.runtime planner

theorem pinned_completion (planner : Planner) {P : Program} {q : Rel}
    (h : EpochTrace.runtime.Terminates P q) : (pinnedRuntime planner).Terminates P q :=
  preserves_completion EpochTrace.runtime planner h

theorem pinned_final_report (planner : Planner) {P : Program} {q : Rel}
    (hw : P.WellFormed q) {n : Nat} {report : List Span}
    (h : EpochTrace.runtime.final (EpochTrace.runtime.init P q) n = some report) :
    (pinnedRuntime planner).final ((pinnedRuntime planner).init P q) (2 * n) = some report ∧
      Answer.pairs P.sorts.interp report = P.pairs q := by
  have hdone : EpochTrace.runtime.Halts (EpochTrace.runtime.init P q) n := by
    simp [Runtime.Halts, h]
  refine ⟨completed_prefix EpochTrace.runtime planner P q h, ?_⟩
  rw [EpochTrace.final_pairs_eq_emitted hw h]
  exact EpochTrace.runtime.emittedPairs_eq_of_halts EpochTrace.honestExhaustion hw hdone

/-- Charged work for the implementation of one step. The setup charge
includes both initializations. The dispatch charge includes state access,
slot arithmetic, and committing the selected continuation. -/
structure Charges (required : Runtime) (planner : Planner) where
  setup : Nat
  dispatch : Nat
  runRequired : required.State → Nat
  runSpeculative : Nat → planner.State → Nat

def charge {required : Runtime} {planner : Planner} (cost : Charges required planner)
    (state : Cursor required planner) : Nat :=
  (Portfolio.select state.slot).2 + cost.dispatch +
    if owner state.slot = 0 then cost.runRequired state.continuation
    else cost.runSpeculative (owner state.slot) state.speculative

/-- Count the charged steps actually taken, stopping on the required report. -/
def workFrom {required : Runtime} {planner : Planner} (cost : Charges required planner) :
    Cursor required planner → Nat → Nat
  | _, 0 => 0
  | state, n + 1 =>
    charge cost state +
      match step state with
      | .done _ => 0
      | .emit _ next => workFrom cost next n

private def allowance (dispatch requiredCap speculativeCap slot : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    (Portfolio.select slot).2 + dispatch + (if owner slot = 0 then requiredCap else speculativeCap) +
      allowance dispatch requiredCap speculativeCap (slot + 1) n

private theorem workFrom_le {required : Runtime} {planner : Planner} (cost : Charges required planner)
    (requiredCap speculativeCap : Nat)
    (hr : ∀ st, cost.runRequired st ≤ requiredCap)
    (hp : ∀ policy st, cost.runSpeculative policy st ≤ speculativeCap)
    (state : Cursor required planner) (n : Nat) :
    workFrom cost state n ≤ allowance cost.dispatch requiredCap speculativeCap state.slot n := by
  induction n generalizing state with
  | zero => rfl
  | succ n ih =>
    have hc : charge cost state ≤ (Portfolio.select state.slot).2 + cost.dispatch +
        (if owner state.slot = 0 then requiredCap else speculativeCap) := by
      unfold charge
      split
      · exact Nat.add_le_add_left (hr _) _
      · exact Nat.add_le_add_left (hp _ _) _
    rw [workFrom, allowance]
    cases hstep : step state with
    | done report => simp only [Nat.add_zero]; omega
    | emit answers next =>
      have hslot := (step_preserves_snapshot hstep).2.2
      have hn := ih next
      rw [hslot] at hn
      change charge cost state + workFrom cost next n ≤ _
      omega

private def selectorWorkFrom (slot : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (Portfolio.select slot).2 + selectorWorkFrom (slot + 1) n

private theorem selectorWorkFrom_eq (slot n : Nat) :
    selectorWorkFrom slot n + Portfolio.selectionWork slot = Portfolio.selectionWork (slot + n) := by
  induction n generalizing slot with
  | zero => simp [selectorWorkFrom]
  | succ n ih =>
    rw [selectorWorkFrom]
    have he := ih (slot + 1)
    rw [Portfolio.selectionWork] at he
    rw [show slot + 1 + n = slot + (n + 1) by omega] at he
    omega

private theorem allowance_eq (dispatch req spec slot n : Nat) :
    allowance dispatch req spec slot n = selectorWorkFrom slot n + dispatch * n +
      req * requiredVisits slot n + spec * (n - requiredVisits slot n) := by
  induction n generalizing slot with
  | zero => simp [allowance, requiredVisits, selectorWorkFrom]
  | succ n ih =>
    rw [allowance, selectorWorkFrom, requiredVisits, ih (slot + 1)]
    have hle := requiredVisits_le (slot + 1) n
    by_cases ho : owner slot = 0
    · simp only [ho, ite_true, Nat.mul_add, Nat.mul_one]
      rw [show n + 1 - (1 + requiredVisits (slot + 1) n) =
          n - requiredVisits (slot + 1) n by omega]
      omega
    · simp only [ho, ite_false, Nat.zero_add, Nat.mul_add, Nat.mul_one]
      rw [show n + 1 - requiredVisits (slot + 1) n =
          (n - requiredVisits (slot + 1) n) + 1 by omega, Nat.mul_add, Nat.mul_one]
      omega

/-- A reference prefix of n required steps is serviced in 2 * n slots.
Under the supplied step caps, count setup, dispatch, selector checks, and
both lanes' work, including unsuccessful speculation. -/
theorem work_bound {required : Runtime} {planner : Planner} (cost : Charges required planner)
    (requiredCap speculativeCap : Nat)
    (hr : ∀ st, cost.runRequired st ≤ requiredCap)
    (hp : ∀ policy st, cost.runSpeculative policy st ≤ speculativeCap)
    (P : Program) (q : Rel) (n : Nat) :
    cost.setup + workFrom cost (Cursor.start required planner P q) (2 * n) ≤
      cost.setup + 4 * n + cost.dispatch * (2 * n) + (requiredCap + speculativeCap) * n := by
  have hw := workFrom_le cost requiredCap speculativeCap hr hp (Cursor.start required planner P q) (2 * n)
  change _ ≤ allowance cost.dispatch requiredCap speculativeCap 0 (2 * n) at hw
  rw [allowance_eq, requiredVisits_even, show 2 * n - n = n by omega] at hw
  have hselect := selectorWorkFrom_eq 0 (2 * n)
  simp only [Portfolio.selectionWork, Nat.add_zero, Nat.zero_add] at hselect
  have hselection := Portfolio.selectionWork_le (2 * n)
  rw [← hselect] at hselection
  rw [Nat.add_mul]
  omega

namespace SyntaxScan

inductive Item where
  | relation (q : Rel)
  | definitions (pending : List (Name × Rel))

/-- A syntax inventory gives a planner the number of join sites. Definitions
and relation subtrees stay as immutable cursors until their slot arrives. -/
structure State where
  pending : List Item
  products : Nat

def tick (state : State) : State :=
  match state.pending with
  | [] => state
  | .definitions [] :: rest => { state with pending := rest }
  | .definitions ((_, body) :: pending) :: rest =>
    { state with pending := .relation body :: .definitions pending :: rest }
  | .relation rel :: rest =>
    match rel with
    | .zero | .span _ | .call _ => { state with pending := rest }
    | .conv child => { state with pending := .relation child :: rest }
    | .or a b => { state with pending := .relation a :: .relation b :: rest }
    | .seq a b | .and a b =>
      ⟨.relation a :: .relation b :: rest, state.products + 1⟩

def planner : Planner where
  State := State
  start P q := ⟨[.relation q, .definitions P.defs], 0⟩
  advance _ _ _ := tick

def productsWhenReady (state : State) : Option Nat :=
  if state.pending.isEmpty then some state.products else none

end SyntaxScan

private structure WaitingPlan where
  polls : Nat
  result : Option Nat

private def delayedPlanner : Planner where
  State := WaitingPlan
  start _ _ := ⟨0, none⟩
  advance _ _ _ state := ⟨state.polls + 1, none⟩

private def seed : Span := ⟨.sym "z", .sym "z", []⟩
private def nestedProgram : Program :=
  ⟨[("outer", .call "inner"), ("inner", .span seed)], []⟩
private def nestedQuery : Rel := .call "outer"

private def oneSpeculativeVisit : Bool :=
  let state := Cursor.start Naive.runtime delayedPlanner nestedProgram nestedQuery
  match step state with
  | .done _ => false
  | .emit _ next =>
    match step next with
    | .done _ => false
    | .emit _ after =>
      after.speculative.polls == 1 && after.speculative.result.isNone

#guard oneSpeculativeVisit

#guard ((runtime Naive.runtime delayedPlanner).final
  ((runtime Naive.runtime delayedPlanner).init nestedProgram nestedQuery) 6).isNone

#guard ((runtime Naive.runtime delayedPlanner).final
  ((runtime Naive.runtime delayedPlanner).init nestedProgram nestedQuery) 7).map List.length == some 1

#guard SyntaxScan.productsWhenReady (SyntaxScan.tick^[8]
  (SyntaxScan.planner.start ⟨[], []⟩ (.seq (.call "left") (.and .zero .zero)))) == some 2

end RwLog.Optimized.RequiredSchedule
