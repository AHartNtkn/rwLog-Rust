import RwLogVerified.FamilyKeys
import RwLogVerified.GroundAutomaton
import RwLogVerified.RecurrenceMembership
import RwLogVerified.SpanBindings
import RwLogVerified.SpanEndpoints

/-! Exact decisions for the extracted guarded-span membership traversal. -/
namespace RwLogVerified.SpanGuards

open Aeneas Aeneas.Std Result ControlFlow RwLog rwlog_certificate
open Runtime.Term (Node deref_list slice_get_list view_eq)
open SourceCertificate (RawTerm TermAt rawPattern returnedBind StackAt stack_pop_sound stack_push_sound)
open family_membership (Port)
open span_match (Binding StateTask GuardPort HiddenSorts PatternArena)
open SpanEndpoints (PatternAt PatternHeadAt)
open alloc.vec (Vec)

abbrev Realizes (scope : ground.Scope) (nodes : Slice Node) (spell : Nat → Sym)
    (key : Nat → GTerm) (env : Nat → Option Port) (σ : Nat → GTerm) : Prop :=
  ∀ slot port, env slot = some port → FamilyKeys.PortAt scope.input nodes spell key port (σ slot)

inductive ViewAt (pattern : PatternArena) (tape : source.SourceTape) (scope : ground.Scope)
    (nodes : Slice Node) (spell : Nat → Sym) (σ : Nat → GTerm) : GuardPort → GTerm → Prop where
  | pattern {id pat} (typed : PatternAt tape spell pattern id pat) :
      ViewAt pattern tape scope nodes spell σ (.Pattern id) (pat.bind σ)
  | key {id value} (atTerm : SourceIndex.GroundAt scope.input.terms.val spell id.val value) :
      ViewAt pattern tape scope nodes spell σ (.Bound (.Key id)) value
  | external {id value} (atTerm : FamilyKeys.GroundView nodes spell id value) :
      ViewAt pattern tape scope nodes spell σ (.Bound (.Term id)) value

private theorem realized_view {pattern tape scope nodes spell key S env σ slot port}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (realizes : Realizes scope nodes spell key env σ) (found : env slot = some port) :
    ViewAt pattern tape scope nodes spell σ (.Bound port) (σ slot) := by
  have typed := realizes slot port found
  cases port with
  | Term id => exact .external typed
  | Key id => exact .key (typed.2 ▸ (known.keys id.val).mp typed.1)

private theorem view_unique {pattern tape scope nodes spell σ port a b}
    (first : ViewAt pattern tape scope nodes spell σ port a)
    (second : ViewAt pattern tape scope nodes spell σ port b) : a = b := by
  cases first with
  | pattern lhs =>
    cases second with
    | pattern rhs => rw [lhs.functional rhs]
  | key lhs =>
    cases second with
    | key rhs => exact SourceIndex.GroundAt.functional lhs rhs
  | external lhs =>
    cases second with
    | external rhs =>
      exact SpanEndpoints.port_unique (input := scope.input) (key := fun _ => a) (port := .Term _) lhs rhs

private def child (port : GuardPort) (id : Usize) : GuardPort :=
  match port with
  | .Pattern _ => .Pattern id
  | .Bound (.Key _) => .Bound (.Key id)
  | .Bound (.Term _) => .Bound (.Term id)

private theorem child_eq (port : GuardPort) (id : Usize) :
    port.child id = .ok (child port id) := by
  cases port with
  | Pattern _ => rfl
  | Bound port => cases port <;> simp [span_match.GuardPort.child, span_match.child, child, bind_ok]

private def HeadAt (pattern : PatternArena) (tape : source.SourceTape) (scope : ground.Scope)
    (nodes : Slice Node) (spell : Nat → Sym) (σ : Nat → GTerm) (port : GuardPort) (value : GTerm) : Node → Prop
  | .Var slot => value = σ slot.val
  | .Sym code => value = .sym (spell code.val)
  | .App left right => ∃ a b, value = .app a b ∧
      ViewAt pattern tape scope nodes spell σ (child port left) a ∧
      ViewAt pattern tape scope nodes spell σ (child port right) b

private theorem head_at {pattern tape scope nodes spell key S σ port value}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (typed : ViewAt pattern tape scope nodes spell σ port value) :
    ∃ node, span_match.guard_node scope.input nodes pattern port = .ok (some node) ∧
      HeadAt pattern tape scope nodes spell σ port value node := by
  cases typed with
  | pattern typed =>
    obtain ⟨node, seen, shape⟩ := SpanEndpoints.pattern_head known typed
    refine ⟨node, seen, ?_⟩
    cases shape with
    | var _ | sym _ => rfl
    | app lhs rhs => exact ⟨_, _, rfl, .pattern lhs, .pattern rhs⟩
  | key atTerm =>
    cases atTerm with
    | @sym _ code read =>
      refine ⟨.Sym code, ?_, rfl⟩
      simp only [span_match.guard_node, span_match.port_node]
      exact RecurrenceMembership.source_node_sym (by simpa only [deref_list] using read)
    | @app _ left right a b read earlierL earlierR lhs rhs =>
      refine ⟨.App left right, ?_, a, b, rfl, .key lhs, .key rhs⟩
      simp only [span_match.guard_node, span_match.port_node]
      exact RecurrenceMembership.source_node_app (by simpa only [deref_list] using read) earlierL earlierR
  | @external id value typed =>
    cases value with
    | var impossible => cases impossible
    | sym sym =>
      cases typed with
      | @sym _ code stored =>
        change nodes.val[id.val]? = some (.Sym code) at stored
        exact ⟨.Sym code, by
          simp [span_match.guard_node, span_match.port_node, rwlog_term.view.read, slice_get_list, bind_ok, stored], rfl⟩
    | app a b =>
      cases typed with
      | @app _ lhs rhs _ _ top left right =>
        obtain ⟨stored, lhsOffset, rhsOffset, lhsBefore, rhsBefore⟩ := top
        have beforeL : lhs.term.val < id.val := lhsBefore
        have beforeR : rhs.term.val < id.val := rhsBefore
        refine ⟨.App lhs.term rhs.term, ?_, a, b, rfl, .external ?_, .external ?_⟩
        · simp [span_match.guard_node, span_match.port_node, rwlog_term.view.read, slice_get_list, bind_ok, stored,
            beforeL, beforeR]
        · exact (view_eq (left := lhs) (right := ⟨lhs.term, 0#usize⟩) rfl lhsOffset) ▸ left
        · exact (view_eq (left := rhs) (right := ⟨rhs.term, 0#usize⟩) rfl rhsOffset) ▸ right

theorem spend_exact {fuel remaining : Usize} {used : Bool}
    (ran : span_match.spend fuel = .ok (used, remaining)) :
    remaining.val ≤ fuel.val ∧ (used = true → remaining.val < fuel.val) := by
  have counted := SpanBindings.spend_exact ran
  cases used with
  | false => exact ⟨by simpa using counted.symm.le, by simp⟩
  | true => exact ⟨by simp at counted; omega, by simp at counted; omega⟩

private theorem bound_head_exact {pattern tape scope nodes spell key S σ env port value}
    {bindings after : Vec Binding} {fuel balance : Usize} {result : Option (GuardPort × Node)}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (realizes : Realizes scope nodes spell key env σ) (bound : SpanBindings.At bindings env)
    (typed : ViewAt pattern tape scope nodes spell σ port value)
    (ran : span_match.bound_head scope.input nodes pattern port bindings fuel = .ok (result, after, balance)) :
    balance.val ≤ fuel.val ∧ SpanBindings.At after env ∧
      ∀ p node, result = some (p, node) → HeadAt pattern tape scope nodes spell σ p value node := by
  obtain ⟨node, read, head⟩ := head_at known typed
  unfold span_match.bound_head at ran
  rw [read, bind_ok] at ran
  cases node with
  | Sym _ | App _ _ =>
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ran)
    exact ⟨Nat.le_refl _, bound, by rintro p node eq; cases Option.some.inj eq; exact head⟩
  | Var slot =>
    obtain ⟨⟨previous, next, remaining⟩, lookup, rest⟩ := returnedBind ran
    obtain ⟨used, atNext, exactSlot⟩ := SpanBindings.lookup_read bound lookup
    cases previous with
    | none =>
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective rest)
      exact ⟨used, atNext, by simp⟩
    | some found =>
      cases found with
      | none =>
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective rest)
        exact ⟨used, atNext, by rintro p node eq; cases Option.some.inj eq; exact head⟩
      | some selected =>
        change value = σ slot.val at head
        have observed := realized_view (pattern := pattern) known realizes (exactSlot _ rfl).symm
        obtain ⟨actual, readBound, headBound⟩ := head_at known (head ▸ observed)
        obtain ⟨seen, readSelected, rest⟩ := returnedBind rest
        obtain rfl := Result.ok_injective (readSelected.symm.trans readBound)
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective rest)
        exact ⟨used, atNext, by rintro p node eq; cases Option.some.inj eq; exact headBound⟩

private def PortPair := GuardPort × GuardPort

private def PairAt (pattern : PatternArena) (tape : source.SourceTape) (scope : ground.Scope) (nodes : Slice Node)
    (spell : Nat → Sym) (σ : Nat → GTerm) (ports : PortPair) (equal : Prop) : Prop :=
  ∃ a b, ViewAt pattern tape scope nodes spell σ ports.1 a ∧ ViewAt pattern tape scope nodes spell σ ports.2 b ∧
    (a = b ↔ equal)

private inductive PairsAt (pattern : PatternArena) (tape : source.SourceTape) (scope : ground.Scope) (nodes : Slice Node)
    (spell : Nat → Sym) (σ : Nat → GTerm) : List PortPair → Prop → Prop where
  | nil : PairsAt pattern tape scope nodes spell σ [] True
  | cons {ports equal rest holds} (pair : PairAt pattern tape scope nodes spell σ ports equal)
      (tail : PairsAt pattern tape scope nodes spell σ rest holds) :
      PairsAt pattern tape scope nodes spell σ (ports :: rest) (equal ∧ holds)

private def ComparisonAt (pattern : PatternArena) (tape : source.SourceTape) (scope : ground.Scope) (nodes : Slice Node)
    (spell : Nat → Sym) (σ : Nat → GTerm) (left right : GuardPort) (a b : GTerm) : Option span_match.Comparison → Prop
  | none => True
  | some .Equal => a = b
  | some .Different => a ≠ b
  | some (.Children functions arguments) => ∃ sameFunction sameArgument,
      PairAt pattern tape scope nodes spell σ (child left functions.1, child right functions.2) sameFunction ∧
      PairAt pattern tape scope nodes spell σ (child left arguments.1, child right arguments.2) sameArgument ∧
      (a = b ↔ sameFunction ∧ sameArgument)

private theorem comparison_exact {pattern tape scope nodes spell σ left right a b first second result}
    (distinct : Function.Injective spell)
    (lhs : HeadAt pattern tape scope nodes spell σ left a first)
    (rhs : HeadAt pattern tape scope nodes spell σ right b second)
    (ran : span_match.compare_heads first second = .ok result) :
    ComparisonAt pattern tape scope nodes spell σ left right a b result := by
  cases first <;> cases second <;> simp only [span_match.compare_heads] at ran
  all_goals try (obtain rfl := (Result.ok_injective ran).symm; trivial)
  · rename_i l r
    change a = σ l.val at lhs
    change b = σ r.val at rhs
    split at ran
    · rename_i same
      obtain rfl := (Result.ok_injective ran).symm
      exact lhs.trans (same ▸ rhs.symm)
    · obtain rfl := (Result.ok_injective ran).symm
      trivial
  · rename_i l r
    change a = .sym (spell l.val) at lhs
    change b = .sym (spell r.val) at rhs
    split at ran
    · rename_i same
      obtain rfl := (Result.ok_injective ran).symm
      exact lhs.trans (same ▸ rhs.symm)
    · rename_i other
      obtain rfl := (Result.ok_injective ran).symm
      intro eq
      exact other (UScalar.eq_of_val_eq (distinct (Term.sym.inj (lhs.symm.trans (eq.trans rhs)))))
  · obtain rfl := (Result.ok_injective ran).symm
    obtain ⟨b₁, b₂, rfl, _, _⟩ := rhs
    rw [lhs]
    intro impossible
    cases impossible
  · obtain rfl := (Result.ok_injective ran).symm
    obtain ⟨a₁, a₂, rfl, _, _⟩ := lhs
    rw [rhs]
    intro impossible
    cases impossible
  · obtain rfl := (Result.ok_injective ran).symm
    obtain ⟨a₁, a₂, rfl, lhs₁, lhs₂⟩ := lhs
    obtain ⟨b₁, b₂, rfl, rhs₁, rhs₂⟩ := rhs
    exact ⟨a₁ = b₁, a₂ = b₂, ⟨_, _, lhs₁, rhs₁, Iff.rfl⟩,
      ⟨_, _, lhs₂, rhs₂, Iff.rfl⟩, Iff.of_eq (Term.app.injEq ..)⟩

private abbrev EqualityCursor := rwlog_graph.lowering.Stack PortPair × Vec Binding × Usize

private abbrev EqualityOutput := Option Bool × Vec Binding × Usize

private def EqualityFinished (env : Nat → Option Port) (holds : Prop) (fuel : Usize)
    (out : EqualityOutput) : Prop :=
  out.2.2.val ≤ fuel.val ∧ SpanBindings.At out.2.1 env ∧
    ∀ answer, out.1 = some answer → (answer = true ↔ holds)

private def EqualityContinues (pattern : PatternArena) (tape : source.SourceTape) (scope : ground.Scope) (nodes : Slice Node)
    (spell : Nat → Sym) (σ : Nat → GTerm) (env : Nat → Option Port)
    (holds : Prop) (cursor : EqualityCursor) : Prop :=
  SpanBindings.At cursor.2.1 env ∧ ∃ pending required,
    StackAt cursor.1 pending ∧ PairsAt pattern tape scope nodes spell σ pending required ∧ (required ↔ holds)

private def EqualityProgress (pattern : PatternArena) (tape : source.SourceTape) (scope : ground.Scope) (nodes : Slice Node)
    (spell : Nat → Sym) (σ : Nat → GTerm) (env : Nat → Option Port) (holds : Prop) (fuel : Usize) :
    ControlFlow EqualityCursor EqualityOutput → Prop
  | .done out => EqualityFinished env holds fuel out
  | .cont more => more.2.2.val < fuel.val ∧ EqualityContinues pattern tape scope nodes spell σ env holds more

private theorem equality_step {pattern tape scope nodes spell key S σ env required}
    {stack : rwlog_graph.lowering.Stack PortPair} {bindings : Vec Binding} {fuel : Usize}
    {pending : List PortPair} {out : ControlFlow EqualityCursor EqualityOutput}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (realizes : Realizes scope nodes spell key env σ) (bound : SpanBindings.At bindings env)
    (atStack : StackAt stack pending) (atPairs : PairsAt pattern tape scope nodes spell σ pending required)
    (ran : span_match.bound_equal_loop.body scope.input nodes pattern stack bindings fuel = .ok out) :
    EqualityProgress pattern tape scope nodes spell σ env required fuel out := by
  unfold span_match.bound_equal_loop.body at ran
  obtain ⟨⟨item, dropped⟩, popped, rest⟩ := returnedBind ran
  obtain ⟨top, tail⟩ := stack_pop_sound atStack popped
  cases atPairs with
  | nil =>
    change item = none at top
    subst item
    obtain rfl := (Result.ok_injective rest).symm
    exact ⟨Nat.le_refl _, bound, by simp⟩
  | @cons ports equal pending holds pair atTail =>
    change item = some ports at top
    subst item
    obtain ⟨left, right⟩ := ports
    obtain ⟨a, b, lhs, rhs, meaning⟩ := pair
    obtain ⟨⟨used, remaining⟩, paid, branch⟩ := returnedBind rest
    obtain ⟨budget, decreases⟩ := spend_exact paid
    cases used with
    | false =>
      obtain rfl := (Result.ok_injective branch).symm
      exact ⟨budget, bound, by simp⟩
    | true =>
      have smaller := decreases rfl
      obtain ⟨same, compared, further⟩ := returnedBind branch
      cases same with
      | true =>
        have samePort : left = right := by
          cases left <;> cases right <;> simp only [span_match.GuardPort.same] at compared ⊢
          all_goals try simp_all
          next l r => cases l <;> cases r <;> simp_all [span_match.same_port]
        subst right
        have agrees := meaning.mp (view_unique lhs rhs)
        obtain rfl := (Result.ok_injective further).symm
        exact ⟨smaller, bound, _, holds, tail, atTail, by simp [agrees]⟩
      | false =>
        obtain ⟨⟨first, after, balance⟩, readLeft, next⟩ := returnedBind further
        obtain ⟨leftFuel, leftBound, leftHead⟩ := bound_head_exact known realizes bound lhs readLeft
        have leftSmaller := Nat.lt_of_le_of_lt leftFuel smaller
        cases first with
        | none =>
          obtain rfl := (Result.ok_injective next).symm
          exact ⟨leftSmaller.le, leftBound, by simp⟩
        | some actualLeft =>
          obtain ⟨leftPort, leftNode⟩ := actualLeft
          obtain ⟨⟨second, final, credit⟩, readRight, next⟩ := returnedBind next
          obtain ⟨rightFuel, finalBound, rightHead⟩ := bound_head_exact known realizes leftBound rhs readRight
          have rightSmaller := Nat.lt_of_le_of_lt rightFuel leftSmaller
          cases second with
          | none =>
            obtain rfl := (Result.ok_injective next).symm
            exact ⟨rightSmaller.le, finalBound, by simp⟩
          | some actualRight =>
            obtain ⟨rightPort, rightNode⟩ := actualRight
            obtain ⟨result, checked, next⟩ := returnedBind next
            have exactResult := comparison_exact known.distinct (leftHead _ _ rfl) (rightHead _ _ rfl) checked
            cases result with
            | none =>
              obtain rfl := (Result.ok_injective next).symm
              exact ⟨rightSmaller.le, finalBound, by simp⟩
            | some decision =>
              cases decision with
              | Equal =>
                obtain rfl := (Result.ok_injective next).symm
                exact ⟨rightSmaller, finalBound, _, holds, tail, atTail, by simp [meaning.mp exactResult]⟩
              | Different =>
                obtain rfl := (Result.ok_injective next).symm
                have unequal : ¬ equal := fun eq => exactResult (meaning.mpr eq)
                exact ⟨rightSmaller.le, finalBound, by simp [unequal]⟩
              | Children functions arguments =>
                obtain ⟨sameFunction, sameArgument, atFunction, atArgument, compound⟩ := exactResult
                simp only [child_eq, bind_ok] at next
                obtain ⟨withArg, pushedArg, next⟩ := returnedBind next
                obtain ⟨withBoth, pushedFn, done⟩ := returnedBind next
                obtain rfl := (Result.ok_injective done).symm
                refine ⟨rightSmaller, finalBound, _, _,
                  stack_push_sound (stack_push_sound tail pushedArg) pushedFn,
                  .cons atFunction (.cons atArgument atTail), ?_⟩
                rw [← and_assoc, ← compound, meaning]

private theorem equality_loop {pattern tape scope nodes spell key S σ env holds}
    {cursor : EqualityCursor} {out : EqualityOutput}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (realizes : Realizes scope nodes spell key env σ)
    (entered : EqualityContinues pattern tape scope nodes spell σ env holds cursor)
    (ran : span_match.bound_equal_loop cursor.1 scope.input nodes pattern cursor.2.1 cursor.2.2 = .ok out) :
    EqualityFinished env holds cursor.2.2 out := by
  generalize fuelEq : cursor.2.2.val = credits
  induction credits using Nat.strong_induction_on generalizing cursor holds with
  | h credits ih =>
    obtain ⟨stack, bindings, fuel⟩ := cursor
    obtain ⟨bound, pending, required, atStack, atPairs, exactRequired⟩ := entered
    unfold span_match.bound_equal_loop at ran
    rw [loop.eq_1] at ran
    obtain ⟨step, checked, rest⟩ := returnedBind ran
    have progress := equality_step known realizes bound atStack atPairs checked
    cases step with
    | done finished =>
      obtain rfl := (Result.ok_injective rest).symm
      obtain ⟨balance, atBindings, verdict⟩ := progress
      exact ⟨balance, atBindings, fun _ detected => (verdict _ detected).trans exactRequired⟩
    | cont next =>
      obtain ⟨used, continues⟩ := progress
      obtain ⟨balance, atBindings, verdict⟩ :=
        ih next.2.2.val (fuelEq ▸ used) continues rest rfl
      exact ⟨balance.trans used.le, atBindings, fun _ detected => (verdict _ detected).trans exactRequired⟩

private theorem equality_exact {pattern tape scope nodes spell key S σ env left right a b}
    {bindings : Vec Binding} {fuel : Usize} {out : EqualityOutput}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (realizes : Realizes scope nodes spell key env σ) (bound : SpanBindings.At bindings env)
    (lhs : ViewAt pattern tape scope nodes spell σ left a) (rhs : ViewAt pattern tape scope nodes spell σ right b)
    (ran : span_match.bound_equal scope.input nodes pattern left right bindings fuel = .ok out) :
    EqualityFinished env (a = b) fuel out := by
  unfold span_match.bound_equal at ran
  obtain ⟨stack, pushed, compared⟩ := returnedBind ran
  have empty : StackAt (⟨Vec.new (Option PortPair), 0#usize⟩ : rwlog_graph.lowering.Stack PortPair) [] :=
    ⟨rfl, [], rfl⟩
  exact equality_loop (cursor := (stack, bindings, fuel)) known realizes
    ⟨bound, _, _, stack_push_sound empty pushed, .cons ⟨a, b, lhs, rhs, Iff.rfl⟩ .nil,
      Iff.of_eq (and_true _)⟩ compared


private inductive FramesAt (pattern : PatternArena) (tape : source.SourceTape) (scope : ground.Scope) (nodes : Slice Node)
    (spell : Nat → Sym) (σ : Nat → GTerm) (stateAt : Usize → GTerm → Prop) :
    List StateTask → GTerm → GTerm → Prop where
  | nil (value) : FramesAt pattern tape scope nodes spell σ stateAt [] value value
  | argument {port arg value whole rest} (typed : ViewAt pattern tape scope nodes spell σ port arg)
      (continues : FramesAt pattern tape scope nodes spell σ stateAt rest (.app value arg) whole) :
      FramesAt pattern tape scope nodes spell σ stateAt (.Argument port :: rest) value whole
  | apply {left a value whole rest} (ready : stateAt left a)
      (continues : FramesAt pattern tape scope nodes spell σ stateAt rest (.app a value) whole) :
      FramesAt pattern tape scope nodes spell σ stateAt (.Apply left :: rest) value whole

private abbrev StateCursor :=
  Vec Binding × GuardPort × Usize × rwlog_graph.lowering.Stack StateTask × Option Usize

private abbrev StateOutput := Option Usize × Vec Binding × Usize

/-- A hidden state lookup keeps its budget and agrees with the valuation at an unbound slot. -/
def HiddenAt (automaton : ground.Automaton) (pattern : PatternArena) (hidden : Option HiddenSorts)
    (env : Nat → Option Port) (σ : Nat → GTerm) (stateAt : Usize → GTerm → Prop) : Prop :=
  match hidden with
  | none => True
  | some context => ∀ {slot fuel remaining : Usize} {result : Option Usize}, env slot.val = none →
      span_match.hidden_state automaton pattern context.guards context.window slot fuel = .ok (result, remaining) →
      remaining.val ≤ fuel.val ∧ (∀ state, result = some state → stateAt state (σ slot.val))

private def StateFinished (env : Nat → Option Port) (stateAt : Usize → GTerm → Prop)
    (whole : GTerm) (limit : Usize) (out : StateOutput) : Prop :=
  out.2.2.val ≤ limit.val ∧ SpanBindings.At out.2.1 env ∧
    ∀ state, out.1 = some state → stateAt state whole

private def StateContinues (pattern : PatternArena) (tape : source.SourceTape) (scope : ground.Scope) (nodes : Slice Node)
    (spell : Nat → Sym) (σ : Nat → GTerm) (env : Nat → Option Port)
    (stateAt : Usize → GTerm → Prop) (whole : GTerm) (cursor : StateCursor) : Prop :=
  SpanBindings.At cursor.1 env ∧
    ∃ pending value, StackAt cursor.2.2.2.1 pending ∧
      FramesAt pattern tape scope nodes spell σ stateAt pending value whole ∧
      match cursor.2.2.2.2 with
      | none => ViewAt pattern tape scope nodes spell σ cursor.2.1 value
      | some state => stateAt state value

private def StateProgress (pattern : PatternArena) (tape : source.SourceTape) (scope : ground.Scope) (nodes : Slice Node)
    (spell : Nat → Sym) (σ : Nat → GTerm) (env : Nat → Option Port)
    (stateAt : Usize → GTerm → Prop) (whole : GTerm) (fuel : Usize) :
    ControlFlow StateCursor StateOutput → Prop
  | .done out => StateFinished env stateAt whole fuel out
  | .cont next => next.2.2.1.val < fuel.val ∧
      StateContinues pattern tape scope nodes spell σ env stateAt whole next

private theorem cached_ready {pattern tape scope nodes spell key S σ port value state stateAt}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (model : GroundAutomaton.ModelAt tape scope.automaton spell S stateAt)
    (typed : ViewAt pattern tape scope nodes spell σ port value)
    (ran : span_match.cached_state scope.automaton pattern port = .ok (some state)) :
    stateAt state value := by
  cases typed with
  | pattern atTerm =>
    cases atTerm with
    | source _ termAt => exact model.source termAt ran σ
    | generated _ => simp [span_match.cached_state] at ran
  | key termAt =>
    exact model.source_ground (by simpa only [known.terms] using termAt) ran
  | external _ =>
    simp [span_match.cached_state] at ran

private theorem node_progress {pattern tape scope nodes spell key S σ env stateAt hidden}
    {bindings : Vec Binding} {term : GuardPort} {fuel remaining : Usize}
    {stack : rwlog_graph.lowering.Stack StateTask} {trail : List StateTask}
    {value whole : GTerm} {out : ControlFlow StateCursor StateOutput}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (model : GroundAutomaton.ModelAt tape scope.automaton spell S stateAt)
    (bound : SpanBindings.At bindings env) (realizes : Realizes scope nodes spell key env σ)
    (hiddenAt : HiddenAt scope.automaton pattern hidden env σ stateAt)
    (stackAt : StackAt stack trail) (frames : FramesAt pattern tape scope nodes spell σ stateAt trail value whole)
    (typed : ViewAt pattern tape scope nodes spell σ term value) (lessFuel : remaining.val < fuel.val)
    (ran : (do
      let result ← span_match.guard_node scope.input nodes pattern term
      match result with
      | none => ok (done (none, bindings, remaining))
      | some node =>
        match node with
        | .Var slot =>
          let (previous, after, balance) ← span_match.lookup_binding bindings slot none remaining
          match previous with
          | none => ok (done (none, after, balance))
          | some recorded =>
            match recorded with
            | none =>
              match hidden with
              | none => ok (done (none, after, balance))
              | some context =>
                let (tested, later) ←
                  span_match.hidden_state scope.automaton pattern context.guards context.window slot balance
                match tested with
                | none => ok (done (none, after, later))
                | some _ => ok (cont (after, term, later, stack, tested))
            | some port => ok (cont (after, GuardPort.Bound port, balance, stack, none))
        | .Sym code =>
          let result ← ground.atom_state scope.automaton code
          match result with
          | none => ok (done (none, bindings, remaining))
          | some _ => ok (cont (bindings, term, remaining, stack, result))
        | .App lhs rhs =>
          let arg ← term.child rhs
          let pushed ← rwlog_graph.lowering.stack_push stack (.Argument arg)
          let fn ← term.child lhs
          ok (cont (bindings, fn, remaining, pushed, none))) = .ok out) :
    StateProgress pattern tape scope nodes spell σ env stateAt whole fuel out := by
  obtain ⟨node, read, head⟩ := head_at known typed
  obtain ⟨observed, executed, ran⟩ := returnedBind ran
  obtain rfl := Result.ok_injective (executed.symm.trans read)
  cases node with
  | Var slot =>
    obtain ⟨⟨previous, after, balance⟩, lookup, rest⟩ := returnedBind ran
    obtain ⟨budget, same, readSlot⟩ := SpanBindings.lookup_read bound lookup
    have left := Nat.lt_of_le_of_lt budget lessFuel
    cases previous with
    | none =>
      obtain rfl := (Result.ok_injective rest).symm
      exact ⟨left.le, same, by simp⟩
    | some earlier =>
      have atSlot := readSlot earlier rfl
      cases earlier with
      | none =>
        cases hidden with
        | none =>
          obtain rfl := (Result.ok_injective rest).symm
          exact ⟨left.le, same, by simp⟩
        | some context =>
          obtain ⟨⟨tested, _⟩, checked, continued⟩ := returnedBind rest
          obtain ⟨spent, sound⟩ := hiddenAt atSlot.symm checked
          have strict := spent.trans_lt left
          cases tested with
          | none =>
            obtain rfl := (Result.ok_injective continued).symm
            exact ⟨strict.le, same, by simp⟩
          | some state =>
            obtain rfl := (Result.ok_injective continued).symm
            change value = σ slot.val at head
            exact ⟨strict, same, trail, value, stackAt, frames, head ▸ sound state rfl⟩
      | some port =>
        obtain rfl := (Result.ok_injective rest).symm
        have decoded := realized_view (pattern := pattern) known realizes atSlot.symm
        change value = σ slot.val at head
        exact ⟨left, same, trail, value, stackAt, frames, head ▸ decoded⟩
  | Sym code =>
    obtain ⟨readState, read, rest⟩ := returnedBind ran
    cases readState with
    | none =>
      obtain rfl := (Result.ok_injective rest).symm
      exact ⟨lessFuel.le, bound, by simp⟩
    | some state =>
      obtain rfl := (Result.ok_injective rest).symm
      change value = .sym (spell code.val) at head
      exact ⟨lessFuel, bound, trail, value, stackAt, frames, head ▸ model.atom read⟩
  | App lhs rhs =>
    obtain ⟨a, b, rfl, typedL, typedR⟩ := head
    obtain ⟨arg, argument, rest⟩ := returnedBind ran
    obtain rfl := Result.ok_injective (argument.symm.trans (child_eq term rhs))
    obtain ⟨newStack, pushed, rest⟩ := returnedBind rest
    obtain ⟨fn, function, rest⟩ := returnedBind rest
    obtain rfl := Result.ok_injective (function.symm.trans (child_eq term lhs))
    obtain rfl := (Result.ok_injective rest).symm
    exact ⟨lessFuel, bound, .Argument (child term rhs) :: trail, a,
      stack_push_sound stackAt pushed, .argument typedR frames, typedL⟩

private theorem state_progress {pattern tape scope nodes spell key S σ env stateAt hidden}
    {bindings : Vec Binding} {term : GuardPort} {fuel : Usize}
    {stack : rwlog_graph.lowering.Stack StateTask} {ready : Option Usize}
    {whole : GTerm} {out : ControlFlow StateCursor StateOutput}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (model : GroundAutomaton.ModelAt tape scope.automaton spell S stateAt)
    (realizes : Realizes scope nodes spell key env σ)
    (hiddenAt : HiddenAt scope.automaton pattern hidden env σ stateAt)
    (atCursor : StateContinues pattern tape scope nodes spell σ env stateAt whole
      (bindings, term, fuel, stack, ready))
    (ran : span_match.bound_state_loop.body scope.input scope.automaton nodes pattern hidden bindings term fuel stack ready =
      .ok out) :
    StateProgress pattern tape scope nodes spell σ env stateAt whole fuel out := by
  obtain ⟨bound, trail, value, stackAt, frames, current⟩ := atCursor
  unfold span_match.bound_state_loop.body at ran
  obtain ⟨⟨used, remaining⟩, spent, rest⟩ := returnedBind ran
  have budget := spend_exact spent
  cases used with
  | false =>
    obtain rfl := (Result.ok_injective rest).symm
    exact ⟨budget.1, bound, by simp⟩
  | true =>
    have paid := budget.2 rfl
    cases ready with
    | none =>
      obtain ⟨cached, cachedAt, resumed⟩ := returnedBind rest
      cases cached with
      | none =>
        exact node_progress known model bound realizes hiddenAt stackAt frames current paid resumed
      | some state =>
        obtain rfl := (Result.ok_injective resumed).symm
        exact ⟨paid, bound, trail, value, stackAt, frames, cached_ready known model current cachedAt⟩
    | some state =>
      obtain ⟨⟨task, popped⟩, pulled, next⟩ := returnedBind rest
      obtain ⟨rfl, tail⟩ := stack_pop_sound stackAt pulled
      cases frames with
      | nil =>
        obtain rfl := (Result.ok_injective next).symm
        exact ⟨paid.le, bound, by intro found h; cases Option.some.inj h; exact current⟩
      | argument typedR proper =>
        obtain ⟨pushed, opened, resumed⟩ := returnedBind next
        obtain rfl := (Result.ok_injective resumed).symm
        exact ⟨paid, bound, _, _, stack_push_sound tail opened, .apply current proper, typedR⟩
      | apply typedL proper =>
        obtain ⟨result, checked, resumed⟩ := returnedBind next
        cases result with
        | none =>
          obtain rfl := (Result.ok_injective resumed).symm
          exact ⟨paid.le, bound, by simp⟩
        | some found =>
          obtain rfl := (Result.ok_injective resumed).symm
          exact ⟨paid, bound, _, _, tail, proper, model.apply typedL current checked⟩

private theorem state_loop_exact {pattern tape scope nodes spell key S σ env stateAt hidden}
    {whole : GTerm} {cursor : StateCursor} {out : StateOutput}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (model : GroundAutomaton.ModelAt tape scope.automaton spell S stateAt)
    (realizes : Realizes scope nodes spell key env σ)
    (hiddenAt : HiddenAt scope.automaton pattern hidden env σ stateAt)
    (atCursor : StateContinues pattern tape scope nodes spell σ env stateAt whole cursor)
    (ran : span_match.bound_state_loop scope.input scope.automaton nodes pattern hidden cursor.1 cursor.2.1 cursor.2.2.1
      cursor.2.2.2.1 cursor.2.2.2.2 = .ok out) :
    StateFinished env stateAt whole cursor.2.2.1 out := by
  generalize creditsEq : cursor.2.2.1.val = credits
  induction credits using Nat.strong_induction_on generalizing cursor with
  | h credits ih =>
    obtain ⟨bindings, term, fuel, stack, ready⟩ := cursor
    unfold span_match.bound_state_loop at ran
    rw [loop.eq_1] at ran
    obtain ⟨tick, stepped, rest⟩ := returnedBind ran
    have progress := state_progress known model realizes hiddenAt atCursor stepped
    cases tick with
    | done done =>
      obtain rfl := (Result.ok_injective rest).symm
      exact progress
    | cont next =>
      obtain ⟨used, more⟩ := progress
      obtain ⟨remaining, bound, exactAt⟩ :=
        ih next.2.2.1.val (creditsEq ▸ used) more rest rfl
      exact ⟨remaining.trans used.le, bound, exactAt⟩

/-- A reported state belongs to the value under the current valuation. -/
theorem state_exact {pattern tape scope nodes spell key S σ env stateAt hidden}
    {bindings : Vec Binding} {value : GTerm} {port : GuardPort} {fuel : Usize}
    {out : Option Usize × Vec Binding × Usize}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (model : GroundAutomaton.ModelAt tape scope.automaton spell S stateAt)
    (realizes : Realizes scope nodes spell key env σ)
    (bound : SpanBindings.At bindings env) (hiddenAt : HiddenAt scope.automaton pattern hidden env σ stateAt)
    (typed : ViewAt pattern tape scope nodes spell σ port value)
    (ran : span_match.bound_state scope.input scope.automaton nodes pattern hidden bindings port fuel = .ok out) :
    out.2.2.val ≤ fuel.val ∧ SpanBindings.At out.2.1 env ∧
      ∀ state, out.1 = some state → stateAt state value := by
  exact state_loop_exact
    (cursor := (bindings, port, fuel, ⟨Vec.new (Option StateTask), 0#usize⟩, none))
    known model realizes hiddenAt ⟨bound, [], value, ⟨rfl, [], rfl⟩, .nil value, typed⟩ ran

private def UniformPrefix (bits : Vec Bool) (answer : Bool) (index : Usize) : Prop :=
  ∀ i < index.val, bits.val[i]? = some answer

private theorem uniform_scan {bits : Vec Bool} {answer uniform yes : Bool}
    {fuel index remaining last : Usize}
    (tested : uniform = true → UniformPrefix bits answer index)
    (ran : ground.uniform_member_loop fuel bits answer index uniform = .ok (remaining, last, yes)) :
    remaining.val ≤ fuel.val ∧ (yes = true → UniformPrefix bits answer last) := by
  generalize rank : fuel.val = credits
  induction credits using Nat.strong_induction_on generalizing fuel index uniform with
  | h credits ih =>
    rw [← rank]
    unfold ground.uniform_member_loop at ran
    rw [loop.eq_1] at ran
    obtain ⟨tick, executed, trailing⟩ := returnedBind ran
    change ground.uniform_member_loop.body bits answer fuel index uniform = .ok tick at executed
    unfold ground.uniform_member_loop.body at executed
    have stop (finished : (ok (done (fuel, index, uniform)) :
        Result (ControlFlow (Usize × Usize × Bool) (Usize × Usize × Bool))) = .ok tick) :
        remaining.val ≤ fuel.val ∧ (yes = true → UniformPrefix bits answer last) := by
      obtain rfl := (Result.ok_injective finished).symm
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective trailing)
      exact ⟨le_rfl, tested⟩
    dsimp only at executed
    split at executed
    · rename_i before
      split at executed
      · rename_i spare
        split at executed
        · rename_i agreed
          obtain ⟨smaller, spent, working⟩ := returnedBind executed
          obtain ⟨bit, read, checked⟩ := returnedBind working
          obtain ⟨next, advanced, finished⟩ := returnedBind checked
          obtain rfl := (Result.ok_injective finished).symm
          have available : index.val < bits.val.length := before
          have exposed := Vec.index_usize_spec bits index available
          rw [Vec.index_slice_index] at read
          rw [read, WP.spec_ok] at exposed
          have found : bits.val[index.val]? = some bit := by
            rw [List.getElem?_eq_getElem available, exposed]
          have reduced := UScalar.sub_equiv fuel 1#usize
          rw [spent, Result.match.ok] at reduced
          have decreases : smaller.val < fuel.val := by scalar_tac
          have increased := UScalar.add_equiv index 1#usize
          rw [advanced] at increased
          have nextAt : next.val = index.val + 1 := increased.2.1
          have prefixAt : decide (bit = answer) = true → UniformPrefix bits answer next := by
            intro agrees i within
            by_cases newest : i = index.val
            · subst i
              rw [found, of_decide_eq_true agrees]
            · exact tested agreed i (by omega)
          obtain ⟨left, all⟩ := ih smaller.val (rank ▸ decreases) prefixAt trailing rfl
          exact ⟨left.trans decreases.le, all⟩
        · exact stop executed
      · exact stop executed
    · exact stop executed

private theorem uniform_exact {automaton : ground.Automaton} {column fuel remaining : Usize}
    {result : Option Bool}
    (ran : ground.uniform_member automaton column fuel = .ok (result, remaining)) :
    remaining.val ≤ fuel.val ∧ ∀ answer, result = some answer → ∀ {state observed},
      ground.column_member automaton column state = .ok (some observed) → observed = answer := by
  simp only [ground.uniform_member, TableScan.read_vec, bind_ok] at ran
  cases stored : automaton.members.val[column.val]? with
  | none =>
    simp only [stored] at ran
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ran)
    simp
  | some bits =>
    simp only [stored] at ran
    by_cases empty : fuel = 0#usize
    · simp only [empty, ite_true] at ran
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ran)
      simp
    · simp only [empty, ite_false] at ran
      obtain ⟨smaller, spent, scan⟩ := returnedBind ran
      have reduced := UScalar.sub_equiv fuel 1#usize
      rw [spent, Result.match.ok] at reduced
      have less : smaller.val ≤ fuel.val := by scalar_tac
      cases first : bits.val[(0#usize : Usize).val]? with
      | none =>
        simp only [first] at scan
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective scan)
        exact ⟨less, by simp⟩
      | some answer =>
        simp only [first] at scan
        obtain ⟨⟨balance, last, uniform⟩, visited, finish⟩ := returnedBind scan
        have initial : true = true → UniformPrefix bits answer 1#usize := by
          intro _ i inside
          have zero : i = 0 := by scalar_tac
          exact zero.symm ▸ first
        obtain ⟨left, same⟩ := uniform_scan initial visited
        by_cases finished : last = bits.len
        · cases uniform with
          | false =>
            simp [finished] at finish
            obtain ⟨rfl, rfl⟩ := finish
            exact ⟨left.trans less, by simp⟩
          | true =>
            simp [finished] at finish
            obtain ⟨rfl, rfl⟩ := finish
            refine ⟨left.trans less, ?_⟩
            rintro result sameAnswer state observed read
            obtain rfl := Option.some.inj sameAnswer
            simp only [ground.column_member, TableScan.read_vec, bind_ok, stored] at read
            cases bitAt : bits.val[state.val]? with
            | none => simp [bitAt] at read
            | some bit =>
              have inside := (List.getElem?_eq_some_iff.mp bitAt).choose
              rw [finished] at same
              have canonical := same rfl state.val inside
              simp [canonical] at read
              exact read.symm
        · simp [finished] at finish
          obtain ⟨rfl, rfl⟩ := finish
          exact ⟨left.trans less, by simp⟩

theorem guard_exact {pattern tape scope nodes spell key S σ env}
    {stateAt : Usize → GTerm → Prop} {position : Usize} {pat : Pat}
    {bindings after : Vec Binding} {fuel remaining : Usize} {out : Option Bool}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (model : GroundAutomaton.ModelAt tape scope.automaton spell S stateAt)
    (realizes : Realizes scope nodes spell key env σ)
    (bound : SpanBindings.At bindings env) (typed : PatternAt tape spell pattern position pat)
    (ran : span_match.bound_guard scope.input scope.automaton nodes pattern position bindings fuel = .ok (out, after, remaining)) :
    remaining.val ≤ fuel.val ∧ SpanBindings.At after env ∧
      ∀ answer, out = some answer → (answer = true ↔ pat.bind σ ∈ S.interp) := by
  have unchanged (result : Option Bool)
      (finished : ok (result, bindings, fuel) = ok (out, after, remaining)) :
      result = out ∧ bindings = after ∧ fuel = remaining := by
    simpa only [Prod.mk.injEq] using Result.ok_injective finished
  have unknown (finished : ok (none, bindings, fuel) = ok (out, after, remaining)) :
      remaining.val ≤ fuel.val ∧ SpanBindings.At after env ∧
        ∀ answer, out = some answer → (answer = true ↔ pat.bind σ ∈ S.interp) := by
    obtain ⟨rfl, rfl, rfl⟩ := unchanged none finished
    exact ⟨Nat.le_refl _, bound, by simp⟩
  obtain ⟨node, observed, shape⟩ := SpanEndpoints.pattern_head known typed
  simp only [span_match.bound_guard, observed, bind_ok] at ran
  cases shape with
  | var _ | sym _ => exact unknown ran
  | app lhs rhs =>
    obtain ⟨head, atHead, headAt⟩ := SpanEndpoints.pattern_head known lhs
    simp only [atHead, bind_ok] at ran
    cases headAt with
    | var _ => exact unknown ran
    | sym nameCode =>
      obtain ⟨named, knownName, branch⟩ := returnedBind ran
      cases named with
      | false => exact unknown branch
      | true =>
        obtain ⟨label, spelling⟩ := model.known_symbol knownName
        have mapped := known.spells nameCode label spelling
        obtain ⟨selected, selectedAt, branch⟩ := returnedBind branch
        have membership := model.column spelling selectedAt
        cases selected with
        | none =>
          obtain ⟨rfl, rfl, rfl⟩ := unchanged (some false) branch
          refine ⟨Nat.le_refl _, bound, ?_⟩
          intro answer exactAnswer
          cases Option.some.inj exactAnswer
          simpa [mapped, Term.bind, Sorts.interp, Sorts.Holds] using membership (Term.bind σ _)
        | some column =>
          obtain ⟨⟨state, next, balance⟩, computed, final⟩ := returnedBind branch
          obtain ⟨used, atNext, exactState⟩ :=
            state_exact (hidden := none) known model realizes bound trivial (.pattern rhs) computed
          cases state with
          | none =>
            obtain ⟨⟨candidate, left⟩, tested, written⟩ := returnedBind final
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective written)
            obtain ⟨afterUniform, all⟩ := uniform_exact tested
            refine ⟨afterUniform.trans used, atNext, ?_⟩
            intro answer exactAnswer
            obtain ⟨state, member, exactState, bitAt⟩ := model.column_total spelling selectedAt (Term.bind σ _)
            have agrees := all answer exactAnswer bitAt
            simpa [mapped, Term.bind, Sorts.interp, Sorts.Holds, agrees] using membership exactState bitAt
          | some actual =>
            obtain ⟨answer, read, finished⟩ := returnedBind final
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finished)
            refine ⟨used, atNext, ?_⟩
            intro decided agreed
            rw [agreed] at read
            simpa [mapped, Term.bind, Sorts.interp, Sorts.Holds] using membership (exactState actual rfl) read
    | app operator left =>
      cases builtin : scope.input.disequality with
      | none => exact unknown (by simpa only [builtin] using ran)
      | some builtinCode =>
        simp only [builtin] at ran
        obtain ⟨operatorNode, operatorRead, operatorAt⟩ := SpanEndpoints.pattern_head known operator
        simp only [operatorRead, bind_ok] at ran
        cases operatorAt with
        | var _ | app _ _ => exact unknown ran
        | sym operatorCode =>
          by_cases same : operatorCode = builtinCode
          · subst operatorCode
            simp at ran
            obtain ⟨⟨result, next, balance⟩, compared, final⟩ := returnedBind ran
            obtain ⟨used, atNext, exactResult⟩ := equality_exact known realizes bound (.pattern left) (.pattern rhs) compared
            cases result with
            | none =>
              obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective final)
              exact ⟨used, atNext, by simp⟩
            | some same =>
              obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective final)
              refine ⟨used, atNext, ?_⟩
              rintro answer detected
              obtain rfl := (Option.some.inj detected).symm
              have mapped := known.spells builtinCode neSym (known.disequality_name _ builtin)
              simpa [mapped, Term.bind, Sorts.interp, Sorts.Holds] using not_congr (exactResult same rfl)
          · exact unknown (by simpa [same] using ran)

private def GuardAt (guards : List Pat) (first : Nat) (σ : Nat → GTerm)
    (S : Sorts) (index : Nat) : Prop :=
  ∀ pat, guards[index - first]? = some pat → pat.bind σ ∈ S.interp

structure WindowAt (pattern : PatternArena) (tape : source.SourceTape) (spell : Nat → Sym)
    (handles : Slice Usize) (window : source.Window) (guards : List Pat) : Prop where
  count : window.first.val + guards.length = window.end.val
  bound : window.end.val ≤ handles.val.length
  read : ∀ i pat, guards[i]? = some pat →
    ∃ handle, handles.val[window.first.val + i]? = some handle ∧ PatternAt tape spell pattern handle pat

private def GuardSuffix (holds : Nat → Prop) (index limit : Nat) (unresolved : Bool) : Option Bool → Prop
  | none => True
  | some answer =>
    (answer = true → unresolved = false ∧ ∀ j, index ≤ j → j < limit → holds j) ∧
    (answer = false → ∃ j, index ≤ j ∧ j < limit ∧ ¬ holds j)

private theorem guard_at_index {pattern tape scope nodes spell key S σ env stateAt handles}
    {bindings after : Vec Binding} {fuel remaining index id : Usize} {out : Option Bool}
    {guards : List Pat} {window : source.Window}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (model : GroundAutomaton.ModelAt tape scope.automaton spell S stateAt)
    (realizes : Realizes scope nodes spell key env σ)
    (bound : SpanBindings.At bindings env)
    (typed : WindowAt pattern tape spell handles window guards)
    (within : window.first.val ≤ index.val) (before : index.val < window.end.val)
    (stored : handles.val[index.val]? = some id)
    (ran : span_match.bound_guard scope.input scope.automaton nodes pattern id bindings fuel = .ok (out, after, remaining)) :
    remaining.val ≤ fuel.val ∧ SpanBindings.At after env ∧
      ∀ answer, out = some answer → (answer = true ↔ GuardAt guards window.first.val σ S index.val) := by
  let j := index.val - window.first.val
  have offset : window.first.val + j = index.val := by omega
  have width := typed.count
  have inside : j < guards.length := by omega
  have selected : guards[j]? = some guards[j] := List.getElem?_eq_getElem inside
  obtain ⟨handle, found, shape⟩ := typed.read j guards[j] selected
  rw [offset, stored] at found
  cases Option.some.inj found
  obtain ⟨used, same, decided⟩ := guard_exact known model realizes bound shape ran
  refine ⟨used, same, ?_⟩
  intro answer returned
  refine (decided answer returned).trans ⟨?_, fun all => all _ selected⟩
  intro accepted pat read
  cases Option.some.inj (selected.symm.trans read)
  exact accepted

private theorem guards_loop_exact {pattern tape scope nodes spell key S σ env stateAt handles}
    {bindings after : Vec Binding} {fuel remaining index : Usize} {out : Option Bool}
    {guards : List Pat} {window : source.Window}
    {unresolved : Bool}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (model : GroundAutomaton.ModelAt tape scope.automaton spell S stateAt)
    (realizes : Realizes scope nodes spell key env σ)
    (bound : SpanBindings.At bindings env)
    (typed : WindowAt pattern tape spell handles window guards)
    (within : window.first.val ≤ index.val)
    (ran : span_match.bound_guards_loop scope.input scope.automaton nodes pattern handles window.end bindings fuel index unresolved = .ok (out, after, remaining)) :
    remaining.val ≤ fuel.val ∧ SpanBindings.At after env ∧
      GuardSuffix (GuardAt guards window.first.val σ S) index.val window.end.val unresolved out := by
  generalize creditsEq : fuel.val = credits
  induction credits using Nat.strong_induction_on generalizing index bindings fuel unresolved with
  | h credits ih =>
    rw [← creditsEq]
    unfold span_match.bound_guards_loop at ran
    rw [loop.eq_1] at ran
    obtain ⟨tick, checked, rest⟩ := returnedBind ran
    change span_match.bound_guards_loop.body scope.input scope.automaton nodes pattern handles window.end bindings fuel index unresolved = .ok tick at checked
    unfold span_match.bound_guards_loop.body at checked
    split at checked
    · rename_i before
      have limit := typed.bound
      have before' : index.val < window.end.val := before
      have inside : index.val < handles.val.length := before'.trans_le limit
      obtain ⟨⟨paid, balance⟩, spent, pending⟩ := returnedBind checked
      have creditsLeft := spend_exact spent
      cases paid with
      | false =>
        obtain rfl := (Result.ok_injective pending).symm
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective rest).symm
        exact ⟨creditsLeft.1, bound, trivial⟩
      | true =>
        obtain ⟨id, selected, pending⟩ := returnedBind pending
        have checkedIndex := Slice.index_usize_spec handles index inside
        rw [selected, WP.spec_ok] at checkedIndex
        have stored : handles.val[index.val]? = some id := by
          rw [List.getElem?_eq_getElem inside, checkedIndex]
        obtain ⟨⟨verdict, nextBindings, nextFuel⟩, checked, pending⟩ := returnedBind pending
        change span_match.bound_guard scope.input scope.automaton nodes pattern id bindings balance =
          .ok (verdict, nextBindings, nextFuel) at checked
        obtain ⟨used, nextBound, decided⟩ :=
          guard_at_index known model realizes bound typed within before' stored checked
        have smaller := Nat.lt_of_le_of_lt used (creditsLeft.2 rfl)
        have successor (flag : Bool)
            (advanced : (do
              let nextIndex ← index + 1#usize
              ok (cont (nextBindings, nextFuel, nextIndex, flag))) = .ok tick) :
            remaining.val ≤ fuel.val ∧ SpanBindings.At after env ∧
              GuardSuffix (GuardAt guards window.first.val σ S) (index.val + 1) window.end.val flag out := by
          obtain ⟨nextIndex, increased, resumed⟩ := returnedBind advanced
          obtain rfl := (Result.ok_injective resumed).symm
          have exactIndex := UScalar.add_equiv index 1#usize
          rw [increased, Result.match.ok] at exactIndex
          have offset := exactIndex.2.1
          change nextIndex.val = index.val + 1 at offset
          obtain ⟨usedMore, kept, later⟩ :=
            ih nextFuel.val (creditsEq ▸ smaller) nextBound (by omega) rest rfl
          rw [offset] at later
          exact ⟨usedMore.trans smaller.le, kept, later⟩
        cases verdict with
        | none =>
          obtain ⟨budget, kept, later⟩ := successor true pending
          refine ⟨budget, kept, ?_⟩
          cases out with
          | none => trivial
          | some answer =>
            refine ⟨?_, ?_⟩
            · intro yes
              cases (later.1 yes).1
            · intro no
              obtain ⟨j, lo, hi, rejected⟩ := later.2 no
              exact ⟨j, by omega, hi, rejected⟩
        | some verdict =>
          cases verdict with
          | false =>
            obtain rfl := (Result.ok_injective pending).symm
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective rest).symm
            exact ⟨smaller.le, nextBound, by simp, fun _ => ⟨index.val, Nat.le_refl _, before',
              fun yes => Bool.false_ne_true ((decided false rfl).mpr yes)⟩⟩
          | true =>
            obtain ⟨budget, kept, later⟩ := successor unresolved pending
            refine ⟨budget, kept, ?_⟩
            cases out with
            | none => trivial
            | some answer =>
              refine ⟨?_, ?_⟩
              · intro yes
                obtain ⟨cleared, all⟩ := later.1 yes
                refine ⟨cleared, fun j lo hi => ?_⟩
                by_cases first : j = index.val
                · subst j
                  exact (decided true rfl).mp rfl
                · exact all j (by omega) hi
              · intro no
                obtain ⟨j, lo, hi, rejected⟩ := later.2 no
                exact ⟨j, by omega, hi, rejected⟩
    · rename_i exhausted
      have exhausted' : ¬ index.val < window.end.val := exhausted
      cases unresolved with
      | false =>
        obtain rfl := (Result.ok_injective checked).symm
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective rest).symm
        exact ⟨Nat.le_refl _, bound, fun _ => ⟨rfl, by intros; omega⟩, by simp⟩
      | true =>
        obtain rfl := (Result.ok_injective checked).symm
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective rest).symm
        exact ⟨Nat.le_refl _, bound, trivial⟩

/-- A guard window respects its budget even if it cannot reach a decision. -/
private theorem bound_window_observation {pattern tape scope nodes spell key S σ env handles}
    {bindings after : Vec Binding} {fuel remaining : Usize} {result : Option Bool}
    {guards : List Pat} {window : source.Window}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (automaton : GroundAutomaton.AutomatonAt tape scope.automaton spell S)
    (typed : WindowAt pattern tape spell handles window guards)
    (bound : SpanBindings.At bindings env)
    (realizes : Realizes scope nodes spell key env σ)
    (ran : span_match.bound_guards scope.input scope.automaton nodes pattern handles window bindings fuel =
      .ok (result, after, remaining)) :
    remaining.val ≤ fuel.val ∧ SpanBindings.At after env ∧
      ∀ out, result = some out → (out = true ↔ ∀ c ∈ guards, c.bind σ ∈ S.interp) := by
  obtain ⟨stateAt, model⟩ := automaton
  have width := typed.count
  have ordered : window.first.val ≤ window.end.val := by omega
  unfold span_match.bound_guards at ran
  rw [ite_eq_right (show ¬ window.end < window.first from by exact Nat.not_lt_of_ge ordered)] at ran
  rw [ite_eq_right (show ¬ handles.len < window.end from by exact Nat.not_lt_of_ge typed.bound)] at ran
  obtain ⟨used, kept, exactAt⟩ := guards_loop_exact known model realizes bound typed (Nat.le_refl _) ran
  refine ⟨used, kept, ?_⟩
  intro out decided
  subst result
  constructor
  · intro yes c member
    obtain ⟨j, stored⟩ := List.mem_iff_getElem?.mp member
    have inside := (List.getElem?_eq_some_iff.mp stored).choose
    obtain ⟨_, all⟩ := exactAt.1 yes
    have checked := all (window.first.val + j) (by omega) (by omega)
    exact checked c (by simpa only [Nat.add_sub_cancel_left] using stored)
  · intro permitted
    cases out with
    | true => rfl
    | false =>
      obtain ⟨j, lo, hi, fails⟩ := exactAt.2 rfl
      exfalso
      apply fails
      intro pat read
      exact permitted pat (List.mem_of_getElem? read)

abbrev ScanCursor := Usize × Usize

def ScanAt {α : Type} (meaning : Usize → Option α → Prop)
    (start : ScanCursor) (answer : Option α × Usize) : Prop :=
  answer.2.val ≤ start.1.val ∧ meaning start.2 answer.1

def ScanStep {α : Type} (valid : Usize → Prop) (meaning : Usize → Option α → Prop)
    (start : ScanCursor) : ControlFlow ScanCursor (Option α × Usize) → Prop
  | .done answer => ScanAt meaning start answer
  | .cont next =>
    next.1.val < start.1.val ∧ valid next.2 ∧ ∀ answer, ScanAt meaning next answer → ScanAt meaning start answer

/-- Induct on the remaining credits of an extracted loop with a checked continuation. -/
theorem metered_loop {cursor output : Type} {body : cursor → Result (ControlFlow cursor output)}
    {fuel : cursor → Nat} {valid : cursor → Prop} {meaning : cursor → output → Prop}
    (progress : ∀ current, valid current → ∀ event, body current = .ok event →
      match event with
      | .done answer => meaning current answer
      | .cont next => fuel next < fuel current ∧ valid next ∧
          ∀ answer, meaning next answer → meaning current answer)
    {start : cursor} {answer : output} (eligible : valid start)
    (ran : loop body start = .ok answer) : meaning start answer := by
  generalize rank : fuel start = credits
  induction credits using Nat.strong_induction_on generalizing start with
  | h credits ih =>
    rw [loop.eq_1] at ran
    obtain ⟨event, stepped, rest⟩ := returnedBind ran
    have checked := progress start eligible event stepped
    cases event with
    | done value =>
      obtain rfl := (Result.ok_injective rest).symm
      exact checked
    | cont next =>
      exact checked.2.2 answer (ih (fuel next) (rank ▸ checked.1) checked.2.1 rest rfl)

theorem metered_scan {α : Type} {body : ScanCursor → Result (ControlFlow ScanCursor (Option α × Usize))}
    {valid : Usize → Prop} {meaning : Usize → Option α → Prop}
    (progress : ∀ current, valid current.2 → ∀ event, body current = .ok event → ScanStep valid meaning current event)
    {start : ScanCursor} {answer : Option α × Usize} (eligible : valid start.2)
    (ran : loop body start = .ok answer) : ScanAt meaning start answer := by
  refine metered_loop (fuel := fun cursor => cursor.1.val) (valid := fun cursor => valid cursor.2)
    (meaning := ScanAt meaning) ?_ eligible ran
  intro current validAt event stepped
  cases event <;> exact progress current validAt _ stepped

theorem stop_scan {α : Type} {valid : Usize → Prop} {meaning : Usize → Option α → Prop}
    {start : ScanCursor} {event : ControlFlow ScanCursor (Option α × Usize)}
    {result : Option α} {left : Usize}
    (spent : left.val ≤ start.1.val) (proved : meaning start.2 result)
    (ran : ok (done (result, left)) = .ok event) :
    ScanStep valid meaning start event := by
  obtain rfl := (Result.ok_injective ran).symm
  exact ⟨spent, proved⟩

theorem next_scan {α : Type} {valid : Usize → Prop} {meaning : Usize → Option α → Prop}
    {start : ScanCursor} {event : ControlFlow ScanCursor (Option α × Usize)} {left : Usize}
    (spent : left.val < start.1.val)
    (validNext : ∀ i, i.val = start.2.val + 1 → valid i)
    (prior : ∀ i, i.val = start.2.val + 1 → ∀ answer, meaning i answer → meaning start.2 answer)
    (ran : (do let i ← start.2 + 1#usize; ok (cont (left, i))) = .ok event) :
    ScanStep valid meaning start event := by
  obtain ⟨i, added, done⟩ := returnedBind ran
  obtain rfl := (Result.ok_injective done).symm
  have advanced := UScalar.add_equiv start.2 1#usize
  rw [added] at advanced
  exact ⟨spent, validNext i advanced.2.1,
    fun answer checked => ⟨checked.1.trans spent.le, prior i advanced.2.1 answer.1 checked.2⟩⟩

theorem window_pattern_at {pattern tape spell handles window guards} {i id : Usize}
    (typed : WindowAt pattern tape spell handles window guards)
    (fromStart : window.first.val ≤ i.val) (within : i.val < window.end.val)
    (read : handles.val[i.val]? = some id) :
    ∃ pat ∈ guards, PatternAt tape spell pattern id pat := by
  let offset := i.val - window.first.val
  have sum : window.first.val + offset = i.val := by omega
  have count := typed.count
  have inside : offset < guards.length := by omega
  have stored : guards[offset]? = some guards[offset] := List.getElem?_eq_getElem inside
  obtain ⟨handle, found, shape⟩ := typed.read offset guards[offset] stored
  rw [sum, read] at found
  obtain rfl := (Option.some.inj found).symm
  exact ⟨_, List.mem_of_getElem? stored, shape⟩

private theorem window_pattern {pattern tape spell handles window guards} {i id : Usize}
    (typed : WindowAt pattern tape spell handles window guards)
    (fromStart : window.first.val ≤ i.val) (within : i.val < window.end.val)
    (read : Slice.index_usize handles i = .ok id) :
    ∃ pat ∈ guards, PatternAt tape spell pattern id pat :=
  window_pattern_at typed fromStart within (TableScan.row_read read)

theorem sort_requirement_at {pattern tape scope spell key S stateAt handle pat argument column}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (model : GroundAutomaton.ModelAt tape scope.automaton spell S stateAt)
    (typed : PatternAt tape spell pattern handle pat)
    (ran : span_match.sort_requirement scope.automaton pattern handle = .ok (some (argument, column))) :
    ∃ (code : Usize) (label : Sym) (arg : Pat), PatternAt tape spell pattern argument arg ∧
      tape.symbols.val[code.val]? = some label ∧
      ground.sort_column scope.automaton code = .ok (some column) ∧
      pat = (Term.sym label).app arg := by
  obtain ⟨_, root, shape⟩ := SpanEndpoints.pattern_head known typed
  simp only [span_match.sort_requirement, root, bind_ok] at ran
  cases shape with
  | var _ | sym _ => simp at ran
  | app lhs rhs =>
    obtain ⟨_, named, nameAt⟩ := SpanEndpoints.pattern_head known lhs
    simp only [named, bind_ok] at ran
    cases nameAt with
    | var _ | app _ _ => simp at ran
    | sym code =>
      obtain ⟨seen, knownName, read⟩ := returnedBind ran
      cases seen with
      | false => simp at read
      | true =>
        obtain ⟨selected, readColumn, done⟩ := returnedBind read
        cases selected with
        | none => simp at done
        | some selected =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective done))
          obtain ⟨label, spelling⟩ := model.known_symbol knownName
          exact ⟨code, label, _, rhs, spelling, readColumn, by rw [known.spells code label spelling]⟩

theorem column_limit {automaton : ground.Automaton} {column state limit : Usize} {answer : Bool}
    (sized : ground.column_size automaton column = .ok (some limit))
    (read : ground.column_member automaton column state = .ok (some answer)) :
    state.val < limit.val := by
  simp only [ground.column_size, ground.column_member, TableScan.read_vec, bind_ok] at sized read
  cases atColumn : automaton.members.val[column.val]? with
  | none => simp [atColumn] at sized
  | some bits =>
    simp only [atColumn] at sized
    obtain rfl := (Option.some.inj (Result.ok_injective sized)).symm
    simp only [atColumn] at read
    cases bitAt : bits.val[state.val]? with
    | none => simp [bitAt] at read
    | some bit => exact (List.getElem?_eq_some_iff.mp bitAt).choose

private theorem blocked_guard {pattern tape scope spell key S σ stateAt handles window guards}
    {argument state index handle column : Usize} {arg : Pat}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (model : GroundAutomaton.ModelAt tape scope.automaton spell S stateAt)
    (typed : WindowAt pattern tape spell handles window guards)
    (argAt : PatternAt tape spell pattern argument arg) (stateAtArg : stateAt state (arg.bind σ))
    (fromStart : window.first.val ≤ index.val) (within : index.val < window.end.val)
    (read : Slice.index_usize handles index = .ok handle)
    (recognized : span_match.sort_requirement scope.automaton pattern handle = .ok (some (argument, column)))
    (refuted : ground.column_member scope.automaton column state = .ok (some false)) :
    ¬ ∀ guard ∈ guards, guard.bind σ ∈ S.interp := by
  obtain ⟨pat, member, shape⟩ := window_pattern typed fromStart within read
  obtain ⟨code, label, other, typedArg, spelling, selected, rfl⟩ :=
    sort_requirement_at known model shape recognized
  have same := PatternAt.functional typedArg argAt
  subst other
  intro holds
  have accepted := holds _ member
  have listed : S.Mem label (arg.bind σ) := by
    simpa only [Term.bind, Sorts.sort_mem_interp] using accepted
  exact Bool.false_ne_true ((model.column spelling selected stateAtArg refuted).mpr listed)

private theorem rejected_state_exact {pattern tape scope spell key S σ stateAt handles window guards}
    {argument state fuel remaining : Usize} {arg : Pat} {out : Option Bool}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (model : GroundAutomaton.ModelAt tape scope.automaton spell S stateAt)
    (typed : WindowAt pattern tape spell handles window guards)
    (argAt : PatternAt tape spell pattern argument arg)
    (ran : span_match.rejected_state scope.automaton pattern handles window argument state fuel =
      .ok (out, remaining)) :
    remaining.val ≤ fuel.val ∧ (out = some true → stateAt state (arg.bind σ) →
      ¬ ∀ guard ∈ guards, guard.bind σ ∈ S.interp) := by
  let valid (i : Usize) := window.first.val ≤ i.val
  let meaning (_ : Usize) (verdict : Option Bool) :=
    verdict = some true → stateAt state (arg.bind σ) →
      ¬ ∀ guard ∈ guards, guard.bind σ ∈ S.interp
  unfold span_match.rejected_state span_match.rejected_state_loop at ran
  suffices checked : ScanAt meaning (fuel, window.first) (out, remaining) from checked
  refine metered_scan (valid := valid) ?_ le_rfl ran
  rintro ⟨start, i⟩ fromStart event executed
  change window.first.val ≤ i.val at fromStart
  simp only [span_match.rejected_state_loop.body] at executed
  split at executed
  · rename_i inWindow
    obtain ⟨⟨paid, balance⟩, spent, working⟩ := returnedBind executed
    have used := spend_exact spent
    cases paid with
    | false => exact stop_scan used.1 (by simp [meaning]) working
    | true =>
      obtain ⟨handle, read, working⟩ := returnedBind working
      obtain ⟨requirement, recognized, working⟩ := returnedBind working
      have advance (step : (do let j ← i + 1#usize; ok (cont (balance, j))) = .ok event) :
          ScanStep valid meaning (start, i) event := by
        refine next_scan (used.2 rfl) ?_ (fun _ _ _ later => later) step
        intro j added
        change j.val = i.val + 1 at added
        exact fromStart.trans (by omega)
      cases requirement with
      | none => exact advance working
      | some required =>
        obtain ⟨guarded, column⟩ := required
        by_cases same : guarded = argument
        · simp [same] at working
          subst guarded
          obtain ⟨bit, checked, working⟩ := returnedBind working
          cases bit with
          | none =>
            conv at working => lhs; simp [bind_ok]
            exact advance working
          | some bit =>
            cases bit with
            | true =>
              conv at working => lhs; simp [bind_ok]
              exact advance working
            | false =>
              conv at working => lhs; simp [bind_ok]
              refine stop_scan used.1 ?_ working
              intro _ stateAtArg
              exact blocked_guard known model typed argAt stateAtArg fromStart inWindow read recognized checked
        · simp [same] at working
          exact advance working
  · exact stop_scan le_rfl (by simp [meaning]) executed

private theorem rejected_argument_scan {pattern tape scope spell key S σ stateAt handles window guards}
    {argument actual limit fuel remaining : Usize} {arg : Pat} {out : Option Bool}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (model : GroundAutomaton.ModelAt tape scope.automaton spell S stateAt)
    (typed : WindowAt pattern tape spell handles window guards)
    (argAt : PatternAt tape spell pattern argument arg) (typedState : stateAt actual (arg.bind σ))
    (inside : actual.val < limit.val)
    (ran : span_match.rejected_argument_loop scope.automaton pattern handles window argument fuel limit 0#usize =
      .ok (out, remaining)) :
    remaining.val ≤ fuel.val ∧ (out = some true → ¬ ∀ guard ∈ guards, guard.bind σ ∈ S.interp) := by
  let meaning (state : Usize) (verdict : Option Bool) :=
    state.val ≤ actual.val → verdict = some true → ¬ ∀ guard ∈ guards, guard.bind σ ∈ S.interp
  unfold span_match.rejected_argument_loop at ran
  suffices checked : ScanAt meaning (fuel, 0#usize) (out, remaining) from
    ⟨checked.1, checked.2 (Nat.zero_le _)⟩
  refine metered_scan (valid := fun _ => True) ?_ trivial ran
  rintro ⟨start, state⟩ _ event executed
  simp only [span_match.rejected_argument_loop.body] at executed
  split at executed
  · obtain ⟨⟨paid, balance⟩, spent, working⟩ := returnedBind executed
    have used := spend_exact spent
    cases paid with
    | false => exact stop_scan used.1 (by simp [meaning]) working
    | true =>
      obtain ⟨⟨verdict, left⟩, tested, working⟩ := returnedBind working
      obtain ⟨spentHere, rulesOut⟩ := rejected_state_exact (σ := σ) known model typed argAt tested
      have budget := spentHere.trans_lt (used.2 rfl)
      cases verdict with
      | none => exact stop_scan budget.le (by simp [meaning]) working
      | some verdict =>
        cases verdict with
        | false => exact stop_scan budget.le (by simp [meaning]) working
        | true =>
          refine next_scan budget (by intros; trivial) ?_ working
          intro j added verdict later fromStart answer
          change j.val = state.val + 1 at added
          change state.val ≤ actual.val at fromStart
          by_cases comparable : state.val = actual.val
          · have same : state = actual := UScalar.eq_of_val_eq comparable
            exact rulesOut rfl (by rwa [same])
          · exact later (by omega) answer
  · rename_i exhausted
    have past : ¬ state.val < limit.val := exhausted
    refine stop_scan le_rfl ?_ executed
    intro before
    change state.val ≤ actual.val at before
    omega

private theorem rejected_argument_exact {pattern tape scope spell key S σ stateAt handles window guards}
    {argument column fuel remaining : Usize} {pat : Pat} {out : Option Bool}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (model : GroundAutomaton.ModelAt tape scope.automaton spell S stateAt)
    (typed : WindowAt pattern tape spell handles window guards)
    (recognized : ∃ (code : Usize) (label : Sym) (arg : Pat), PatternAt tape spell pattern argument arg ∧
      tape.symbols.val[code.val]? = some label ∧
      ground.sort_column scope.automaton code = .ok (some column) ∧
      pat = (Term.sym label).app arg)
    (ran : span_match.rejected_argument scope.automaton pattern handles window argument column fuel =
      .ok (out, remaining)) :
    remaining.val ≤ fuel.val ∧ (out = some true → ¬ ∀ guard ∈ guards, guard.bind σ ∈ S.interp) := by
  unfold span_match.rejected_argument at ran
  obtain ⟨sized, measured, working⟩ := returnedBind ran
  cases sized with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective working)
    simp
  | some limit =>
    obtain ⟨code, label, arg, argAt, named, columnAt, _⟩ := recognized
    obtain ⟨actual, _, typedState, read⟩ := model.column_total named columnAt (arg.bind σ)
    exact rejected_argument_scan known model typed argAt typedState (column_limit measured read) working

private theorem contradictory_sorts_exact {pattern tape scope spell key S σ stateAt handles window guards}
    {fuel remaining : Usize} {out : Option Unit}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (model : GroundAutomaton.ModelAt tape scope.automaton spell S stateAt)
    (typed : WindowAt pattern tape spell handles window guards)
    (ran : span_match.contradictory_sorts scope.automaton pattern handles window fuel = .ok (out, remaining)) :
    remaining.val ≤ fuel.val ∧ (out = some () → ¬ ∀ guard ∈ guards, guard.bind σ ∈ S.interp) := by
  let valid (i : Usize) := window.first.val ≤ i.val
  let meaning (_ : Usize) (verdict : Option Unit) :=
    verdict = some () → ¬ ∀ guard ∈ guards, guard.bind σ ∈ S.interp
  have count := typed.count
  have ordered : window.first.val ≤ window.end.val := by omega
  unfold span_match.contradictory_sorts at ran
  rw [ite_eq_right (show ¬ window.end < window.first from Nat.not_lt_of_ge ordered)] at ran
  rw [ite_eq_right (show ¬ handles.len < window.end from Nat.not_lt_of_ge typed.bound)] at ran
  unfold span_match.contradictory_sorts_loop at ran
  suffices checked : ScanAt meaning (fuel, window.first) (out, remaining) from checked
  refine metered_scan (valid := valid) ?_ le_rfl ran
  rintro ⟨start, i⟩ fromStart event executed
  change window.first.val ≤ i.val at fromStart
  simp only [span_match.contradictory_sorts_loop.body] at executed
  split at executed
  · rename_i inWindow
    obtain ⟨⟨paid, balance⟩, spent, working⟩ := returnedBind executed
    have used := spend_exact spent
    cases paid with
    | false => exact stop_scan used.1 (by simp [meaning]) working
    | true =>
      obtain ⟨handle, read, working⟩ := returnedBind working
      obtain ⟨requirement, recognized, working⟩ := returnedBind working
      have advance {left : Usize} (spent : left.val < start.val)
          (step : (do let j ← i + 1#usize; ok (cont (left, j))) = .ok event) :
          ScanStep valid meaning (start, i) event := by
        refine next_scan spent ?_ (fun _ _ _ later => later) step
        intro j added
        change j.val = i.val + 1 at added
        exact fromStart.trans (by omega)
      cases requirement with
      | none => exact advance (used.2 rfl) working
      | some requirement =>
        obtain ⟨argument, column⟩ := requirement
        obtain ⟨⟨verdict, left⟩, tested, working⟩ := returnedBind working
        obtain ⟨_, _, guardAt⟩ := window_pattern typed fromStart inWindow read
        obtain ⟨spentHere, refuted⟩ := rejected_argument_exact (σ := σ) known model typed
          (sort_requirement_at known model guardAt recognized) tested
        have strict := spentHere.trans_lt (used.2 rfl)
        cases verdict with
        | none => exact stop_scan strict.le (by simp [meaning]) working
        | some verdict =>
          cases verdict with
          | false => exact advance strict working
          | true =>
            refine stop_scan strict.le ?_ working
            intro _
            exact refuted rfl
  · exact stop_scan le_rfl (by simp [meaning]) executed

/-- The native observation preserves bindings and every returned verdict is exact. -/
theorem window_observation {pattern tape scope nodes spell key S σ env handles}
    {bindings after : Vec Binding} {fuel remaining : Usize} {result : Option Bool}
    {guards : List Pat} {window : source.Window}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (automaton : GroundAutomaton.AutomatonAt tape scope.automaton spell S)
    (typed : WindowAt pattern tape spell handles window guards)
    (bound : SpanBindings.At bindings env)
    (realizes : Realizes scope nodes spell key env σ)
    (ran : span_match.observe_guards scope nodes pattern handles window bindings fuel =
      .ok (result, after, remaining)) :
    remaining.val ≤ fuel.val ∧ SpanBindings.At after env ∧
      ∀ out, result = some out → (out = true ↔ ∀ c ∈ guards, c.bind σ ∈ S.interp) := by
  unfold span_match.observe_guards at ran
  obtain ⟨⟨verdict, next, balance⟩, tested, working⟩ := returnedBind ran
  obtain ⟨observed, kept, exactAt⟩ := bound_window_observation known automaton typed bound realizes tested
  cases verdict with
  | some answer =>
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective working)
    exact ⟨observed, kept, exactAt⟩
  | none =>
    obtain ⟨⟨contradiction, left⟩, refuted, finished⟩ := returnedBind working
    obtain ⟨stateAt, model⟩ := automaton
    have checked := contradictory_sorts_exact (σ := σ) known model typed refuted
    cases contradiction with
    | none =>
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finished)
      exact ⟨checked.1.trans observed, kept, by simp⟩
    | some witness =>
      cases witness
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finished)
      refine ⟨checked.1.trans observed, kept, ?_⟩
      intro answer returned
      obtain rfl := (Option.some.inj returned).symm
      simp [checked.2 rfl]

theorem source_window_at {tape scope spell key S}
    {span : SourceCertificate.RawSpan} {left right : Usize} {window : source.Window}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (typed : SourceCertificate.SpanAt tape span left right window) :
    WindowAt (.Source scope.input.terms.deref) tape spell scope.input.guards.deref
      window (SourceCertificate.sourceSpan span).c := by
  refine ⟨?_, by simpa only [deref_list, ← known.guards] using typed.window.2.1, ?_⟩
  · have ordered := typed.window.1
    have count := typed.window.2.2
    simp only [SourceCertificate.sourceSpan, List.length_map]
    omega
  intro i pat read
  have inside := (List.getElem?_eq_some_iff.mp read).choose
  have rawInside : i < span.c.val.length := by simpa [SourceCertificate.sourceSpan] using inside
  let raw := span.c.val[i]
  have selected : span.c.val[i]? = some raw := List.getElem?_eq_getElem rawInside
  have meaning : rawPattern raw = pat := by
    simpa [SourceCertificate.sourceSpan, List.getElem?_map, selected] using read
  subst pat
  obtain ⟨id, stored, shape⟩ := typed.terms i raw (Nat.zero_le _) selected
  exact ⟨id, by simpa only [deref_list, ← known.guards] using stored,
    .source (by simp only [deref_list, known.terms]) shape⟩

private theorem decoded_node {nodes : Slice Node} {spell : Nat → Sym} {width : Nat}
    {view : Runtime.Term.View} {pat : Pat} {node : Node}
    (typed : Runtime.Term.TermAt nodes spell width view pat)
    (read : nodes.val[view.term.val]? = some node) :
    match node with
    | .Var raw => pat = .var (view.offset.val + raw.val)
    | .Sym code => pat = .sym (spell code.val)
    | .App lhs rhs => ∃ a b,
        Runtime.Term.TermAt nodes spell width ⟨lhs, view.offset⟩ a ∧
        Runtime.Term.TermAt nodes spell width ⟨rhs, view.offset⟩ b ∧ pat = .app a b := by
  cases typed with
  | var root =>
    obtain ⟨_, loaded, slot, _⟩ := root
    obtain rfl := Option.some.inj (read.symm.trans loaded)
    exact congrArg Term.var slot
  | sym root =>
    obtain rfl := Option.some.inj (read.symm.trans root)
    rfl
  | @app _ lhs rhs _ _ root first second =>
    obtain ⟨loaded, leftOffset, rightOffset, _, _⟩ := root
    obtain rfl := Option.some.inj (read.symm.trans loaded)
    have leftView : lhs = ⟨lhs.term, view.offset⟩ := view_eq rfl leftOffset
    have rightView : rhs = ⟨rhs.term, view.offset⟩ := view_eq rfl rightOffset
    exact ⟨_, _, leftView ▸ first, rightView ▸ second, rfl⟩

private theorem same_normalized_term {nodes : Slice Node} {spell : Nat → Sym} {width : Nat}
    {left right : Usize} {a b : Pat} {node : Node}
    (first : Runtime.Term.TermAt nodes spell width ⟨left, 0#usize⟩ a)
    (second : Runtime.Term.TermAt nodes spell width ⟨right, 0#usize⟩ b)
    (leftAt : nodes.val[left.val]? = some node) (rightAt : nodes.val[right.val]? = some node) : a = b := by
  have firstShape := decoded_node first leftAt
  have secondShape := decoded_node second rightAt
  cases node with
  | Var _ | Sym _ => exact firstShape.trans secondShape.symm
  | App _ _ =>
    obtain ⟨_, _, lhs, rhs, rfl⟩ := firstShape
    obtain ⟨_, _, otherL, otherR, rfl⟩ := secondShape
    exact congrArg₂ Term.app (Runtime.Term.term_unique lhs otherL) (Runtime.Term.term_unique rhs otherR)

private theorem residual_disequality_reads {input : machine.Input} {nodes : Slice Node}
    {guard lhs rhs : Usize}
    (ran : family_spans.residual_disequality input nodes guard = .ok (some (lhs, rhs))) :
    ∃ (code head operator : Usize), input.disequality = some code ∧
      nodes.val[guard.val]? = some (.App head rhs) ∧ nodes.val[head.val]? = some (.App operator lhs) ∧
      nodes.val[operator.val]? = some (.Sym code) := by
  simp only [family_spans.residual_disequality, slice_get_list, bind_ok] at ran
  cases marked : input.disequality with
  | none => simp [marked] at ran
  | some builtin =>
    simp only [marked] at ran
    cases rootAt : nodes.val[guard.val]? with
    | none => simp [rootAt] at ran
    | some root =>
      simp only [rootAt] at ran
      cases root with
      | Var _ | Sym _ => simp at ran
      | App head right =>
        cases headAt : nodes.val[head.val]? with
        | none => simp [headAt] at ran
        | some headNode =>
          simp only [headAt] at ran
          cases headNode with
          | Var _ | Sym _ => simp at ran
          | App operator left =>
            cases operatorAt : nodes.val[operator.val]? with
            | none => simp [operatorAt] at ran
            | some operatorNode =>
              simp only [operatorAt] at ran
              cases operatorNode with
              | Var _ | App _ _ => simp at ran
              | Sym code =>
                by_cases same : code = builtin
                · subst code
                  have handles : left = lhs ∧ right = rhs := by simpa using ran
                  obtain ⟨rfl, rfl⟩ := handles
                  exact ⟨builtin, head, operator, rfl, rfl, headAt, operatorAt⟩
                · simp [same] at ran

private theorem residual_descriptor_reads {input : machine.Input} {nodes : Slice Node} {guard : Usize}
    (ran : family_spans.residual_refutes input nodes guard = .ok true) :
    ∃ (left right : Usize) (node : Node),
      family_spans.residual_disequality input nodes guard = .ok (some (left, right)) ∧
      nodes.val[left.val]? = some node ∧ nodes.val[right.val]? = some node := by
  simp only [family_spans.residual_refutes, slice_get_list, bind_ok] at ran
  obtain ⟨found, recognized, ran⟩ := returnedBind ran
  cases found with
  | none => simp at ran
  | some pair =>
    obtain ⟨left, right⟩ := pair
    cases leftAt : nodes.val[left.val]? with
    | none => simp [leftAt] at ran
    | some leftNode =>
      cases rightAt : nodes.val[right.val]? with
      | none => simp [leftAt, rightAt] at ran
      | some rightNode =>
        have equal : leftNode = rightNode := by
          cases leftNode <;> cases rightNode <;> simp_all
          split at ran <;> simp_all
        exact ⟨left, right, leftNode, recognized, leftAt, equal.symm ▸ rightAt⟩

private theorem residual_guard_at {input : machine.Input} {nodes : Slice Node} {guard lhs rhs : Usize}
    {spell : Nat → Sym} {width : Nat} {pat : Pat}
    (typed : Runtime.Term.TermAt nodes spell width ⟨guard, 0#usize⟩ pat)
    (ran : family_spans.residual_disequality input nodes guard = .ok (some (lhs, rhs))) :
    ∃ code left right, input.disequality = some code ∧
      Runtime.Term.TermAt nodes spell width ⟨lhs, 0#usize⟩ left ∧
      Runtime.Term.TermAt nodes spell width ⟨rhs, 0#usize⟩ right ∧
      pat = Term.app (Term.app (.sym (spell code.val)) left) right := by
  obtain ⟨code, _, _, builtin, root, head, operator⟩ := residual_disequality_reads ran
  obtain ⟨_, _, headAt, right, rfl⟩ := decoded_node typed root
  obtain ⟨_, _, named, left, rfl⟩ := decoded_node headAt head
  obtain rfl := decoded_node named operator
  exact ⟨code, _, _, builtin, left, right, rfl⟩

/-- Equal values under the same valuation refute a recognized disequality in the row. -/
theorem residual_rejects {scope : ground.Scope} {spell : Nat → Sym} {M : Interp}
    {nodes : ScopedSpans.Nodes} {guards : ScopedSpans.Guards} {row : machine.Row} {span : Span}
    {index handle lhs rhs : Usize} {σ : Nat → GTerm}
    (rowAt : DirectReference.RowSpanAt nodes.deref spell guards.val row span)
    (disequality : TableScan.DisequalityAt scope spell M)
    (first : row.first_guard.val ≤ index.val) (last : index.val < row.end_guard.val)
    (stored : guards.val[index.val]? = some handle)
    (recognized : family_spans.residual_disequality scope.input nodes.deref handle = .ok (some (lhs, rhs)))
    (holds : ∀ guard ∈ span.c, guard.bind σ ∈ M)
    (equal : ∀ {p q : Pat}, Runtime.Term.TermAt nodes.deref spell row.width.val ⟨lhs, 0#usize⟩ p →
      Runtime.Term.TermAt nodes.deref spell row.width.val ⟨rhs, 0#usize⟩ q → p.bind σ = q.bind σ) : False := by
  let offset := index.val - row.first_guard.val
  have address : row.first_guard.val + offset = index.val := by omega
  have count := rowAt.guardCount
  have inside : offset < span.c.length := by omega
  have selected : span.c[offset]? = some span.c[offset] := List.getElem?_eq_getElem inside
  obtain ⟨id, loaded, guardAt⟩ := rowAt.guardAt offset _ selected
  rw [address, stored] at loaded
  obtain rfl := (Option.some.inj loaded).symm
  obtain ⟨code, left, right, builtin, leftAt, rightAt, shape⟩ := residual_guard_at guardAt recognized
  have accepted := holds _ (List.mem_of_getElem? selected)
  rw [shape] at accepted
  simp only [Term.bind, ← equal leftAt rightAt] at accepted
  exact disequality code builtin (left.bind σ) accepted

theorem refuted_row_by_terms {scope : ground.Scope} {spell : Nat → Sym} {M : Interp}
    {nodes : ScopedSpans.Nodes} {guards : ScopedSpans.Guards} {row : machine.Row} {rel : PRel}
    {index handle lhs rhs : Usize}
    (typed : ScopedSpans.RowAt spell M nodes guards row rel)
    (disequality : TableScan.DisequalityAt scope spell M)
    (first : row.first_guard.val ≤ index.val) (last : index.val < row.end_guard.val)
    (stored : guards.val[index.val]? = some handle)
    (recognized : family_spans.residual_disequality scope.input nodes.deref handle = .ok (some (lhs, rhs)))
    (equal : ∀ {p q : Pat}, Runtime.Term.TermAt nodes.deref spell row.width.val ⟨lhs, 0#usize⟩ p →
       Runtime.Term.TermAt nodes.deref spell row.width.val ⟨rhs, 0#usize⟩ q → p = q) : rel = ∅ := by
  obtain ⟨span, rowAt, rfl⟩ := typed
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro point ⟨σ, _, _, holds⟩
  exact residual_rejects rowAt disequality first last stored recognized holds
    (fun leftAt rightAt => congrArg (fun pat => pat.bind σ) (equal leftAt rightAt))

theorem refuted_row {scope : ground.Scope} {spell : Nat → Sym} {M : Interp}
    {nodes : ScopedSpans.Nodes} {guards : ScopedSpans.Guards} {row : machine.Row} {rel : PRel}
    {index handle : Usize}
    (typed : ScopedSpans.RowAt spell M nodes guards row rel)
    (disequality : TableScan.DisequalityAt scope spell M)
    (first : row.first_guard.val ≤ index.val) (last : index.val < row.end_guard.val)
    (stored : guards.val[index.val]? = some handle)
    (ran : family_spans.residual_refutes scope.input nodes.deref handle = .ok true) : rel = ∅ := by
  obtain ⟨_, _, _, recognized, leftAt, rightAt⟩ := residual_descriptor_reads ran
  exact refuted_row_by_terms typed disequality first last stored recognized
    (fun left right => same_normalized_term left right leftAt rightAt)

end RwLogVerified.SpanGuards
