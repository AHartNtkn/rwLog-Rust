import RwLogVerified.FamilyKeys
import RwLogVerified.GroundAutomaton
import RwLogVerified.RecurrenceMembership
import RwLogVerified.SpanBindings

/-! Exact decisions for the extracted guarded-span membership traversal. -/
namespace RwLogVerified.SpanGuards

open Aeneas Aeneas.Std Result ControlFlow RwLog rwlog_certificate
open Runtime.Term (Node deref_list slice_get_list view_eq)
open SourceCertificate (RawTerm TermAt rawPattern returnedBind StackAt stack_pop_sound stack_push_sound)
open family_membership (Port)
open span_match (Binding StateTask)
open alloc.vec (Vec)

abbrev Realizes (scope : ground.Scope) (nodes : Slice Node) (spell : Nat → Sym)
    (key : Nat → GTerm) (env : Nat → Option Port) (σ : Nat → GTerm) : Prop :=
  ∀ slot port, env slot = some port → FamilyKeys.PortAt scope.input nodes spell key port (σ slot)

private inductive ViewAt (tape : source.SourceTape) (scope : ground.Scope) (nodes : Slice Node)
    (spell : Nat → Sym) (σ : Nat → GTerm) : Port → GTerm → Prop where
  | raw {id term} (atTerm : TermAt tape.symbols tape.terms id term) :
      ViewAt tape scope nodes spell σ (.Key id) ((rawPattern term).bind σ)
  | key {id value} (atTerm : SourceIndex.GroundAt scope.input.terms.val spell id.val value) :
      ViewAt tape scope nodes spell σ (.Key id) value
  | external {id value} (atTerm : FamilyKeys.GroundView nodes spell id value) :
      ViewAt tape scope nodes spell σ (.Term id) value

private theorem realized_view {tape scope nodes spell key S env σ slot port}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (realizes : Realizes scope nodes spell key env σ) (found : env slot = some port) :
    ViewAt tape scope nodes spell σ port (σ slot) := by
  have typed := realizes slot port found
  cases port with
  | Term id => exact .external typed
  | Key id => exact .key (typed.2 ▸ (known.keys id.val).mp typed.1)

private def child (port : Port) (id : Usize) : Port :=
  match port with
  | .Key _ => .Key id
  | .Term _ => .Term id

private theorem child_eq (port : Port) (id : Usize) :
    span_match.child port id = .ok (child port id) := by
  cases port <;> rfl

private def HeadAt (tape : source.SourceTape) (scope : ground.Scope) (nodes : Slice Node)
    (spell : Nat → Sym) (σ : Nat → GTerm) (port : Port) (value : GTerm) : Node → Prop
  | .Var slot => value = σ slot.val
  | .Sym code => value = .sym (spell code.val)
  | .App left right => ∃ a b, value = .app a b ∧
      ViewAt tape scope nodes spell σ (child port left) a ∧
      ViewAt tape scope nodes spell σ (child port right) b

private theorem source_var {records : Slice SourceCertificate.TermRecord} {id slot : Usize}
    (read : records.val[id.val]? = some (0#u8, slot, 0#usize)) :
    source_index.node_at records id = .ok (some (.Var slot)) := by
  unfold source_index.node_at
  rw [slice_get_list, bind_ok, read]
  rfl

private theorem head_at {tape scope nodes spell key S σ port value}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (typed : ViewAt tape scope nodes spell σ port value) :
    ∃ node, span_match.port_node scope.input nodes port = .ok (some node) ∧
      HeadAt tape scope nodes spell σ port value node := by
  cases typed with
  | raw atTerm =>
    cases atTerm with
    | var read =>
      exact ⟨_, source_var (by simpa only [deref_list, ← known.terms] using read), rfl⟩
    | sym read named =>
      exact ⟨_, RecurrenceMembership.source_node_sym
        (by simpa only [deref_list, ← known.terms] using read), by
          simp [HeadAt, rawPattern, known.spells _ _ named]⟩
    | app read earlierL earlierR lhs rhs =>
      exact ⟨_, RecurrenceMembership.source_node_app
        (by simpa only [deref_list, ← known.terms] using read) earlierL earlierR,
        _, _, rfl, .raw lhs, .raw rhs⟩
  | key atTerm =>
    cases atTerm with
    | sym read =>
      exact ⟨_, RecurrenceMembership.source_node_sym (by simpa only [deref_list] using read), rfl⟩
    | app read earlierL earlierR lhs rhs =>
      exact ⟨_, RecurrenceMembership.source_node_app (by simpa only [deref_list] using read)
        earlierL earlierR, _, _, rfl, .key lhs, .key rhs⟩
  | @external id value typed =>
    cases value with
    | var impossible => cases impossible
    | sym sym =>
      cases typed with
      | @sym _ code stored =>
        change nodes.val[id.val]? = some (.Sym code) at stored
        exact ⟨.Sym code, by
          simp [span_match.port_node, rwlog_term.view.read, slice_get_list, bind_ok, stored], rfl⟩
    | app a b =>
      cases typed with
      | @app _ lhs rhs _ _ top left right =>
        obtain ⟨stored, lhsOffset, rhsOffset, lhsBefore, rhsBefore⟩ := top
        have beforeL : lhs.term.val < id.val := lhsBefore
        have beforeR : rhs.term.val < id.val := rhsBefore
        refine ⟨.App lhs.term rhs.term, ?_, a, b, rfl, .external ?_, .external ?_⟩
        · simp [span_match.port_node, rwlog_term.view.read, slice_get_list, bind_ok, stored,
            beforeL, beforeR]
        · exact (view_eq (left := lhs) (right := ⟨lhs.term, 0#usize⟩) rfl lhsOffset) ▸ left
        · exact (view_eq (left := rhs) (right := ⟨rhs.term, 0#usize⟩) rfl rhsOffset) ▸ right

private theorem spend_exact {fuel remaining : Usize} {used : Bool}
    (ran : span_match.spend fuel = .ok (used, remaining)) :
    remaining.val ≤ fuel.val ∧ (used = true → remaining.val < fuel.val) := by
  have counted := SpanBindings.spend_exact ran
  cases used with
  | false => exact ⟨by simpa using counted.symm.le, by simp⟩
  | true => exact ⟨by simp at counted; omega, by simp at counted; omega⟩


private inductive FramesAt (tape : source.SourceTape) (scope : ground.Scope) (nodes : Slice Node)
    (spell : Nat → Sym) (σ : Nat → GTerm) (stateAt : Usize → GTerm → Prop) :
    List StateTask → GTerm → GTerm → Prop where
  | nil (value) : FramesAt tape scope nodes spell σ stateAt [] value value
  | argument {port arg value whole rest} (typed : ViewAt tape scope nodes spell σ port arg)
      (continues : FramesAt tape scope nodes spell σ stateAt rest (.app value arg) whole) :
      FramesAt tape scope nodes spell σ stateAt (.Argument port :: rest) value whole
  | apply {left a value whole rest} (ready : stateAt left a)
      (continues : FramesAt tape scope nodes spell σ stateAt rest (.app a value) whole) :
      FramesAt tape scope nodes spell σ stateAt (.Apply left :: rest) value whole

private abbrev StateCursor :=
  Vec Binding × Port × Usize × rwlog_graph.lowering.Stack StateTask × Option Usize

private abbrev StateOutput := Option Usize × Vec Binding × Usize

private def StateFinished (env : Nat → Option Port) (stateAt : Usize → GTerm → Prop)
    (whole : GTerm) (limit : Usize) (out : StateOutput) : Prop :=
  out.2.2.val ≤ limit.val ∧ SpanBindings.At out.2.1 env ∧
    ∀ state, out.1 = some state → stateAt state whole

private def StateContinues (tape : source.SourceTape) (scope : ground.Scope) (nodes : Slice Node)
    (spell : Nat → Sym) (σ : Nat → GTerm) (env : Nat → Option Port)
    (stateAt : Usize → GTerm → Prop) (whole : GTerm) (cursor : StateCursor) : Prop :=
  SpanBindings.At cursor.1 env ∧
    ∃ pending value, StackAt cursor.2.2.2.1 pending ∧
      FramesAt tape scope nodes spell σ stateAt pending value whole ∧
      match cursor.2.2.2.2 with
      | none => ViewAt tape scope nodes spell σ cursor.2.1 value
      | some state => stateAt state value

private def StateProgress (tape : source.SourceTape) (scope : ground.Scope) (nodes : Slice Node)
    (spell : Nat → Sym) (σ : Nat → GTerm) (env : Nat → Option Port)
    (stateAt : Usize → GTerm → Prop) (whole : GTerm) (fuel : Usize) :
    ControlFlow StateCursor StateOutput → Prop
  | .done out => StateFinished env stateAt whole fuel out
  | .cont next => next.2.2.1.val < fuel.val ∧
      StateContinues tape scope nodes spell σ env stateAt whole next

private theorem source_ready {tape scope nodes spell key S σ port value state stateAt}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (model : GroundAutomaton.ModelAt tape scope.automaton spell S stateAt)
    (typed : ViewAt tape scope nodes spell σ (.Key port) value)
    (ran : ground.source_state scope.automaton port = .ok (some state)) : stateAt state value := by
  cases typed with
  | raw termAt => exact model.source termAt ran σ
  | key termAt =>
    exact model.source_ground (by simpa only [known.terms] using termAt) ran

private theorem node_progress {tape scope nodes spell key S σ env stateAt}
    {bindings : Vec Binding} {term : Port} {fuel remaining : Usize}
    {stack : rwlog_graph.lowering.Stack StateTask} {trail : List StateTask}
    {value whole : GTerm} {out : ControlFlow StateCursor StateOutput}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (model : GroundAutomaton.ModelAt tape scope.automaton spell S stateAt)
    (bound : SpanBindings.At bindings env) (realizes : Realizes scope nodes spell key env σ)
    (stackAt : StackAt stack trail) (frames : FramesAt tape scope nodes spell σ stateAt trail value whole)
    (typed : ViewAt tape scope nodes spell σ term value) (lessFuel : remaining.val < fuel.val)
    (ran : (do
      let result ← span_match.port_node scope.input nodes term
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
            | none => ok (done (none, after, balance))
            | some port => ok (cont (after, port, balance, stack, none))
        | .Sym code =>
          let result ← ground.atom_state scope.automaton code
          match result with
          | none => ok (done (none, bindings, remaining))
          | some _ => ok (cont (bindings, term, remaining, stack, result))
        | .App lhs rhs =>
          let arg ← span_match.child term rhs
          let pushed ← rwlog_graph.lowering.stack_push stack (.Argument arg)
          let fn ← span_match.child term lhs
          ok (cont (bindings, fn, remaining, pushed, none))) = .ok out) :
    StateProgress tape scope nodes spell σ env stateAt whole fuel out := by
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
        obtain rfl := (Result.ok_injective rest).symm
        exact ⟨left.le, same, by simp⟩
      | some port =>
        obtain rfl := (Result.ok_injective rest).symm
        have decoded := realized_view known realizes atSlot.symm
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

private theorem state_progress {tape scope nodes spell key S σ env stateAt}
    {bindings : Vec Binding} {term : Port} {fuel : Usize}
    {stack : rwlog_graph.lowering.Stack StateTask} {ready : Option Usize}
    {whole : GTerm} {out : ControlFlow StateCursor StateOutput}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (model : GroundAutomaton.ModelAt tape scope.automaton spell S stateAt)
    (realizes : Realizes scope nodes spell key env σ)
    (atCursor : StateContinues tape scope nodes spell σ env stateAt whole
      (bindings, term, fuel, stack, ready))
    (ran : span_match.bound_state_loop.body scope.input nodes scope.automaton bindings term fuel stack ready =
      .ok out) :
    StateProgress tape scope nodes spell σ env stateAt whole fuel out := by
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
      cases term with
      | Term id =>
        exact node_progress (bindings := bindings) (term := .Term id) (stack := stack)
          known model bound realizes stackAt frames current paid rest
      | Key id =>
        obtain ⟨cached, cachedAt, resumed⟩ := returnedBind rest
        cases cached with
        | none =>
          exact node_progress (bindings := bindings) (term := .Key id) (stack := stack)
            known model bound realizes stackAt frames current paid resumed
        | some state =>
          obtain rfl := (Result.ok_injective resumed).symm
          exact ⟨paid, bound, trail, value, stackAt, frames, source_ready known model current cachedAt⟩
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

private theorem state_loop_exact {tape scope nodes spell key S σ env stateAt}
    {whole : GTerm} {cursor : StateCursor} {out : StateOutput}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (model : GroundAutomaton.ModelAt tape scope.automaton spell S stateAt)
    (realizes : Realizes scope nodes spell key env σ)
    (atCursor : StateContinues tape scope nodes spell σ env stateAt whole cursor)
    (ran : span_match.bound_state_loop scope.input nodes cursor.1 cursor.2.1 cursor.2.2.1
      scope.automaton cursor.2.2.2.1 cursor.2.2.2.2 = .ok out) :
    StateFinished env stateAt whole cursor.2.2.1 out := by
  generalize creditsEq : cursor.2.2.1.val = credits
  induction credits using Nat.strong_induction_on generalizing cursor with
  | h credits ih =>
    obtain ⟨bindings, term, fuel, stack, ready⟩ := cursor
    unfold span_match.bound_state_loop at ran
    rw [loop.eq_1] at ran
    obtain ⟨tick, stepped, rest⟩ := returnedBind ran
    have progress := state_progress known model realizes atCursor stepped
    cases tick with
    | done done =>
      obtain rfl := (Result.ok_injective rest).symm
      exact progress
    | cont next =>
      obtain ⟨used, more⟩ := progress
      obtain ⟨remaining, bound, exactAt⟩ :=
        ih next.2.2.1.val (creditsEq ▸ used) more rest rfl
      exact ⟨remaining.trans used.le, bound, exactAt⟩

private theorem state_exact {tape scope nodes spell key S σ env stateAt}
    {bindings : Vec Binding} {value : GTerm} {port : Port} {fuel : Usize} {out : StateOutput}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (model : GroundAutomaton.ModelAt tape scope.automaton spell S stateAt)
    (realizes : Realizes scope nodes spell key env σ)
    (bound : SpanBindings.At bindings env) (typed : ViewAt tape scope nodes spell σ port value)
    (ran : span_match.bound_state scope nodes bindings port fuel = .ok out) :
    StateFinished env stateAt value fuel out := by
  exact state_loop_exact
    (cursor := (bindings, port, fuel, ⟨Vec.new (Option StateTask), 0#usize⟩, none))
    known model realizes ⟨bound, [], value, ⟨rfl, [], rfl⟩, .nil value, typed⟩ ran

private theorem guard_exact {tape scope nodes spell key S σ env}
    {stateAt : Usize → GTerm → Prop} {position : Usize} {raw : RawTerm}
    {bindings after : Vec Binding} {fuel remaining : Usize} {out : Option Bool}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (model : GroundAutomaton.ModelAt tape scope.automaton spell S stateAt)
    (realizes : Realizes scope nodes spell key env σ)
    (bound : SpanBindings.At bindings env) (typed : TermAt tape.symbols tape.terms position raw)
    (ran : span_match.bound_guard scope nodes position bindings fuel = .ok (out, after, remaining)) :
    remaining.val ≤ fuel.val ∧ SpanBindings.At after env ∧
      ∀ answer, out = some answer → (answer = true ↔ (rawPattern raw).bind σ ∈ S.interp) := by
  have unchanged (result : Option Bool)
      (finished : ok (result, bindings, fuel) = ok (out, after, remaining)) :
      result = out ∧ bindings = after ∧ fuel = remaining := by
    simpa only [Prod.mk.injEq] using Result.ok_injective finished
  unfold span_match.bound_guard at ran
  obtain ⟨node, observed, rest⟩ := returnedBind ran
  cases typed with
  | var read =>
    have stored := source_var (records := scope.input.terms.deref)
      (by simpa only [deref_list, ← known.terms] using read)
    obtain rfl := Result.ok_injective (observed.symm.trans stored)
    obtain ⟨rfl, rfl, rfl⟩ := unchanged none rest
    exact ⟨Nat.le_refl _, bound, by simp⟩
  | sym read named =>
    have stored := RecurrenceMembership.source_node_sym (records := scope.input.terms.deref)
      (by simpa only [deref_list, ← known.terms] using read)
    obtain rfl := Result.ok_injective (observed.symm.trans stored)
    obtain ⟨rfl, rfl, rfl⟩ := unchanged none rest
    exact ⟨Nat.le_refl _, bound, by simp⟩
  | app read earlierL earlierR lhs rhs =>
    have stored := RecurrenceMembership.source_node_app (records := scope.input.terms.deref)
      (by simpa only [deref_list, ← known.terms] using read) earlierL earlierR
    obtain rfl := Result.ok_injective (observed.symm.trans stored)
    obtain ⟨nameAt, found, branch⟩ := returnedBind rest
    cases nameAt with
    | none =>
      obtain ⟨rfl, rfl, rfl⟩ := unchanged none branch
      exact ⟨Nat.le_refl _, bound, by simp⟩
    | some nameCode =>
      obtain ⟨label, rfl, spelled⟩ :=
        RecurrenceCertificate.symbol_at lhs (known.terms.symm ▸ GroundCertificate.symbol_read found)
      obtain ⟨selected, selectedAt, branch⟩ := returnedBind branch
      have membership := model.column spelled selectedAt
      cases selected with
      | none =>
        obtain ⟨rfl, rfl, rfl⟩ := unchanged (some false) branch
        refine ⟨Nat.le_refl _, bound, ?_⟩
        intro answer exactAnswer
        cases Option.some.inj exactAnswer
        simpa [rawPattern, Term.bind, Sorts.interp, Sorts.Holds] using
          membership ((rawPattern _).bind σ)
      | some column =>
        obtain ⟨⟨state, next, balance⟩, computed, final⟩ := returnedBind branch
        obtain ⟨used, atNext, exactState⟩ := state_exact known model realizes bound (.raw rhs) computed
        cases state with
        | none =>
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective final)
          exact ⟨used, atNext, by simp⟩
        | some actual =>
          obtain ⟨answer, read, finished⟩ := returnedBind final
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finished)
          refine ⟨used, atNext, ?_⟩
          intro decided agreed
          rw [agreed] at read
          simpa [rawPattern, Term.bind, Sorts.interp, Sorts.Holds] using
            membership (exactState actual rfl) read

private def GuardAt (span : SourceCertificate.RawSpan) (first : Nat) (σ : Nat → GTerm)
    (S : Sorts) (index : Nat) : Prop :=
  ∀ raw, span.c.val[index - first]? = some raw → (rawPattern raw).bind σ ∈ S.interp

private def GuardSuffix (holds : Nat → Prop) (index limit : Nat) (unresolved : Bool) : Option Bool → Prop
  | none => True
  | some answer =>
    (answer = true → unresolved = false ∧ ∀ j, index ≤ j → j < limit → holds j) ∧
    (answer = false → ∃ j, index ≤ j ∧ j < limit ∧ ¬ holds j)

private theorem guard_at_index {tape scope nodes spell key S σ env stateAt}
    {bindings after : Vec Binding} {fuel remaining index id : Usize} {out : Option Bool}
    {span : SourceCertificate.RawSpan} {left right : Usize} {window : source.Window}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (model : GroundAutomaton.ModelAt tape scope.automaton spell S stateAt)
    (realizes : Realizes scope nodes spell key env σ)
    (bound : SpanBindings.At bindings env)
    (typed : SourceCertificate.SpanAt tape span left right window)
    (within : window.first.val ≤ index.val) (before : index.val < window.end.val)
    (stored : scope.input.guards.val[index.val]? = some id)
    (ran : span_match.bound_guard scope nodes id bindings fuel = .ok (out, after, remaining)) :
    remaining.val ≤ fuel.val ∧ SpanBindings.At after env ∧
      ∀ answer, out = some answer → (answer = true ↔ GuardAt span window.first.val σ S index.val) := by
  let j := index.val - window.first.val
  have offset : window.first.val + j = index.val := by omega
  have width := typed.window.2.2
  have inside : j < span.c.val.length := by omega
  have selected : span.c.val[j]? = some span.c.val[j] := List.getElem?_eq_getElem inside
  obtain ⟨handle, found, shape⟩ := typed.terms j span.c.val[j] (Nat.zero_le _) selected
  rw [offset, known.guards, stored] at found
  cases Option.some.inj found
  obtain ⟨used, same, decided⟩ := guard_exact known model realizes bound shape ran
  refine ⟨used, same, ?_⟩
  intro answer returned
  refine (decided answer returned).trans ⟨?_, fun all => all _ selected⟩
  intro accepted raw read
  cases Option.some.inj (selected.symm.trans read)
  exact accepted

private theorem guards_loop_exact {tape scope nodes spell key S σ env stateAt}
    {bindings after : Vec Binding} {fuel remaining index : Usize} {out : Option Bool}
    {span : SourceCertificate.RawSpan} {left right : Usize} {window : source.Window}
    {unresolved : Bool}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (model : GroundAutomaton.ModelAt tape scope.automaton spell S stateAt)
    (realizes : Realizes scope nodes spell key env σ)
    (bound : SpanBindings.At bindings env)
    (typed : SourceCertificate.SpanAt tape span left right window)
    (within : window.first.val ≤ index.val)
    (ran : span_match.bound_guards_loop scope.input.terms scope.input.instructions scope.input.guards
      scope.input.bodies scope.input.root scope.input.term_order scope.input.term_ground
      scope.input.disequality scope.automaton nodes window.end bindings fuel index unresolved = .ok (out, after, remaining)) :
    remaining.val ≤ fuel.val ∧
      GuardSuffix (GuardAt span window.first.val σ S) index.val window.end.val unresolved out := by
  generalize creditsEq : fuel.val = credits
  induction credits using Nat.strong_induction_on generalizing index bindings fuel unresolved with
  | h credits ih =>
    rw [← creditsEq]
    unfold span_match.bound_guards_loop at ran
    rw [loop.eq_1] at ran
    obtain ⟨tick, checked, rest⟩ := returnedBind ran
    change span_match.bound_guards_loop.body scope.input.terms scope.input.instructions
      scope.input.guards scope.input.bodies scope.input.root scope.input.term_order scope.input.term_ground
      scope.input.disequality scope.automaton nodes window.end bindings fuel index unresolved = .ok tick at checked
    unfold span_match.bound_guards_loop.body at checked
    split at checked
    · rename_i before
      have limit := typed.window.2.1
      have before' : index.val < window.end.val := before
      have inside : index.val < scope.input.guards.val.length := by
        rw [← known.guards]
        omega
      obtain ⟨⟨paid, balance⟩, spent, pending⟩ := returnedBind checked
      have creditsLeft := spend_exact spent
      cases paid with
      | false =>
        obtain rfl := (Result.ok_injective pending).symm
        obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj (Result.ok_injective rest).symm
        exact ⟨creditsLeft.1, trivial⟩
      | true =>
        obtain ⟨id, selected, pending⟩ := returnedBind pending
        have checkedIndex := alloc.vec.Vec.index_usize_spec scope.input.guards index inside
        rw [alloc.vec.Vec.index_slice_index] at selected
        rw [selected, WP.spec_ok] at checkedIndex
        have stored : scope.input.guards.val[index.val]? = some id := by
          rw [List.getElem?_eq_getElem inside, checkedIndex]
        obtain ⟨⟨verdict, nextBindings, nextFuel⟩, checked, pending⟩ := returnedBind pending
        change span_match.bound_guard scope nodes id bindings balance =
          .ok (verdict, nextBindings, nextFuel) at checked
        obtain ⟨used, nextBound, decided⟩ :=
          guard_at_index known model realizes bound typed within before' stored checked
        have smaller := Nat.lt_of_le_of_lt used (creditsLeft.2 rfl)
        have successor (flag : Bool)
            (advanced : (do
              let nextIndex ← index + 1#usize
              ok (cont (nextBindings, nextFuel, nextIndex, flag))) = .ok tick) :
            remaining.val ≤ fuel.val ∧
              GuardSuffix (GuardAt span window.first.val σ S) (index.val + 1) window.end.val flag out := by
          obtain ⟨nextIndex, increased, resumed⟩ := returnedBind advanced
          obtain rfl := (Result.ok_injective resumed).symm
          have exactIndex := UScalar.add_equiv index 1#usize
          rw [increased, Result.match.ok] at exactIndex
          have offset := exactIndex.2.1
          change nextIndex.val = index.val + 1 at offset
          obtain ⟨usedMore, later⟩ :=
            ih nextFuel.val (creditsEq ▸ smaller) nextBound (by omega) rest rfl
          rw [offset] at later
          exact ⟨usedMore.trans smaller.le, later⟩
        cases verdict with
        | none =>
          have later := successor true pending
          refine ⟨later.1, ?_⟩
          cases out with
          | none => trivial
          | some answer =>
            refine ⟨?_, ?_⟩
            · intro yes
              cases (later.2.1 yes).1
            · intro no
              obtain ⟨j, lo, hi, rejected⟩ := later.2.2 no
              exact ⟨j, by omega, hi, rejected⟩
        | some verdict =>
          cases verdict with
          | false =>
            obtain rfl := (Result.ok_injective pending).symm
            obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj (Result.ok_injective rest).symm
            exact ⟨smaller.le, by simp, fun _ => ⟨index.val, Nat.le_refl _, before',
              fun yes => Bool.false_ne_true ((decided false rfl).mpr yes)⟩⟩
          | true =>
            have later := successor unresolved pending
            refine ⟨later.1, ?_⟩
            cases out with
            | none => trivial
            | some answer =>
              refine ⟨?_, ?_⟩
              · intro yes
                obtain ⟨cleared, all⟩ := later.2.1 yes
                refine ⟨cleared, fun j lo hi => ?_⟩
                by_cases first : j = index.val
                · subst j
                  exact (decided true rfl).mp rfl
                · exact all j (by omega) hi
              · intro no
                obtain ⟨j, lo, hi, rejected⟩ := later.2.2 no
                exact ⟨j, by omega, hi, rejected⟩
    · rename_i exhausted
      have exhausted' : ¬ index.val < window.end.val := exhausted
      cases unresolved with
      | false =>
        obtain rfl := (Result.ok_injective checked).symm
        obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj (Result.ok_injective rest).symm
        exact ⟨Nat.le_refl _, fun _ => ⟨rfl, by intros; omega⟩, by simp⟩
      | true =>
        obtain rfl := (Result.ok_injective checked).symm
        obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj (Result.ok_injective rest).symm
        exact ⟨Nat.le_refl _, trivial⟩

/-- Each concrete guard verdict is exact for every assignment extending the
bindings found by the endpoint traversal. A missing verdict leaves membership
undecided. -/
theorem guards_exact {tape scope nodes spell key S σ env}
    {bindings after : Vec Binding} {fuel remaining : Usize} {out : Bool}
    {span : SourceCertificate.RawSpan} {left right : Usize} {window : source.Window}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (automaton : GroundAutomaton.AutomatonAt tape scope.automaton spell S)
    (typed : SourceCertificate.SpanAt tape span left right window)
    (bound : SpanBindings.At bindings env)
    (realizes : Realizes scope nodes spell key env σ)
    (ran : span_match.bound_guards scope nodes window bindings fuel = .ok (some out, after, remaining)) :
    remaining.val ≤ fuel.val ∧ (out = true ↔
      ∀ c ∈ (SourceCertificate.sourceSpan span).c, c.bind σ ∈ S.interp) := by
  obtain ⟨stateAt, model⟩ := automaton
  have width := typed.window.2.2
  have ordered := typed.window.1
  have bounded : window.end.val ≤ scope.input.guards.val.length := known.guards ▸ typed.window.2.1
  unfold span_match.bound_guards at ran
  rw [ite_eq_right (show ¬ window.end < window.first from by exact Nat.not_lt_of_ge ordered)] at ran
  rw [ite_eq_right (show ¬ scope.input.guards.len < window.end from by exact Nat.not_lt_of_ge bounded)] at ran
  obtain ⟨prior, cached, resumed⟩ := returnedBind ran
  cases prior with
  | some verdict =>
    obtain ⟨same, _, rfl⟩ := Prod.mk.inj (Result.ok_injective resumed)
    cases Option.some.inj same
    exact ⟨Nat.le_refl _, GroundCertificate.guards_correct known typed cached σ⟩
  | none =>
    obtain ⟨used, exactAt⟩ := guards_loop_exact known model realizes bound typed
      (Nat.le_refl _) resumed
    refine ⟨used, ?_⟩
    constructor
    · intro yes c member
      obtain ⟨raw, original, rfl⟩ := List.mem_map.mp member
      obtain ⟨j, stored⟩ := List.mem_iff_getElem?.mp original
      have inside := (List.getElem?_eq_some_iff.mp stored).choose
      obtain ⟨_, all⟩ := exactAt.1 yes
      have checked := all (window.first.val + j) (by omega) (by omega)
      exact checked raw (by simpa only [Nat.add_sub_cancel_left] using stored)
    · intro permitted
      cases out with
      | true => rfl
      | false =>
        obtain ⟨j, lo, hi, fails⟩ := exactAt.2 rfl
        exfalso
        apply fails
        intro raw read
        exact permitted _ (List.mem_map.mpr ⟨_, List.mem_of_getElem? read, rfl⟩)

end RwLogVerified.SpanGuards
