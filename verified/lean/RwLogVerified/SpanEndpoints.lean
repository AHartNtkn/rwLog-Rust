import RwLogVerified.FamilyKeys
import RwLogVerified.RecurrenceMembership
import RwLogVerified.SpanBindings

/-! The extracted two-endpoint matcher preserves all extending substitutions. -/
namespace RwLogVerified.SpanEndpoints

open Aeneas Aeneas.Std Result ControlFlow RwLog rwlog_certificate
open family_membership (Port)
open Runtime.Term (Node Head HeadAt TermAt head_unique read_spec deref_list slice_get_list)
open SourceCertificate (RawTerm rawPattern returnedBind StackAt stack_push_sound stack_pop_sound)
open FamilyKeys (PortAt)
open span_match (Task Binding PatternArena)
open rwlog_graph.lowering (Stack stack_push stack_pop)

abbrev Environment := Nat → Option Port
abbrev Valuation := Nat → GTerm

def Extends (input : machine.Input) (nodes : Slice Node) (spell : Nat → Sym) (key : Nat → GTerm)
    (env : Environment) (σ : Valuation) : Prop :=
  ∀ slot port, env slot = some port → PortAt input nodes spell key port (σ slot)

def BindingsGround (input : machine.Input) (nodes : Slice Node) (spell : Nat → Sym) (key : Nat → GTerm)
    (env : Environment) : Prop :=
  ∀ slot port, env slot = some port → ∃ value, PortAt input nodes spell key port value

theorem extends_exists {input : machine.Input} {nodes : Slice Node} {spell : Nat → Sym}
    {key : Nat → GTerm} {env : Environment} (ground : BindingsGround input nodes spell key env) :
    ∃ σ, Extends input nodes spell key env σ := by
  classical
  have existsValue (slot : Nat) : ∃ t : GTerm, ∀ port, env slot = some port → PortAt input nodes spell key port t := by
    cases stored : env slot with
    | none => exact ⟨.sym "", by simp⟩
    | some port =>
      obtain ⟨value, read⟩ := ground slot port stored
      exact ⟨value, by intro requested same; cases Option.some.inj same; exact read⟩
  exact ⟨fun slot => (existsValue slot).choose, fun slot => (existsValue slot).choose_spec⟩

private theorem ground_rename_inj : Function.Injective (fun t : GTerm => t.rename (Empty.elim : Empty → Nat)) := by
  intro left right same
  let σ : Valuation := fun _ => left
  have recover (t : GTerm) : (t.rename (Empty.elim : Empty → Nat)).bind σ = t := by
    rw [Term.rename, Term.bind_bind]
    exact (Term.bind_congr (fun (x : Empty) _ => Empty.elim x)).trans (Term.bind_var_id t)
  simpa only [recover] using congrArg (Term.bind σ) same

theorem port_unique {input : machine.Input} {nodes : Slice Node} {spell : Nat → Sym} {key : Nat → GTerm}
    {port : Port} {a b : GTerm} (first : PortAt input nodes spell key port a)
    (second : PortAt input nodes spell key port b) : a = b := by
  cases port with
  | Key _ => exact first.2.symm.trans second.2
  | Term _ => exact ground_rename_inj (Runtime.Term.term_unique first second)

private def childPort (port : Port) (id : Usize) : Port :=
  match port with
  | .Key _ => .Key id
  | .Term _ => .Term id

private theorem child_eval (port : Port) (id : Usize) : span_match.child port id = .ok (childPort port id) := by
  cases port <;> rfl

private theorem same_port_exact {left right : Port} {answer : Bool}
    (checked : span_match.same_port left right = .ok answer) : answer = true ↔ left = right := by
  cases left <;> cases right <;> simp [span_match.same_port] at checked <;> simp [← checked]

private inductive GroundHead (input : machine.Input) (nodes : Slice Node) (spell : Nat → Sym)
    (key : Nat → GTerm) (port : Port) : Node → GTerm → Prop where
  | sym (code : Usize) : GroundHead input nodes spell key port (.Sym code) (.sym (spell code.val))
  | app {left right : Usize} {a b : GTerm}
      (first : PortAt input nodes spell key (childPort port left) a)
      (second : PortAt input nodes spell key (childPort port right) b) :
      GroundHead input nodes spell key port (.App left right) (.app a b)

private theorem read_known {nodes : Slice Node} {id : Usize} {head : Head}
    (known : HeadAt nodes 0 ⟨id, 0#usize⟩ head) :
    rwlog_certificate.rwlog_term.view.read nodes ⟨id, 0#usize⟩ 0#usize = .ok (.Ok head) := by
  have spec := read_spec nodes ⟨id, 0#usize⟩ 0#usize
  cases ran : rwlog_certificate.rwlog_term.view.read nodes ⟨id, 0#usize⟩ 0#usize with
  | ret result =>
    rw [ran, WP.spec_ok] at spec
    cases result with
    | Ok observed => rw [head_unique spec known]
    | Err failure =>
      cases failure
      · exact (spec ⟨_, known⟩).elim
      · exact spec.elim
  | vis effect next => rw [ran, WP.spec_vis] at spec; exact spec.elim
  | div => rw [ran, WP.spec_div] at spec; exact spec.elim

private theorem port_node {input : machine.Input} {nodes : Slice Node} {tape : source.SourceTape}
    {spell : Nat → Sym} {key : Nat → GTerm} {automaton : ground.Automaton} {S : Sorts}
    (sourceAt : GroundCertificate.ScopeAt tape ⟨input, automaton⟩ spell key S) {port : Port} {value : GTerm}
    (wellPort : PortAt input nodes spell key port value) :
    ∃ node, span_match.port_node input nodes port = .ok (some node) ∧ GroundHead input nodes spell key port node value := by
  cases port with
  | Key id =>
    obtain ⟨flag, valueAt⟩ := wellPort
    have decoded : SourceIndex.GroundAt input.terms.val spell id.val value := valueAt ▸ (sourceAt.keys id.val).mp flag
    cases decoded with
    | sym read =>
      have ran := RecurrenceMembership.source_node_sym (records := input.terms.deref) (id := id)
        (by simpa only [deref_list] using read)
      exact ⟨_, ran, .sym _⟩
    | app read lowerLeft lowerRight first second =>
      have ran := RecurrenceMembership.source_node_app (records := input.terms.deref) (id := id)
        (by simpa only [deref_list] using read) lowerLeft lowerRight
      have portAt {i : Usize} {t : GTerm} (decoded : SourceIndex.GroundAt input.terms.val spell i.val t) :
          PortAt input nodes spell key (.Key i) t := by
        have same := sourceAt.key_at i.val t decoded
        exact ⟨(sourceAt.keys i.val).mpr (same.symm ▸ decoded), same⟩
      exact ⟨_, ran, .app (portAt first) (portAt second)⟩
  | Term id =>
    cases value with
    | var impossible => cases impossible
    | sym label =>
      change TermAt nodes spell 0 ⟨id, 0#usize⟩ (.sym label) at wellPort
      cases wellPort with
      | sym read => exact ⟨_, by simp [span_match.port_node, read_known read], .sym _⟩
    | app left right =>
      cases wellPort with
      | @app _ f a _ _ read first second =>
        have observed := read_known read
        obtain ⟨_, leftOffset, rightOffset, _, _⟩ := read
        have lhs : PortAt input nodes spell key (.Term f.term) left :=
          Runtime.Term.view_eq (left := f) (right := ⟨f.term, 0#usize⟩) rfl leftOffset ▸ first
        have rhs : PortAt input nodes spell key (.Term a.term) right :=
          Runtime.Term.view_eq (left := a) (right := ⟨a.term, 0#usize⟩) rfl rightOffset ▸ second
        exact ⟨_, by simp [span_match.port_node, observed], .app lhs rhs⟩

private theorem insert_at_empty {input : machine.Input} {nodes : Slice Node} {spell : Nat → Sym}
    {key : Nat → GTerm} {env : Environment} {slot : Nat} {port : Port} {value : GTerm}
    (ground : BindingsGround input nodes spell key env) (missing : env slot = none)
    (read : PortAt input nodes spell key port value) :
    BindingsGround input nodes spell key (SpanBindings.insert env slot (some port)) ∧
      ∀ σ, Extends input nodes spell key (SpanBindings.insert env slot (some port)) σ ↔
        Extends input nodes spell key env σ ∧ σ slot = value := by
  have here : SpanBindings.insert env slot (some port) slot = some port := by
    simp [SpanBindings.insert, missing]
  have elsewhere {i : Nat} (different : i ≠ slot) : SpanBindings.insert env slot (some port) i = env i := by
    simp [SpanBindings.insert, different]
  refine ⟨?_, ?_⟩
  · intro i p stored
    by_cases same : i = slot
    · subst i
      rw [here] at stored
      cases Option.some.inj stored
      exact ⟨value, read⟩
    · exact ground i p ((elsewhere same).symm.trans stored)
  · intro σ
    constructor
    · intro all
      refine ⟨?_, port_unique (all slot port here) read⟩
      intro i p stored
      by_cases same : i = slot
      · subst i
        simp [missing] at stored
      · exact all i p ((elsewhere same).trans stored)
    · rintro ⟨prior, chosen⟩ i p stored
      by_cases same : i = slot
      · subst i
        rw [here] at stored
        cases Option.some.inj stored
        exact chosen.symm ▸ read
      · exact prior i p ((elsewhere same).symm.trans stored)

private theorem insert_at_present {env : Environment} {slot : Nat} {old value : Port}
    (stored : env slot = some old) : SpanBindings.insert env slot (some value) = env := by
  funext i
  by_cases same : i = slot
  · subst i
    simp [SpanBindings.insert, stored]
  · simp [SpanBindings.insert, same]

inductive PatternAt (tape : source.SourceTape) (spell : Nat → Sym) :
    PatternArena → Usize → Pat → Prop where
  | source {records : Slice SourceCertificate.TermRecord} {term : Usize} {raw : RawTerm}
      (same : records.val = tape.terms.val)
      (typed : SourceCertificate.TermAt tape.symbols tape.terms term raw) :
      PatternAt tape spell (.Source records) term (rawPattern raw)
  | generated {nodes : Slice Node} {width : Nat} {term : Usize} {pat : Pat}
      (typed : TermAt nodes spell width ⟨term, 0#usize⟩ pat) :
      PatternAt tape spell (.Generated nodes) term pat

private theorem raw_unique {symbols records id a b}
    (first : SourceCertificate.TermAt symbols records id a) (second : SourceCertificate.TermAt symbols records id b) : a = b := by
  induction first generalizing b with
  | var read =>
    cases second with
    | var other =>
      cases Option.some.inj (read.symm.trans other)
      rfl
    | sym other _ | app other _ _ _ _ => cases Option.some.inj (read.symm.trans other)
  | sym read named =>
    cases second with
    | var other | app other _ _ _ _ => cases Option.some.inj (read.symm.trans other)
    | sym other label =>
      cases Option.some.inj (read.symm.trans other)
      cases Option.some.inj (named.symm.trans label)
      rfl
  | app read _ _ _ _ ihLeft ihRight =>
    cases second with
    | var other | sym other _ => cases Option.some.inj (read.symm.trans other)
    | app other _ _ left right =>
      cases Option.some.inj (read.symm.trans other)
      rw [ihLeft left, ihRight right]

theorem PatternAt.functional {tape spell arena id a b}
    (first : PatternAt tape spell arena id a) (second : PatternAt tape spell arena id b) : a = b := by
  cases first with
  | source same first =>
    cases second with
    | source _ second => rw [raw_unique first second]
  | generated first =>
    cases second with
    | generated second =>
      exact Runtime.Term.term_unique
        (first.in_scope (fun slot held => (first.variables_lt slot held).trans_le (Nat.le_max_left _ _)))
        (second.in_scope (fun slot held => (second.variables_lt slot held).trans_le (Nat.le_max_right _ _)))

inductive PatternHeadAt (tape : source.SourceTape) (spell : Nat → Sym)
    (arena : PatternArena) : Node → Pat → Prop where
  | var (slot : Usize) : PatternHeadAt tape spell arena (.Var slot) (.var slot.val)
  | sym (code : Usize) : PatternHeadAt tape spell arena (.Sym code) (.sym (spell code.val))
  | app {lhs rhs : Usize} {a b : Pat} (left : PatternAt tape spell arena lhs a)
      (right : PatternAt tape spell arena rhs b) : PatternHeadAt tape spell arena (.App lhs rhs) (.app a b)

theorem pattern_head {tape scope spell key S arena id pat}
    (sourceAt : GroundCertificate.ScopeAt tape scope spell key S)
    (pattern : PatternAt tape spell arena id pat) :
    ∃ node, span_match.pattern_node arena id = .ok (some node) ∧ PatternHeadAt tape spell arena node pat := by
  cases pattern with
  | @source records term raw same typed =>
    cases typed with
    | @var _ slot read =>
      refine ⟨_, ?_, .var slot⟩
      simp only [span_match.pattern_node, source_index.node_at, slice_get_list, same, read, bind_ok]
      rfl
    | @sym _ code label read spelling =>
      have seen := RecurrenceMembership.source_node_sym (id := id) (code := code)
        (records := records) (by rwa [same])
      refine ⟨_, by simpa only [span_match.pattern_node] using seen, ?_⟩
      rw [rawPattern, ← sourceAt.spells code label spelling]
      exact .sym code
    | @app _ lhs rhs first second read leftBefore rightBefore left right =>
      have seen := RecurrenceMembership.source_node_app (id := id) (left := lhs) (right := rhs)
        (records := records) (by rwa [same]) (by scalar_tac) (by scalar_tac)
      exact ⟨_, by simpa only [span_match.pattern_node] using seen, .app (.source same left) (.source same right)⟩
  | @generated nodes width term pat typed =>
    generalize viewEq : (⟨id, 0#usize⟩ : Runtime.Term.View) = view at typed
    cases typed with
    | @var v slot root =>
      obtain rfl := viewEq.symm
      obtain ⟨raw, read, same, _⟩ := root
      have equal : raw = slot := UScalar.eq_of_val_eq (by simpa using same.symm)
      subst raw
      exact ⟨_, by simp [span_match.pattern_node, slice_get_list, read], .var slot⟩
    | @sym v code root =>
      obtain rfl := viewEq.symm
      have read : nodes.val[id.val]? = some (.Sym code) := root
      exact ⟨_, by simp [span_match.pattern_node, slice_get_list, read], .sym code⟩
    | @app v lhs rhs a b root left right =>
      obtain rfl := viewEq.symm
      obtain ⟨read, offsetL, offsetR, _, _⟩ := root
      exact ⟨_, by simp [span_match.pattern_node, slice_get_list, read], .app
        (.generated (Runtime.Term.view_eq (left := lhs) (right := ⟨lhs.term, 0#usize⟩) rfl offsetL ▸ left))
        (.generated (Runtime.Term.view_eq (left := rhs) (right := ⟨rhs.term, 0#usize⟩) rfl offsetR ▸ right))⟩

private inductive TaskAt (arena : PatternArena) (tape : source.SourceTape) (input : machine.Input) (nodes : Slice Node)
    (spell : Nat → Sym) (key : Nat → GTerm) : Task → (Valuation → Prop) → Prop where
  | matching {id port pat value} (typed : PatternAt tape spell arena id pat)
      (actual : PortAt input nodes spell key port value) :
      TaskAt arena tape input nodes spell key (.Match id port) (fun σ => pat.bind σ = value)
  | equal {left right a b} (first : PortAt input nodes spell key left a) (second : PortAt input nodes spell key right b) :
      TaskAt arena tape input nodes spell key (.Equal left right) (fun _ => a = b)

private def Satisfies : List (Valuation → Prop) → Valuation → Prop
  | [], _ => True
  | goal :: rest, σ => goal σ ∧ Satisfies rest σ

abbrev MatchResult := Option Bool × alloc.vec.Vec Binding × Usize

private abbrev MatchState := Stack Task × alloc.vec.Vec Binding × Usize

private def AnswerAt (input : machine.Input) (nodes : Slice Node) (spell : Nat → Sym) (key : Nat → GTerm)
    (env : Environment) (goals : List (Valuation → Prop)) (fuel : Usize) (out : MatchResult) : Prop :=
  out.2.2.val ≤ fuel.val ∧
    match out.1 with
    | none => True
    | some false => ∀ σ, ¬ (Extends input nodes spell key env σ ∧ Satisfies goals σ)
    | some true => ∃ final, SpanBindings.At out.2.1 final ∧ BindingsGround input nodes spell key final ∧
        ∀ σ, Extends input nodes spell key final σ ↔ Extends input nodes spell key env σ ∧ Satisfies goals σ

private def StepAt (arena : PatternArena) (tape : source.SourceTape) (input : machine.Input) (nodes : Slice Node)
    (spell : Nat → Sym) (key : Nat → GTerm) (env : Environment) (goals : List (Valuation → Prop))
    (fuel : Usize) : ControlFlow MatchState MatchResult → Prop
  | .done out => AnswerAt input nodes spell key env goals fuel out
  | .cont (stack, bindings, remaining) => remaining.val < fuel.val ∧
      ∃ todo obligations current, StackAt stack todo ∧ List.Forall₂ (TaskAt arena tape input nodes spell key) todo obligations ∧
        SpanBindings.At bindings current ∧ BindingsGround input nodes spell key current ∧
        ∀ σ, (Extends input nodes spell key current σ ∧ Satisfies obligations σ) ↔
          (Extends input nodes spell key env σ ∧ Satisfies goals σ)

private theorem answer_transport {input : machine.Input} {nodes : Slice Node} {spell : Nat → Sym}
    {key : Nat → GTerm} {start current : Environment} {before after : List (Valuation → Prop)}
    {fuel remaining : Usize} {out : MatchResult} (enough : remaining.val ≤ fuel.val)
    (same : ∀ σ, (Extends input nodes spell key current σ ∧ Satisfies after σ) ↔
      (Extends input nodes spell key start σ ∧ Satisfies before σ))
    (observed : AnswerAt input nodes spell key current after remaining out) :
    AnswerAt input nodes spell key start before fuel out := by
  obtain ⟨answer, saved, budgetLeft⟩ := out
  obtain ⟨budget, read⟩ := observed
  refine ⟨budget.trans enough, ?_⟩
  cases answer with
  | none => trivial
  | some answer =>
    cases answer with
    | false => exact fun σ impossible => read σ ((same σ).mpr impossible)
    | true =>
      obtain ⟨env, stored, ground, complete⟩ := read
      exact ⟨env, stored, ground, fun σ => (complete σ).trans (same σ)⟩

private theorem step_exact {arena : PatternArena} {tape : source.SourceTape} {input : machine.Input} {nodes : Slice Node}
    {spell : Nat → Sym} {key : Nat → GTerm} {automaton : ground.Automaton} {S : Sorts}
    (sourceAt : GroundCertificate.ScopeAt tape ⟨input, automaton⟩ spell key S)
    {stack : Stack Task} {todo : List Task} {goals : List (Valuation → Prop)}
    {bindings : alloc.vec.Vec Binding} {env : Environment} {fuel : Usize}
    {event : ControlFlow MatchState MatchResult}
    (atStack : StackAt stack todo) (atTasks : List.Forall₂ (TaskAt arena tape input nodes spell key) todo goals)
    (atEnv : SpanBindings.At bindings env) (ground : BindingsGround input nodes spell key env)
    (ran : span_match.match_ports_loop.body input nodes arena stack bindings fuel = .ok event) :
    StepAt arena tape input nodes spell key env goals fuel event := by
  unfold span_match.match_ports_loop.body at ran
  obtain ⟨⟨top, stack1⟩, popped, rest⟩ := returnedBind ran
  obtain ⟨topAt, stackAt⟩ := stack_pop_sound atStack popped
  cases atTasks with
  | nil =>
    have none : top = none := topAt
    subst top
    obtain rfl := (Result.ok_injective rest).symm
    exact ⟨le_rfl, env, atEnv, ground, fun _ => ⟨fun h => ⟨h, trivial⟩, And.left⟩⟩
  | @cons task goal tasks goals head remaining =>
    have found : top = some task := topAt
    subst top
    obtain ⟨⟨paid, leftFuel⟩, spent, dispatched⟩ := returnedBind rest
    have cost := SpanBindings.spend_exact spent
    cases paid with
    | false =>
      obtain rfl := (Result.ok_injective dispatched).symm
      have unchanged : leftFuel.val = fuel.val := by simpa using cost.symm
      exact ⟨unchanged.le, trivial⟩
    | true =>
      have used : leftFuel.val + 1 = fuel.val := cost.symm
      have unknown {newBindings : alloc.vec.Vec Binding} {remainingFuel : Usize}
          (budget : remainingFuel.val ≤ leftFuel.val)
          (packed : (ok (done (none, newBindings, remainingFuel)) : Result (ControlFlow MatchState MatchResult)) = .ok event) :
          StepAt arena tape input nodes spell key env (goal :: goals) fuel event := by
        obtain rfl := (Result.ok_injective packed).symm
        exact ⟨budget.trans (by omega : leftFuel.val ≤ fuel.val), trivial⟩
      have reject (packed : (ok (done (some false, bindings, leftFuel)) : Result (ControlFlow MatchState MatchResult)) =
          .ok event) (contradiction : ∀ σ, ¬ goal σ) : StepAt arena tape input nodes spell key env (goal :: goals) fuel event := by
        obtain rfl := (Result.ok_injective packed).symm
        exact ⟨(by omega : leftFuel.val ≤ fuel.val), fun σ impossible => contradiction σ impossible.2.1⟩
      have move {newStack : Stack Task} {newBindings : alloc.vec.Vec Binding} {newFuel : Usize}
          {newTasks : List Task} {newGoals : List (Valuation → Prop)} {newEnv : Environment}
          (budget : newFuel.val ≤ leftFuel.val)
          (physical : StackAt newStack newTasks)
          (logical : List.Forall₂ (TaskAt arena tape input nodes spell key) newTasks newGoals)
          (known : SpanBindings.At newBindings newEnv) (bound : BindingsGround input nodes spell key newEnv)
          (preserves : ∀ σ, (Extends input nodes spell key newEnv σ ∧ Satisfies newGoals σ) ↔
            (Extends input nodes spell key env σ ∧ Satisfies (goal :: goals) σ))
          (packed : (ok (cont (newStack, newBindings, newFuel)) : Result (ControlFlow MatchState MatchResult)) = .ok event) :
          StepAt arena tape input nodes spell key env (goal :: goals) fuel event := by
        obtain rfl := (Result.ok_injective packed).symm
        exact ⟨by omega, newTasks, newGoals, newEnv, physical, logical, known, bound, preserves⟩
      have discharge (packed : (ok (cont (stack1, bindings, leftFuel)) : Result (ControlFlow MatchState MatchResult)) = .ok event)
          (solved : ∀ σ, goal σ) : StepAt arena tape input nodes spell key env (goal :: goals) fuel event :=
        move le_rfl stackAt remaining atEnv ground
          (fun σ => ⟨fun h => ⟨h.1, solved σ, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩) packed
      cases head with
      | @matching pattern port pat value typed actual =>
        obtain ⟨observed, observedAt, exactPort⟩ := port_node sourceAt actual
        obtain ⟨expected, seen, expectedAt⟩ := pattern_head sourceAt typed
        simp only [seen, bind_ok, observedAt] at dispatched
        cases expectedAt with
        | var slot =>
          have bindSlot (ran : (do
              let (found, bound, rest) ← span_match.lookup_binding bindings slot (some port) leftFuel
              match found with
              | none => ok (done (none, bound, rest))
              | some previous =>
                match previous with
                | none => ok (cont (stack1, bound, rest))
                | some port' => do
                  let next ← stack_push stack1 (.Equal port' port)
                  ok (cont (next, bound, rest))) = .ok event) :
              StepAt arena tape input nodes spell key env ((fun σ => σ slot.val = value) :: goals) fuel event := by
            obtain ⟨⟨found, bound, rest⟩, looked, finished⟩ := returnedBind ran
            obtain ⟨budget, binding⟩ := SpanBindings.lookup_exact atEnv looked
            cases found with
            | none => exact unknown budget finished
            | some previous =>
              obtain ⟨exactLookup, stored⟩ := binding
              cases previous with
              | none =>
                have fresh := insert_at_empty ground exactLookup.symm actual
                apply move budget stackAt remaining stored fresh.1 _ finished
                intro σ
                simp only [Satisfies, fresh.2 σ, Term.bind, and_assoc]
              | some prior =>
                have unchanged := insert_at_present (value := port) exactLookup.symm
                rw [unchanged] at stored
                obtain ⟨expected, priorAt⟩ := ground slot.val prior exactLookup.symm
                obtain ⟨next, pushed, packed⟩ := returnedBind finished
                apply move budget (stack_push_sound stackAt pushed)
                  (.cons (.equal priorAt actual) remaining) stored ground _ packed
                intro σ
                constructor <;> intro h
                · exact ⟨h.1, (port_unique (h.1 _ _ exactLookup.symm) priorAt).trans h.2.1, h.2.2⟩
                · exact ⟨h.1, (port_unique (h.1 _ _ exactLookup.symm) priorAt).symm.trans h.2.1, h.2.2⟩
          cases exactPort <;> exact bindSlot dispatched
        | sym code =>
          cases exactPort with
          | sym other =>
            by_cases same : code = other
            · exact discharge (by simpa [same] using dispatched) (by intro σ; simp [same])
            · exact reject (by simpa [same] using dispatched) (by
                intro σ inconsistent
                exact same (UScalar.eq_of_val_eq (sourceAt.distinct
                  (Term.sym.inj inconsistent))))
          | app _ _ => exact reject dispatched (by intro σ impossible; cases impossible)
        | @app function argument first second atF atA =>
          cases exactPort with
          | sym _ => exact reject dispatched (by intro σ impossible; cases impossible)
          | @app left right _ _ leftAt rightAt =>
            simp only [child_eval, bind_ok] at dispatched
            obtain ⟨stack2, pushed, afterRight⟩ := returnedBind dispatched
            obtain ⟨stack3, installed, packed⟩ := returnedBind afterRight
            apply move le_rfl (stack_push_sound (stack_push_sound stackAt pushed) installed)
              (.cons (.matching atF leftAt) (.cons (.matching atA rightAt) remaining)) atEnv ground _ packed
            intro σ
            simp [Satisfies, and_assoc]
      | @equal left right a b leftAt rightAt =>
        obtain ⟨coincident, compared, dispatched⟩ := returnedBind dispatched
        cases coincident with
        | true =>
          have identical : a = b := port_unique ((same_port_exact compared).mp rfl ▸ leftAt) rightAt
          exact discharge dispatched (fun _ => identical)
        | false =>
          obtain ⟨l, inspectedL, exactL⟩ := port_node sourceAt leftAt
          obtain ⟨r, inspectedR, exactR⟩ := port_node sourceAt rightAt
          simp only [Bool.false_eq_true, ite_false, inspectedL, inspectedR, bind_ok,
            span_match.compare_heads] at dispatched
          cases exactL with
          | sym lCode =>
            cases exactR with
            | sym rCode =>
              by_cases equal : lCode = rCode
              · exact discharge (by simpa [equal] using dispatched) (by intro σ; rw [equal])
              · exact reject (by simpa [equal] using dispatched) (by
                  intro σ incompatible
                  exact equal (UScalar.eq_of_val_eq (sourceAt.distinct (Term.sym.inj incompatible))))
            | app _ _ =>
              exact reject (by simpa only [bind_ok] using dispatched) (by intro σ impossible; cases impossible)
          | @app lf la _ _ firstL secondL =>
            cases exactR with
            | sym _ =>
              exact reject (by simpa only [bind_ok] using dispatched) (by intro σ impossible; cases impossible)
            | @app rf ra _ _ firstR secondR =>
              simp only [child_eval, bind_ok] at dispatched
              obtain ⟨stack2, pushed, rest⟩ := returnedBind dispatched
              obtain ⟨stack3, installed, packed⟩ := returnedBind rest
              apply move le_rfl (stack_push_sound (stack_push_sound stackAt pushed) installed)
                (.cons (.equal firstL firstR) (.cons (.equal secondL secondR) remaining)) atEnv ground _ packed
              intro σ
              simp [Satisfies, and_assoc]

private theorem loop_exact {arena : PatternArena} {tape : source.SourceTape} {input : machine.Input} {nodes : Slice Node}
    {spell : Nat → Sym} {key : Nat → GTerm} {automaton : ground.Automaton} {S : Sorts}
    (sourceAt : GroundCertificate.ScopeAt tape ⟨input, automaton⟩ spell key S)
    {stack : Stack Task} {todo : List Task} {goals : List (Valuation → Prop)}
    {bindings : alloc.vec.Vec Binding} {env : Environment} {fuel : Usize} {out : MatchResult}
    (atStack : StackAt stack todo) (atTasks : List.Forall₂ (TaskAt arena tape input nodes spell key) todo goals)
    (atEnv : SpanBindings.At bindings env) (ground : BindingsGround input nodes spell key env)
    (ran : span_match.match_ports_loop stack input nodes arena bindings fuel = .ok out) :
    AnswerAt input nodes spell key env goals fuel out := by
  generalize sized : fuel.val = remaining
  induction remaining using Nat.strong_induction_on generalizing stack todo goals bindings env fuel with
  | h remaining ih =>
    unfold span_match.match_ports_loop at ran
    rw [loop.eq_1] at ran
    obtain ⟨event, stepped, rest⟩ := returnedBind ran
    have next := step_exact sourceAt atStack atTasks atEnv ground stepped
    cases event with
    | done result =>
      obtain rfl := Result.ok_injective rest
      exact next
    | cont state =>
      obtain ⟨stack1, bindings1, fuel1⟩ := state
      obtain ⟨spent, tasks, obligations, extended, physical, logical, known, bound, preserves⟩ := next
      have suffix : span_match.match_ports_loop stack1 input nodes arena bindings1 fuel1 = .ok out :=
        by simpa only [span_match.match_ports_loop] using rest
      exact answer_transport spent.le preserves
        (ih fuel1.val (sized ▸ spent) physical logical known bound suffix rfl)

/-- The actual matcher decides both endpoints with one shared environment.
When it succeeds, extending the returned bindings is equivalent to extending
the incoming bindings and satisfying both endpoint equations. -/
theorem match_ports_exact {arena : PatternArena} {tape : source.SourceTape} {scope : ground.Scope} {nodes : Slice Node}
    {spell : Nat → Sym} {key : Nat → GTerm} {S : Sorts}
    (sourceAt : GroundCertificate.ScopeAt tape scope spell key S)
    {lhs rhs : Usize} {left right : Port} {a b : GTerm} {first second : Pat}
    (knownLeft : PatternAt tape spell arena lhs first)
    (knownRight : PatternAt tape spell arena rhs second)
    (leftAt : PortAt scope.input nodes spell key left a) (rightAt : PortAt scope.input nodes spell key right b)
    {bindings after : alloc.vec.Vec Binding} {env : Environment} {fuel leftFuel : Usize} {result : Option Bool}
    (atEnv : SpanBindings.At bindings env) (ground : BindingsGround scope.input nodes spell key env)
    (ran : span_match.match_ports scope.input nodes arena (lhs, left) (rhs, right) bindings fuel =
      .ok (result, after, leftFuel)) :
    leftFuel.val ≤ fuel.val ∧
      match result with
      | none => True
      | some false => ∀ σ, ¬ (Extends scope.input nodes spell key env σ ∧
          first.bind σ = a ∧ second.bind σ = b)
      | some true => ∃ final, SpanBindings.At after final ∧ BindingsGround scope.input nodes spell key final ∧
          ∀ σ, Extends scope.input nodes spell key final σ ↔ Extends scope.input nodes spell key env σ ∧
            first.bind σ = a ∧ second.bind σ = b := by
  obtain ⟨input, automaton⟩ := scope
  unfold span_match.match_ports at ran
  obtain ⟨stack1, pushedRight, rest⟩ := returnedBind ran
  obtain ⟨stack2, pushedLeft, executed⟩ := returnedBind rest
  have empty : StackAt (⟨alloc.vec.Vec.new (Option Task), 0#usize⟩ : Stack Task) [] := ⟨rfl, [], rfl⟩
  have stackAt := stack_push_sound (stack_push_sound empty pushedRight) pushedLeft
  have tasksAt := List.Forall₂.cons (TaskAt.matching knownLeft leftAt)
    (.cons (TaskAt.matching knownRight rightAt) .nil)
  have exactAt := loop_exact sourceAt stackAt tasksAt atEnv ground executed
  cases result with
  | none => exact exactAt
  | some answer => cases answer <;> simpa only [AnswerAt, Satisfies, and_true] using exactAt

end RwLogVerified.SpanEndpoints
