import RwLogVerified.FamilyGate
import RwLogVerified.FamilySpans
import RwLogVerified.RecurrenceMembership
import RwLogVerified.FamilyTableMembership
import RwLogVerified.PartialAdmission
import RwLogVerified.GroundAutomaton
import RwLogVerified.SpanEndpoints
import RwLogVerified.SpanGuards

/-! Ground membership over the native, shared family circuit. -/

namespace RwLogVerified.FamilyMembership

open Aeneas Aeneas.Std Result ControlFlow RwLog rwlog_certificate
open Runtime.Term (Node HeadAt TermAt head_unique read_spec)
open SourceCertificate (returnedBind StackAt stack_push_sound stack_pop_sound)
open FamilyCertificate (pairs recurrencePairs)
open family_membership

abbrev Spelling := Nat → Sym
abbrev Readback := Usize → GTerm

private def FamilyReady (tape : source.SourceTape) (scope : ground.Scope) (claim : family.FamilyClaim) : Prop :=
  (FamilyCertificate.CheckedPrefix scope claim .Accepted ∧
    tape.bodies.val = scope.input.bodies.val ∧ ∃ program root, SourceCertificate.SourceAt program root tape) ∨
  PartialAdmission.PartialAt scope claim

private theorem FamilyReady.table {tape : source.SourceTape} {scope : ground.Scope} {claim : family.FamilyClaim}
    (checked : FamilyReady tape scope claim) {snapshot : table.TableClaim} (held : claim.table = some snapshot) :
    TableScan.DerivationsAt scope snapshot := by
  rcases checked with exactAt | partialAt
  · exact (FamilyCertificate.checked_table exactAt.1 held).toDerivationsAt
  · obtain ⟨snapshotAt, actual, derivations, _, _⟩ := partialAt.table
    cases Option.some.inj (actual.symm.trans held)
    exact derivations

private theorem partial_is_table {scope : ground.Scope} {claim : family.FamilyClaim}
    (partialAt : PartialAdmission.PartialAt scope claim) {position : Nat} {entry : family.ClaimEntry}
    (found : claim.entries.val[position]? = some entry) : ∃ address, entry.node = .Table address := by
  rw [partialAt.entries] at found
  cases position with
  | zero =>
    have same : PartialAdmission.rootEntry scope.input.root = entry := by simpa using found
    subst entry
    exact ⟨_, rfl⟩
  | succ i => simp at found

private theorem FamilyReady.non_table {tape : source.SourceTape} {scope : ground.Scope} {claim : family.FamilyClaim}
    (checked : FamilyReady tape scope claim) {position : Nat} {entry : family.ClaimEntry}
    (found : claim.entries.val[position]? = some entry) (nonTable : ∀ address, entry.node ≠ .Table address) :
    FamilyCertificate.CheckedPrefix scope claim .Accepted := by
  rcases checked with exactAt | partialAt
  · exact exactAt.1
  · obtain ⟨address, tableNode⟩ := partial_is_table partialAt found
    exact (nonTable address tableNode).elim

private def portValue (key : Nat → GTerm) (terms : Readback) : Port → GTerm
  | .Key id => key id.val
  | .Term id => terms id

def PortAt (scope : ground.Scope) (nodes : Slice Node) (spell : Spelling)
    (key : Nat → GTerm) (terms : Readback) (port : Port) : Prop :=
  FamilyKeys.PortAt scope.input nodes spell key port (portValue key terms port)

private def PortsAt (scope : ground.Scope) (nodes : Slice Node) (spell : Spelling)
    (key : Nat → GTerm) (terms : Readback) (demand : Demand) : Prop :=
  PortAt scope nodes spell key terms demand.left ∧ PortAt scope nodes spell key terms demand.right

private def TypedAt (tape : source.SourceTape) (scope : ground.Scope) (claim : family.FamilyClaim)
    (id : Usize) : Prop :=
  (∀ entry, claim.entries.val[id.val]? = some entry → ∃ raw, SourceCertificate.ExprAt tape entry.instruction raw) ∨
  PartialAdmission.PartialAt scope claim

private def DemandAt (tape : source.SourceTape) (scope : ground.Scope) (claim : family.FamilyClaim)
    (nodes : Slice Node) (spell : Spelling) (key : Nat → GTerm) (terms : Readback) (demand : Demand) : Prop :=
  PortsAt scope nodes spell key terms demand ∧ TypedAt tape scope claim demand.family

private theorem FamilyReady.child {tape : source.SourceTape} {scope : ground.Scope} {claim : family.FamilyClaim}
    (checked : FamilyReady tape scope claim) (expressions : tape.expressions.val = scope.input.instructions.val)
    {parent child : Usize} {entry : family.ClaimEntry}
    (found : claim.entries.val[parent.val]? = some entry) (typed : TypedAt tape scope claim parent)
    (link : FamilyCertificate.CircuitChild child entry.node) : TypedAt tape scope claim child := by
  rcases typed with typed | lower
  · rcases checked with ⟨accepted, bodies, program, root, sourceAt⟩ | lower
    · obtain ⟨raw, parentAt⟩ := typed entry found
      obtain ⟨_, childEntry, childRaw, childAt, typedChild⟩ :=
        FamilyCertificate.checked_child_typed sourceAt expressions bodies accepted found parentAt link
      exact .inl fun other otherAt => ⟨childRaw, Option.some.inj (childAt.symm.trans otherAt) ▸ typedChild⟩
    · exact .inr lower
  · exact .inr lower

private def point (key : Nat → GTerm) (terms : Readback) (demand : Demand) : GTerm × GTerm :=
  (portValue key terms demand.left, portValue key terms demand.right)

private def member (tape : source.SourceTape) (M : Interp) (spell : Spelling) (key : Nat → GTerm) (terms : Readback)
    (claim : family.FamilyClaim) (demand : Demand) : Prop :=
  point key terms demand ∈ pairs tape M spell key claim.table claim.entries.val demand.family.val

private def operand (holds : Demand → Prop) (branch : Branch) (answer : Prop) : Prop :=
  if branch.decisive then answer ∨ holds branch.other else answer ∧ holds branch.other

private def meaning (holds : Demand → Prop) : Step → Prop
  | .Descend demand => holds demand
  | .Test first branch => operand holds branch (holds first)
  | .Value b => b = true

private def Readable (valid : Demand → Prop) : Step → Prop
  | .Descend demand => valid demand
  | .Test first branch => valid first ∧ valid branch.other
  | .Value _ => True

private def continuation (holds : Demand → Prop) : List Branch → Prop → Prop
  | [], answer => answer
  | branch :: rest, answer => continuation holds rest (operand holds branch answer)

private theorem same_symbol {spell : Spelling} (separate : Function.Injective spell) {a b : Usize} :
    a = b ↔ spell a.val = spell b.val :=
  ⟨fun same => congrArg (fun i : Usize => spell i.val) same,
   fun same => UScalar.eq_of_val_eq (separate same)⟩

private theorem atom_exact {nodes : Slice Node} {spell : Spelling} {terms : Readback}
    {scope : ground.Scope} {tape : source.SourceTape} {key : Nat → GTerm} {S : Sorts}
    {port : Port} {out : Option Usize} (groundAt : GroundCertificate.ScopeAt tape scope spell key S)
    (atPort : PortAt scope nodes spell key terms port) (ran : atom scope.input nodes port = .ok (some out)) :
    ∀ code, out = some code ↔ portValue key terms port = .sym (spell code.val) := by
  cases port with
  | Key id =>
    have ground := (groundAt.keys id.val).mp atPort.1
    cases found : key id.val with
    | var impossible => exact impossible.elim
    | sym label =>
      rw [found] at ground
      cases ground with
      | sym read =>
        have actual : source_index.node_at scope.input.terms.deref id = .ok (some (.Sym _)) :=
          RecurrenceMembership.source_node_sym (by simpa only [Runtime.Term.deref_list] using read)
        simp only [atom, actual, bind_ok] at ran
        obtain rfl := Option.some.inj (Result.ok_injective ran)
        intro code
        simp [portValue, found, same_symbol groundAt.distinct]
    | app left right =>
      rw [found] at ground
      cases ground with
      | app read leftBefore rightBefore _ _ =>
        have actual : source_index.node_at scope.input.terms.deref id = .ok (some (.App _ _)) :=
          RecurrenceMembership.source_node_app (by simpa only [Runtime.Term.deref_list] using read) leftBefore rightBefore
        simp only [atom, actual, bind_ok] at ran
        obtain rfl := Option.some.inj (Result.ok_injective ran)
        simp [portValue, found]
  | Term id =>
    change TermAt nodes spell 0 ⟨id, 0#usize⟩ ((terms id).rename (Empty.elim : Empty → Nat)) at atPort
    unfold atom at ran
    obtain ⟨read, inspected, tail⟩ := returnedBind ran
    have root := read_spec nodes ⟨id, 0#usize⟩ 0#usize
    rw [inspected, WP.spec_ok] at root
    cases found : terms id with
    | var impossible => exact impossible.elim
    | sym label =>
      rw [found] at atPort
      change TermAt nodes spell 0 ⟨id, 0#usize⟩ (.sym label) at atPort
      cases atPort with
      | @sym _ actual expected =>
        have distinctRead : read = .Ok (.Sym actual) := by
          cases read with
          | Err failure =>
            cases failure
            · exact (root ⟨_, expected⟩).elim
            · exact root.elim
          | Ok observed => exact congrArg core.result.Result.Ok (head_unique root expected)
        rw [distinctRead] at tail
        obtain rfl := Option.some.inj (Result.ok_injective tail)
        intro code
        simpa only [Option.some.injEq, Term.sym.injEq, portValue, found] using
          (@same_symbol spell groundAt.distinct actual code)
    | app left right =>
      rw [found] at atPort
      cases atPort with
      | @app _ f a _ _ expected _ _ =>
        have distinctRead : read = .Ok (.App f a) := by
          cases read with
          | Err failure =>
            cases failure
            · exact (root ⟨_, expected⟩).elim
            · exact root.elim
          | Ok observed => exact congrArg core.result.Result.Ok (head_unique root expected)
        rw [distinctRead] at tail
        obtain rfl := Option.some.inj (Result.ok_injective tail)
        simp [portValue, found]


private theorem atoms_equal_exact {atom : Option Usize} {code : Usize} {out : Bool}
    (ran : atoms_equal atom code = .ok out) : out = true ↔ atom = some code := by
  cases atom with
  | none => simp_all [atoms_equal]
  | some actual =>
    have confirmed : decide (actual = code) = out := Result.ok_injective ran
    rw [← confirmed]
    simp

private theorem reserved {fuel right reads budget remaining : Usize}
    (ran : reserve fuel right reads = .ok (some budget, remaining)) :
    budget.val = 2 * right.val + reads.val ∧ remaining.val ≤ fuel.val := by
  simp only [reserve, lift, bind_ok] at ran
  cases mulAt : Usize.checked_mul right 2#usize with
  | none => simp [mulAt] at ran
  | some doubled =>
    simp only [mulAt] at ran
    cases addAt : Usize.checked_add doubled reads with
    | none => simp [addAt] at ran
    | some bound =>
      simp only [addAt] at ran
      cases subAt : Usize.checked_sub fuel bound with
      | none => simp [subAt] at ran
      | some rest =>
        simp only [subAt] at ran
        obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective ran)
        obtain rfl := Option.some.inj same
        have doubledAt := Usize.checked_mul_bv_spec right 2#usize
        have boundAt := Usize.checked_add_bv_spec doubled reads
        have restAt := Usize.checked_sub_bv_spec fuel bound
        rw [mulAt] at doubledAt
        rw [addAt] at boundAt
        rw [subAt] at restAt
        constructor <;> scalar_tac

private theorem decided_at {verdict : recurrence.Membership} {out : Bool}
    (ran : decided verdict = .ok (some out)) :
    (out = true ↔ verdict = .Member) ∧ (verdict = .Member ∨ verdict = .Outside) := by
  cases verdict <;> simp_all [decided]

private theorem term_recurrence {nodes : Slice Node} {spell : Spelling} {terms : Readback}
    {scope : ground.Scope} {key : Nat → GTerm}
    {index left right fuel remaining : Usize} {summary : recurrence.RecurrenceClaim} {out : Bool}
    (apart : Function.Injective spell)
    (leftAt : PortAt scope nodes spell key terms (.Term left)) (rightAt : PortAt scope nodes spell key terms (.Term right))
    (ran : recurrence_member scope.input nodes ⟨index, .Term left, .Term right⟩ summary fuel =
      .ok (some out, remaining)) :
    remaining.val ≤ fuel.val ∧ (out = true ↔ (terms left, terms right) ∈ recurrencePairs spell summary) := by
  simp only [recurrence_member] at ran
  obtain ⟨⟨bound, after⟩, allocated, rest⟩ := returnedBind ran
  cases bound with
  | none => simp at rest
  | some budget =>
    obtain ⟨verdict, tested, last⟩ := returnedBind rest
    obtain ⟨result, decoded, same⟩ := returnedBind last
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective same)
    obtain ⟨reads, budgetAt⟩ := reserved allocated
    have view := RecurrenceMembership.contains_ground (pair := (terms left, terms right))
      leftAt rightAt apart summary budget (by scalar_tac)
    rw [tested, WP.spec_ok] at view
    exact ⟨budgetAt, (decided_at decoded).1.trans view.1⟩

private theorem recurrence_tail {nodes : Slice Node} {spell : Spelling} {terms : Readback}
    {scope : ground.Scope} {tape : source.SourceTape} {key : Nat → GTerm} {S : Sorts}
    {demand : Demand} {fuel remaining : Usize} {summary : recurrence.RecurrenceClaim} {out : Bool}
    (groundAt : GroundCertificate.ScopeAt tape scope spell key S)
    (ports : PortsAt scope nodes spell key terms demand)
    (ran : (do
      let left ← atom scope.input nodes demand.left
      match left with
      | none => ok (none, fuel)
      | some left =>
        let equal ← atoms_equal left summary.zero
        if equal then
          let (port, term) ←
            match demand.right with
            | .Term term => ok (Port.Term term, term)
            | .Key key => ok (Port.Key key, key)
          let (bound, remaining) ← reserve fuel term 1#usize
          match bound with
          | none => ok (none, remaining)
          | some budget =>
            match port with
            | .Term _ =>
              let answer ← recurrence.contains_right (.External nodes) term summary budget
              let read ← decided answer
              ok (read, remaining)
            | .Key _ =>
              let answer ← recurrence.contains_right (.Source scope.input.terms.deref) term summary budget
              let read ← decided answer
              ok (read, remaining)
        else ok (some false, fuel)) = .ok (some out, remaining)) :
    remaining.val ≤ fuel.val ∧ (out = true ↔ point key terms demand ∈ recurrencePairs spell summary) := by
  unfold recurrencePairs
  rw [RwLog.Optimized.Recurrence.pairs_one]
  change remaining.val ≤ fuel.val ∧ (out = true ↔
    portValue key terms demand.left = .sym (spell summary.zero.val) ∧
      ∃ n, portValue key terms demand.right = RwLog.Optimized.Recurrence.tower
        (spell summary.successor.val) n (.sym (spell summary.zero.val)))
  obtain ⟨observed, leftRead, rest⟩ := returnedBind ran
  cases observed with
  | none => simp at rest
  | some left =>
    obtain ⟨verdict, inspected, tail⟩ := returnedBind rest
    have correct := (atoms_equal_exact inspected).trans (atom_exact groundAt ports.1 leftRead summary.zero)
    cases verdict with
    | false =>
      obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective tail)
      obtain rfl := Option.some.inj same
      exact ⟨Nat.le_refl _, by simp [← correct]⟩
    | true =>
      have lhs := correct.mp rfl
      rw [lhs]
      simp only [eq_self, true_and]
      have atTerm := ports.2
      cases port : demand.right with
      | Key handle | Term handle =>
        all_goals
          simp only [ite_true, port] at tail
          obtain ⟨selected, returnedPort, tail⟩ := returnedBind tail
          obtain rfl := (Result.ok_injective returnedPort).symm
          obtain ⟨⟨trial, after⟩, planned, read⟩ := returnedBind tail
          cases trial with
          | none => simp at read
          | some budget =>
            obtain ⟨answer, tested, finish⟩ := returnedBind read
            obtain ⟨result, checked, returned⟩ := returnedBind finish
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
            rw [port] at atTerm
            obtain ⟨correct, present⟩ := decided_at checked
            refine ⟨(reserved planned).2, ?_⟩
            first
            | have meaning := RecurrenceMembership.contains_right_ground atTerm groundAt.distinct summary budget
              rw [tested, WP.spec_ok] at meaning
              simpa only [port, portValue] using correct.trans (meaning present)
            | have atKey := (groundAt.keys handle.val).mp atTerm.1
              have meaning := RecurrenceMembership.contains_right_source_ground
                (records := scope.input.terms.deref)
                (by simpa only [Runtime.Term.deref_list] using atKey) groundAt.distinct summary budget
              change recurrence.contains_right (.Source scope.input.terms.deref) handle summary budget = .ok answer at tested
              rw [tested, WP.spec_ok] at meaning
              simpa only [port, portValue] using correct.trans (meaning present)

private theorem recurrence_exact {nodes : Slice Node} {spell : Spelling} {terms : Readback}
    {scope : ground.Scope} {tape : source.SourceTape} {key : Nat → GTerm} {S : Sorts}
    {demand : Demand} {fuel remaining : Usize} {summary : recurrence.RecurrenceClaim} {out : Bool}
    (groundAt : GroundCertificate.ScopeAt tape scope spell key S)
    (ports : PortsAt scope nodes spell key terms demand)
    (ran : recurrence_member scope.input nodes demand summary fuel = .ok (some out, remaining)) :
    remaining.val ≤ fuel.val ∧ (out = true ↔ point key terms demand ∈ recurrencePairs spell summary) := by
  rcases demand with ⟨index, a, b⟩
  cases a <;> cases b
  · exact term_recurrence groundAt.distinct ports.1 ports.2 ran
  all_goals exact recurrence_tail groundAt ports ran

private theorem nested_at {parent childDemand : Demand} {child : Usize} {left right : Port}
    (ran : nested parent child left right = .ok (some childDemand)) :
    child.val < parent.family.val ∧ childDemand = ⟨child, left, right⟩ := by
  unfold nested at ran
  dsimp only at ran
  split at ran
  · rename_i before
    exact ⟨before, (Option.some.inj (Result.ok_injective ran)).symm⟩
  · simp at ran

private theorem combined_at {parent : Demand} {l r : Usize} {inner : Port × Port}
    {decisive : Bool} {out : Step}
    (ran : combine parent (l, r) inner decisive = .ok (some out)) :
    l.val < parent.family.val ∧ r.val < parent.family.val ∧
      out = .Test ⟨l, parent.left, inner.1⟩ ⟨⟨r, inner.2, parent.right⟩, decisive⟩ := by
  unfold combine at ran
  obtain ⟨first, left, rest⟩ := returnedBind ran
  cases first with
  | none => simp at rest
  | some a =>
    obtain ⟨second, right, finished⟩ := returnedBind rest
    cases second with
    | none => simp at finished
    | some b =>
      obtain ⟨lAt, rfl⟩ := nested_at left
      obtain ⟨rAt, rfl⟩ := nested_at right
      exact ⟨lAt, rAt, (Option.some.inj (Result.ok_injective finished)).symm⟩

private theorem read_span {tape : source.SourceTape} {id left right : Usize} {guards : source.Window}
    {expr : SourceCertificate.RawExpr}
    (typed : SourceCertificate.ExprAt tape id expr)
    (read : tape.expressions.val[id.val]? = some (.Span left right guards)) :
    ∃ span, SourceCertificate.ExprAt tape id (.Span span) ∧ SourceCertificate.SpanAt tape span left right guards := by
  cases typed with
  | span stored shape =>
    cases Option.some.inj (stored.symm.trans read)
    exact ⟨_, .span stored shape, shape⟩
  | zero stored | or stored _ _ _ _ | and stored _ _ _ _ | seq stored _ _ _ _
  | conv stored _ _ | call stored _ _ =>
    cases Option.some.inj (stored.symm.trans read)

private theorem span_exact {nodes : Slice Node} {spell : Spelling}
    {scope : ground.Scope} {tape : source.SourceTape} {key : Nat → GTerm} {S : Sorts}
    {instruction lhs rhs : Usize} {window : source.Window} {span : SourceCertificate.RawSpan}
    {left right : Port} {a b : GTerm} {fuel remaining : Usize} {out : Bool}
    (groundAt : GroundCertificate.ScopeAt tape scope spell key S)
    (machineAt : GroundAutomaton.AutomatonAt tape scope.automaton spell S)
    (read : scope.input.instructions.val[instruction.val]? = some (.Span lhs rhs window))
    (typed : SourceCertificate.SpanAt tape span lhs rhs window)
    (first : FamilyKeys.PortAt scope.input nodes spell key left a)
    (second : FamilyKeys.PortAt scope.input nodes spell key right b)
    (ran : span_match.contains scope nodes instruction left right fuel = .ok (some out, remaining)) :
    remaining.val ≤ fuel.val ∧ (out = true ↔ (a, b) ∈ (SourceCertificate.sourceSpan span).denAt S.interp) := by
  simp only [span_match.contains, TableScan.read_vec, bind_ok, read] at ran
  obtain ⟨cell, empty, initialized⟩ := returnedBind ran
  obtain ⟨bindings, pushed, matched⟩ := returnedBind initialized
  obtain ⟨⟨answer, after, leftFuel⟩, calculated, rest⟩ := returnedBind matched
  have initial := SpanBindings.initial empty pushed
  have vacant : SpanEndpoints.BindingsGround scope.input nodes spell key (fun _ => none) := by
    intro slot port absent
    simp at absent
  obtain ⟨leftover, matching⟩ :=
    SpanEndpoints.match_ports_exact groundAt
      (.source (Runtime.Term.deref_list _ |>.trans groundAt.terms.symm) typed.lhs)
      (.source (Runtime.Term.deref_list _ |>.trans groundAt.terms.symm) typed.rhs)
      first second initial vacant calculated
  cases answer with
  | none => simp at rest
  | some answer =>
    cases answer with
    | false =>
      obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective rest)
      obtain rfl := Option.some.inj same
      refine ⟨leftover, ?_⟩
      constructor
      · intro impossible
        cases impossible
      · rintro ⟨σ, l, r, _⟩
        exact (matching σ ⟨by intro _ _ h; simp at h, l.symm, r.symm⟩).elim
    | true =>
      obtain ⟨⟨accepted, final, balance⟩, guarded, result⟩ := returnedBind rest
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective result)
      obtain ⟨environment, atEnv, groundEnv, exactEndpoints⟩ := matching
      obtain ⟨σ, valuation⟩ := SpanEndpoints.extends_exists groundEnv
      have ⟨budget, correct⟩ :=
        SpanGuards.guards_exact groundAt machineAt typed atEnv valuation guarded
      refine ⟨budget.trans leftover, ⟨?_, ?_⟩⟩
      · intro trueAt
        obtain ⟨_, l, r⟩ := (exactEndpoints σ).mp valuation
        exact ⟨σ, l.symm, r.symm, correct.mp trueAt⟩
      · rintro ⟨witness, l, r, holds⟩
        have extended := (exactEndpoints witness).mpr ⟨by intro _ _ h; simp at h, l.symm, r.symm⟩
        exact (SpanGuards.guards_exact groundAt machineAt typed atEnv extended guarded).2.mpr holds

private theorem generated_exact {nodes : Slice Node} {spell : Spelling}
    {scope : ground.Scope} {tape : source.SourceTape} {key : Nat → GTerm} {S : Sorts}
    {arena : family_spans.SpanArena} {row : machine.Row} {span : Span}
    {left right : Port} {a b : GTerm} {fuel remaining : Usize} {out : Bool}
    (groundAt : GroundCertificate.ScopeAt tape scope spell key S)
    (machineAt : GroundAutomaton.AutomatonAt tape scope.automaton spell S)
    (typed : DirectReference.RowSpanAt arena.nodes.deref spell arena.guards.val row span)
    (first : FamilyKeys.PortAt scope.input nodes spell key left a)
    (second : FamilyKeys.PortAt scope.input nodes spell key right b)
    (ran : span_match.contains_generated scope nodes arena row left right fuel = .ok (some out, remaining)) :
    remaining.val ≤ fuel.val ∧ (out = true ↔ (a, b) ∈ span.denAt S.interp) := by
  unfold span_match.contains_generated at ran
  obtain ⟨cell, empty, initialized⟩ := returnedBind ran
  obtain ⟨bindings, pushed, matched⟩ := returnedBind initialized
  obtain ⟨⟨answer, after, leftFuel⟩, calculated, rest⟩ := returnedBind matched
  have initial := SpanBindings.initial empty pushed
  have vacant : SpanEndpoints.BindingsGround scope.input nodes spell key (fun _ => none) := by
    intro slot port absent
    simp at absent
  obtain ⟨leftover, matching⟩ := SpanEndpoints.match_ports_exact groundAt
    (.generated typed.left) (.generated typed.right) first second initial vacant calculated
  cases answer with
  | none => simp at rest
  | some answer =>
    cases answer with
    | false =>
      obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective rest)
      obtain rfl := Option.some.inj same
      refine ⟨leftover, ?_⟩
      constructor
      · intro impossible
        cases impossible
      · rintro ⟨σ, l, r, _⟩
        exact (matching σ ⟨by intro _ _ h; simp at h, l.symm, r.symm⟩).elim
    | true =>
      obtain ⟨⟨accepted, final, balance⟩, guarded, result⟩ := returnedBind rest
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective result)
      obtain ⟨environment, atEnv, groundEnv, exactEndpoints⟩ := matching
      obtain ⟨σ, valuation⟩ := SpanEndpoints.extends_exists groundEnv
      have windowAt : SpanGuards.WindowAt (.Generated arena.nodes.deref) tape spell arena.guards.deref
          ⟨row.first_guard, row.end_guard⟩ span.c := by
        refine ⟨typed.guardCount, by simpa only [Runtime.Term.deref_list] using typed.guardBound, ?_⟩
        intro i pat expected
        obtain ⟨id, stored, term⟩ := typed.guardAt i pat expected
        exact ⟨id, by simpa only [Runtime.Term.deref_list] using stored, .generated term⟩
      obtain ⟨budget, correct⟩ := SpanGuards.window_exact groundAt machineAt windowAt atEnv valuation guarded
      refine ⟨budget.trans leftover, ⟨?_, ?_⟩⟩
      · intro trueAt
        obtain ⟨_, l, r⟩ := (exactEndpoints σ).mp valuation
        exact ⟨σ, l.symm, r.symm, correct.mp trueAt⟩
      · rintro ⟨witness, l, r, holds⟩
        have extended := (exactEndpoints witness).mpr ⟨by intro _ _ h; simp at h, l.symm, r.symm⟩
        exact (SpanGuards.window_exact groundAt machineAt windowAt atEnv extended guarded).2.mpr holds

private theorem step_exact {nodes : Slice Node} {spell : Spelling} {terms : Readback}
    {scope : ground.Scope} {tape : source.SourceTape} {key : Nat → GTerm} {S : Sorts}
    {claim : family.FamilyClaim} {demand : Demand} {fuel remaining : Usize} {out : Step}
    {cache after : alloc.vec.Vec Resolution}
    (groundAt : GroundCertificate.ScopeAt tape scope spell key S) (index : FamilyKeys.IndexAt scope.input)
    (checked : FamilyReady tape scope claim)
    (sorts : GroundAutomaton.AutomatonAt tape scope.automaton spell S ∨ PartialAdmission.PartialAt scope claim)
    (compiled : FamilySpans.CompiledRowsAt tape S.interp spell key claim ∨ PartialAdmission.PartialAt scope claim)
    (readyDemand : DemandAt tape scope claim nodes spell key terms demand)
    (cached : FamilyKeys.CacheAt scope.input nodes spell cache.val)
    (ran : step scope claim nodes demand cache fuel = .ok (some out, after, remaining)) :
    remaining.val ≤ fuel.val ∧ FamilyKeys.CacheAt scope.input nodes spell after.val ∧
      Readable (DemandAt tape scope claim nodes spell key terms) out ∧
      (meaning (member tape S.interp spell key terms claim) out ↔ member tape S.interp spell key terms claim demand) := by
  obtain ⟨ports, typed⟩ := readyDemand
  simp only [step, TableScan.read_vec, bind_ok] at ran
  cases found : claim.entries.val[demand.family.val]? with
  | none => simp [found] at ran
  | some entry =>
    have childTyped {child : Usize} (link : FamilyCertificate.CircuitChild child entry.node) :
        TypedAt tape scope claim child :=
      checked.child groundAt.expressions found typed link
    simp only [found] at ran
    cases node : entry.node with
    | Empty =>
      simp only [node] at ran
      obtain ⟨same, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ran)
      obtain rfl := Option.some.inj same
      exact ⟨Nat.le_refl _, cached, trivial, by simp only [member, pairs, found, node, meaning]; simp⟩
    | Pair a b =>
      simp only [node] at ran
      obtain ⟨⟨l, nextCache, nextFuel⟩, lhs, more⟩ := returnedBind ran
      cases l with
      | none => simp at more
      | some left =>
        obtain ⟨partialCache, _, inBudget, actualLeft⟩ :=
          FamilyKeys.ground_key_exact index groundAt ports.1 cached lhs
        obtain ⟨⟨r, finalCache, finalFuel⟩, rhs, rest⟩ := returnedBind more
        cases r with
        | none => simp at rest
        | some right =>
          obtain ⟨settledCache, _, moreBudget, actualRight⟩ :=
            FamilyKeys.ground_key_exact index groundAt ports.2 partialCache rhs
          have exactAt := checked.non_table found (by intro address; simp [node])
          obtain ⟨firstValid, secondValid⟩ := FamilyCertificate.pair_ground exactAt found node
          obtain ⟨le, eqLeft, tail⟩ := returnedBind rest
          have leftAt := (atoms_equal_exact eqLeft).trans
            (FamilyTableMembership.matches_key groundAt actualLeft firstValid)
          cases le with
          | false =>
            obtain ⟨same, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective tail)
            obtain rfl := Option.some.inj same
            exact ⟨moreBudget.trans inBudget, settledCache, trivial, by
              simp only [member, pairs, found, node, meaning, point, Set.mem_singleton_iff, Prod.mk.injEq]
              simp [← leftAt]⟩
          | true =>
            obtain ⟨re, eqRight, finish⟩ := returnedBind tail
            obtain ⟨same, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
            obtain rfl := Option.some.inj same
            have rightAt := (atoms_equal_exact eqRight).trans
              (FamilyTableMembership.matches_key groundAt actualRight secondValid)
            exact ⟨moreBudget.trans inBudget, settledCache, trivial, by
              simp only [member, pairs, found, node, meaning, point, Set.mem_singleton_iff, Prod.mk.injEq]
              simpa only [leftAt.mp rfl, true_and] using rightAt⟩
    | Span address =>
      simp only [node] at ran
      obtain ⟨⟨candidate, next⟩, tested, returned⟩ := returnedBind ran
      cases candidate with
      | none => simp at returned
      | some value =>
        obtain ⟨same, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
        obtain rfl := Option.some.inj same
        have notPartial : ¬ PartialAdmission.PartialAt scope claim := by
          intro partialAt
          obtain ⟨other, tableNode⟩ := partial_is_table partialAt found
          simp [node] at tableNode
        have typedAt := typed.resolve_right notPartial
        have machineAt := sorts.resolve_right notPartial
        have exactAt := checked.non_table found (by intro other; simp [node])
        obtain ⟨sameAddress, lhs, rhs, window, sourceRead⟩ := FamilyCertificate.span_source exactAt found node
        obtain ⟨_, sourceTyped⟩ := typedAt entry found
        rw [← sameAddress] at sourceTyped
        obtain ⟨span, typedExpr, shape⟩ := read_span sourceTyped (groundAt.expressions.symm ▸ sourceRead)
        obtain ⟨budget, correct⟩ := span_exact groundAt machineAt sourceRead shape ports.1 ports.2 tested
        refine ⟨budget, cached, trivial, ?_⟩
        simpa only [member, pairs, found, node, point, meaning, FamilyCertificate.span_pairs_exact spell typedExpr]
          using correct
    | Recurrence summary zero =>
      simp only [node] at ran
      obtain ⟨⟨candidate, next⟩, tested, returned⟩ := returnedBind ran
      cases candidate with
      | none => simp at returned
      | some value =>
        obtain ⟨same, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
        obtain rfl := Option.some.inj same
        obtain ⟨left, truth⟩ := recurrence_exact groundAt ports tested
        have exactAt := checked.non_table found (by intro address; simp [node])
        obtain ⟨_, zeroAt⟩ := FamilyCertificate.recurrence_key groundAt exactAt found node
        exact ⟨left, cached, trivial, by
          simpa only [member, pairs, found, node, meaning, zeroAt, FamilyCertificate.recurrenceAt_symbol] using truth⟩
    | Table address =>
      simp only [node] at ran
      obtain ⟨⟨candidate, nextCache, nextFuel⟩, tested, returned⟩ := returnedBind ran
      cases candidate with
      | none => simp at returned
      | some value =>
        obtain ⟨same, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
        obtain rfl := Option.some.inj same
        obtain ⟨newCache, _, budget, exactTable⟩ :=
          FamilyTableMembership.table_exact index groundAt (fun _ held => checked.table held)
            ports.1 ports.2 cached tested
        exact ⟨budget, newCache, trivial, by
          cases held : claim.table <;>
            simpa only [member, pairs, found, node, meaning, held, point] using exactTable value rfl⟩
    | Alias child | Converse child =>
      all_goals
        simp only [node] at ran
        obtain ⟨candidate, tested, returned⟩ := returnedBind ran
        cases candidate with
        | none => simp at returned
        | some next =>
          obtain ⟨same, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
          obtain rfl := Option.some.inj same
          obtain ⟨prior, rfl⟩ := nested_at tested
          refine ⟨Nat.le_refl _, cached, ?_, ?_⟩
          · have reachable := childTyped (child := child) (by simp [node, FamilyCertificate.CircuitChild])
            first | exact ⟨ports, reachable⟩ | exact ⟨⟨ports.2, ports.1⟩, reachable⟩
          · simp only [meaning, member]
            conv_rhs => rw [pairs, found]
            simp [node, prior, point, PRel.inv]
    | Union a b | Meet a b =>
      all_goals
        simp only [node] at ran
        obtain ⟨candidate, tested, returned⟩ := returnedBind ran
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
        obtain ⟨leftAt, rightAt, rfl⟩ := combined_at tested
        refine ⟨Nat.le_refl _, cached, ?_, ?_⟩
        · have first := childTyped (child := a) (by simp [node, FamilyCertificate.CircuitChild])
          have second := childTyped (child := b) (by simp [node, FamilyCertificate.CircuitChild])
          exact ⟨⟨ports, first⟩, ⟨ports, second⟩⟩
        · simp only [meaning, member, operand]
          conv_rhs => rw [pairs, found]
          simp [node, leftAt, rightAt, point, portValue]
    | Join a b middle =>
      cases middle with
      | none =>
        simp only [node] at ran
        rcases compiled with exactRows | partialAt
        · cases actual : claim.arena with
          | none => simp [actual] at ran
          | some arena =>
            simp only [actual] at ran
            obtain ⟨candidate, loaded, observed⟩ := returnedBind ran
            cases candidate with
            | none => simp at observed
            | some row =>
              obtain ⟨⟨candidate, leftFuel⟩, matched, finished⟩ := returnedBind observed
              cases candidate with
              | none => simp at finished
              | some value =>
                obtain ⟨same, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finished)
                obtain rfl := Option.some.inj same
                rcases typed with ready | partialAt
                · obtain ⟨_, source⟩ := ready entry found
                  obtain ⟨dense, represented, agrees⟩ := exactRows actual loaded found source
                  have machineAt : GroundAutomaton.AutomatonAt tape scope.automaton spell S := by
                    rcases sorts with machineAt | partialAt
                    · exact machineAt
                    · obtain ⟨address, tableNode⟩ := partial_is_table partialAt found
                      simp [node] at tableNode
                  obtain ⟨budget, truth⟩ := generated_exact groundAt machineAt represented ports.1 ports.2 matched
                  refine ⟨budget, cached, trivial, ?_⟩
                  exact truth.trans (Set.ext_iff.mp agrees _)
                · obtain ⟨address, tableNode⟩ := partial_is_table partialAt found
                  simp [node] at tableNode
        · obtain ⟨address, tableNode⟩ := partial_is_table partialAt found
          simp [node] at tableNode
      | some middle =>
        simp only [node] at ran
        obtain ⟨candidate, tested, returned⟩ := returnedBind ran
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
        obtain ⟨leftAt, rightAt, rfl⟩ := combined_at tested
        refine ⟨Nat.le_refl _, cached, ?_, ?_⟩
        · have first := childTyped (child := a) (by simp [node, FamilyCertificate.CircuitChild])
          have second := childTyped (child := b) (by simp [node, FamilyCertificate.CircuitChild])
          have exactAt := checked.non_table found (by intro address; simp [node])
          have groundMiddle := FamilyCertificate.join_ground groundAt exactAt found node
          exact ⟨⟨⟨ports.1, ⟨groundMiddle, rfl⟩⟩, first⟩,
            ⟨⟨⟨groundMiddle, rfl⟩, ports.2⟩, second⟩⟩
        · simp only [meaning, member, operand]
          conv_rhs => rw [pairs, found]
          simp [node, leftAt, rightAt, point, portValue]


private theorem continuation_congr (holds : Demand → Prop) (trail : List Branch)
    {left right : Prop} (same : left ↔ right) :
    continuation holds trail left ↔ continuation holds trail right := by
  rw [propext same]

private theorem follow_exact {holds valid : Demand → Prop} {value : Bool}
    {stack resumed : rwlog_graph.lowering.Stack Branch} {trail : List Branch}
    {next : Option Demand} (frames : StackAt stack trail)
    (ports : ∀ frame ∈ trail, valid frame.other)
    (ran : follow stack value = .ok (next, resumed)) :
    match next with
    | none => continuation holds trail (value = true) ↔ value = true
    | some demand => ∃ more, StackAt resumed more ∧ (∀ frame ∈ more, valid frame.other) ∧
        valid demand ∧
        (continuation holds trail (value = true) ↔ continuation holds more (holds demand)) := by
  induction trail generalizing stack with
  | nil =>
    unfold follow follow_loop at ran
    rw [loop.eq_1] at ran
    obtain ⟨tick, step, finish⟩ := returnedBind ran
    unfold follow_loop.body at step
    obtain ⟨⟨branch, rest⟩, taken, returned⟩ := returnedBind step
    have first := (stack_pop_sound frames taken).1
    subst branch
    obtain rfl := (Result.ok_injective returned).symm
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective finish)
    rfl
  | cons top tail ih =>
    unfold follow follow_loop at ran
    rw [loop.eq_1] at ran
    obtain ⟨tick, step, finish⟩ := returnedBind ran
    unfold follow_loop.body at step
    obtain ⟨⟨branch, rest⟩, taken, returned⟩ := returnedBind step
    obtain ⟨first, tailAt⟩ := stack_pop_sound frames taken
    subst branch
    have tailPorts : ∀ frame ∈ tail, valid frame.other :=
      fun frame h => ports frame (List.mem_cons_of_mem _ h)
    have topPorts := ports top List.mem_cons_self
    simp only [List.tail_cons] at tailAt
    change (if top.decisive != value then ok (done (some top.other, rest)) else
      ok (cont rest)) = .ok tick at returned
    split at returned
    · rename_i different
      obtain rfl := (Result.ok_injective returned).symm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
      refine ⟨tail, tailAt, tailPorts, topPorts, continuation_congr holds tail ?_⟩
      cases top with
      | mk other decisive => cases decisive <;> cases value <;> simp_all [operand]
    · rename_i same
      obtain rfl := (Result.ok_injective returned).symm
      have absorbed : operand holds top (value = true) ↔ value = true := by
        cases top with
        | mk other decisive => cases decisive <;> cases value <;> simp_all [operand]
      have exactTail := ih tailAt tailPorts finish
      have fold := continuation_congr holds tail absorbed
      cases next with
      | none => exact fold.trans exactTail
      | some demand =>
        obtain ⟨more, framesAt, restPorts, ready, equal⟩ := exactTail
        exact ⟨more, framesAt, restPorts, ready, fold.trans equal⟩

private theorem loop_exact {nodes : Slice Node} {spell : Spelling} {terms : Readback}
    {scope : ground.Scope} {tape : source.SourceTape} {key : Nat → GTerm} {S : Sorts}
    {claim : family.FamilyClaim} {fuel : Usize} {demand : Demand}
    {stack : rwlog_graph.lowering.Stack Branch} {trail : List Branch} {out : Bool}
    {cache : alloc.vec.Vec Resolution}
    (groundAt : GroundCertificate.ScopeAt tape scope spell key S) (index : FamilyKeys.IndexAt scope.input)
    (checked : FamilyReady tape scope claim)
    (sorts : GroundAutomaton.AutomatonAt tape scope.automaton spell S ∨ PartialAdmission.PartialAt scope claim)
    (compiled : FamilySpans.CompiledRowsAt tape S.interp spell key claim ∨ PartialAdmission.PartialAt scope claim)
    (atDemand : DemandAt tape scope claim nodes spell key terms demand)
    (frames : StackAt stack trail)
    (ports : ∀ frame ∈ trail, DemandAt tape scope claim nodes spell key terms frame.other)
    (cached : FamilyKeys.CacheAt scope.input nodes spell cache.val)
    (ran : contains_loop scope.input scope.automaton claim nodes fuel demand stack cache = .ok (some out)) :
    out = true ↔ continuation (member tape S.interp spell key terms claim) trail (member tape S.interp spell key terms claim demand) := by
  generalize fuelAt : fuel.val = credits
  induction credits using Nat.strong_induction_on generalizing fuel demand stack trail cache with
  | h credits ih =>
    unfold contains_loop at ran
    rw [loop.eq_1] at ran
    obtain ⟨result, tick, suffix⟩ := returnedBind ran
    change contains_loop.body scope.input scope.automaton claim nodes fuel demand stack cache = .ok result at tick
    simp only [contains_loop.body, lift, bind_ok] at tick
    cases cut : Usize.checked_sub fuel 1#usize with
    | none =>
      simp only [cut] at tick
      obtain rfl := (Result.ok_injective tick).symm
      simp at suffix
    | some rest =>
      simp only [cut] at tick
      obtain ⟨⟨state, newCache, balance⟩, stepped, waiting⟩ := returnedBind tick
      cases state with
      | none =>
        obtain rfl := (Result.ok_injective waiting).symm
        simp at suffix
      | some next =>
        obtain ⟨budget, nextCache, ready, exactAt⟩ := step_exact groundAt index checked sorts compiled atDemand cached stepped
        have spend := Usize.checked_sub_bv_spec fuel 1#usize
        rw [cut] at spend
        have decreases : balance.val < credits := by scalar_tac
        have relates := continuation_congr (member tape S.interp spell key terms claim) trail exactAt
        cases next with
        | Descend child =>
          obtain rfl := (Result.ok_injective waiting).symm
          exact (ih balance.val decreases ready frames ports nextCache suffix rfl).trans relates
        | Test child branch =>
          obtain ⟨more, saved, continued⟩ := returnedBind waiting
          obtain rfl := (Result.ok_injective continued).symm
          refine (ih balance.val decreases ready.1 (stack_push_sound frames saved) ?_ nextCache suffix rfl).trans relates
          intro frame used
          rcases List.mem_cons.mp used with rfl | old
          · exact ready.2
          · exact ports frame old
        | Value value =>
          obtain ⟨⟨resume, after⟩, restored, returned⟩ := returnedBind waiting
          have lookup := follow_exact (holds := member tape S.interp spell key terms claim) frames ports restored
          cases resume with
          | none =>
            obtain rfl := (Result.ok_injective returned).symm
            obtain rfl := Option.some.inj (Result.ok_injective suffix)
            exact lookup.symm.trans relates
          | some child =>
            obtain rfl := (Result.ok_injective returned).symm
            obtain ⟨more, saved, tailPorts, childAt, exactSuffix⟩ := lookup
            exact (ih balance.val decreases childAt saved tailPorts nextCache suffix rfl).trans
              (exactSuffix.symm.trans relates)

private theorem contains_ready {nodes : Slice Node} {spell : Spelling} {terms : Readback}
    {scope : ground.Scope} {claim : family.FamilyClaim} {fuel root left right : Usize} {out : Bool}
    {tape : source.SourceTape} {key : Nat → GTerm} {S : Sorts}
    (groundAt : GroundCertificate.ScopeAt tape scope spell key S) (index : FamilyKeys.IndexAt scope.input)
    (l : PortAt scope nodes spell key terms (.Term left)) (r : PortAt scope nodes spell key terms (.Term right))
    (checked : FamilyReady tape scope claim)
    (sorts : GroundAutomaton.AutomatonAt tape scope.automaton spell S ∨ PartialAdmission.PartialAt scope claim)
    (compiled : FamilySpans.CompiledRowsAt tape S.interp spell key claim ∨ PartialAdmission.PartialAt scope claim)
    (typed : TypedAt tape scope claim root)
    (ran : family_membership.contains scope claim nodes root left right fuel = .ok (some out)) :
    out = true ↔ (terms left, terms right) ∈ pairs tape S.interp spell key claim.table claim.entries.val root.val := by
  have empty : StackAt (⟨alloc.vec.Vec.new (Option Branch), 0#usize⟩ :
      rwlog_graph.lowering.Stack Branch) [] := ⟨rfl, [], rfl⟩
  exact loop_exact groundAt index checked sorts compiled (⟨⟨l, r⟩, typed⟩ : DemandAt tape scope claim nodes spell key terms
    ⟨root, .Term left, .Term right⟩) empty (by simp) (FamilyKeys.CacheAt.empty _ _ _) ran

/-- A positive or negative decision through the extracted family traversal
agrees with the same denotation used by the query contract. -/
theorem contains_exact {nodes : Slice Node} {spell : Spelling} {terms : Readback}
    {scope : ground.Scope} {claim : family.FamilyClaim} {fuel root left right : Usize} {out : Bool}
    {tape : source.SourceTape} {key : Nat → GTerm} {S : Sorts}
    {program : SourceCertificate.RawProgram} {rootExpr : SourceCertificate.RawExpr}
    (groundAt : GroundCertificate.ScopeAt tape scope spell key S) (index : FamilyKeys.IndexAt scope.input)
    (l : PortAt scope nodes spell key terms (.Term left)) (r : PortAt scope nodes spell key terms (.Term right))
    (checked : FamilyCertificate.CheckedPrefix scope claim .Accepted)
    (sorts : GroundAutomaton.AutomatonAt tape scope.automaton spell S)
    (compiled : FamilySpans.CompiledRowsAt tape S.interp spell key claim)
    (sourceAt : SourceCertificate.SourceAt program rootExpr tape)
    (bodies : tape.bodies.val = scope.input.bodies.val)
    (typed : ∀ entry, claim.entries.val[root.val]? = some entry →
      ∃ raw, SourceCertificate.ExprAt tape entry.instruction raw)
    (ran : family_membership.contains scope claim nodes root left right fuel = .ok (some out)) :
    out = true ↔ (terms left, terms right) ∈ pairs tape S.interp spell key claim.table claim.entries.val root.val :=
  contains_ready groundAt index l r (.inl ⟨checked, bodies, program, rootExpr, sourceAt⟩) (.inl sorts) (.inl compiled) (.inl typed) ran

/-- A decision exposed by the public Rust answer view uses a circuit
accepted on the original source even when it was offered after startup. -/
theorem public_contains_exact {started after : query.Query} {credits : Nat}
    {nodes : Slice Node} {spell : Spelling} {terms : Readback}
    {tape : source.SourceTape} {key : Nat → GTerm}
    {id left right fuel : Usize} {out : Bool} {exact : query.PublishedFamily}
    {claim : family.FamilyClaim}
    {program : SourceCertificate.RawProgram} {rootExpr : SourceCertificate.RawExpr}
    (trace : FamilyGate.Run started credits after)
    (noFamily : started.family = none) (unpublished : started.exact = none)
    (noAdmission : started.admission = none)
    (emptyPartial : started.partial.val = [])
    (groundAt : GroundCertificate.ScopeAt tape (FamilyGate.scopeOf started) spell key
      (DirectReference.sourceProgram program).sorts)
    (sorts : GroundAutomaton.AutomatonAt tape (FamilyGate.scopeOf started).automaton spell
      (DirectReference.sourceProgram program).sorts)
    (sourceAt : SourceCertificate.SourceAt program rootExpr tape)
    (bodies : tape.bodies.val = (FamilyGate.scopeOf started).input.bodies.val)
    (index : FamilyKeys.IndexAt (FamilyGate.scopeOf started).input)
    (l : PortAt (FamilyGate.scopeOf started) nodes spell key terms (.Term left))
    (r : PortAt (FamilyGate.scopeOf started) nodes spell key terms (.Term right))
    (settled : after.exact = some exact) (stored : after.family = some claim)
    (idBound : id.val < after.protected.reference.input.instructions.val.length)
    (typed : ∀ entry, claim.entries.val[id.val]? = some entry →
      ∃ raw, SourceCertificate.ExprAt tape entry.instruction raw)
    (ran : after.contains id nodes (left, right) fuel = .ok (some out)) :
    out = true ↔ (terms left, terms right) ∈ pairs tape (DirectReference.sourceProgram program).sorts.interp
      spell key claim.table claim.entries.val id.val := by
  obtain ⟨sameScope, certified, _, _⟩ :=
    trace.protected_service noFamily unpublished noAdmission emptyPartial
  have compiled : FamilySpans.CompiledRowsAt tape (DirectReference.sourceProgram program).sorts.interp spell key claim :=
    FamilySpans.compiled_rows trace noFamily unpublished noAdmission emptyPartial sourceAt groundAt bodies stored
  apply contains_exact groundAt index l r (certified claim stored) sorts compiled sourceAt bodies typed
  rw [← sameScope]
  simp only [query.Query.contains, FamilyGate.exact_family_at settled stored idBound, bind_ok,
    query.Query.scope, gate.Query.input, machine.Reference.impl.input] at ran
  exact ran

/-- Membership in the published root decides the original query relation. -/
theorem public_root_contains {started after : query.Query} {credits : Nat}
    {nodes : Slice Node} {spell : Spelling} {terms : Readback} {tape : source.SourceTape}
    {key : Nat → GTerm} {left right fuel : Usize} {out : Bool} {exact : query.PublishedFamily}
    {program : SourceCertificate.RawProgram} {rootExpr : SourceCertificate.RawExpr}
    (trace : FamilyGate.Run started credits after)
    (noFamily : started.family = none) (unpublished : started.exact = none)
    (noAdmission : started.admission = none) (emptyPartial : started.partial.val = [])
    (groundAt : GroundCertificate.ScopeAt tape (FamilyGate.scopeOf started) spell key
      (DirectReference.sourceProgram program).sorts)
    (sorts : GroundAutomaton.AutomatonAt tape (FamilyGate.scopeOf started).automaton spell
      (DirectReference.sourceProgram program).sorts)
    (sourceAt : SourceCertificate.SourceAt program rootExpr tape)
    (bodies : tape.bodies.val = (FamilyGate.scopeOf started).input.bodies.val)
    (root : (FamilyGate.scopeOf started).input.root = tape.root)
    (index : FamilyKeys.IndexAt (FamilyGate.scopeOf started).input)
    (l : PortAt (FamilyGate.scopeOf started) nodes spell key terms (.Term left))
    (r : PortAt (FamilyGate.scopeOf started) nodes spell key terms (.Term right))
    (settled : after.exact = some exact)
    (ran : after.contains exact.root nodes (left, right) fuel = .ok (some out)) :
    out = true ↔ (terms left, terms right) ∈ (DirectReference.sourceProgram program).pairs
      (SourceCertificate.sourceRel rootExpr) := by
  obtain ⟨scopeAt, certified, _, exposed⟩ :=
    trace.protected_service noFamily unpublished noAdmission emptyPartial
  obtain ⟨claim, stored, last, _, _⟩ := exposed exact settled
  have checked := certified claim stored
  obtain ⟨id, entry, final, found, typed⟩ := FamilyCertificate.checked_root_typed sourceAt root checked
  have sameId : id = exact.root := UScalar.eq_of_val_eq (by omega)
  subst id
  have width := FamilyCertificate.checked_size checked
  rw [← scopeAt] at width
  have bound : exact.root.val < after.protected.reference.input.instructions.val.length := by
    change claim.entries.val.length ≤ after.protected.reference.input.instructions.val.length at width
    omega
  have typedRoot : ∀ next, claim.entries.val[exact.root.val]? = some next →
      ∃ raw, SourceCertificate.ExprAt tape next.instruction raw := by
    intro next nextAt
    exact ⟨rootExpr, Option.some.inj (found.symm.trans nextAt) ▸ typed⟩
  have decided := public_contains_exact trace noFamily unpublished noAdmission emptyPartial
    groundAt sorts sourceAt bodies index l r settled stored bound typedRoot ran
  obtain ⟨lastId, lastAt, agrees, _⟩ := FamilyCertificate.check_exact sourceAt groundAt bodies root checked
  have sameLast : lastId = exact.root.val := by omega
  rw [sameLast] at agrees
  rwa [agrees] at decided

/-- Public membership for a partial family decides membership in its checked lower table. -/
theorem public_contains_partial {state : query.Query} {nodes : Slice Node} {spell : Spelling}
    {terms : Readback} {tape : source.SourceTape} {key : Nat → GTerm} {S : Sorts}
    {id left right fuel : Usize} {out : Bool} {slot : Nat} {claim : family.FamilyClaim}
    (groundAt : GroundCertificate.ScopeAt tape (FamilyGate.scopeOf state) spell key S)
    (index : FamilyKeys.IndexAt (FamilyGate.scopeOf state).input)
    (l : PortAt (FamilyGate.scopeOf state) nodes spell key terms (.Term left))
    (r : PortAt (FamilyGate.scopeOf state) nodes spell key terms (.Term right))
    (checked : PartialAdmission.PartialAt (FamilyGate.scopeOf state) claim)
    (stored : state.partial.val[slot]? = some claim)
    (positive : 0 < state.protected.reference.input.instructions.val.length)
    (encoded : id.val = (slot + 1) * state.protected.reference.input.instructions.val.length)
    (ran : state.contains id nodes (left, right) fuel = .ok (some out)) :
    ∃ snapshot, claim.table = some snapshot ∧
      (out = true ↔ (terms left, terms right) ∈
        TableCertificate.unbound_pairs key snapshot (FamilyGate.scopeOf state).input.root) := by
  obtain ⟨snapshot, held, _, _, _⟩ := checked.table
  refine ⟨snapshot, held, ?_⟩
  have actual : family_membership.contains (FamilyGate.scopeOf state) claim nodes
      0#usize left right fuel = .ok (some out) := by
    simp only [query.Query.contains, FamilyGate.partial_family_at stored positive encoded, bind_ok,
      query.Query.scope, gate.Query.input, machine.Reference.impl.input] at ran
    exact ran
  have truth := contains_ready groundAt index l r (.inr checked) (.inr checked) (.inr checked) (.inr checked) actual
  simpa [pairs, checked.entries, PartialAdmission.rootEntry, held] using truth

/-- Ground handles read through the public view retain their checked DAG children. -/
theorem public_source_node {state : query.Query} {spell : Spelling} {id : Usize} {term : GTerm}
    (ground : SourceIndex.GroundAt state.protected.reference.input.terms.val spell id.val term) :
    ∃ node, state.source_node id = .ok (some node) ∧
      match node with
      | .Sym code => term = .sym (spell code.val)
      | .App left right => ∃ a b, term = .app a b ∧
          SourceIndex.GroundAt state.protected.reference.input.terms.val spell left.val a ∧
          SourceIndex.GroundAt state.protected.reference.input.terms.val spell right.val b
      | .Var _ => False := by
  simp only [query.Query.source_node, gate.Query.input, machine.Reference.impl.input, bind_ok]
  cases ground with
  | sym read =>
    exact ⟨.Sym _, RecurrenceMembership.source_node_sym
      (by simpa only [Runtime.Term.deref_list] using read), rfl⟩
  | app read leftBefore rightBefore left right =>
    exact ⟨.App _ _, RecurrenceMembership.source_node_app
      (by simpa only [Runtime.Term.deref_list] using read) leftBefore rightBefore, _, _, rfl, left, right⟩

end RwLogVerified.FamilyMembership
