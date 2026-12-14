import RwLogVerified.BooleanProduct
import RwLogVerified.FactorHistory
import RwLogVerified.FactorProgress

/-! Shape of the families produced by lowering independent Boolean choices. -/
namespace RwLogVerified.Factor

open Aeneas Aeneas.Std Result RwLog rwlog_certificate rwlog_driver family
open SourceCertificate (RawProgram RawExpr RawTerm ExprAt SpanAt TermAt)
open BooleanProduct (choices coordinate prepend unguarded)

/-- Operands already present at lowering time keep their handles in the published table. -/
theorem built_child {cells : List Cell} {pre : Slice Cell} {pos child : Usize}
    (included : pre.val <+: cells) (len : pre.val.length = pos.val) (before : child < pos) :
    ∃ c, cells[child.val]? = some c ∧ family.read pre child = .ok c := by
  have bound : child.val < pre.val.length := len.symm ▸ (UScalar.lt_equiv _ _).mp before
  have stored := List.getElem?_eq_getElem bound
  obtain ⟨suffix, rfl⟩ := included
  exact ⟨_, by rwa [List.getElem?_append_left bound], by simp [family.read, StorageRead.read_slice, stored]⟩

private theorem Built.pure {input : machine.Input} {cells : List Cell} {i : Usize}
    {c : Cell} {r : RelationalSource.Record} {P : Cell → Prop}
    (built : Built input cells) (read : cells[i.val]? = some c) (record : RecordAt input i r)
    (lower : ∀ pre : Slice Cell, pre.val <+: cells → pre.val.length = i.val →
      ∃ value, family.lower pre input.terms.deref input.term_ground.deref r = .ok (.Done value) ∧
        P value) : P c := by
  obtain ⟨pre, d, included, len, ran, result⟩ := built read record
  obtain ⟨value, op, property⟩ := lower pre included len
  cases Result.ok_injective (op.symm.trans ran)
  rcases result with eq | ⟨⟨p, bad⟩, _⟩
  · cases eq
    exact property
  · cases bad

variable {ctx : Context} {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
  {input : machine.Input} {cells : List Cell} {i : Usize} {c : Cell}

private theorem variable_built {rhs : RawTerm} {P : Cell → Prop}
    (valid : InputAt ctx raw query tape input) (built : Built input cells)
    (typed : ExprAt tape i (unguarded (.Var 0#usize) rhs)) (read : cells[i.val]? = some c)
    (lower : ∀ x y : Usize,
      tape.terms.val[x.val]? = some (0#u8, 0#usize, 0#usize) →
      input.term_ground.deref.val[x.val]? = some false →
      TermAt tape.symbols tape.terms y rhs →
      ∃ value, family.leaf tape.terms input.term_ground.deref x y = .ok value ∧ P value) : P c := by
  cases typed with
  | @span _ _ x y guards inst matched =>
    have noGuards : guards.first = guards.end := by
      have before := matched.window.1
      have size : guards.end.val - guards.first.val = 0 := matched.window.2.2
      exact UScalar.eq_of_val_eq (by omega)
    have record : RecordAt input i (1#u8, x, y, guards.first, guards.end) := by
      simp [RecordAt, valid.typed.instructions, inst, RelationalSource.encode]
    apply built.pure read record
    intro pre _ _
    cases matched.lhs with
    | var stored =>
      have layout := valid.layout
      rw [valid.same] at layout
      cases layout.records _ _ stored with
      | var _ flag =>
        obtain ⟨value, leaf, prop⟩ := lower x y stored
          (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using flag) matched.rhs
        exact ⟨value, by simp [family.lower, valid.typed.terms, noGuards, leaf]; rfl, prop⟩

private theorem var_position (valid : InputAt ctx raw query tape input) {x y : Usize}
    (lhs : tape.terms.val[x.val]? = some (0#u8, 0#usize, 0#usize))
    (rhs : TermAt tape.symbols tape.terms y (.Var 0#usize)) : x = y := by
  cases rhs with
  | var row =>
    have unique := valid.same ▸ ctx.unique
    exact UScalar.eq_of_val_eq (unique.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp lhs).choose
      (lhs.trans row.symm))

theorem identity_built (valid : InputAt ctx raw query tape input) (built : Built input cells)
    (typed : ExprAt tape i (choices 0)) (read : cells[i.val]? = some c) : c = .Identity := by
  apply variable_built (rhs := .Var 0#usize) valid built typed read
  intro x y lhs flag rhs
  obtain rfl := var_position valid lhs rhs
  exact ⟨.Identity, by simp [family.leaf, StorageRead.read_slice, flag, lhs]; rfl, rfl⟩

private theorem prepend_built {bit : Bool}
    (valid : InputAt ctx raw query tape input) (built : Built input cells)
    (typed : ExprAt tape i (prepend bit)) (read : cells[i.val]? = some c) :
    ∃ a, c = .Product a a none false := by
  unfold prepend at typed
  apply variable_built valid built typed read
  intro x y lhs flag rhs
  cases rhs with
  | app row _ earlier fn arg =>
    obtain rfl := var_position valid lhs arg
    cases fn with
    | @sym _ id _ stored _ =>
      have diff : x ≠ y := ne_of_lt earlier
      exact ⟨.Product id id none false, by
        simp [family.leaf, StorageRead.read_slice, flag, lhs, diff, row, stored]; rfl, id, rfl⟩

private theorem coordinate_built (valid : InputAt ctx raw query tape input) (built : Built input cells)
    (typed : ExprAt tape i coordinate) (read : cells[i.val]? = some c) :
    ∃ a b, c = .Product a b none false := by
  cases typed with
  | @or _ x y _ _ inst lt rt left right =>
    have record : RecordAt input i (2#u8, x, y, 0#usize, 0#usize) := by
      simp [RecordAt, valid.typed.instructions, inst, RelationalSource.encode]
    apply built.pure read record
    intro pre included len
    obtain ⟨_, storedL, lookupL⟩ := built_child included len lt
    obtain ⟨_, storedR, lookupR⟩ := built_child included len rt
    obtain ⟨a, rfl⟩ := prepend_built valid built left storedL
    obtain ⟨b, rfl⟩ := prepend_built valid built right storedR
    exact ⟨.Product a b none false, by
      simp [family.lower, lookupL, lookupR, Cell.union]; rfl, a, b, rfl⟩

theorem choices_succ_built {n : Nat} (valid : InputAt ctx raw query tape input)
    (built : Built input cells) (typed : ExprAt tape i (choices (n+1)))
    (read : cells[i.val]? = some c) : ∃ a b tail, c = .Product a b tail false := by
  induction n generalizing i c with
  | zero =>
    obtain ⟨a, b, rfl⟩ := coordinate_built valid built typed read
    exact ⟨a, b, none, rfl⟩
  | succ n ih =>
    rw [choices] at typed
    cases typed with
    | @seq _ x y _ _ inst lt rt left right =>
      have record : RecordAt input i (4#u8, x, y, 0#usize, 0#usize) := by
        simp [RecordAt, valid.typed.instructions, inst, RelationalSource.encode]
      apply built.pure read record
      intro pre included len
      obtain ⟨_, storedL, lookupL⟩ := built_child included len lt
      obtain ⟨_, storedR, lookupR⟩ := built_child included len rt
      obtain ⟨_, _, _, rfl⟩ := ih left storedL
      obtain ⟨a, b, rfl⟩ := coordinate_built valid built right storedR
      exact ⟨.Product a b (some x) false, by
        simp [family.lower, lookupL, lookupR, Cell.compose]; rfl, a, b, some x, rfl⟩

theorem choices_built {n : Nat} (valid : InputAt ctx raw query tape input)
    (built : Built input cells) (typed : ExprAt tape i (choices n))
    (read : cells[i.val]? = some c) : c = .Identity ∨ ∃ a b tail, c = .Product a b tail false := by
  cases n with
  | zero => exact .inl (identity_built valid built typed read)
  | succ n => exact .inr (choices_succ_built valid built typed read)

end RwLogVerified.Factor

/-! The extracted evaluator restricts the Boolean product by a fully decoded
point. In particular neither the empty word nor a suspended probe falls back
to the open case. -/
namespace RwLogVerified.Factor

open Aeneas Aeneas.Std Result RwLog rwlog_certificate rwlog_driver family
open SourceCertificate (RawProgram RawExpr ExprAt TermAt)
open BooleanProduct (rawWord unguarded)
open SourceIndex (GroundAt)

variable {ctx : Context} {raw : RawProgram} {query : RawExpr}
    {tape : source.SourceTape} {input : machine.Input} {cells : List Cell}
    {n : Nat} {bits : Fin n → Bool} {i : Usize} {c : Cell}

private theorem word_ground (spell : Nat → Sym)
    (typed : TermAt tape.symbols tape.terms i (rawWord n bits)) :
    ∃ t, GroundAt tape.terms.val spell i.val t := by
  induction n generalizing i with
  | zero =>
    rw [rawWord] at typed
    cases typed with
    | sym stored _ => exact ⟨_, .sym stored⟩
  | succ n ih =>
    rw [rawWord] at typed
    cases typed with
    | app stored l r fn arg =>
      obtain ⟨t, tail⟩ := ih arg
      cases fn with
      | sym label _ =>
        exact ⟨_, .app stored ((UScalar.lt_equiv _ _).mp l)
          ((UScalar.lt_equiv _ _).mp r) (.sym label) tail⟩

private theorem fixed_built (valid : InputAt ctx raw query tape input) (built : Built input cells)
    (typed : ExprAt tape i (unguarded (.Sym "nil") (rawWord n bits)))
    (read : cells[i.val]? = some c) : ∃ x y, c = .Point x y := by
  cases typed with
  | @span _ _ x y guards inst span =>
    have encoded : RecordAt input i (1#u8, x, y, guards.first, guards.end) := by
      simp [RecordAt, valid.typed.instructions, inst, RelationalSource.encode]
    obtain ⟨pre, d, _, _, ran, outcome⟩ := built read encoded
    have empty : guards.first = guards.end := by
      have win := span.window
      simp [SourceCertificate.WindowAt, alloc.vec.Vec.new] at win
      exact UScalar.eq_of_val_eq (by omega)
    have marked {id : Usize} (g : ∃ t, GroundAt tape.terms.val ctx.spell id.val t) :
        input.term_ground.val[id.val]? = some true := by
      apply (SourceIndex.ground_iff valid.layout ctx.spell _).mpr
      rwa [valid.same]
    have left : input.term_ground.val[x.val]? = some true := by
      apply marked
      cases span.lhs with
      | sym stored _ => exact ⟨_, .sym stored⟩
    have right := marked (id := y) (word_ground ctx.spell span.rhs)
    have step : family.leaf input.terms.deref input.term_ground.deref x y = .ok (.Point x y) := by
      simp [family.leaf, StorageRead.read_vec, left, right]
    simp [family.lower, empty, step] at ran
    cases Result.ok_injective ran
    simp at outcome
    exact ⟨x, y, outcome.symm⟩

private theorem meet_not_open {d : Cell} {x y : Usize}
    (shape : d = .Identity ∨ ∃ a b tail, d = .Product a b tail false)
    (ran : family.meet d (.Point x y) = .ok (.Done c)) : c ≠ .Open := by
  rcases shape with rfl | ⟨a, b, tail, rfl⟩
  · by_cases equal : x = y <;> simp [family.meet, family.restrict, equal] at ran <;>
      subst c <;> simp
  · simp [family.meet, family.restrict] at ran

theorem restriction_built (valid : InputAt ctx raw query tape input) (built : Built input cells)
    (typed : ExprAt tape i (BooleanProduct.restriction n bits))
    (read : cells[i.val]? = some c) : c ≠ .Open := by
  cases typed with
  | @and _ x y _ _ inst lt rt left right =>
    have encoded : RecordAt input i (3#u8, x, y, 0#usize, 0#usize) := by
      simp [RecordAt, valid.typed.instructions, inst, RelationalSource.encode]
    obtain ⟨pre, d, included, len, ran, outcome⟩ := built read encoded
    rcases outcome with rfl | ⟨_, closed⟩
    · obtain ⟨a, leftAt, ra⟩ := built_child included len lt
      obtain ⟨b, rightAt, rb⟩ := built_child included len rt
      obtain ⟨l, r, rfl⟩ := fixed_built valid built right rightAt
      have shape := choices_built valid built left leftAt
      simp [family.lower, ra, rb] at ran
      exact meet_not_open shape ran
    · exact closed

end RwLogVerified.Factor

/-! Calls to the checked Boolean product and converse preserve successful lowering. -/
namespace RwLogVerified.Factor

open Aeneas Aeneas.Std Result rwlog_certificate rwlog_driver family
open SourceCertificate (ExprAt)
open BooleanProduct (fixtureProgram fixtureQuery forward restriction)

theorem fixture_built {ctx : Context} {tape : source.SourceTape} {input : machine.Input}
    {cells : List Cell} {n : Nat} {bits : Fin n → Bool} {named backward : Bool} {c : Cell}
    (valid : InputAt ctx (fixtureProgram n bits named) (fixtureQuery n bits named backward) tape input)
    (built : Built input cells)
    (backrefs : ∀ {pos defId body : Usize}, tape.expressions.val[pos.val]? = some (.Call defId) →
      tape.bodies.val[defId.val]? = some body → body < pos)
    (read : cells[input.root.val]? = some c) :
    c ≠ .Open := by
  have fwd {i : Usize} {d : Cell} (typed : ExprAt tape i (forward n bits named))
      (stored : cells[i.val]? = some d) : d ≠ .Open := by
    cases named with
    | false => exact restriction_built valid built typed stored
    | true =>
      change ExprAt tape i (.Call "bits") at typed
      cases typed with
      | call instruction declared spelled =>
        obtain ⟨body, entry, definition, selected, atBody⟩ :=
          valid.accepted.resolve_call (.call instruction declared spelled) instruction
        have same : body = restriction n bits := by
          simpa [fixtureProgram] using List.mem_of_getElem? definition
        subst body
        have record : RecordAt input i (6#u8, entry, 0#usize, 0#usize, 0#usize) := by
          simp [RecordAt, valid.typed.instructions, instruction, RelationalSource.encode,
            valid.bodies, selected]
        obtain ⟨pre, out, included, len, ran, rfl | ⟨_, done⟩⟩ := built stored record
        · obtain ⟨child, got, earlier⟩ := built_child included len (backrefs instruction selected)
          simp [family.lower, earlier] at ran
          cases Result.ok_injective ran
          exact restriction_built valid built atBody got
        · exact done
  rw [valid.root] at read
  have root := valid.accepted.queryAt
  cases backward with
  | false => exact fwd root read
  | true =>
    change ExprAt tape tape.root (.Conv (forward n bits named)) at root
    cases root with
    | @conv _ child _ instruction before atChild =>
      have record : RecordAt input tape.root (5#u8, child, 0#usize, 0#usize, 0#usize) := by
        simp [RecordAt, valid.typed.instructions, instruction, RelationalSource.encode]
      obtain ⟨pre, out, included, len, ran, rfl | ⟨_, done⟩⟩ := built read record
      · obtain ⟨d, got, earlier⟩ := built_child included len before
        have known := fwd atChild got
        simp [family.lower, earlier] at ran
        change (do let value ← d.converse; ok (Decision.Done value)) = .ok (.Done c) at ran
        intro opened
        subst c
        cases d <;> simp [Cell.converse] at ran known
      · exact done

end RwLogVerified.Factor

/-! ACASE06. The typed query is parameterized by an arbitrary assignment.
The input size hypotheses describe the postorder and hash-consed source tape,
never the optimizer's decisions or its output. -/
namespace RwLogVerified.Factor

open Aeneas Aeneas.Std RwLog rwlog_certificate rwlog_driver family
open SourceCertificate (RawProgram sourceRel)
open DirectReference (GateRoom sourceProgram)
open BooleanProduct (fixtureProgram fixtureQuery choices nilPairs answer)

structure Encoding (tape : source.SourceTape) (n : Nat) : Prop where
  instructions : tape.root.val + 1 ≤ 4 * n + 5
  terms : tape.terms.val.length ≤ n + 7
  meet : ∃ k, SingleMeet tape k
  calls : ∀ {pos defId body : Usize}, tape.expressions.val[pos.val]? = some (.Call defId) →
    tape.bodies.val[defId.val]? = some body → body < pos

variable {ctx : Context} {tape : source.SourceTape} {s t : State}
    {n spent : Nat} {bits : Fin n → Bool} {named backward : Bool}

private theorem fixed_supported
    (init : Started ctx (fixtureProgram n bits named) (fixtureQuery n bits named backward) tape s)
    (shape : Encoding tape n) : Supported (inputOf s) :=
  fun built read => fixture_built init.valid built shape.calls read

/-- Work includes every reserved slot as well as every protected step, across
arbitrary grants, even if the caller continues to poll a completed query. -/
theorem fixed_work
    (init : Started ctx (fixtureProgram n bits named) (fixtureQuery n bits named backward) tape s)
    (shape : Encoding tape n) (run : Run s spent t) :
    spent ≤ 5 * n + 12 ∧ t.table.cells.val.length ≤ 4 * n + 5 ∧
      (tape.root.val + 1 + tape.terms.val.length ≤ spent → Sealed t) := by
  obtain ⟨_, single⟩ := shape.meet
  obtain ⟨cost, size, sealed⟩ := init.bound (fixed_supported init shape) single run
  have small := shape.terms
  have short := shape.instructions
  exact ⟨by omega, size.trans short, sealed⟩

/-- The exact family is addressable at the first index after all earlier rows. -/
theorem fixed_entry
    (init : Started ctx (fixtureProgram n bits named) (fixtureQuery n bits named backward) tape s)
    (run : Run s spent t) (done : Sealed t) :
    ∃ c, result t = .ok c ∧
      rwlog_driver.Cell.entry c (gateState t).published.len (gateState t).published.len =
        .ok (.Family c) ∧ Exact ctx t.table.cells.val c {answer n bits backward} := by
  obtain ⟨c, read, closed⟩ := done
  have meaning := init.exact run read
  rw [BooleanProduct.fixture_exact] at meaning
  have nonempty : c ≠ .Empty := by
    rintro rfl
    have impossible := meaning.unique .empty closed
    simp at impossible
  exact ⟨_, read, family_entry closed nonempty _, meaning⟩

theorem fixed_complete
    (init : Started ctx (fixtureProgram n bits named) (fixtureQuery n bits named backward) tape s)
    (shape : Encoding tape n) (room : GateRoom (gateState s)) (inner : CursorTotal s) :
    ∃ t spent, Run s spent t ∧ Complete t ∧ spent ≤ 5 * n + 12 ∧
      t.table.cells.val.length ≤ 4 * n + 5 ∧
      pairs ctx (fixtureProgram n bits named) t = {answer n bits backward} := by
  obtain ⟨_, single⟩ := shape.meet
  obtain ⟨t, spent, run, done, _, _, meaning⟩ :=
    init.finish room inner (fixed_supported init shape) single
  obtain ⟨cost, size, _⟩ := fixed_work init shape run
  exact ⟨_, _, run, done, cost, size, meaning.trans (BooleanProduct.fixture_exact ..)⟩

private theorem free_supported {raw : RawProgram} (init : Started ctx raw (choices n) tape s) :
    Supported (inputOf s) := by
    intro cells c built read
    rw [init.valid.root] at read
    rcases choices_built init.valid built init.valid.accepted.queryAt read with rfl | ⟨_, _, _, rfl⟩ <;> simp

/-- The very same operators retain every word on the nil input when no
point restriction is requested. The cardinality counts distinct valuations. -/
theorem unrestricted_complete {raw : RawProgram} (init : Started ctx raw (choices n) tape s)
    (shape : Encoding tape n) (room : GateRoom (gateState s)) (inner : CursorTotal s) :
    ∃ t spent, Run s spent t ∧ Complete t ∧ spent ≤ 5 * n + 12 ∧
      t.table.cells.val.length ≤ 4 * n + 5 ∧
      pairs ctx raw t ∩ {p | p.1 = .sym "nil"} = nilPairs n ∧
      (nilPairs n).encard = (2 : ℕ∞) ^ n := by
  have supported : Supported (inputOf s) := free_supported init
  obtain ⟨_, single⟩ := shape.meet
  obtain ⟨t, spent, run, done, cost, size, meaning⟩ := init.finish room inner supported single
  have small := shape.terms
  have short := shape.instructions
  refine ⟨_, _, run, done, by omega, size.trans short, ?_, BooleanProduct.nilPairs_encard n⟩
  rw [meaning]
  exact BooleanProduct.unrestricted_on_nil _ _

end RwLogVerified.Factor

namespace RwLogVerified.Factor

open Aeneas Aeneas.Std Result RwLog rwlog_certificate rwlog_driver family
open BooleanProduct (fixtureProgram fixtureQuery)

variable {s t : State} {spent : Nat}

theorem reported_complete {out : Report} {work : Usize} (call : advance s work = .ok (out,t)) :
    rwlog_driver.status out.exact out.reference.status .Complete = .ok .Complete ↔ Complete t := by
  rw [← (receipt call).1]
  cases out.exact <;> simp [rwlog_driver.status]

private theorem emitted_le (events : List (Option machine.Step)) :
    (events.flatMap Gate.emission).length ≤ events.length := by
  induction events with
  | nil => exact le_rfl
  | cons e es ih =>
    have one : (Gate.emission e).length ≤ 1 := by
      rcases e with _ | (_ | _ | _ | _) <;> simp [Gate.emission]
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem Run.row_bound (run : Run s spent t) :
    (gateState t).published.val.length ≤ (gateState s).published.val.length + spent := by
  induction run with
  | stop => simp
  | @more s m t work out spent call rest ih =>
    obtain ⟨_, _, served⟩ := (advance_transition call).served
    obtain ⟨_, _, gated⟩ := (CombinedService.advance_phases served).gated
    obtain ⟨events, service, _, _, emitted, _⟩ := Gate.advance_publication gated
    have clock : out.reference.spent.val = events.length := by
      simpa [Gate.state, Gate.spent] using service.summary.1
    have h : (gateState m).published.val.length =
        (gateState s).published.val.length + (events.flatMap Gate.emission).length :=
      (congrArg List.length emitted).trans List.length_append
    have small := emitted_le events
    omega

/-- The source DAG, factor table and protected publication prefix together
are linear in n, even when the protected cursor publishes first. -/
theorem fixed_records {ctx : Context} {tape : source.SourceTape} {n : Nat}
    {bits : Fin n → Bool} {named backward : Bool}
    (init : Started ctx (fixtureProgram n bits named) (fixtureQuery n bits named backward) tape s)
    (shape : Encoding tape n) (run : Run s spent t) :
    tape.terms.val.length + t.table.cells.val.length + (gateState t).published.val.length ≤
      10 * n + 24 := by
  obtain ⟨cost, size, _⟩ := fixed_work init shape run
  have rows := run.row_bound
  rw [init.checked.empty, List.length_nil] at rows
  have terms := shape.terms
  omega

end RwLogVerified.Factor

namespace RwLogVerified.Factor

open Aeneas Aeneas.Std RwLog rwlog_certificate
open BooleanProduct (fixtureProgram fixtureQuery answer)
open DirectReference (GateRoom)

open SourceCertificate (RawExpr RawProgram sourceRel)
open DirectReference (sourceProgram)
open BooleanProduct (choices nilPairs)

/-- The bound is also a caller-side deadline. Even a trace mixing arbitrary
grant sizes and zero-work polls cannot spend forever in a pending state.
This statement needs no totality assumption on the inner cursor. -/
theorem family_grants {ctx : Context} {tape : source.SourceTape} {n positive : Nat}
    {raw : RawProgram} {query : RawExpr} {s t : State}
    (init : Started ctx raw query tape s) (supported : Supported (inputOf s))
    (shape : Encoding tape n) (room : GateRoom (gateState s))
    (calls : Grants s positive t) (enough : 5 * n + 12 ≤ positive) :
    Complete t ∧ pairs ctx raw t = (sourceProgram raw).pairs (sourceRel query) := by
  obtain ⟨spent, run, progress⟩ := calls.accounted
  have done : Complete t := by
    by_contra unfinished
    have opened := not_sealed (fun h => unfinished (.inr h))
    have pending := (valid_status init room run.protected).resolve_right (fun h => unfinished (.inl h))
    have charged := (progress ⟨opened, pending⟩).2
    have small := shape.terms
    have short := shape.instructions
    obtain ⟨_, single⟩ := shape.meet
    exact unfinished (.inr ((init.bound supported single run).2.2 (by omega)))
  exact ⟨done, init.completeReport room run done⟩

theorem fixed_grants {ctx : Context} {tape : source.SourceTape} {n positive : Nat}
    {bits : Fin n → Bool} {named backward : Bool} {s t : State}
    (init : Started ctx (fixtureProgram n bits named) (fixtureQuery n bits named backward) tape s)
    (shape : Encoding tape n) (room : GateRoom (gateState s))
    (calls : Grants s positive t) (enough : 5 * n + 12 ≤ positive) :
    Complete t ∧ pairs ctx (fixtureProgram n bits named) t = {answer n bits backward} := by
  obtain ⟨done, meaning⟩ := family_grants init (fixed_supported init shape) shape room calls enough
  exact ⟨done, meaning.trans (BooleanProduct.fixture_exact ..)⟩

theorem unrestricted_grants {ctx : Context} {tape : source.SourceTape} {n positive : Nat}
    {raw : RawProgram} {s t : State} (init : Started ctx raw (choices n) tape s)
    (shape : Encoding tape n) (room : GateRoom (gateState s))
    (calls : Grants s positive t) (enough : 5 * n + 12 ≤ positive) :
    Complete t ∧ (pairs ctx raw t ∩ {p | p.1 = .sym "nil"}).encard = (2 : ℕ∞) ^ n := by
  obtain ⟨done, meaning⟩ := family_grants init (free_supported init) shape room calls enough
  refine ⟨done, ?_⟩
  rw [meaning]
  exact (congrArg Set.encard (BooleanProduct.unrestricted_on_nil _ n)).trans
    (BooleanProduct.nilPairs_encard n)

end RwLogVerified.Factor
