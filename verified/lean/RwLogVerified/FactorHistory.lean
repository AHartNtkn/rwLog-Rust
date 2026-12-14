import RwLogVerified.FactorMeaning
import RwLogVerified.FactorTable
import RwLogVerified.FactorPublic

/-! Execution evidence used only in the proof. No history is retained by the evaluator. -/
namespace RwLogVerified.Factor

open Aeneas Aeneas.Std RwLog rwlog_certificate rwlog_driver family

def RecordAt (input : machine.Input) (pos : Usize) (r : RelationalSource.Record) :=
  input.instructions.val[pos.val]?.bind (RelationalSource.encode input.bodies.val) = some r

def Built (input : machine.Input) (cells : List Cell) :=
  ∀ {pos : Usize} {c r}, cells[pos.val]? = some c → RecordAt input pos r →
  ∃ (pre : Slice Cell) (d : Decision), pre.val <+: cells ∧ pre.val.length = pos.val ∧
    family.lower pre input.terms.deref input.term_ground.deref r = .ok d ∧
    (d = .Done c ∨ (∃ p, d = .More p) ∧ c ≠ .Open)

structure History (input : machine.Input) (table : family.Table) : Prop where
  built : Built input table.cells.val
  suspended : ∀ {p}, table.pending = some p →
    ∃ r q, RecordAt input table.cells.len r ∧
      family.lower table.cells.deref input.terms.deref input.term_ground.deref r = .ok (.More q)

structure SingleMeet (tape : source.SourceTape) (k : Nat) : Prop where
  single : ∀ {i : Usize} {x y}, i ≤ tape.root →
    tape.expressions.val[i.val]? = some (.And x y) → i.val = k
  typed : ∀ {i : Usize} {x y}, i ≤ tape.root →
    tape.expressions.val[i.val]? = some (.And x y) → ∃ e, SourceCertificate.ExprAt tape i e

def clock (terms k : Nat) (table : family.Table) : Nat :=
  table.cells.val.length + if k < table.cells.val.length then terms else
    match table.pending with
    | none => 0
    | some p => terms - p.current.val

end RwLogVerified.Factor

/-! Exact execution provenance and progress of a table with at most one restriction. -/
namespace RwLogVerified.Factor

open Aeneas Aeneas.Std Result RwLog rwlog_certificate rwlog_driver family
open SourceCertificate (RawProgram RawExpr ExprAt returnedBind)
open alloc.vec (Vec)

private theorem more_position {ctx : Context} {raw : RawProgram} {query : RawExpr}
    {tape : source.SourceTape} {input : machine.Input} {k : Nat} {cells : Slice Cell}
    {pos : Usize} {r : RelationalSource.Record} {p : Probe}
    (valid : InputAt ctx raw query tape input) (single : SingleMeet tape k)
    (within : pos ≤ input.root) (read : RecordAt input pos r)
    (ran : family.lower cells input.terms.deref input.term_ground.deref r = .ok (.More p)) :
    pos.val = k ∧ ∃ e, ExprAt tape pos e := by
  rw [valid.root] at within
  unfold RecordAt at read
  rw [valid.typed.instructions] at read
  cases atPos : tape.expressions.val[pos.val]? with
  | none => simp [atPos] at read
  | some inst =>
    cases inst with
    | And x y => exact ⟨single.single within atPos, single.typed within atPos⟩
    | Zero =>
      simp [atPos, RelationalSource.encode] at read
      subst r
      cases Result.ok_injective ran
    | Span _ _ guards =>
      simp [atPos, RelationalSource.encode] at read
      subst r
      by_cases equal : guards.first = guards.end
      · simp [family.lower, equal] at ran
        obtain ⟨_,_,out⟩ := returnedBind ran
        cases Result.ok_injective out
      · simp [family.lower, equal] at ran
        cases Result.ok_injective ran
    | Or _ _ | Seq _ _ =>
      simp [atPos, RelationalSource.encode] at read
      subst r
      simp [family.lower] at ran
      obtain ⟨_,_,next⟩ := returnedBind ran
      obtain ⟨_,_,done⟩ := returnedBind next
      obtain ⟨_,_,out⟩ := returnedBind done
      cases Result.ok_injective out
    | Conv _ =>
      simp [atPos, RelationalSource.encode] at read
      subst r
      simp [family.lower] at ran
      obtain ⟨_,_,done⟩ := returnedBind ran
      obtain ⟨_,_,out⟩ := returnedBind done
      cases Result.ok_injective out
    | Call _ =>
      simp [atPos, RelationalSource.encode] at read
      obtain ⟨_,_,rfl⟩ := read
      simp [family.lower] at ran
      obtain ⟨_,_,out⟩ := returnedBind ran
      cases Result.ok_injective out

private theorem current_bound {ctx : Context} {cells : List Cell} {p : Probe} {R : PRel}
    (pending : Pending ctx cells p R) : p.current.val < ctx.terms.val.length := by
  cases pending with
  | checking _ _ _ current _ => exact SourceIndex.GroundAt.inside current

private theorem built_append {input : machine.Input} {cells : Vec Cell} {next : Cell}
    (known : Built input cells.val)
    (fresh : ∀ r, RecordAt input cells.len r → ∃ d,
      family.lower cells.deref input.terms.deref input.term_ground.deref r = .ok d ∧
        (d = .Done next ∨ (∃ p, d = .More p) ∧ next ≠ .Open)) :
    Built input (cells.val ++ [next]) := by
  intro i c r found read
  by_cases inside : i.val < cells.val.length
  · rw [List.getElem?_append_left inside] at found
    obtain ⟨pre, d, sub, rest⟩ := known found read
    exact ⟨pre, d, sub.trans (List.prefix_append _ _), rest⟩
  have bound := (List.getElem?_eq_some_iff.mp found).choose
  rw [List.length_append, List.length_singleton] at bound
  have pos : cells.len.val = cells.val.length := Vec.len_val cells
  have last : i = cells.len := UScalar.eq_of_val_eq (by omega)
  subst i
  rw [pos, List.getElem?_append_right le_rfl, Nat.sub_self] at found
  cases Option.some.inj found
  obtain ⟨d, lowered, result⟩ := fresh r read
  have same : cells.deref.val = cells.val := by simp only [Vec.deref, Slice.from_val]
  exact ⟨cells.deref, d, by rw [same]; exact List.prefix_append _ _, (congrArg List.length same).trans pos.symm, lowered, result⟩

private theorem pushed {cells next : Vec Cell} {c : Cell} (ran : cells.push c = .ok next) :
    next.val = cells.val ++ [c] := by
  simp only [Vec.push] at ran
  split at ran
  · cases Result.ok_injective ran
    simp
  · simp at ran

theorem step_history {S : Type} {reader : family.Source S} {s : S} {ctx : Context}
    {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape} {input : machine.Input}
    {before after : family.Table} {k : Nat}
    (valid : InputAt ctx raw query tape input) (known : TableAt ctx raw tape before)
    (record : ∀ pos, reader.record s pos = .ok
      (input.instructions.val[pos.val]?.bind (RelationalSource.encode input.bodies.val)))
    (terms : reader.terms s = .ok input.terms.deref)
    (ground : reader.ground s = .ok input.term_ground.deref)
    (hist : History input before) (single : SingleMeet tape k)
    (within : before.cells.len ≤ input.root)
    (ran : before.step reader s = .ok after) :
    History input after ∧ clock ctx.terms.val.length k before < clock ctx.terms.val.length k after ∧
      after.cells.val.length ≤ before.cells.val.length + 1 := by
  have nextKnown := step_exact valid known record terms ground ran
  have len : before.cells.len.val = before.cells.val.length := Vec.len_val before.cells
  unfold family.Table.step at ran
  obtain ⟨d, decision, finished⟩ := returnedBind ran
  have origin :
      (before.pending = none ∨ before.cells.val.length = k) ∧
      (∀ c, d = .Done c → ∀ r, RecordAt input before.cells.len r → ∃ initial,
        family.lower before.cells.deref input.terms.deref input.term_ground.deref r = .ok initial ∧
        (initial = .Done c ∨ (∃ p, initial = .More p) ∧ c ≠ .Open)) ∧
      (∀ q, d = .More q →
        (∃ r p, RecordAt input before.cells.len r ∧
          family.lower before.cells.deref input.terms.deref input.term_ground.deref r = .ok (.More p)) ∧
        (∀ p, before.pending = some p → q.current.val < p.current.val ∧
          p.current.val < ctx.terms.val.length)) := by
    cases suspended : before.pending with
    | some p =>
      obtain ⟨r, q, read, lowered⟩ := hist.suspended suspended
      obtain ⟨pos, e, typed⟩ := more_position valid single within read lowered
      have pending := known.pending suspended typed
      have bound := current_bound pending
      have readCells : before.cells.deref.val = before.cells.val := by
        simp only [Vec.deref, Slice.from_val]
      rw [← readCells] at pending
      obtain ⟨actual, run, _, closed, smaller⟩ := probe_progress (cells := before.cells.deref) pending
      simp only [suspended, terms, valid.typed.terms, ← valid.same, bind_ok] at decision
      cases Result.ok_injective (run.symm.trans decision)
      refine ⟨.inr (len.symm.trans pos), ?_, ?_⟩
      · intro c done entry atEntry
        cases Option.some.inj (read.symm.trans atEntry)
        exact ⟨_, lowered, .inr ⟨⟨q, rfl⟩, fun eq => closed (eq ▸ done)⟩⟩
      · intro next more
        refine ⟨⟨r, q, read, lowered⟩, ?_⟩
        intro prior atPrior
        cases Option.some.inj atPrior
        exact ⟨smaller _ more, bound⟩
    | none =>
      simp only [suspended, record, bind_ok] at decision
      refine ⟨.inl rfl, ?_, ?_⟩
      · intro c done r read
        unfold RecordAt at read
        simp only [read, terms, ground, bind_ok] at decision
        exact ⟨_, decision, .inl done⟩
      · intro q more
        cases stored : input.instructions.val[before.cells.len.val]?.bind
            (RelationalSource.encode input.bodies.val) with
        | none =>
          rw [stored, more] at decision
          cases Result.ok_injective decision
        | some entry =>
          simp only [stored, terms, ground, bind_ok, more] at decision
          exact ⟨⟨entry, q, stored, decision⟩, by simp⟩
  cases d with
  | Done next =>
    obtain ⟨extended, added, saved⟩ := returnedBind finished
    cases Result.ok_injective saved
    have append := pushed added
    refine ⟨⟨?_, by simp⟩, ?_, ?_⟩
    · change Built input extended.val
      rw [append]
      exact built_append (cells := before.cells) hist.built (origin.2.1 next rfl)
    · simp only [clock, append, List.length_append, List.length_singleton]
      rcases origin.1 with none | atMeet
      · simp only [none]
        split_ifs <;> omega
      · rw [atMeet]
        simp
        split <;> omega
    · simp [append]
  | More next =>
    cases Result.ok_injective finished
    obtain ⟨⟨r, q, read, lowered⟩, smaller⟩ := origin.2.2 next rfl
    obtain ⟨pos, e, typed⟩ := more_position valid single within read lowered
    have bound := current_bound (nextKnown.pending rfl typed)
    refine ⟨⟨hist.built, fun _ => ⟨r, q, read, lowered⟩⟩, ?_, Nat.le_succ _⟩
    simp only [clock, len.symm.trans pos, lt_self_iff_false, ite_false]
    cases suspended : before.pending with
    | none => simp only; omega
    | some p =>
      obtain ⟨less, inside⟩ := smaller p suspended
      simp only
      omega

end RwLogVerified.Factor

/-! Total charged work for exact families with at most one point restriction.
Every paid public step advances the table until the root is available. -/
namespace RwLogVerified.Factor

open Aeneas Aeneas.Std Result RwLog rwlog_certificate rwlog_driver family
open SourceCertificate (RawExpr RawProgram)

def Supported (input : machine.Input) : Prop :=
  ∀ {cells c}, Built input cells → cells[input.root.val]? = some c → c ≠ .Open

variable {ctx : Context} {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {s t : State} {spent k : Nat}

theorem Supported.sealed (supported : Supported (inputOf s)) (hist : History (inputOf s) s.table)
    (past : ¬ s.table.cells.len ≤ (inputOf s).root) : Sealed s := by
  have lt : (inputOf s).root.val < s.table.cells.val.length := by
    simpa only [UScalar.le_equiv, alloc.vec.Vec.len_val, not_le] using past
  have found := List.getElem?_eq_getElem lt
  refine ⟨_, ?_, supported hist.built found⟩
  have root : CombinedService.protectedPort.root s.cursor.gate = .ok (inputOf s).root := rfl
  rw [result, rwlog_driver.Query.result, root, bind_ok]
  simp only [family.Table.cell, family.read, StorageRead.read_vec, found, bind_ok]

private theorem accounting (run : Run s spent t) (valid : InputAt ctx raw query tape (inputOf s))
    (ok : TableAt ctx raw tape s.table) (hist : History (inputOf s) s.table)
    (supported : Supported (inputOf s)) (single : SingleMeet tape k)
    (size : s.table.cells.val.length ≤ tape.root.val + 1) :
    History (inputOf t) t.table ∧ t.table.cells.val.length ≤ tape.root.val + 1 ∧
    spent + clock ctx.terms.val.length k s.table ≤ clock ctx.terms.val.length k t.table := by
  induction run with
  | stop => exact ⟨hist, size, by simp⟩
  | @more s m t work out spent call rest ih =>
    have a := advance_transition call
    obtain ⟨next, kept⟩ := a.keep valid ok
    have supports : Supported (inputOf m) := a.stable.symm ▸ supported
    have history : History (inputOf m) s.table := a.stable.symm ▸ hist
    by_cases zero : out.reference.spent.val = 0
    · have same := a.idle (.inr zero)
      obtain ⟨final, len, cost⟩ := ih next kept (same.symm ▸ history) supports (same.symm ▸ size)
      exact ⟨final, len, by rw [same] at cost; simpa only [zero, Nat.zero_add] using cost⟩
    have active : s.table.cells.len ≤ (inputOf s).root := by
      by_contra past
      obtain ⟨c, read, closed⟩ := supported.sealed hist past
      exact zero (sealed_cost call (fun e => closed (Result.ok_injective (read.symm.trans e))))
    obtain ⟨one, ran⟩ := a.progress active zero
    have bound : s.table.cells.len ≤ (inputOf m).root := a.stable.symm ▸ active
    obtain ⟨built, advances, limit⟩ := step_history next ok
      (RelationalSource.plan_record_exact (gateState m)) rfl rfl history single bound ran
    rw [next.root, UScalar.le_equiv, alloc.vec.Vec.len_val] at bound
    change s.table.cells.val.length ≤ tape.root.val at bound
    obtain ⟨final, len, cost⟩ := ih next kept built supports (by omega)
    exact ⟨final, len, by omega⟩

private theorem clock_le (table : family.Table) (terms k : Nat) :
    clock terms k table ≤ table.cells.val.length + terms := by
  unfold clock
  split
  · exact le_rfl
  · cases table.pending <;> simp

theorem Started.bound (init : Started ctx raw query tape s)
    (supported : Supported (inputOf s)) (single : SingleMeet tape k) (run : Run s spent t) :
    spent ≤ tape.root.val + 1 + tape.terms.val.length ∧
    t.table.cells.val.length ≤ tape.root.val + 1 ∧
    (tape.root.val + 1 + tape.terms.val.length ≤ spent → Sealed t) := by
  have blank := Result.ok_injective init.empty
  have hist : History (inputOf s) s.table := by
    rw [← blank]
    constructor
    · intro i c r found
      simp [alloc.vec.Vec.new] at found
    · intro p found
      cases found
  obtain ⟨final, size, cost⟩ := accounting run init.valid (new_exact init.empty) hist supported single
    (by rw [← blank]; simp [alloc.vec.Vec.new])
  have limit := clock_le t.table ctx.terms.val.length k
  rw [init.valid.same] at cost limit
  refine ⟨by omega, size, ?_⟩
  intro enough
  have stable : inputOf t = inputOf s := by
    clear cost size limit final enough hist supported blank init
    induction run with
    | stop => rfl
    | more call _ ih => exact ih.trans (advance_transition call).stable
  have supports : Supported (inputOf t) := stable.symm ▸ supported
  apply supports.sealed final
  rw [stable, init.valid.root, UScalar.le_equiv, alloc.vec.Vec.len_val]
  change ¬ t.table.cells.val.length ≤ tape.root.val
  omega

end RwLogVerified.Factor
