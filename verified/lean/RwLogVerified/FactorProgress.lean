import RwLogVerified.FactorPublic
import RwLogVerified.FactorDriver
import RwLogVerified.FactorHistory

/-! A single credit reaches the inner cursor unchanged while the root is open. -/
namespace RwLogVerified.Factor

open Aeneas Aeneas.Std Result rwlog_certificate rwlog_driver family
open CombinedService (protectedPort relationalPort)

theorem unit_total {s : State} (openRoot : result s = .ok .Open)
    (room : (inputOf s).root.val < Usize.max)
    (inner : ∃ out probes reuses cursor, Cursor.advance protectedPort relationalPort s.cursor 1#usize =
      .ok ((out, probes, reuses), cursor)) : ∃ out t, advance s 1#usize = .ok (out, t) := by
  obtain ⟨out, probes, reuses, cursor, served⟩ := inner
  have root : protectedPort.root s.cursor.gate = .ok (inputOf s).root := rfl
  rw [result, rwlog_driver.Query.result, root, bind_ok] at openRoot
  have progress : ∃ table, (if s.table.cells.len ≤ (inputOf s).root then
      if out.spent != 0#usize then s.table.step reader cursor.gate else ok s.table
      else ok s.table) = .ok table := by
    split
    · rename_i active
      split
      · apply step_total s cursor
        have length : s.table.cells.len.val = s.table.cells.val.length := alloc.vec.Vec.len_val _
        rw [← length]
        exact Nat.lt_of_le_of_lt active room
      · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨table, stepped⟩ := progress
  obtain ⟨value, read⟩ := result_exists { s with table }
  simp only [result, rwlog_driver.Query.result, root, bind_ok] at read
  change table.cell (inputOf s).root = .ok value at read
  obtain ⟨flag, decided⟩ : ∃ flag, rwlog_driver.Cell.exact value = .ok flag := by
    cases value <;> simp [rwlog_driver.Cell.exact]
  obtain ⟨first, before, _⟩ := Gate.result_witness (count_exact .Open out.first)
  obtain ⟨last, after, _⟩ := Gate.result_witness (count_exact value out.end)
  have opened : rwlog_driver.Cell.exact .Open = .ok false := by simp [rwlog_driver.Cell.exact]
  simp only [advance, rwlog_driver.Query.advance, root, bind_ok, openRoot, family.Table.len,
    opened, Bool.false_eq_true, ↓reduceIte, ite_self, served, counters]
  refine ⟨⟨out, probes, reuses, flag, first, last⟩, ⟨cursor, table⟩, ?_⟩
  change Aeneas.Std.bind _ _ = _
  simp only [stepped, bind_ok, read, decided, before, after]

end RwLogVerified.Factor

/-! Existence of public traces assuming the existing inner cursor can execute a
single slot. No success, progress or exactness hypothesis on the family evaluator. -/
namespace RwLogVerified.Factor

open Aeneas Aeneas.Std Result RwLog rwlog_certificate rwlog_driver family
open SourceCertificate (RawExpr RawProgram sourceRel ExprAt)
open DirectReference (sourceProgram PublicContract GateRoom)
open CombinedService (protectedPort relationalPort)

def CursorTotal (s : State) : Prop :=
  ∀ {t spent}, Run s spent t → ¬ Complete t →
    ∃ out probes reuses cursor, Cursor.advance protectedPort relationalPort t.cursor 1#usize =
      .ok ((out, probes, reuses), cursor)

variable {ctx : Context} {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {s t : State} {spent k : Nat}

private theorem root_room (valid : InputAt ctx raw query tape (inputOf t)) :
    (inputOf t).root.val < Usize.max := by
  have typed := valid.accepted.queryAt
  rw [valid.root]
  have bound : tape.root.val < tape.expressions.val.length := by
    cases typed <;> grind
  exact lt_of_lt_of_le bound tape.expressions.property

/-- Either a completed observation is available, or the public driver can
supply another paid slot. The zero-spent case cannot mask an invalid gate. -/
theorem Started.reach (init : Started ctx raw query tape s) (room : GateRoom (gateState s))
    (inner : CursorTotal s) (required : Nat) :
    ∃ after credits, Run s credits after ∧ (Complete after ∨ required ≤ credits) := by
  induction required with
  | zero => exact ⟨_, _, .stop s, .inr le_rfl⟩
  | succ n ih =>
    obtain ⟨t, used, ran, reached⟩ := ih
    by_cases done : Complete t
    · exact ⟨_, _, ran, .inl done⟩
    have free := not_sealed (fun h => done (.inr h))
    have valid := (ran.keeps init.valid (new_exact init.empty)).1
    obtain ⟨out, u, call⟩ := unit_total free (root_room valid) (inner ran done)
    have trace := ran.append (.more call (.stop u))
    refine ⟨_, _, trace, ?_⟩
    rcases unit_service call free with paid | terminal
    · have enough := reached.resolve_left done
      exact .inr (by omega)
    · exact .inl (.inl ((valid_status init room trace.protected).resolve_left terminal))

theorem Started.finish (init : Started ctx raw query tape s) (room : GateRoom (gateState s))
    (inner : CursorTotal s) (supported : Supported (inputOf s)) (single : SingleMeet tape k) :
    ∃ after credits, Run s credits after ∧ Complete after ∧
      credits ≤ tape.root.val + 1 + tape.terms.val.length ∧
      after.table.cells.val.length ≤ tape.root.val + 1 ∧
      pairs ctx raw after = (sourceProgram raw).pairs (sourceRel query) := by
  obtain ⟨t, n, ran, done⟩ := init.reach room inner (tape.root.val + 1 + tape.terms.val.length)
  obtain ⟨bound, size, exactAt⟩ := init.bound supported single ran
  have finished : Complete t := done.elim id (fun enough => .inr (exactAt enough))
  exact ⟨_, _, ran, finished, bound, size, init.completeReport room ran finished⟩

/-- Same contract as the protected gate for the extracted public driver.
All universal clauses also hold without the existence premise (FactorPublic). -/
theorem Started.public_contract (init : Started ctx raw query tape s) (room : GateRoom (gateState s))
    (inner : CursorTotal s) :
    PublicContract (sourceProgram raw) (sourceRel query) Run (pairs ctx raw) Complete s := by
  have wf := (init.contract room).wellFormed
  refine ⟨wf, fun run => init.sound room run, init.symbolic room,
    fun run => init.completeReport room run, init.preservesTermination room, ?_⟩
  rw [Optimized.EpochTrace.allEmittedPairs_eq_pairs wf]
  ext point
  constructor
  · rintro ⟨t, n, run, member⟩
    exact init.sound room run member
  · intro member
    obtain ⟨required, seen⟩ := init.complete room point member
    obtain ⟨t, n, ran, done | enough⟩ := init.reach room inner required
    · exact ⟨_, _, ran, (init.completeReport room ran done).symm ▸ member⟩
    · exact ⟨_, _, ran, seen ran enough⟩

end RwLogVerified.Factor

namespace RwLogVerified.Factor

open RwLog rwlog_certificate
open SourceCertificate (RawExpr RawProgram sourceRel)
open DirectReference (sourceProgram PublicContract GateRoom)

variable {ctx : Context} {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {s t : State} {spent : Nat}

theorem Run.grants (run : Run s spent t) : ∃ count, Grants s count t := by
  induction run with
  | stop => exact ⟨_, .stop _⟩
  | more call _ ih =>
    obtain ⟨_, rest⟩ := ih
    exact ⟨_, .more call rest⟩

/-- Count caller requests, so a zero-spend implementation could not satisfy
the coverage clauses simply by refusing all positive grants. -/
theorem Started.grant_contract (init : Started ctx raw query tape s) (room : GateRoom (gateState s))
    (inner : CursorTotal s) :
    PublicContract (sourceProgram raw) (sourceRel query) Grants (pairs ctx raw) Complete s := by
  have checked := init.public_contract room inner
  have progress {u : State} {count : Nat} (calls : Grants s count u) :
      ∃ work, Run s work u ∧ (count ≤ work ∨ Complete u) := by
    obtain ⟨work, run, charged⟩ := calls.accounted
    refine ⟨_, run, ?_⟩
    by_cases done : Complete u
    · exact .inr done
    have opened := not_sealed (fun h => done (.inr h))
    have pending := (valid_status init room run.protected).resolve_right (fun h => done (.inl h))
    exact .inl (charged ⟨opened, pending⟩).2
  refine ⟨checked.wellFormed, ?_, ?_, ?_, ?_, ?_⟩
  · intro after count calls
    obtain ⟨_, run, _⟩ := calls.accounted
    exact checked.sound run
  · intro n
    obtain ⟨required, covered⟩ := checked.symbolic n
    refine ⟨required, ?_⟩
    intro after count calls enough
    obtain ⟨work, run, paid | done⟩ := progress calls
    · exact covered run (enough.trans paid)
    rw [checked.completeReport run done]
    obtain ⟨_, _, trace, seen⟩ := DirectReference.reference_coverage init.checked room n
    obtain ⟨_, actual, _⟩ := trace.to_budget
    exact seen.trans ((init.contract room).sound actual)
  · intro after count calls
    obtain ⟨_, run, _⟩ := calls.accounted
    exact checked.completeReport run
  · intro terminates
    obtain ⟨required, done⟩ := checked.preservesTermination terminates
    refine ⟨required, ?_⟩
    intro after count calls enough
    obtain ⟨_, run, paid | closed⟩ := progress calls
    · exact done run (enough.trans paid)
    · exact closed
  · rw [← checked.equivalent]
    ext point
    constructor
    · rintro ⟨after, _, calls, member⟩
      obtain ⟨_, run, _⟩ := calls.accounted
      exact ⟨_, _, run, member⟩
    · rintro ⟨after, _, run, member⟩
      obtain ⟨_, calls⟩ := run.grants
      exact ⟨_, _, calls, member⟩

end RwLogVerified.Factor
