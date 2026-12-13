import RwLogVerified.CombinedService

/-! Realizing graph derivations on the extracted driver for bounded grants. -/

namespace RwLogVerified.RelationalAdvance

open Aeneas Aeneas.Std Result rwlog_certificate rwlog_relational
open FamilyPorts (jointProduct)
open RelationalSource (admittedReader patternReader)

variable {source : gate.AdmittedSource} {start final : State} {used probes reuses : Nat}

theorem bind_after {α β : Type} {m : Result α} {a : α} {b : β} {k : α → Result β}
    (call : m = .ok a) (rest : k a = .ok b) : Aeneas.Std.bind m k = .ok b := by
  rw [call, bind_ok, rest]

private theorem increment (counter limit : Usize) (room : counter.val < limit.val) :
    ∃ next, (counter + 1#usize : Result Usize) = .ok next ∧ next.val = counter.val + 1 := by
  obtain ⟨n, call, size⟩ := Gate.result_witness
    (Usize.add_spec (x := counter) (y := 1#usize) (by scalar_tac))
  exact ⟨n, call, by simpa using size⟩

private theorem count (counter limit : Usize) (room : counter.val < limit.val) (flag : Bool) :
    ∃ next, (if flag then counter + 1#usize else ok counter) = .ok next ∧
      next.val = counter.val + flag.toNat := by
  cases flag with
  | false => exact ⟨counter, rfl, rfl⟩
  | true => exact increment counter limit room

private theorem Run.loop_exact (trace : Run source start used probes reuses final)
    (limit spent p r : Usize) (time : spent.val + used = limit.val) (hp : p.val ≤ spent.val)
    (hr : r.val ≤ spent.val) :
    ∃ p' r', demand.Execution.advance_loop admittedReader patternReader jointProduct
        start source limit spent p r = .ok (final, p', r') ∧
      p'.val = p.val + probes ∧ r'.val = r.val + reuses := by
  induction trace generalizing spent p r with
  | stop state =>
    have full : ¬ spent < limit := by scalar_tac
    refine ⟨p, r, ?_, rfl, rfl⟩
    unfold demand.Execution.advance_loop
    rw [loop.eq_1]
    simp only [demand.Execution.advance_loop.body, full, ite_false, bind_ok]
  | @lower start final plan position record used probes reuses avail requested read lowered _ ih =>
    obtain ⟨next, call, size⟩ := increment spent limit (by omega)
    obtain ⟨p', r', done, pn, rn⟩ := ih next p r (by omega) (by omega) (by omega)
    have room : spent < limit := by scalar_tac
    refine ⟨p', r', ?_, pn, rn⟩
    unfold demand.Execution.advance_loop
    rw [loop.eq_1]
    simp only [demand.Execution.advance_loop.body, room, ite_true, avail, requested, read, lowered,
      call, bind_ok]
    exact done
  | @tick start mid final probe reuse used probes reuses avail requested ran _ ih =>
    obtain ⟨next, call, size⟩ := increment spent limit (by omega)
    obtain ⟨p1, cp, sp⟩ := count p limit (by omega) probe
    obtain ⟨r1, cr, sr⟩ := count r limit (by omega) reuse
    obtain ⟨p', r', done, pn, rn⟩ := ih next p1 r1 (by omega)
      (by cases probe <;> simp at sp <;> omega) (by cases reuse <;> simp at sr <;> omega)
    have room : spent < limit := by scalar_tac
    refine ⟨p', r', ?_, by omega, by omega⟩
    have body : demand.Execution.advance_loop.body admittedReader patternReader jointProduct
        source limit start spent p r = .ok (.cont (mid, next, p1, r1)) := by
      simp only [demand.Execution.advance_loop.body, room, ite_true, avail, requested, ran,
        call, bind_ok]
      change Aeneas.Std.bind (if probe then p + 1#usize else ok p) (fun probes1 =>
        Aeneas.Std.bind (if reuse then r + 1#usize else ok r) (fun reuses1 =>
          ok (ControlFlow.cont (mid, next, probes1, reuses1)))) = _
      rw [cp, bind_ok, cr, bind_ok]
    unfold demand.Execution.advance_loop
    rw [loop.eq_1]
    simp only [body, bind_ok]
    exact done

theorem Run.realize (trace : Run source start used probes reuses final) {grant : Usize}
    (exactGrant : grant.val = used) :
    ∃ p r, demand.Execution.advance admittedReader patternReader jointProduct start source grant =
      .ok ((p, r), final) ∧ p.val = probes ∧ r.val = reuses := by
  obtain ⟨p, r, ran, pn, rn⟩ := trace.loop_exact grant 0#usize 0#usize 0#usize
    (by simpa using exactGrant.symm) le_rfl le_rfl
  refine ⟨p, r, ?_, by simpa using pn, by simpa using rn⟩
  simp only [demand.Execution.advance, ran, bind_ok]
  rfl

/-- Splitting service preserves the exact graph state, pending obligation
and both work counters. This includes a cut inside a product solve. -/
theorem Run.split (trace : Run source start used probes reuses final)
    (n : Nat) (within : n ≤ used) :
    ∃ mid p r p' r', Run source start n p r mid ∧ Run source mid (used - n) p' r' final ∧
      probes = p + p' ∧ reuses = r + r' := by
  induction trace generalizing n with
  | stop state =>
    obtain rfl := Nat.eq_zero_of_le_zero within
    exact ⟨state, 0, 0, 0, 0, .stop _, .stop _, rfl, rfl⟩
  | lower a b c d rest ih =>
    cases n with
    | zero => exact ⟨_, 0, 0, _, _, .stop _, .lower a b c d rest, by simp, by simp⟩
    | succ n =>
      obtain ⟨mid, p, r, p', r', left, right, hp, hr⟩ := ih n (by omega)
      exact ⟨mid, _, _, _, _, .lower a b c d left, by simpa using right, hp, hr⟩
  | tick a b c rest ih =>
    cases n with
    | zero => exact ⟨_, 0, 0, _, _, .stop _, .tick a b c rest, by simp, by simp⟩
    | succ n =>
      obtain ⟨mid, p, r, p', r', left, right, hp, hr⟩ := ih n (by omega)
      exact ⟨mid, _, _, p', r', .tick a b c left, by simpa using right, by omega, by omega⟩

end RwLogVerified.RelationalAdvance

namespace RwLogVerified.CombinedService

open Aeneas Aeneas.Std Result rwlog_certificate rwlog_driver

/-- Given actual protected service and a graph derivation extending through
its grant, the extracted public driver executes that prefix exactly. -/
theorem advance_prefix {before : State} {work : Usize} {report : gate.Advance}
    {available : Bool} {gateAfter : gate.Query} {used probes reuses : Nat}
    {finish : RelationalAdvance.State}
    (tested : before.graph.available = .ok available)
    (gated : before.gate.admitted.protected.advance work available = .ok (report, gateAfter))
    (trace : RelationalAdvance.Run { before.gate.admitted with «protected» := gateAfter }
      before.graph used probes reuses finish)
    (within : report.graph_slots.val ≤ used) :
    ∃ after p r p' r', Cursor.advance protectedPort relationalPort before work =
        .ok ((report, p, r), after) ∧
      after.gate.admitted = { before.gate.admitted with «protected» := gateAfter } ∧
      RelationalAdvance.Run after.gate.admitted after.graph (used - report.graph_slots.val) p' r' finish ∧
      probes = p.val + p' ∧ reuses = r.val + r' := by
  obtain ⟨mid, _, _, p', r', left, right, pc, rc⟩ := trace.split _ within
  obtain ⟨p, r, executed, hp, hr⟩ := left.realize (grant := report.graph_slots) rfl
  refine ⟨⟨⟨{ before.gate.admitted with «protected» := gateAfter }⟩, mid⟩, p, r, p', r',
    ?_, rfl, right, by rw [hp, pc], by rw [hr, rc]⟩
  let tape : PlanTape := ⟨{ before.gate.admitted with «protected» := gateAfter }⟩
  have served : protectedPort.advance before.gate work available = .ok (report, tape) := by
    simp only [protectedPort, gated, bind_ok]
    rfl
  have avail : relationalPort.available before.graph = .ok available := tested
  have slots : protectedPort.slots report = .ok report.graph_slots := rfl
  have ran : relationalPort.advance before.graph tape report.graph_slots = .ok ((p, r), mid) := executed
  rw [Cursor.advance, avail, bind_ok, served, bind_ok]
  apply RelationalAdvance.bind_after slots
  apply RelationalAdvance.bind_after ran
  rfl

end RwLogVerified.CombinedService
