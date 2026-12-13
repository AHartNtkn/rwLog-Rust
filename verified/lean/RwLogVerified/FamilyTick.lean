import RwLogVerified.FamilyProjection
import RwLogVerified.RelationalGrant
import RwLogVerified.FamilyReadback

/-! Charging a selected scoped product to the actual demand stack. -/
namespace RwLogVerified.FamilyTick

open Aeneas Aeneas.Std Result rwlog_certificate rwlog_relational
open FamilyCandidate (Candidate withSystem)
open FamilyPorts (Joint jointProduct)
open RelationalSource (patternReader)
open RelationalAdvance (State Run keyIndex workQueue)
open alloc.vec (Vec)

abbrev Task := demand.Task Joint

/-- The top demand has consumed its inputs and is running a selected product. -/
structure Active (s : State) (depth table : Usize) (task : Task)
    (region : planner.Region) (candidate : Candidate) : Prop where
  available : s.available = .ok true
  planned : planner.Planner.request keyIndex workQueue s.plan = .ok none
  live : s.height ≠ 0#usize
  top : (s.height - 1#usize : Result Usize) = .ok depth
  read : s.stack.val[depth.val]? = some (some task)
  body : planner.Planner.region keyIndex workQueue s.plan task.region = .ok (some region)
  drained : ¬ task.input.pending.len > 0#usize
  collected : ¬ task.layout.unions.len < task.factor
  ready : ¬ task.factor < region.factors.len
  found : index.Radix.Insts.Rwlog_relationalIndexIndex.get s.table_at task.region = .ok (some table)
  supported : task.supported = true
  current : task.candidate = some candidate

def resume (s : State) (depth : Usize) (task : Task) (next : Option Candidate) : State :=
  { s with stack := s.stack.set depth (some { task with candidate := next }) }

variable {s : State} {depth table : Usize} {task : Task} {region : planner.Region}
  {candidate updated : Candidate} {source : gate.AdmittedSource}

private theorem read_mut {α : Type} {v : Vec α} {i : Usize} {x : α} (read : v.val[i.val]? = some x) :
    Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = .ok (x, Vec.set v i) := by
  rw [Vec.index_mut_slice_index]
  simp [Vec.index_mut_usize, Vec.index_usize, read]

/-- Only a finished product writes the family. The empty and pending branches
preserve all demands, including the previously stored solutions. -/
theorem Active.dispatch (active : Active s depth table task region candidate)
    {tag : U8} {finish : State}
    (step : candidate.step patternReader jointProduct source task.layout region s.tables.deref =
      .ok (tag, updated))
    (result : (tag = 0#u8 ∧ finish = resume s depth task (some updated)) ∨
      (tag = 2#u8 ∧ finish = resume s depth task none) ∨
      (tag = 1#u8 ∧ ∃ entry span spans,
        s.tables.val[table.val]? = some entry ∧ updated.finish jointProduct = .ok span ∧
        entry.family.spans.push span = .ok spans ∧
        finish = { resume s depth task none with
          tables := s.tables.set table { entry with family := { entry.family with spans } } })) :
    s.tick patternReader jointProduct source = .ok ((false, false), finish) := by
  rw [demand.Execution.tick, ite_eq_right active.live, active.top, bind_ok, read_mut active.read, bind_ok]
  apply RelationalAdvance.bind_after active.body
  simp (config := { zetaHave := true }) only [active.drained, active.collected,
    active.ready, active.found, active.supported, ite_true, ite_false, bind_ok, active.current]
  apply RelationalAdvance.bind_after step
  rw [← active.supported]
  rcases result with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, entry, span, spans, read, done, pushed, rfl⟩
  · rfl
  · rfl
  · apply RelationalAdvance.bind_after (read_mut read)
    apply RelationalAdvance.bind_after done
    apply RelationalAdvance.bind_after pushed
    rfl

private theorem Active.resumed (active : Active s depth table task region candidate) (next : Candidate) :
    Active (resume s depth task (some next)) depth table { task with candidate := some next } region next := by
  refine ⟨active.available, active.planned, active.live, active.top, ?_, active.body,
    active.drained, active.collected, active.ready, active.found, active.supported, rfl⟩
  have inside := (List.getElem?_eq_some_iff.mp active.read).1
  simp [resume, Vec.set_val_eq, inside]

private theorem tick_after {start finish : State} {used probes reuses : Nat}
    (prior : Run source start used probes reuses s) (available : s.available = .ok true)
    (planned : planner.Planner.request keyIndex workQueue s.plan = .ok none)
    (step : s.tick patternReader jointProduct source = .ok ((false, false), finish)) :
    Run source start (used + 1) probes reuses finish := by
  induction prior with
  | stop => exact .tick available planned step (.stop _)
  | lower a b c d _ ih => exact .lower a b c d (ih available planned step)
  | tick a b c _ ih => exact .tick a b c (ih available planned step)

/-- The actual demand service follows every pending candidate step. Neither
the tables nor the current join position change during matching. -/
theorem Active.matching (active : Active s depth table task region candidate)
    {n : Nat} {system : rwlog_term.direct.System}
    (trace : FamilyCandidate.Reaches source task.layout region s.tables.deref candidate n system) :
    ∃ final, Run source s n 0 0 final ∧ final.tables = s.tables ∧
      Active final depth table { task with candidate := some (withSystem candidate system) }
        region (withSystem candidate system) := by
  induction trace with
  | start =>
    have same : { task with candidate := some candidate } = task := by rw [← active.current]
    refine ⟨s, .stop _, rfl, ?_⟩
    change Active s _ _ { task with candidate := some candidate } _ candidate
    rw [same]
    exact active
  | @pending n before after _ call ih =>
    obtain ⟨mid, ran, stable, ready⟩ := ih
    rw [← stable] at call
    exact ⟨resume mid depth task (some (withSystem candidate after)),
      tick_after ran ready.available ready.planned (ready.dispatch call (.inl ⟨rfl, rfl⟩)),
      stable, ready.resumed (withSystem candidate after)⟩

/-- A refutation clears the candidate in its charged slot, preserving the
join continuation and every previously retained answer. -/
theorem Active.reject (active : Active s depth table task region candidate)
    (rejected : ∃ n before after,
      FamilyCandidate.Reaches source task.layout region s.tables.deref candidate n before ∧
      (withSystem candidate before).step patternReader jointProduct source task.layout region s.tables.deref =
        .ok (2#u8, withSystem candidate after)) :
    ∃ n final, Run source s (n + 1) 0 0 final ∧ final.tables = s.tables ∧
      final.stack.val[depth.val]? = some (some { task with candidate := none }) := by
  obtain ⟨n, before, after, trace, call⟩ := rejected
  obtain ⟨mid, ran, stable, ready⟩ := active.matching trace
  rw [← stable] at call
  refine ⟨n, resume mid depth task none, tick_after ran ready.available ready.planned
    (ready.dispatch call (.inr (.inl ⟨rfl, rfl⟩))), stable, ?_⟩
  have inside := (List.getElem?_eq_some_iff.mp ready.read).1
  simp [resume, Vec.set_val_eq, inside]

/-- A completed readback adds precisely one span to the current demand.
It does not replace earlier rows or confuse finishing one candidate with
sealing the whole demand. -/
theorem Active.store (active : Active s depth table task region candidate)
    (projecting : FamilyReadback.Projecting task.layout region candidate)
    (empty : candidate.product.walk.stack.val = [])
    (exhausted : candidate.product.cursor.val = region.interface.val.length + candidate.product.guards.val.length)
    (source : gate.AdmittedSource) {entry : demand.Table} (read : s.tables.val[table.val]? = some entry)
    (room : entry.family.spans.val.length < Usize.max) :
    ∃ final spans, Run source s 1 0 0 final ∧
      final = { resume s depth task none with
        tables := s.tables.set table { entry with family := { entry.family with spans } } } ∧
      spans.val = entry.family.spans.val ++ [(candidate.product.output.terms,
        candidate.product.output.columns, candidate.product.output.guards)] := by
  obtain ⟨call, done⟩ := FamilyReadback.completed_finish projecting source s.tables.deref empty exhausted
  obtain ⟨spans, pushed, records⟩ := Gate.result_witness
    (Vec.push_spec entry.family.spans (candidate.product.output.terms,
      candidate.product.output.columns, candidate.product.output.guards) room)
  refine ⟨_, spans, ?_, rfl, records⟩
  exact .tick active.available active.planned
    (active.dispatch call (.inr (.inr ⟨rfl, _, _, spans, read, done, pushed, rfl⟩))) (.stop _)

end RwLogVerified.FamilyTick

namespace RwLogVerified.CombinedService

open Aeneas Aeneas.Std Result rwlog_certificate rwlog_relational rwlog_driver RwLog
open FamilyCandidate (Candidate Selected selected_terminates)
open FamilyTick (Active Task)
open Runtime.Term (Equation InitialEquations BootAt Room TermAt)
open RegionArena (atZero)
open SourceCertificate (rawPattern)

variable {before : State} {depth table : Usize} {task : Task} {region : planner.Region}
  {candidate : Candidate} {work : Usize} {report : gate.Advance} {gateAfter : gate.Query}

/-- ACASE04 on the combined driver from an imported matching problem.
Any grant through the refutation leaves exactly the outstanding suffix.
At the rejection boundary no answer has been inserted in any table. -/
theorem advance_occurs (active : Active before.graph depth table task region candidate)
    (gated : before.gate.admitted.protected.advance work true = .ok (report, gateAfter))
    (selected : Selected task.layout region candidate)
    {names : Nat → Sym} (distinct : Function.Injective names) {width : Usize} {eqs : List Equation}
    (typed : InitialEquations candidate.product.arena.nodes.deref names width eqs)
    (boot : BootAt eqs width candidate.product.arena.solver)
    (space : ∀ n state, RegionSolve.Run candidate.product.arena n state →
      state.solver.state.bindings.val.length = width.val → Room state.solver.state)
    {port lhs rhs x y : Usize} {p : Pat}
    (shared : TermAt candidate.product.arena.nodes.deref names width.val (atZero port) p)
    (left : TermAt candidate.product.arena.nodes.deref names width.val (atZero lhs)
      (rawPattern (OccursFamily.repeated x)))
    (right : TermAt candidate.product.arena.nodes.deref names width.val (atZero rhs)
      (rawPattern (OccursFamily.nested y)))
    (first : (atZero port, atZero lhs) ∈ eqs) (second : (atZero port, atZero rhs) ∈ eqs) :
    ∃ n final, final.tables = before.graph.tables ∧
      final.stack.val[depth.val]? = some (some { task with candidate := none }) ∧
      RelationalAdvance.Run { before.gate.admitted with «protected» := gateAfter }
        before.graph (n + 1) 0 0 final ∧
      (report.graph_slots.val ≤ n + 1 → ∃ after,
        Cursor.advance protectedPort relationalPort before work = .ok ((report, 0#usize, 0#usize), after) ∧
        RelationalAdvance.Run after.gate.admitted after.graph (n + 1 - report.graph_slots.val) 0 0 final) := by
  have decided := selected_terminates selected { before.gate.admitted with «protected» := gateAfter }
    before.graph.tables.deref names distinct width eqs typed boot space
  obtain ⟨n, final, ran, kept, cleared⟩ :=
    active.reject (decided.occurs shared left right first second)
  refine ⟨n, final, kept, cleared, ran, fun within => ?_⟩
  obtain ⟨after, a, b, p', r', call, _, remaining, hp, hr⟩ :=
    advance_prefix active.available gated ran within
  have az : a = 0#usize := UScalar.eq_of_val_eq (by change a.val = 0; omega)
  have bz : b = 0#usize := UScalar.eq_of_val_eq (by change b.val = 0; omega)
  exact ⟨after, by simpa only [az, bz] using call,
    by rwa [show p' = 0 by omega, show r' = 0 by omega] at remaining⟩

/-- One graph slot suffices to deposit an exhausted projection. The driver
returns the original protected report and preserves the other demands. -/
theorem advance_store (active : Active before.graph depth table task region candidate)
    (gated : before.gate.admitted.protected.advance work true = .ok (report, gateAfter))
    (grant : report.graph_slots.val = 1)
    (projecting : FamilyReadback.Projecting task.layout region candidate)
    (empty : candidate.product.walk.stack.val = [])
    (exhausted : candidate.product.cursor.val = region.interface.val.length + candidate.product.guards.val.length)
    {entry : demand.Table} (read : before.graph.tables.val[table.val]? = some entry)
    (room : entry.family.spans.val.length < Usize.max) :
    ∃ after spans, Cursor.advance protectedPort relationalPort before work =
        .ok ((report, 0#usize, 0#usize), after) ∧
      after.graph = { FamilyTick.resume before.graph depth task none with
        tables := before.graph.tables.set table { entry with family := { entry.family with spans } } } ∧
      spans.val = entry.family.spans.val ++ [(candidate.product.output.terms,
        candidate.product.output.columns, candidate.product.output.guards)] := by
  obtain ⟨final, spans, ran, stored, rows⟩ := active.store projecting empty exhausted
    { before.gate.admitted with «protected» := gateAfter } read room
  obtain ⟨after, a, b, _, _, call, _, remaining, hp, hr⟩ :=
    advance_prefix active.available gated ran grant.le
  have az : a = 0#usize := UScalar.eq_of_val_eq (by change a.val = 0; omega)
  have bz : b = 0#usize := UScalar.eq_of_val_eq (by change b.val = 0; omega)
  rw [grant, Nat.sub_self] at remaining
  cases remaining
  exact ⟨after, spans, by simpa only [az, bz] using call, stored, rows⟩

end RwLogVerified.CombinedService
