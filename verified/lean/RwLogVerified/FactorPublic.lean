import RwLogVerified.FactorDriver
import RwLogVerified.FactorMeaning
import RwLogVerified.FactorTable

/-! Public observations of the extracted driver. A negative answer requires an
exact empty family or the protected evaluator's own completion. -/
namespace RwLogVerified.Factor

open Aeneas Aeneas.Std Result RwLog rwlog_certificate rwlog_driver family
open SourceCertificate (RawExpr RawProgram sourceRel returnedBind)
open DirectReference (sourceProgram PublicContract publishedPairs CheckedGate GateRoom)
open CombinedService (protectedPort relationalPort)

def Sealed (s : State) : Prop := ∃ c, result s = .ok c ∧ c ≠ .Open
def Complete (s : State) : Prop := (gateState s).status = .Complete ∨ Sealed s

/-- The second summand uses the actual entry selector at the next row index.
Empty results have no entry. -/
def pairs (ctx : Context) (raw : RawProgram) (s : State) : PRel :=
  publishedPairs ctx.spell (gateState s) (sourceProgram raw).sorts.interp ∪
    {point | ∃ c R, result s = .ok c ∧
      rwlog_driver.Cell.entry c (gateState s).published.len (gateState s).published.len =
        .ok (.Family c) ∧ c ≠ .Open ∧ Exact ctx s.table.cells.val c R ∧ point ∈ R}

structure Started (ctx : Context) (raw : RawProgram) (query : RawExpr)
    (tape : source.SourceTape) (s : State) : Prop where
  valid : InputAt ctx raw query tape (inputOf s)
  checked : CheckedGate raw query tape ctx.spell (gateState s)
  empty : family.Table.new = .ok s.table
  contract : GateRoom (gateState s) → PublicContract (sourceProgram raw) (sourceRel query)
    Gate.BudgetRun (fun q => publishedPairs ctx.spell q (sourceProgram raw).sorts.interp)
    (fun q => q.status = .Complete) (gateState s)

theorem start_total (a : gate.AdmittedSource) : ∃ s, start ⟨a⟩ = .ok s := by
  obtain ⟨cursor, ran⟩ := CombinedService.start_total a
  simp [start, rwlog_driver.Query.start, ran, family.Table.new]

theorem checked_start {Reader : Type} {view : source.NameBytes Reader} {reader' : Reader}
    {Names : Type} {index : rwlog_graph.source_structure.DefinitionNames Names} {before after : Names}
    {raw : RawProgram} {query : RawExpr} {input : machine.Input} {claims : gate.SourceClaims}
    {admitted : gate.AdmittedSource} {structureAt : gate.CheckedStructure} {s : State}
    {pending : gate.PendingStartup} {work left : Usize}
    {witness : Option (rwlog_certificate.rwlog_sorts.sort_wellformed.OwnedCertificate ×
      rwlog_certificate.rwlog_sorts.sort_wellformed.Limits)}
    (bytesAt : SourceCertificate.NameBytesAt view reader')
    (structureRun : gate.check_structure index raw query before = .ok (.Ok structureAt, after))
    (pendingRun : gate.Query.start_with_names view reader' structureAt input claims work =
      .ok (.Ok (some pending), left))
    (finished : pending.finish witness = .ok (.Ok admitted))
    (initialized : start ⟨admitted⟩ = .ok s) :
    ∃ ctx, Started ctx raw query (Gate.inputTape input claims) s := by
  unfold start rwlog_driver.Query.start at initialized
  obtain ⟨cursor, ran, initialized⟩ := returnedBind initialized
  obtain ⟨table, empty, initialized⟩ := returnedBind initialized
  cases Result.ok_injective initialized
  obtain ⟨atGate, _⟩ := CombinedService.start_receipt ran
  obtain ⟨spell, checked, contract⟩ :=
    DirectReference.checked_public_budget_contract bytesAt structureRun pendingRun finished
  obtain ⟨ctx, rfl, valid⟩ := start_input bytesAt structureRun pendingRun finished checked
  exact ⟨ctx, by
    constructor
    · simpa [inputOf, gateState, CombinedService.protectedState, atGate] using valid
    · simpa [gateState, CombinedService.protectedState, atGate] using checked
    · exact empty
    · simpa [gateState, CombinedService.protectedState, atGate] using contract⟩

variable {ctx : Context} {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {s t : State} {spent : Nat}

theorem result_exists (s : State) : ∃ c, result s = .ok c := by
  simp only [result, rwlog_driver.Query.result, CombinedService.protectedPort, bind_ok,
    family.Table.cell, family.read, StorageRead.read_vec]
  split <;> exact ⟨_, rfl⟩

theorem not_sealed (h : ¬ Sealed s) : result s = .ok .Open := by
  obtain ⟨c, read⟩ := result_exists s
  exact (show c = .Open by by_contra ne; exact h ⟨c, read, ne⟩) ▸ read

theorem valid_status (init : Started ctx raw query tape s) (room : GateRoom (gateState s))
    (run : Gate.BudgetRun (gateState s) spent (gateState t)) :
    (gateState t).status = .Pending ∨ (gateState t).status = .Complete := by
  obtain ⟨credits, actual, _⟩ := run.to_public
  have checked := init.checked
  obtain ⟨_, steps, _, status, _, plan, _, observed⟩ :=
    DirectReference.finish_protected_prefix checked.accepted checked.input checked.bodies checked.root
      checked.distinct checked.initial checked.arena credits (fun ran ready _ => room.native ran ready)
  have enough : credits ≤ steps ∨ status = .Complete := by
    rcases observed.exit with ⟨done, _⟩ | ⟨_, _, count, _⟩
    · exact .inr done
    · exact .inl (by omega)
  obtain ⟨_, _, _, same | prior⟩ := actual.compare checked.pending plan enough
  · rw [same.2.2.1]
    exact observed.exit.elim (fun h => .inr h.1) (fun h => .inl h.1)
  · exact .inl prior.2.1

theorem Transition.keep {work : Usize} {out : Report} (a : Transition s t work out)
    (valid : InputAt ctx raw query tape (inputOf s)) (ok : TableAt ctx raw tape s.table) :
    InputAt ctx raw query tape (inputOf t) ∧ TableAt ctx raw tape t.table := by
  have nextValid : InputAt ctx raw query tape (inputOf t) := a.stable.symm ▸ valid
  refine ⟨nextValid, ?_⟩
  by_cases act : s.table.cells.len ≤ (inputOf s).root ∧ out.reference.spent.val ≠ 0
  · exact step_exact nextValid ok (RelationalSource.plan_record_exact (gateState t))
      rfl rfl (a.progress act.1 act.2).2
  · rw [a.idle (by by_cases h : s.table.cells.len ≤ (inputOf s).root
                   · exact .inr (by by_contra ne; exact act ⟨h, ne⟩)
                   · exact .inl h)]
    exact ok

end RwLogVerified.Factor

/-! Universal public guarantees, measured in all charged slots. -/
namespace RwLogVerified.Factor

open Aeneas Aeneas.Std Result RwLog rwlog_certificate rwlog_driver family
open SourceCertificate (RawExpr RawProgram sourceRel)
open DirectReference (sourceProgram PublicContract GateRoom)

variable {ctx : Context} {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {s t : State} {spent : Nat}

theorem Run.cursor (run : Run s spent t) : CombinedService.Run s.cursor spent t.cursor := by
  induction run with
  | stop => exact .stop _
  | more call _ ih =>
    obtain ⟨_, _, served⟩ := (advance_transition call).served
    exact .more served ih

theorem Run.protected (run : Run s spent t) : Gate.BudgetRun (gateState s) spent (gateState t) :=
  run.cursor.protected_run

theorem Run.keeps (run : Run s spent t) (valid : InputAt ctx raw query tape (inputOf s))
    (ok : TableAt ctx raw tape s.table) :
    InputAt ctx raw query tape (inputOf t) ∧ TableAt ctx raw tape t.table := by
  induction run with
  | stop => exact ⟨valid, ok⟩
  | more call _ ih =>
    obtain ⟨next, kept⟩ := (advance_transition call).keep valid ok
    exact ih next kept

theorem Started.exact (init : Started ctx raw query tape s) (run : Run s spent t)
    {c : Cell} (found : result t = .ok c) :
    Exact ctx t.table.cells.val c ((sourceProgram raw).pairs (sourceRel query)) := by
  obtain ⟨valid, ok⟩ := run.keeps init.valid (new_exact init.empty)
  simp only [result, rwlog_driver.Query.result, CombinedService.protectedPort, bind_ok] at found
  exact root_exact valid ok found

theorem Started.sound (init : Started ctx raw query tape s) (room : GateRoom (gateState s))
    (run : Run s spent t) : pairs ctx raw t ⊆ (sourceProgram raw).pairs (sourceRel query) := by
  rintro point (prior | ⟨c, R, read, _, closed, meaning, member⟩)
  · exact (init.contract room).sound run.protected prior
  · exact (meaning.unique (init.exact run read) closed) ▸ member

theorem Started.completeReport (init : Started ctx raw query tape s) (room : GateRoom (gateState s))
    (run : Run s spent t) (done : Complete t) :
    pairs ctx raw t = (sourceProgram raw).pairs (sourceRel query) := by
  apply Set.Subset.antisymm (init.sound room run)
  intro point member
  rcases done with gateDone | ⟨c, read, closed⟩
  · exact .inl (((init.contract room).completeReport run.protected gateDone).symm ▸ member)
  have meaning := init.exact run read
  have present : c ≠ .Empty := by
    rintro rfl
    have empty := meaning.unique .empty closed
    rw [empty] at member
    exact member
  exact .inr ⟨c, _, read, family_entry closed present _, closed, meaning, member⟩

theorem Started.symbolic (init : Started ctx raw query tape s) (room : GateRoom (gateState s))
    (n : Nat) : ∃ required : Nat, ∀ {after credits}, Run s credits after → required ≤ credits →
    Optimized.EpochTrace.runtime.emittedPairs (sourceProgram raw) (sourceRel query) n ⊆ pairs ctx raw after := by
  obtain ⟨required, seen⟩ := (init.contract room).symbolic n
  exact ⟨required, fun actual enough _ member => .inl (seen actual.protected enough member)⟩

theorem Started.complete (init : Started ctx raw query tape s) (room : GateRoom (gateState s))
    (point : GTerm × GTerm) (member : point ∈ (sourceProgram raw).pairs (sourceRel query)) :
    ∃ required : Nat, ∀ {after credits}, Run s credits after → required ≤ credits →
      point ∈ pairs ctx raw after := by
  obtain ⟨required, seen⟩ := (init.contract room).complete point member
  exact ⟨required, fun actual enough => .inl (seen actual.protected enough)⟩

theorem Started.preservesTermination (init : Started ctx raw query tape s) (room : GateRoom (gateState s))
    (halts : Epoch1.Reference.Terminates (Epoch1.ofProgram (sourceProgram raw))
      (Epoch1.ofRel (sourceRel query))) :
    ∃ required : Nat, ∀ {after credits}, Run s credits after → required ≤ credits → Complete after := by
  obtain ⟨required, done⟩ := (init.contract room).preservesTermination halts
  exact ⟨required, fun actual enough => .inl (done actual.protected enough)⟩

theorem Run.append {u : State} {extra : Nat} (first : Run s spent t) (next : Run t extra u) :
    Run s (spent + extra) u := by
  induction first with
  | stop => simpa using next
  | more call _ ih => rw [Nat.add_assoc]; exact .more call (ih next)

/-- Completion and emission ranges on public receipts come from the same state
as subsequent calls to status and the answer selector. -/
theorem receipt {out : Report} {work : Usize} (call : advance s work = .ok (out,t)) :
    (out.exact = true ∨ out.reference.status = .Complete ↔ Complete t) ∧
    ∃ old new, result s = .ok old ∧ result t = .ok new ∧
      rwlog_driver.Cell.count old (gateState s).published.len = .ok out.first ∧
      rwlog_driver.Cell.count new (gateState t).published.len = .ok out.end := by
  obtain ⟨old, new, a, b, certified, first, last, status⟩ := (advance_transition call).observation
  refine ⟨?_, old, new, a, b, first, last⟩
  rw [status, certified, or_comm]
  simp [Complete, Sealed, b]

end RwLogVerified.Factor

namespace RwLogVerified.Factor

open Aeneas Aeneas.Std Result rwlog_certificate rwlog_driver family

/-- Count positive caller grants independently of the implementation's
reported spend. Arbitrary zero-grant polls may be interleaved. -/
inductive Grants : State → Nat → State → Prop where
  | stop (s : State) : Grants s 0 s
  | more {s m t : State} {work : Usize} {out : Report} {positive : Nat}
      (call : advance s work = .ok (out, m)) (rest : Grants m positive t) :
      Grants s ((if work.val = 0 then 0 else 1) + positive) t

def Waiting (s : State) : Prop := result s = .ok .Open ∧ (gateState s).status = .Pending

private theorem prior {work : Usize} {available : Bool} {first last : Gate.State}
    {events : List (Option machine.Step)} (trace : Gate.Service work available first events last)
    (pending : (Gate.stateQuery last).status = .Pending) :
    (Gate.stateQuery first).status = .Pending := by
  cases trace with
  | stop => exact pending
  | more _ served _ _ _ =>
    cases served with
    | tick before _ _ _ _ => exact before

private theorem waiting_before {s t : State} {work : Usize} {out : Report}
    (call : advance s work = .ok (out, t)) (waiting : Waiting t) : Waiting s := by
  have a := advance_transition call
  obtain ⟨_, _, served⟩ := a.served
  obtain ⟨_, _, gated⟩ := (CombinedService.advance_phases served).gated
  obtain ⟨_, trace, _⟩ := Gate.advance_trace gated
  refine ⟨?_, prior trace waiting.2⟩
  by_contra closed
  have same := a.idle (.inr (sealed_cost call closed))
  have root (q : State) : result q = q.table.cell (inputOf q).root := by
    simp only [result, rwlog_driver.Query.result, CombinedService.protectedPort, bind_ok]
    rfl
  apply closed
  rw [root, ← a.stable, ← same, ← root]
  exact waiting.1

theorem Grants.accounted {s t : State} {positive : Nat} (g : Grants s positive t) :
    ∃ spent, Run s spent t ∧ (Waiting t → Waiting s ∧ positive ≤ spent) := by
  induction g with
  | stop => exact ⟨0, .stop _, fun h => ⟨h, le_rfl⟩⟩
  | @more s m t work out count call _ ih =>
    obtain ⟨spent, run, progress⟩ := ih
    refine ⟨_, .more call run, ?_⟩
    intro waiting
    obtain ⟨middle, enough⟩ := progress waiting
    have before := waiting_before call middle
    refine ⟨before, Nat.add_le_add ?_ enough⟩
    split
    · exact Nat.zero_le _
    · rename_i positive
      exact (paid_service call positive before.1).resolve_right (fun no => no middle.2)

end RwLogVerified.Factor
