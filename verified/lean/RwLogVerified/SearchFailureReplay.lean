import RwLogVerified.FailureCapture
import RwLogVerified.FailureReplayEval
import RwLogVerified.SearchOptimized

/-!
# Initial search with a checked finite failure snapshot

Capture and re-evaluation share one optional allowance. An exhausted table
closes the search only when its full source grade has been covered and both
public coordinates were unconstrained. Otherwise the retained cursor takes
the existing optimized step.
-/

open Aeneas Aeneas.Std Result
open rwlog_core RwLog RwLog.Optimized

namespace RwLogVerified.SearchFailureReplay

open WordPlan (Reads)
open FailureCapture (atomName)
open FailureReplay (SlotsAt)
open FailureReplayEval (EvalStatusAt initialEval)
open Optimized.FailureReplay (Assignment Mask Snapshot)

private noncomputable def encode (nm : Option Nat → Sym) (sym : Sym) : Option U32 := by
  classical
  exact if h : ∃ key, atomName nm key = sym then some h.choose else none

private theorem encode_code (nm : Option Nat → Sym) (hnm : Function.Injective nm) (key : U32) :
    encode nm (atomName nm key) = some key := by
  unfold encode
  split
  · rename_i h
    have he := Option.some.inj (hnm h.choose_spec)
    have hk : h.choose = key := by scalar_tac
    rw [hk]
  · rename_i h
    exact (h ⟨key, rfl⟩).elim

private theorem decode_code (nm : Option Nat → Sym) {sym : Sym} {key : U32}
    (h : encode nm sym = some key) : atomName nm key = sym := by
  unfold encode at h
  split at h
  · rename_i hex
    cases h
    exact hex.choose_spec
  · contradiction

private theorem atomName_injective (nm : Option Nat → Sym) (hnm : Function.Injective nm) :
    Function.Injective (atomName nm) := by
  intro a b hab
  have hv := Option.some.inj (hnm hab)
  scalar_tac

private def freeMask : Mask 2 U32 := fun _ => none

private def rawMask : Slice (Option U32) := (Array.make 2#usize [none, none]).to_slice

private theorem mask_spec : SlotsAt rawMask freeMask := by
  refine ⟨rfl, ?_⟩
  intro i
  fin_cases i <;> rfl

private theorem accepts_free (values : Assignment 2 U32) : freeMask.Accepts values := by
  intro i key h
  cases h

private theorem exhausted_empty {nm : Option Nat → Sym} (hnm : Function.Injective nm)
    (P : Program) (q : Rel) (raw : failure_replay.Snapshot) (model : Snapshot 2 U32)
    (compiled : FailureReplaySource.compile (encode nm) 0 q = some model)
    (fuel spent : Usize) (finished : failure_replay.Evaluation)
    (exhausted : EvalStatusAt (initialEval raw rawMask 2#usize) model freeMask fuel spent (.Exhausted finished)) :
    P.pairs q = ∅ := by
  have hex := FailureReplayEval.recognized_source_exhausted exhausted (fun _ _ => decode_code nm)
    (atomName_injective nm hnm) P q 0 compiled (Nat.le_refl 2)
  apply Set.eq_empty_of_forall_notMem
  intro pair hpair
  obtain ⟨values, hobs⟩ := FailureReplaySource.compile_observe (fun _ _ => decode_code nm) P q 0 compiled hpair
  have bad : pair ∈ P.pairs q ∩ {pair | ∃ v, freeMask.Accepts v ∧ FailureReplaySource.observe (atomName nm) v = pair} :=
    ⟨hpair, values, accepts_free _, hobs⟩
  rw [hex] at bad
  exact bad

structure CheckAt (P : Program) (q : Rel) (fuel : Usize) (arena next : store.Store)
    (checked : failure_search.Check) : Prop where
  budget : checked.charged.val ≤ fuel.val
  reads : Reads arena next (3 * checked.charged.val)
  empty_exact : checked.empty = true → P.pairs q = ∅

private def Exhausted : failure_replay.EvaluationStatus → Prop
  | .Exhausted _ => True
  | _ => False

private theorem is_exhausted_spec (status : failure_replay.EvaluationStatus) :
    failure_search.is_exhausted status ⦃ empty => empty = true ↔ Exhausted status ⦄ := by
  cases status <;> simp [failure_search.is_exhausted, Exhausted]

variable {nm : Option Nat → Sym} {names : Nat → Name}

/-- Every promoted empty result is exact for the whole source relation.
The paid allowance includes capture and every checked candidate probe. -/
theorem try_empty_spec (hnm : Function.Injective nm) (arena : store.Store) (query : eval.Expr)
    (P : Program) (q : Rel) (fuel entryCapacity : Usize) (hi : Inv arena)
    (hq : ExprAt nm names arena query q) (hr : Room arena (3 * fuel.val)) :
    failure_search.try_empty arena query fuel entryCapacity ⦃ check next => CheckAt P q fuel arena next check ⦄ := by
  unfold failure_search.try_empty
  step with FailureCapture.capture_spec arena query q hi hq (encode nm) (encode_code nm hnm)
    fuel entryCapacity hr as ⟨report, after, check⟩
  have hBudget := check.budget
  have hRead := check.reads
  cases hStatus : report.status with
  | Declined _ => exact (WP.spec_ok _).mpr ⟨hBudget, hRead, by simp⟩
  | Ready table =>
    have hCaptured := check.status
    rw [hStatus] at hCaptured
    obtain ⟨model, hCompiled, hTable⟩ := hCaptured
    step with Usize.sub_spec (x := fuel) (y := report.charged) (by scalar_tac) as ⟨available, hAvailable, _⟩
    step with FailureCapture.snapshot_spec table as ⟨raw, hRaw⟩
    have hSnapshot : FailureReplay.SnapshotAt raw model := hRaw ▸ hTable
    simp only [lift, bind_ok]
    change (do
      let scanned ← failure_replay.reevaluate raw rawMask 2#usize available
      let empty ← failure_search.is_exhausted scanned.status
      let charged ← report.charged + scanned.charged
      ok (({ empty := empty, charged := charged } : failure_search.Check), after)) ⦃ result next => CheckAt P q fuel arena next result ⦄
    step with FailureReplayEval.reevaluate_spec raw model hSnapshot rawMask freeMask mask_spec 2#usize available
      as ⟨scanned, hProbe, hScan⟩
    step with is_exhausted_spec scanned.status as ⟨empty, hEmpty⟩
    step with Usize.add_spec (x := report.charged) (y := scanned.charged) (by scalar_tac) as ⟨charged, hCharged⟩
    refine ⟨by scalar_tac, hRead.mono (by dsimp; omega), ?_⟩
    intro hyes
    have hExhausted := hEmpty.mp hyes
    cases hResult : scanned.status with
    | Exhausted last =>
      rw [hResult] at hScan
      exact exhausted_empty hnm P q raw model hCompiled available scanned.charged last hScan
    | Invalid | Witness | Paused =>
      rw [hResult] at hExhausted
      exact hExhausted.elim

theorem unfolding_try_failure_empty_spec (hnm : Function.Injective nm) (session : eval.Unfolding)
    (query : eval.Expr) (P : Program) (q : Rel) (fuel entryCapacity : Usize)
    (hs : UnfoldingAt nm names P session) (hq : ExprAt nm names session.arena query q)
    (hr : Room session.arena (3 * fuel.val)) :
    eval.Unfolding.try_failure_empty session query fuel entryCapacity ⦃ checked next =>
      UnfoldingAt nm names P next ∧ next.definitions = session.definitions ∧ next.memo = session.memo ∧
      CheckAt P q fuel session.arena next.arena checked ⦄ := by
  unfold eval.Unfolding.try_failure_empty
  step with try_empty_spec hnm session.arena query P q fuel entryCapacity hs.arena hq hr as ⟨checked, arena, hcheck⟩
  exact ⟨⟨hcheck.reads.inv, hs.definitions.extends hcheck.reads.extends, hs.memo.extends hcheck.reads.extends⟩,
    hcheck⟩

/-- The replay attempt changes only the depth-zero work allowance and the
advance function. Covers and closes retain the protected pinned meaning. -/
def failurePolicy (nil : Sym) (P : Program) (q : Rel) (arena : store.Store)
    (sorts : Slice sort_decision.Declaration) (config : optimization_plan.Config)
    (fuel entryCapacity : Usize) : SearchPolicy P q :=
  let base := OptimizationPlan.policy nil P q arena sorts config
  { base with
    advance := fun state => Prod.fst <$> state.advance_failure_replay sorts config fuel entryCapacity
    budget := fun depth => (if depth = 0 then 3 * fuel.val else 0) + base.budget depth }

private theorem optimizedBudget_of_nodes {old next : store.Store} (h : next.nodes.val = old.nodes.val)
    (P : Program) (q : Rel) (nil : Sym) (sorts : Slice sort_decision.Declaration)
    (config : optimization_plan.Config) (depth : Nat) :
    (OptimizationPlan.policy nil P q next sorts config).budget depth =
      (OptimizationPlan.policy nil P q old sorts config).budget depth := by
  simp only [OptimizationPlan.policy, OptimizationPlan.triangleBudget_of_nodes h]

/-- A granted replay attempt never preempts protected progress. A successful
exclusion is an exact report and every decline uses the retained cursor. -/
theorem advance_failure_replay_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {q : Rel} (state : search.Search) (sorts : Slice sort_decision.Declaration)
    (config : optimization_plan.Config) (fuel entryCapacity : Usize) (hs : SearchAt nm names P q state)
    (hB : OptimizationPlan.BooleanAt nm P sorts config.boolean) (hW : OptimizationPlan.WordsAt nm config.word)
    (hr : Room state.unfolding.arena
      ((failurePolicy (nm none) P q state.unfolding.arena sorts config fuel entryCapacity).budget state.depth.val)) :
    state.advance_failure_replay sorts config fuel entryCapacity ⦃ event spent =>
      spent.val ≤ fuel.val ∧ PolicyStep nm names
        (failurePolicy (nm none) P q state.unfolding.arena sorts config fuel entryCapacity) state event ⦄ := by
  let base := OptimizationPlan.policy (nm none) P q state.unfolding.arena sorts config
  let policy := failurePolicy (nm none) P q state.unfolding.arena sorts config fuel entryCapacity
  change Room state.unfolding.arena (policy.budget state.depth.val) at hr
  change state.advance_failure_replay sorts config fuel entryCapacity ⦃ event spent =>
    spent.val ≤ fuel.val ∧ PolicyStep nm names policy state event ⦄
  unfold search.Search.advance_failure_replay
  split
  · have hz : state.depth.val ≠ 0 := by scalar_tac
    have hbudget : policy.budget state.depth.val = base.budget state.depth.val := by
      simp [policy, failurePolicy, hz, base]
    have fallback := fallback_planned_spec base policy state state.unfolding 0 rfl rfl (by simp)
      (by simp [hbudget]) (OptimizationPlan.search_advance_optimized_spec hnm hnames state sorts config hs hB hW (hbudget ▸ hr))
    change state.advance_optimized sorts config ⦃ PolicyStep nm names policy state ⦄ at fallback
    step with fallback as ⟨event, hEvent⟩
    exact ⟨Nat.zero_le _, hEvent⟩
  · have hz : state.depth.val = 0 := by scalar_tac
    have hbudget : policy.budget state.depth.val = 3 * fuel.val + base.budget state.depth.val := by
      simp [policy, failurePolicy, hz, base]
    have hRoom : Room state.unfolding.arena (3 * fuel.val + base.budget state.depth.val) := hbudget ▸ hr
    step with unfolding_try_failure_empty_spec hnm state.unfolding state.query P q fuel entryCapacity
      hs.unfolding hs.query (hRoom.mono (Nat.le_add_right _ _)) as ⟨checked, session, hsession, hdefs, _, hcheck⟩
    have hread := hcheck.reads.mono (Nat.mul_le_mul_left 3 hcheck.budget)
    have hs' : SearchAt nm names P q {state with unfolding := session} :=
      ⟨hsession, hs.query.extends hread.extends, hs.flagsUpper, by simpa only [hdefs] using hs.flagsLength⟩
    let after := OptimizationPlan.policy (nm none) P q session.arena sorts config
    have hSame : after.budget state.depth.val = base.budget state.depth.val :=
      optimizedBudget_of_nodes hread.nodes P q (nm none) sorts config state.depth.val
    have hRoomAfter : Room session.arena (after.budget state.depth.val) := by
      rw [hSame]
      exact hread.room hRoom
    split
    · rename_i hEmpty
      have he : P.pairs q = ∅ := hcheck.empty_exact hEmpty
      have hAnswers : rustAnswerPairs nm session.arena P.sorts.interp eval.Answers.Nil = P.pairs q := by
        rw [he, AnswersAt.nil.pairs_eq]
        simp [Answer.pairs]
      have hTicks : session.arena.ticks.val ≤ state.unfolding.arena.ticks.val + policy.budget state.depth.val := by
        have ht := hread.ticks
        rw [hbudget]
        omega
      step with finish_planned_spec policy state session .Nil hs hsession hdefs hread.extends hTicks hAnswers
        as ⟨event, hEvent⟩
      exact ⟨hcheck.budget, hEvent⟩
    · have fallback := fallback_planned_spec after policy state session (3 * fuel.val) rfl rfl hread.ticks
        (by rw [hbudget, hSame])
        (OptimizationPlan.search_advance_optimized_spec hnm hnames {state with unfolding := session}
          sorts config hs' hB hW hRoomAfter)
      change ({state with unfolding := session} : search.Search).advance_optimized sorts config
        ⦃ PolicyStep nm names policy state ⦄ at fallback
      step with fallback as ⟨event, hEvent⟩
      exact ⟨hcheck.budget, hEvent⟩

/-- A declined check hands the unchanged query, depth and productivity
flags to the ordinary optimized step, along with its paid optional work. -/
theorem advance_failure_replay_declined {state : search.Search} {next : eval.Unfolding}
    {checked : failure_search.Check} (sorts : Slice sort_decision.Declaration)
    (config : optimization_plan.Config) (fuel entryCapacity : Usize) (hdepth : state.depth.val = 0)
    (attempt : state.unfolding.try_failure_empty state.query fuel entryCapacity = ok (checked, next))
    (declined : checked.empty = false) :
    state.advance_failure_replay sorts config fuel entryCapacity = (do
      let event ← ({state with unfolding := next} : search.Search).advance_optimized sorts config
      ok (event, checked.charged)) := by
  unfold search.Search.advance_failure_replay
  split
  · exfalso
    scalar_tac
  · rw [attempt]
    simp only [bind_ok, uncurry_apply_pair, declined, Bool.false_eq_true, ite_false]

/-- Positive-depth calls do no failure work and use the pinned operation. -/
theorem advance_failure_replay_positive {state : search.Search} (sorts : Slice sort_decision.Declaration)
    (config : optimization_plan.Config) (fuel entryCapacity : Usize) (hdepth : state.depth.val ≠ 0) :
    state.advance_failure_replay sorts config fuel entryCapacity = (do
      let event ← state.advance_pinned
      ok (event, 0#usize)) := by
  unfold search.Search.advance_failure_replay
  split
  · rw [advance_optimized_eq_pinned sorts config hdepth]
  · exact (hdepth (by scalar_tac)).elim

end RwLogVerified.SearchFailureReplay
