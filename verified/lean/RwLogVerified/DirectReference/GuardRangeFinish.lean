import RwLogVerified.DirectReference.ReadFinish

/-! A finite guard range finishes by servicing each selected term and its
bounded guard write on the real reader. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open Runtime.Term (Node View)

def ReaderRoom (reader : readback.Readback) (nodes : alloc.vec.Vec Node)
    (guards : alloc.vec.Vec Usize) : Prop :=
  TermRoom reader.reifier nodes ∧ guards.val.length < Usize.max

/-- The native cursor finishes the current source or solved range in finite
work, with exact guard prefix accumulation and retained prior endpoints. -/
theorem guard_range_finishes (ctx : ReadContext) (input : machine.Input) (base : List Usize)
    (side : GuardSide) (reader : readback.Readback) (cursor : Usize)
    (nodes : alloc.vec.Vec Node) (guards : alloc.vec.Vec Usize) (left right : Pat) (past done pending : List Pat)
    (state : GuardCursorAt ctx input base side cursor reader nodes.deref guards left right past done pending)
    (idle : ReaderIdle ctx reader nodes.deref) (rank : View → Nat) (order : ReadOrder ctx rank)
    (well : ctx.Well) (source : input.terms.deref = ctx.source)
    (space : ∀ n current recent written, ReadRun input reader nodes guards n current recent written →
      ReaderRoom current recent written) :
    ∃ n after recent written arrived, ReadRun input reader nodes guards n after recent written ∧
      ReaderIdle ctx after recent.deref ∧
      GuardCursorAt ctx input base side arrived after recent.deref written left right past (done ++ pending) [] ∧
      after.first = reader.first ∧ after.second = reader.second := by
  induction pending generalizing reader cursor nodes guards done with
  | nil =>
    exact ⟨0, reader, nodes, guards, cursor, .root _ _ _, idle, by simpa using state, rfl, rfl⟩
  | cons goal rest ih =>
    obtain ⟨⟨event, started, currentNodes, currentGuards⟩, begin, reported, sameNodes, sameGuards,
      running, unblocked, reifierAt, startedAt⟩ :=
      read_result (begin_guard ctx input base side reader cursor nodes guards left right goal past done rest state idle)
    subst event
    subst currentNodes
    subst currentGuards
    have beginRun : ReadRun input reader nodes guards 1 started nodes guards := (ReadRun.root _ _ _).step begin
    obtain ⟨ids, _, inputLayout, _⟩ := state.buffer.values
    obtain ⟨view, read, exactInput⟩ := guard_range_input state.range rfl state.position state.scope inputLayout
    have selected : reader.root_view input guards.deref = .ok (some view) := by
      cases side <;> simpa only [readback.Readback.root_view, state.root, GuardSide.root, GuardSide.range] using read
    have eligible : RootInside reader := by
      cases side <;> simpa only [RootInside, state.root, GuardSide.root, GuardSide.range] using state.inside
    have began := begin_root_spec ctx reader input nodes guards goal view exactInput selected idle.idle idle.noAppend
      eligible idle.phase idle.emptyFrames idle.emptyValues idle.arena idle.topological idle.alpha idle.memo
    rw [begin] at began
    obtain ⟨_, _, _, ⟨frames, layout⟩, _⟩ := (WP.spec_ok _).mp began
    have sameFirst : started.first = reader.first := by rw [layout]
    have sameSecond : started.second = reader.second := by rw [layout]
    have active : RootInside started := by
      cases side <;> simpa only [RootInside, startedAt.root, GuardSide.root, GuardSide.range] using startedAt.inside
    have termSpace : ∀ n reifier recent,
        ReadRun input started nodes guards n { started with reifier } recent guards → TermRoom reifier recent :=
      fun _ _ _ later => (space _ _ _ _ (beginRun.append later)).1
    obtain ⟨cost, fresh, recent, id, termPath, position, termRead⟩ :=
      running_root_finishes ctx input started nodes guards goal rank order well source startedAt.scope
        running unblocked active reifierAt termSpace
    have guardSpace := (space _ _ _ _ (beginRun.append termPath)).2
    obtain ⟨next, written, guardCost, advanced, _, scan, recentIdle, lhs, rhs, buffered⟩ :=
      collect_finished_guard ctx started fresh input nodes recent guards base side cursor id left right goal (past ++ done)
        startedAt.root idle.arena startedAt.leftAt startedAt.rightAt startedAt.buffer position termRead guardSpace
    let settled := ReaderGuardSettled started side next fresh.reifier
    have settledAt : GuardCursorAt ctx input base side next settled recent.deref written left right past (done ++ [goal]) rest :=
      guard_cursor_advance startedAt advanced lhs rhs buffered
    have processed := (beginRun.append termPath).append scan
    have future : ∀ n current nodes guards, ReadRun input settled recent written n current nodes guards →
        ReaderRoom current nodes guards := fun _ _ _ _ ran => space _ _ _ _ (processed.append ran)
    obtain ⟨remaining, after, outNodes, outGuards, arrived, later, finished, exactPrefix, keptFirst, keptSecond⟩ :=
      ih settled next recent written (done ++ [goal]) settledAt recentIdle future
    exact ⟨_, after, outNodes, outGuards, arrived, processed.append later, finished,
      by simpa only [List.append_assoc, List.singleton_append] using exactPrefix,
      keptFirst.trans sameFirst, keptSecond.trans sameSecond⟩

end RwLogVerified.DirectReference
