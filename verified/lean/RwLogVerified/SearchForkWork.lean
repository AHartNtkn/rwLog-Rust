import RwLogVerified.SearchFork
import RwLogVerified.GradeBuckets

/-! Record-copy charges for the extracted source fork. -/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core RwLog

namespace RwLogVerified.SearchForkWork

open GradeBuckets (exprNodes)

variable {names : Nat → Name}

/-- The trace follows successful calls to the native loop body. A continuing
call charges its copy operation; the final length check copies no records. -/
inductive CopyLoopTrace {State Output : Type}
    (body : State → Result (ControlFlow State Output)) (charge : State → Nat) :
    State → Output → Nat → Nat → Prop where
  | done {state out} (native : body state = ok (.done out)) :
      CopyLoopTrace body charge state out 0 0
  | step {state next out copies work} (native : body state = ok (.cont next))
      (tail : CopyLoopTrace body charge next out copies work) :
      CopyLoopTrace body charge state out (copies + 1) (charge state + work)

theorem CopyLoopTrace.native_result {State Output : Type}
    {body : State → Result (ControlFlow State Output)} {charge : State → Nat}
    {state : State} {out : Output} {copies work : Nat}
    (trace : CopyLoopTrace body charge state out copies work) : loop body state = ok out := by
  induction trace with
  | done native => rw [loop, native, bind_ok]
  | step native _ ih => rw [loop, native, bind_ok]; exact ih

private theorem copyLoopTrace_of_step {State Output : Type}
    (body : State → Result (ControlFlow State Output)) (charge copiesLeft workLeft : State → Nat)
    (Inv : State → Prop) (Finished : Output → Prop)
    (hstep : ∀ state, Inv state → body state ⦃ result => match result with
      | .done out => copiesLeft state = 0 ∧ workLeft state = 0 ∧ Finished out
      | .cont next => Inv next ∧ copiesLeft state = copiesLeft next + 1 ∧
          workLeft state = charge state + workLeft next ⦄)
    (state : State) (hs : Inv state) :
    ∃ out, CopyLoopTrace body charge state out (copiesLeft state) (workLeft state) ∧ Finished out := by
  generalize hn : copiesLeft state = n
  induction n using Nat.strong_induction_on generalizing state with
  | h n ih =>
    have hp := hstep state hs
    cases hraw : body state using Result.cases with
    | vis error continuation => exact (WP.spec_vis error continuation |>.mp (hraw ▸ hp)).elim
    | div => exact (WP.spec_div.mp (hraw ▸ hp)).elim
    | ret result =>
      have he := (WP.spec_ok result).mp (hraw ▸ hp)
      cases result with
      | done out =>
        obtain ⟨hnil, hzero, hout⟩ := he
        exact ⟨out, (hn.symm.trans hnil).symm ▸ hzero.symm ▸ CopyLoopTrace.done hraw, hout⟩
      | cont after =>
        obtain ⟨hvalid, hlen, hwork⟩ := he
        obtain ⟨out, htail, hout⟩ := ih (copiesLeft after) (by omega) after hvalid rfl
        exact ⟨out, (hn.symm.trans hlen).symm ▸ hwork.symm ▸ CopyLoopTrace.step hraw htail, hout⟩

set_option maxHeartbeats 1000000 in
private theorem copy_slice_trace {α : Type} (records : Slice α) :
    ∃ out : Vec α, CopyLoopTrace (store.copy_records_loop.body records) (fun _ => 1)
      (Vec.new α) out records.val.length records.val.length ∧ out.val = records.val := by
  let remaining (copied : Vec α) := records.val.length - copied.val.length
  have hstep : ∀ copied : Vec α, copied.val.length ≤ records.val.length ∧
      copied.val = records.val.take copied.val.length →
      store.copy_records_loop.body records copied ⦃ out => match out with
        | .done rows => remaining copied = 0 ∧ remaining copied = 0 ∧ rows.val = records.val
        | .cont next => (next.val.length ≤ records.val.length ∧ next.val = records.val.take next.val.length) ∧
          remaining copied = remaining next + 1 ∧ remaining copied = 1 + remaining next ⦄ := by
    intro copied ⟨hlen, hp⟩
    unfold store.copy_records_loop.body
    dsimp only
    split
    · rename_i test
      have hi : copied.val.length < records.val.length := test
      step with Slice.index_usize_spec records copied.len hi as ⟨value, hv⟩
      change value = records.val[copied.val.length] at hv
      step with Vec.push_spec copied value (hi.trans_le records.length_ineq) as ⟨next, hn⟩
      have hl : next.val.length = copied.val.length + 1 := by simp [hn]
      refine ⟨by omega, ?_, ?_, ?_⟩
      · rw [hl, List.take_succ_eq_append_getElem hi, ← hv, ← hp, hn]
      · dsimp only [remaining]; omega
      · dsimp only [remaining]; omega
    · rename_i test
      have hfull : records.val.length ≤ copied.val.length := Nat.le_of_not_gt test
      rw [WP.spec_ok]
      refine ⟨?_, ?_, by simpa only [List.take_of_length_le hfull] using hp⟩ <;>
        simp [remaining, Nat.sub_eq_zero_of_le hfull]
  have htrace := copyLoopTrace_of_step (store.copy_records_loop.body records)
    (fun _ => 1) remaining remaining
    (fun copied => copied.val.length ≤ records.val.length ∧ copied.val = records.val.take copied.val.length)
    (fun out => out.val = records.val)
  obtain ⟨out, trace, hout⟩ := htrace (by
    intro copied h
    refine WP.spec_mono (hstep copied h) ?_
    intro out ho
    cases out <;> exact ho) (Vec.new α) (by simp [Vec.new])
  exact ⟨out, by simpa [remaining, Vec.new] using trace, hout⟩

private theorem copy_records_trace {α : Type} (records : Vec α) :
    CopyLoopTrace (store.copy_records_loop.body records.deref) (fun _ => 1)
      (Vec.new α) records records.val.length records.val.length := by
  obtain ⟨out, trace, hout⟩ := copy_slice_trace records.deref
  have he := Vec.ext out records (by simpa only [Vec.deref, Slice.from_val] using hout)
  subst out
  simpa only [Vec.deref, Slice.from_val] using trace

def arenaRecords (arena : store.Store) : Nat :=
  arena.nodes.val.length + arena.slots.val.length + arena.trie.val.length

structure StoreCopyTrace (arena : store.Store) : Prop where
  nodes : CopyLoopTrace (store.copy_records_loop.body arena.nodes.deref) (fun _ => 1)
    (Vec.new store.Node) arena.nodes arena.nodes.val.length arena.nodes.val.length
  slots : CopyLoopTrace (store.copy_records_loop.body arena.slots.deref) (fun _ => 1)
    (Vec.new store.Slot) arena.slots arena.slots.val.length arena.slots.val.length
  trie : CopyLoopTrace (store.copy_records_loop.body arena.trie.deref) (fun _ => 1)
    (Vec.new store.Trie) arena.trie arena.trie.val.length arena.trie.val.length

theorem store_copy_trace (arena : store.Store) : StoreCopyTrace arena :=
  ⟨copy_records_trace arena.nodes, copy_records_trace arena.slots, copy_records_trace arena.trie⟩

theorem store_fork_work (arena : store.Store) : store.Store.fork arena ⦃ after =>
    after = arena ∧ StoreCopyTrace arena ∧ arenaRecords after = arenaRecords arena ⦄ := by
  refine WP.spec_mono (store_fork_spec arena) ?_
  intro after h
  exact ⟨h, store_copy_trace arena, congrArg arenaRecords h⟩

/-- Every exposed expression constructor is copied once, including each
recursive child of a sequence, conjunction, disjunction or converse. -/
inductive ExprCopyTrace : eval.Expr → Nat → Prop where
  | leaf {expr : eval.Expr} (leaf : exprNodes expr = 1) (native : eval.copy_expr expr = ok expr) :
      ExprCopyTrace expr 1
  | conv {expr : eval.Expr} {work : Nat} (child : ExprCopyTrace expr work)
      (native : eval.copy_expr (.Conv expr) = ok (.Conv expr)) : ExprCopyTrace (.Conv expr) (work + 1)
  | or {a b : eval.Expr} {left right : Nat} (first : ExprCopyTrace a left) (second : ExprCopyTrace b right)
      (native : eval.copy_expr (.Or a b) = ok (.Or a b)) : ExprCopyTrace (.Or a b) (left + right + 1)
  | seq {a b : eval.Expr} {left right : Nat} (first : ExprCopyTrace a left) (second : ExprCopyTrace b right)
      (native : eval.copy_expr (.Seq a b) = ok (.Seq a b)) : ExprCopyTrace (.Seq a b) (left + right + 1)
  | and {a b : eval.Expr} {left right : Nat} (first : ExprCopyTrace a left) (second : ExprCopyTrace b right)
      (native : eval.copy_expr (.And a b) = ok (.And a b)) : ExprCopyTrace (.And a b) (left + right + 1)

private theorem copy_expr_result (expr : eval.Expr) : eval.copy_expr expr = ok expr := by
  have hs := copy_expr_spec expr
  cases he : eval.copy_expr expr using Result.cases with
  | ret out =>
    have h : out = expr := (WP.spec_ok out).mp (he ▸ hs)
    rw [h]
  | vis error continuation => exact (WP.spec_vis error continuation |>.mp (he ▸ hs)).elim
  | div => exact (WP.spec_div.mp (he ▸ hs)).elim

theorem expr_copy_trace (expr : eval.Expr) : ExprCopyTrace expr (exprNodes expr) := by
  induction expr with
  | Zero | Span | Call => exact .leaf rfl (copy_expr_result _)
  | Conv child ih => exact .conv ih (copy_expr_result _)
  | Or a b ha hb => exact .or ha hb (copy_expr_result _)
  | Seq a b ha hb => exact .seq ha hb (copy_expr_result _)
  | And a b ha hb => exact .and ha hb (copy_expr_result _)

def definitionNodes (definitions : Vec eval.Expr) : Nat := (definitions.val.map exprNodes).sum

private def nextDefinitionNodes (session : eval.Unfolding) (visited : Vec eval.Expr) : Nat :=
  (session.definitions.val[visited.val.length]?).map exprNodes |>.getD 0

theorem definitions_copy_trace (session : eval.Unfolding) :
    CopyLoopTrace (eval.Unfolding.fork_source_loop.body session) (nextDefinitionNodes session)
      (Vec.new eval.Expr) (session.arena, session.definitions) session.definitions.val.length
      (definitionNodes session.definitions) := by
  let defs := session.definitions
  let remaining (copied : Vec eval.Expr) := defs.val.length - copied.val.length
  let work (copied : Vec eval.Expr) := ((defs.val.drop copied.val.length).map exprNodes).sum
  let inv (copied : Vec eval.Expr) := copied.val.length ≤ defs.val.length ∧ copied.val = defs.val.take copied.val.length
  let final (out : store.Store × Vec eval.Expr) := out.1 = session.arena ∧ out.2 = defs
  have hstep : ∀ copied, inv copied → eval.Unfolding.fork_source_loop.body session copied ⦃ result =>
      match result with
      | .done out => remaining copied = 0 ∧ work copied = 0 ∧ final out
      | .cont next => inv next ∧ remaining copied = remaining next + 1 ∧
          work copied = nextDefinitionNodes session copied + work next ⦄ := by
    rintro copied ⟨hlen, hp⟩
    unfold eval.Unfolding.fork_source_loop.body
    dsimp only
    split
    · rename_i test
      have hi : copied.val.length < defs.val.length := test
      step with Vec.index_usize_spec defs copied.len hi as ⟨expr, he⟩
      change expr = defs.val[copied.val.length] at he
      step with copy_expr_spec expr as ⟨copy, hc⟩
      have hcap : defs.val.length ≤ Usize.max := defs.slice.length_ineq
      step with Vec.push_spec copied copy (hi.trans_le hcap) as ⟨next, hn⟩
      have hl : next.val.length = copied.val.length + 1 := by simp [hn]
      refine ⟨⟨by omega, ?_⟩, ?_, ?_⟩
      · rw [hl, List.take_succ_eq_append_getElem hi, ← he, ← hc, ← hp, hn]
      · dsimp only [remaining]; omega
      · simp only [work, hl, List.drop_eq_getElem_cons hi, List.map_cons, List.sum_cons,
          nextDefinitionNodes, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, defs]
    · rename_i test
      have hfull : defs.val.length ≤ copied.val.length := Nat.le_of_not_gt test
      rw [WP.spec_ok]
      refine ⟨?_, ?_, rfl, Vec.ext _ _ ?_⟩
      · exact Nat.sub_eq_zero_of_le hfull
      · dsimp only [work]
        rw [List.drop_of_length_le hfull]
        rfl
      · simpa only [List.take_of_length_le hfull] using hp
  have htrace := copyLoopTrace_of_step
    (eval.Unfolding.fork_source_loop.body session) (nextDefinitionNodes session) remaining work inv final
  obtain ⟨⟨arena, copied⟩, trace, ha, hd⟩ := htrace (by
    intro copied h
    refine WP.spec_mono (hstep copied h) ?_
    intro out ho
    cases out <;> exact ho) (Vec.new eval.Expr) (by simp [inv, Vec.new])
  change arena = session.arena at ha
  change copied = defs at hd
  subst arena copied
  simpa [remaining, work, definitionNodes, Vec.new, defs] using trace

def sourceCopyWork (session : eval.Unfolding) (query : eval.Expr) : Nat :=
  arenaRecords session.arena + session.definitions.val.length + definitionNodes session.definitions + exprNodes query

structure SourceCopyTrace (session : eval.Unfolding) (query : eval.Expr) : Prop where
  arena : StoreCopyTrace session.arena
  definitions : CopyLoopTrace (eval.Unfolding.fork_source_loop.body session) (nextDefinitionNodes session)
    (Vec.new eval.Expr) (session.arena, session.definitions) session.definitions.val.length
    (definitionNodes session.definitions)
  definitionSyntax : ∀ expr ∈ session.definitions.val, ExprCopyTrace expr (exprNodes expr)
  querySyntax : ExprCopyTrace query (exprNodes query)

theorem source_copy_trace (session : eval.Unfolding) (query : eval.Expr) : SourceCopyTrace session query :=
  ⟨store_copy_trace session.arena, definitions_copy_trace session, fun expr _ => expr_copy_trace expr,
    expr_copy_trace query⟩

theorem search_fork_work (hnames : Function.Injective names) {nm : Option Nat → Sym} {P : Program} {q : Rel}
    (state : search.Search) (hs : SearchAt nm names P q state) :
    state.fork_source ⦃ out => SearchAt nm names P q out ∧ out.query = state.query ∧ out.depth.val = 0 ∧
      out.unfolding = { state.unfolding with memo := .Empty } ∧ SourceCopyTrace state.unfolding state.query ⦄ := by
  refine WP.spec_mono (search_fork_source_spec hnames state hs) ?_
  rintro out ⟨ho, hq, hd, hu⟩
  exact ⟨ho, hq, hd, hu, source_copy_trace state.unfolding state.query⟩

end RwLogVerified.SearchForkWork
