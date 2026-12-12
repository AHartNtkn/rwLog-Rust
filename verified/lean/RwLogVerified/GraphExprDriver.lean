import RwLogVerified.GraphSpanDriver

/-! Expression lowering uses the actual Rust postorder driver and append-only tape. -/

open Aeneas Aeneas.Std Result ControlFlow alloc.vec rwlog_native_graph RwLog

namespace RwLogVerified.GraphExprDriver

open Optimized GraphLowering GraphCallFixups GraphSpanDriver GraphStack GraphTermLowering

abbrev Job := lowering.ExprJob
abbrev Tape := driver.Tape

def decodeExpr : source.Expr → Rel
  | .Zero => .zero
  | .Span span => .span (decodeSpan span)
  | .Call decl => .call decl
  | .Or a b => .or (decodeExpr a) (decodeExpr b)
  | .And a b => .and (decodeExpr a) (decodeExpr b)
  | .Seq a b => .seq (decodeExpr a) (decodeExpr b)
  | .Conv a => .conv (decodeExpr a)

def requiredNodes : source.Expr → Nat
  | .Zero => 0
  | .Span span => 6 + 2 * span.c.val.length
  | .Call _ => 1
  | .Or a b | .And a b => requiredNodes a + requiredNodes b + 1
  | .Seq a b => requiredNodes a + requiredNodes b + 2
  | .Conv a => requiredNodes a

def arenaNeeded : source.Expr → Nat
  | .Span span => spanArena span
  | .Or a b => arenaNeeded a + arenaNeeded b
  | .And a b | .Seq a b => arenaNeeded a + arenaNeeded b + 1
  | .Conv a => arenaNeeded a
  | .Zero | .Call _ => 0

def work : source.Expr → Nat
  | .Zero | .Span _ | .Call _ => 1
  | .Or a b | .And a b => work a + work b + 2
  | .Seq a b => work a + work b + 3
  | .Conv a => work a + 1

def slotDemand : source.Expr → Nat
  | .Zero | .Call _ => 1
  | .Span span => (spanSlots span).length + 1
  | .Or a b | .And a b => max (slotDemand a) (slotDemand b)
  | .Seq a b => max (slotDemand a) (slotDemand b) + 1
  | .Conv a => slotDemand a

def termsFit : source.Expr → Prop
  | .Zero | .Call _ => True
  | .Span span => sourceWork span.l ≤ Usize.max ∧ sourceWork span.r ≤ Usize.max ∧
      ∀ t ∈ span.c.val, sourceWork t ≤ Usize.max
  | .Or a b | .And a b | .Seq a b => termsFit a ∧ termsFit b
  | .Conv a => termsFit a

def jobNodes : Job → Nat
  | .Visit expression _ _ => requiredNodes expression
  | .Choice | .Both _ | .Hide => 1

def jobArena : Job → Nat
  | .Visit expression _ _ => arenaNeeded expression
  | .Both _ => 1
  | .Choice | .Hide => 0

def jobWork : Job → Nat
  | .Visit expression _ _ => work expression
  | .Choice | .Both _ | .Hide => 1

/-- The expression's work budget also reserves room to lift either endpoint under
the two local slots used by a completed call. -/
def JobFit (job : Job) : Prop := match job with
  | .Visit expression left right =>
    left.val + slotDemand expression ≤ Usize.max ∧ right.val + slotDemand expression ≤ Usize.max ∧
      termsFit expression ∧ left.val + work expression + 1 ≤ Usize.max ∧
      right.val + work expression + 1 ≤ Usize.max
  | .Choice | .Both _ | .Hide => True

def JobsFit (jobs : List Job) : Prop := ∀ job ∈ jobs, JobFit job

private theorem jobs_fit_cons (head : Job) (tail : List Job) :
    JobsFit (head :: tail) ↔ JobFit head ∧ JobsFit tail := by
  simp [JobsFit]

private theorem slot_demand_positive (expression : source.Expr) : 0 < slotDemand expression := by
  induction expression <;> simp [slotDemand, *]

private theorem work_positive (expression : source.Expr) : 0 < work expression := by
  cases expression <;> simp [work]

private theorem job_work_positive (job : Job) : 0 < jobWork job := by
  cases job with
  | Visit expr l r => exact work_positive expr
  | Choice => decide
  | Both slot => simp [jobWork]
  | Hide => decide

private abbrev sumWork (jobs : List Job) : Nat := (jobs.map jobWork).sum
private abbrev sumNodes (jobs : List Job) : Nat := (jobs.map jobNodes).sum
private abbrev sumArena (jobs : List Job) : Nat := (jobs.map jobArena).sum

private theorem sum_arena_cons (j : Job) (js : List Job) : sumArena (j :: js) = jobArena j + sumArena js := rfl

private theorem sum_work_cons (j : Job) (js : List Job) : sumWork (j :: js) = jobWork j + sumWork js := rfl
private theorem sum_nodes_cons (j : Job) (js : List Job) : sumNodes (j :: js) = jobNodes j + sumNodes js := rfl

private theorem stack_count_le_work (jobs : List Job) : jobs.length ≤ sumWork jobs := by
  induction jobs with
  | nil => decide
  | cons head tail ih =>
    have h := job_work_positive head
    change tail.length + 1 ≤ jobWork head + sumWork tail
    omega

private def stackWork (stack : GraphStack.Stack Job) : Nat :=
  (stack.slots.val.map (fun cell => cell.elim 0 jobWork)).sum

private theorem stack_work_eq {stack : GraphStack.Stack Job} {jobs : List Job}
    (known : StackAt stack jobs) : stackWork stack = sumWork jobs := by
  obtain ⟨_, spare, slots⟩ := known
  unfold stackWork
  rw [slots]
  simp [List.map_map, Function.comp_def, List.map_reverse]

/-- The actual tape grows by appending instructions and fixup records. -/
def TapeExtends (before after : Tape) : Prop :=
  before.nodes.val <+: after.nodes.val ∧ before.calls.val <+: after.calls.val

structure TapeAt (tape : Tape) : Prop where
  empty : tape.nodes.val[0]? = some .Empty
  fixups : FixupsAt tape.calls.val tape.nodes.val
  call_count : tape.calls.val.length ≤ tape.nodes.val.length
  ordered : Postorder tape.nodes.val
  call_sites : CallSitesAt tape.calls.val tape.nodes.val
  call_offsets_fit : CallOffsetsFit tape.nodes.val

/-- A root can be read using any term decoder that respects the actual adapter state. -/
structure OpenAt {S : Type} (rep : S → Usize → Pat → Prop) (state : S) (tape : Tape)
    (address : Usize) (graph : Graph) : Prop where
  inBounds : address.val < tape.nodes.val.length
  encoded : ∀ term, DecodesTerms rep state term → OpenEncoded term tape.nodes.val tape.calls.val address.val graph

theorem OpenAt.extend {S : Type} {rep : S → Usize → Pat → Prop} {s t : S} {before after : Tape}
    {atLocation : Usize} {graph : Graph} (known : OpenAt rep s before atLocation graph)
    (arena : Preserves rep s t) (append : TapeExtends before after) : OpenAt rep t after atLocation graph :=
  ⟨known.inBounds.trans_le append.1.length_le, fun term d => (known.encoded term (d.restrict arena)).extend append.1 append.2⟩


theorem TapeExtends.refl (tape : Tape) : TapeExtends tape tape :=
  ⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩

theorem TapeExtends.trans {a b c : Tape} (first : TapeExtends a b) (second : TapeExtends b c) :
    TapeExtends a c := ⟨first.1.trans second.1, first.2.trans second.2⟩

private theorem prefix_lookup {T : Type} {old new : List T} {pc : Nat} {value : T}
    (ext : old <+: new) (known : old[pc]? = some value) : new[pc]? = some value := by
  obtain ⟨suffix, rfl⟩ := ext
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp known).choose, known]

private theorem lookup_appended {T : Type} {old new : List T} (value : T)
    (appended : new = old ++ [value]) (address : Usize) (addr : address.val = old.length) :
    new[address.val]? = some value := by
  rw [appended, addr]
  exact List.getElem?_concat_length

theorem TapeAt.extend_nodes {tape : Tape} (known : TapeAt tape) (nodes : Vec Instruction)
    (ext : tape.nodes.val <+: nodes.val) (ordered : Postorder nodes.val)
    (calls : CallsBefore tape.nodes.val nodes.val) : TapeAt ⟨nodes, tape.calls⟩ where
  empty := prefix_lookup ext known.empty
  fixups := ⟨fun i hi => by
    obtain ⟨old, left, right, read⟩ := known.fixups.read i hi
    exact ⟨old, left, right, prefix_lookup ext read⟩, known.fixups.unique⟩
  call_count := known.call_count.trans ext.length_le
  ordered := ordered
  call_sites := fun pc target left right read => known.call_sites pc target left right (calls pc target left right read)
  call_offsets_fit := fun pc target left right read =>
    known.call_offsets_fit pc target left right (calls pc target left right read)

private theorem appended_call_at {tape : Tape} (known : TapeAt tape) (after : Tape)
    (address left right : Usize) (decl : Name) (addr : address.val = tape.nodes.val.length)
    (nodesAppended : after.nodes.val = tape.nodes.val ++ [.Call 0#usize left right])
    (callsAppended : after.calls.val = tape.calls.val ++ [⟨address, decl⟩])
    (leftFits : left.val + 2 ≤ Usize.max) (rightFits : right.val + 2 ≤ Usize.max) :
    TapeAt after ∧ ∀ term, OpenEncoded term after.nodes.val after.calls.val address.val (.call decl left.val right.val) := by
  have nodesPrefix : tape.nodes.val <+: after.nodes.val := ⟨_, nodesAppended.symm⟩
  have callsPrefix : tape.calls.val <+: after.calls.val := ⟨_, callsAppended.symm⟩
  have callsLen : after.calls.val.length = tape.calls.val.length + 1 := by simp [callsAppended]
  have nodesLen : after.nodes.val.length = tape.nodes.val.length + 1 := by simp [nodesAppended]
  have newNode := lookup_appended (.Call 0#usize left right) nodesAppended address addr
  have freshAt (i : Nat) (h : i < after.calls.val.length) (fresh : tape.calls.val.length ≤ i) :
      after.calls.val[i] = (⟨address, decl⟩ : Fixup) := by
    have last : i = tape.calls.val.length := by omega
    have read : after.calls.val[i]? = some (⟨address, decl⟩ : Fixup) := by
      rw [callsAppended, last]
      exact List.getElem?_concat_length
    rw [List.getElem?_eq_getElem h] at read
    exact Option.some.inj read
  refine ⟨⟨prefix_lookup nodesPrefix known.empty, ?_, by rw [nodesLen, callsLen]; exact Nat.succ_le_succ known.call_count,
    known.ordered.snoc nodesAppended trivial, ?_, ?_⟩, ?_⟩
  · constructor
    · intro i hi
      by_cases prior : i < tape.calls.val.length
      · obtain ⟨old, a, b, read⟩ := known.fixups.read i prior
        refine ⟨old, a, b, ?_⟩
        rw [← callsPrefix.getElem prior]
        exact prefix_lookup nodesPrefix read
      · rw [freshAt i hi (by omega)]
        exact ⟨0#usize, left, right, newNode⟩
    · intro i j hi hj equalAddr
      by_cases pi : i < tape.calls.val.length <;> by_cases pj : j < tape.calls.val.length
      · rw [← callsPrefix.getElem pi, ← callsPrefix.getElem pj] at equalAddr
        exact known.fixups.unique i j pi pj equalAddr
      · obtain ⟨old, a, b, read⟩ := known.fixups.read i pi
        have earlier := (List.getElem?_eq_some_iff.mp read).choose
        rw [← callsPrefix.getElem pi, freshAt j hj (by omega), addr] at equalAddr
        omega
      · obtain ⟨old, a, b, read⟩ := known.fixups.read j pj
        have earlier := (List.getElem?_eq_some_iff.mp read).choose
        rw [← callsPrefix.getElem pj, freshAt i hi (by omega), addr] at equalAddr
        omega
      · omega
  · intro pc target leftSlot rightSlot read
    by_cases older : pc < tape.nodes.val.length
    · have before : tape.nodes.val[pc]? = after.nodes.val[pc]? := by
        rw [nodesAppended, List.getElem?_append_left older]
      obtain ⟨i, inside, _, recorded⟩ := known.call_sites pc target leftSlot rightSlot (before.trans read)
      refine ⟨i, by omega, by omega, ?_⟩
      rw [← callsPrefix.getElem inside]
      exact recorded
    · have pcInside := (List.getElem?_eq_some_iff.mp read).1
      have last : pc = address.val := by omega
      have inside : tape.calls.val.length < after.calls.val.length := by omega
      refine ⟨tape.calls.val.length, inside, inside, ?_⟩
      rw [freshAt tape.calls.val.length inside le_rfl]
      exact last.symm
  · intro pc target leftSlot rightSlot read
    by_cases older : pc < tape.nodes.val.length
    · rw [nodesAppended, List.getElem?_append_left older] at read
      exact known.call_offsets_fit pc target leftSlot rightSlot read
    · have pcInside := (List.getElem?_eq_some_iff.mp read).1
      have last : pc = address.val := by omega
      have same := Option.some.inj ((last ▸ read).symm.trans newNode)
      obtain ⟨_, rfl, rfl⟩ := plan.Instruction.Call.inj same
      exact ⟨leftFits, rightFits⟩
  · intro term
    have hi : tape.calls.val.length < after.calls.val.length := by omega
    have hit := freshAt tape.calls.val.length hi (Nat.le_refl _)
    have resolved := OpenEncoded.call (term := term) tape.calls.val.length hi 0#usize left right
      (by rw [hit]; exact newNode)
    simpa only [hit] using resolved

/-- Strong enough to identify the graph built by each scheduled job after its children finish. -/
inductive Finishes : List Job → List Graph → Graph → Prop where
  | done {graph : Graph} : Finishes [] [graph] graph
  | zero {l r : Usize} {todo : List Job} {stack : List Graph} {goal : Graph} :
    Finishes todo (.empty :: stack) goal → Finishes (.Visit .Zero l r :: todo) stack goal
  | span {raw : source.Span} {l r : Usize} {todo : List Job} {stack : List Graph} {goal : Graph} :
    Finishes todo (compileWith l.val r.val (.span (decodeSpan raw)) :: stack) goal →
    Finishes (.Visit (.Span raw) l r :: todo) stack goal
  | call {decl : Name} {l r : Usize} {todo : List Job} {stack : List Graph} {goal : Graph} :
    Finishes todo (.call decl l.val r.val :: stack) goal → Finishes (.Visit (.Call decl) l r :: todo) stack goal
  | choice {a b : source.Expr} {l r : Usize} {todo : List Job} {stack : List Graph} {goal : Graph} :
    Finishes (.Visit a l r :: .Visit b l r :: .Choice :: todo) stack goal →
    Finishes (.Visit (.Or a b) l r :: todo) stack goal
  | both {a b : source.Expr} {l r : Usize} {todo : List Job} {stack : List Graph} {goal : Graph} :
    Finishes (.Visit a l r :: .Visit b l r :: .Both l :: todo) stack goal →
    Finishes (.Visit (.And a b) l r :: todo) stack goal
  | seq {a b : source.Expr} {l r : Usize} {todo : List Job} {stack : List Graph} {goal : Graph} :
    (∀ l' r' : Usize, l'.val = l.val + 1 → r'.val = r.val + 1 →
      Finishes (.Visit a l' 0#usize :: .Visit b 0#usize r' :: .Both 0#usize :: .Hide :: todo) stack goal) →
    Finishes (.Visit (.Seq a b) l r :: todo) stack goal
  | conv {a : source.Expr} {l r : Usize} {todo : List Job} {stack : List Graph} {goal : Graph} :
    Finishes (.Visit a r l :: todo) stack goal → Finishes (.Visit (.Conv a) l r :: todo) stack goal
  | sealChoice {a b : Graph} {todo : List Job} {stack : List Graph} {goal : Graph} :
    Finishes todo (.choice a b :: stack) goal → Finishes (.Choice :: todo) (b :: a :: stack) goal
  | sealBoth {a b : Graph} {slot : Usize} {todo : List Job} {stack : List Graph} {goal : Graph} :
    Finishes todo (.both a b :: stack) goal → Finishes (.Both slot :: todo) (b :: a :: stack) goal
  | sealHide {g : Graph} {todo : List Job} {stack : List Graph} {goal : Graph} :
    Finishes todo (.hide 1 g :: stack) goal → Finishes (.Hide :: todo) (g :: stack) goal

theorem Finishes.visit (expression : source.Expr) (l r : Usize) {todo : List Job}
    {stack : List Graph} {goal : Graph}
    (restProof : Finishes todo (compileWith l.val r.val (decodeExpr expression) :: stack) goal) :
    Finishes (.Visit expression l r :: todo) stack goal := by
  induction expression generalizing l r todo stack with
  | Zero => exact .zero restProof
  | Span raw => exact .span restProof
  | Call decl => exact .call restProof
  | Or a b ihA ihB => exact .choice (ihA l r (ihB l r (.sealChoice restProof)))
  | And a b ihA ihB => exact .both (ihA l r (ihB l r (.sealBoth restProof)))
  | Seq a b ihA ihB =>
    refine .seq (fun l' r' left right => ihA l' 0#usize (ihB 0#usize r' (.sealBoth (.sealHide ?_))))
    simpa only [left, right, show (0#usize).val = 0 from rfl, decodeExpr, compileWith] using restProof
  | Conv body ih => exact .conv (ih r l restProof)


private theorem pop_operands_spec (stack : Stack Usize) (left right : Usize) (tail : List Usize)
    (known : StackAt stack (right :: left :: tail)) : driver.pop_operands stack ⦃ out =>
      out.1.1 = left ∧ out.1.2 = right ∧ StackAt out.2 tail ⦄ := by
  unfold driver.pop_operands
  step with stack_pop_spec stack (right :: left :: tail) known as ⟨_, afterRight, poppedRight⟩
  obtain ⟨readRight, hasLeft⟩ := poppedRight
  simp only [readRight, core.option.Option.expect, Result.ofOption, Std.bind_ok]
  step with stack_pop_spec afterRight (left :: tail) hasLeft as ⟨_, afterLeft, poppedLeft⟩
  obtain ⟨readLeft, restAt⟩ := poppedLeft
  simp [readLeft, Std.bind_ok, restAt]

private theorem expression_loop_spec {S : Type} (adapter : driver.PlanAdapter S) (valid : Roots → S → Prop)
    (rep : S → Usize → Pat → Prop) (scope : Roots → source.Span → S → List Usize → Prop)
    (footprint : S → Nat) (correct : CorrectAdapter adapter valid rep scope footprint) (roots : Roots)
    (jobs : Stack Job) (state : S) (tape : Tape) (results : Stack Usize)
    (todo : List Job) (ids : List Usize) (graphs : List Graph) (target : Graph)
    (jobsAt : StackAt jobs todo) (resultAt : StackAt results ids) (stateAt : valid roots state) (tapeAt : TapeAt tape)
    (recorded : List.Forall₂ (OpenAt rep state tape) ids graphs) (finish : Finishes todo graphs target)
    (scopes : JobsFit todo) (workBound nodeBound : Nat)
    (workCap : workBound + 4 ≤ Usize.max) (nodeCap : nodeBound ≤ Usize.max)
    (fits : sumWork todo + ids.length ≤ workBound) (size : tape.nodes.val.length + sumNodes todo = nodeBound)
    (arenaRoom : footprint state + sumArena todo ≤ Usize.max) :
    driver.compile_expression_loop adapter jobs state tape results ⦃ out =>
      ∃ address, StackAt out.2.2 [address] ∧ valid roots out.1 ∧ Preserves rep state out.1 ∧ footprint out.1 ≤ footprint state + sumArena todo ∧
        TapeAt out.2.1 ∧ TapeExtends tape out.2.1 ∧ out.2.1.nodes.val.length = nodeBound ∧
        OpenAt rep out.1 out.2.1 address target ⦄ := by
  let Inv : Stack Job × S × Tape × Stack Usize → Prop := fun (jobs, sink, current, results) =>
    ∃ remaining ids graphs, StackAt jobs remaining ∧ StackAt results ids ∧ valid roots sink ∧
      Preserves rep state sink ∧ TapeAt current ∧ TapeExtends tape current ∧
      List.Forall₂ (OpenAt rep sink current) ids graphs ∧ Finishes remaining graphs target ∧
      JobsFit remaining ∧ sumWork remaining + ids.length ≤ workBound ∧
      current.nodes.val.length + sumNodes remaining = nodeBound ∧
      footprint sink + sumArena remaining ≤ footprint state + sumArena todo
  unfold driver.compile_expression_loop
  apply loop.spec_decr_nat (fun st : Stack Job × S × Tape × Stack Usize => stackWork st.1) Inv
  · rintro ⟨currentJobs, currentSink, currentTape, currentResults⟩ inv
    obtain ⟨pending, produced, decoded, pendingAt, producedAt, validSink, arena, validTape, tapeExt,
      producedRoots, toFinish, scopesAt, workRoom, tapeSize, available⟩ := inv
    unfold driver.compile_expression_loop.body
    dsimp only
    cases pending with
    | nil =>
      step with stack_pop_spec currentJobs [] pendingAt as ⟨_, _, popped⟩
      obtain ⟨noneRead, _⟩ := popped
      simp only [noneRead]
      cases toFinish with
      | done =>
        obtain ⟨address, leftovers, finalRoot, nilProof, rfl⟩ := List.forall₂_cons_right_iff.mp producedRoots
        have noLeftovers : leftovers = [] := List.forall₂_nil_right_iff.mp nilProof
        subst leftovers
        exact (WP.spec_ok _).mpr ⟨address, producedAt, validSink, arena, by simpa [sumArena] using available, validTape, tapeExt,
          by simpa [sumNodes] using tapeSize, finalRoot⟩
    | cons head tail =>
      have workBefore := stack_work_eq pendingAt
      rw [sum_work_cons] at workBefore workRoom
      rw [sum_nodes_cons] at tapeSize
      rw [sum_arena_cons] at available
      obtain ⟨headScope, tailScopes⟩ := (jobs_fit_cons head tail).mp scopesAt
      have tailCount := stack_count_le_work tail
      have headCost := job_work_positive head
      have pushRoom : produced.length < Usize.max := by omega
      step with stack_pop_spec currentJobs (head :: tail) pendingAt as ⟨_, tailJobs, popped⟩
      obtain ⟨headRead, tailJobsAt⟩ := popped
      simp only [headRead]
      have workTail := stack_work_eq tailJobsAt
      cases head with
      | Visit expression left right =>
        have canFit := slot_demand_positive expression
        obtain ⟨leftScope, rightScope, termsScope, leftWork, rightWork⟩ := headScope
        cases expression with
        | Zero =>
          cases toFinish with
          | zero restProof =>
            step with schedule_expr_spec tailJobs tail .Zero left right tailJobsAt
              (by omega) (by omega) (by omega) as ⟨_, suffix, scheduled⟩
            obtain ⟨visit, suffixAt⟩ := scheduled
            simp only [visit]
            step with stack_push_spec currentResults lowering.EMPTY produced producedAt pushRoom
              as ⟨nextResults, nextResultsAt⟩
            have readZero : OpenAt rep currentSink currentTape lowering.EMPTY .empty := by
              refine ⟨by simpa [lowering.EMPTY] using (List.getElem?_eq_some_iff.mp validTape.empty).1, ?_⟩
              intro term _
              simpa only [lowering.EMPTY, show (0#usize).val = 0 from rfl] using OpenEncoded.empty (term := term) (calls := currentTape.calls.val) validTape.empty
            have m := stack_work_eq suffixAt
            simp only [jobWork, work] at workRoom workBefore
            simp only [jobNodes, requiredNodes, Nat.zero_add] at tapeSize
            simp only [jobArena, arenaNeeded, Nat.zero_add] at available
            refine ⟨⟨tail, lowering.EMPTY :: produced, _, suffixAt, nextResultsAt, validSink, arena,
              validTape, tapeExt, .cons readZero producedRoots, restProof, tailScopes, ?_, tapeSize, available⟩, ?_⟩
            · simp only [List.length_cons]; omega
            · omega
        | Span raw =>
          cases toFinish with
          | span restProof =>
            step with schedule_expr_spec tailJobs tail (.Span raw) left right tailJobsAt
              (by omega) (by omega) (by omega) as ⟨_, suffix, scheduled⟩
            obtain ⟨visit, suffixAt⟩ := scheduled
            simp only [visit]
            obtain ⟨workL, workR, workC⟩ := termsScope
            simp only [jobNodes, requiredNodes] at tapeSize
            simp only [jobArena, arenaNeeded] at available
            simp only [slotDemand] at leftScope rightScope
            step with compile_span_spec adapter valid rep scope footprint correct roots currentSink currentTape.nodes
              raw left right validSink workL workR workC (by omega) (by omega) (by omega) (by omega)
              as ⟨root, nextSink, nextNodes, validNext, preserve, used, prefixNodes, lengthNodes, rootInside, ordered, calls, meaning⟩
            step with stack_push_spec currentResults root produced producedAt pushRoom as ⟨nextResults, nextResultsAt⟩
            let nextTape : Tape := ⟨nextNodes, currentTape.calls⟩
            have tapeStep : TapeExtends currentTape nextTape := ⟨prefixNodes, ⟨[], by simp [nextTape]⟩⟩
            have m := stack_work_eq suffixAt
            simp only [jobWork, work] at workRoom workBefore
            refine ⟨⟨tail, root :: produced, _, suffixAt, nextResultsAt, validNext, arena.trans preserve,
              validTape.extend_nodes nextNodes prefixNodes (ordered validTape.ordered) calls, tapeExt.trans tapeStep, .cons ?_ ?_, restProof,
              tailScopes, ?_, ?_, ?_⟩, ?_⟩
            · exact ⟨rootInside, fun term d => meaning term d currentTape.calls.val⟩
            · exact List.Forall₂.imp (fun _ _ read => read.extend preserve tapeStep) producedRoots
            · simp only [List.length_cons]; omega
            · change nextNodes.val.length + sumNodes tail = nodeBound; omega
            · omega
            · omega
        | Call decl =>
          cases toFinish with
          | call restProof =>
            step with schedule_expr_spec tailJobs tail (.Call decl) left right tailJobsAt
              (by omega) (by omega) (by omega) as ⟨_, suffix, scheduled⟩
            obtain ⟨visit, suffixAt⟩ := scheduled
            simp only [visit]
            simp only [jobNodes, requiredNodes] at tapeSize
            simp only [jobWork, work] at workRoom workBefore
            simp only [jobArena, arenaNeeded] at available
            step with emit_spec currentTape.nodes (.Call lowering.EMPTY left right) (by omega)
              as ⟨root, grown, emitted, appended⟩
            have callsRoom : currentTape.calls.val.length < Usize.max := by
              have h := validTape.call_count
              omega
            step with Vec.push_spec currentTape.calls ⟨root, decl⟩ callsRoom as ⟨nextCalls, callsEq⟩
            step with stack_push_spec currentResults root produced producedAt pushRoom as ⟨nextResults, nextResultsAt⟩
            let nextTape : Tape := ⟨grown, nextCalls⟩
            have tapeStep : TapeExtends currentTape nextTape := ⟨⟨_, appended.symm⟩, ⟨_, callsEq.symm⟩⟩
            simp only [work] at leftWork rightWork
            have ⟨nextAt, openCall⟩ := appended_call_at validTape nextTape root left right decl emitted
              (by simpa only [lowering.EMPTY] using appended) callsEq
              (by omega) (by omega)
            have grew : grown.val.length = currentTape.nodes.val.length + 1 := by simp [appended]
            have m := stack_work_eq suffixAt
            refine ⟨⟨tail, root :: produced, _, suffixAt, nextResultsAt, validSink, arena,
              nextAt, tapeExt.trans tapeStep, .cons ?_ ?_, restProof, tailScopes, ?_, ?_, ?_⟩, ?_⟩
            · exact ⟨by change root.val < grown.val.length; omega, fun term _ => openCall term⟩
            · exact List.Forall₂.imp (fun _ _ read => read.extend (Preserves.refl rep currentSink) tapeStep) producedRoots
            · simp only [List.length_cons]; omega
            · change grown.val.length + sumNodes tail = nodeBound; omega
            · omega
            · omega
        | Or a b =>
          cases toFinish with
          | choice restProof =>
            step with schedule_expr_spec tailJobs tail (.Or a b) left right tailJobsAt
              (by omega) (by omega) (by omega) as ⟨_, suffix, scheduled⟩
            obtain ⟨visit, suffixAt⟩ := scheduled
            simp only [visit]
            have leftMax := Nat.le_max_left (slotDemand a) (slotDemand b)
            have rightMax := Nat.le_max_right (slotDemand a) (slotDemand b)
            simp only [slotDemand] at leftScope rightScope
            simp only [work] at leftWork rightWork
            have nextScopes : JobsFit (.Visit a left right :: .Visit b left right :: .Choice :: tail) := by
              simp only [jobs_fit_cons, JobFit]
              exact ⟨⟨by omega, by omega, termsScope.1, by omega, by omega⟩,
                ⟨by omega, by omega, termsScope.2, by omega, by omega⟩, trivial, tailScopes⟩
            have m := stack_work_eq suffixAt
            simp only [sum_work_cons, jobWork, work] at m workRoom workBefore
            simp only [jobNodes, requiredNodes] at tapeSize
            simp only [jobArena, arenaNeeded] at available
            refine (WP.spec_ok _).mpr ⟨⟨_, produced, decoded, suffixAt, producedAt, validSink, arena,
              validTape, tapeExt, producedRoots, restProof, nextScopes, ?_, ?_, ?_⟩, ?_⟩
            · simp only [sum_work_cons, jobWork]; omega
            · simp only [sum_nodes_cons, jobNodes]; omega
            · simp only [sum_arena_cons, jobArena]; omega
            · change stackWork suffix < stackWork currentJobs; omega
        | And a b =>
          cases toFinish with
          | both restProof =>
            step with schedule_expr_spec tailJobs tail (.And a b) left right tailJobsAt
              (by omega) (by omega) (by omega) as ⟨_, suffix, scheduled⟩
            obtain ⟨visit, suffixAt⟩ := scheduled
            simp only [visit]
            have leftMax := Nat.le_max_left (slotDemand a) (slotDemand b)
            have rightMax := Nat.le_max_right (slotDemand a) (slotDemand b)
            simp only [slotDemand] at leftScope rightScope
            simp only [work] at leftWork rightWork
            have nextScopes : JobsFit (.Visit a left right :: .Visit b left right :: .Both left :: tail) := by
              simp only [jobs_fit_cons, JobFit]
              exact ⟨⟨by omega, by omega, termsScope.1, by omega, by omega⟩,
                ⟨by omega, by omega, termsScope.2, by omega, by omega⟩, trivial, tailScopes⟩
            have m := stack_work_eq suffixAt
            simp only [sum_work_cons, jobWork, work] at m workRoom workBefore
            simp only [jobNodes, requiredNodes] at tapeSize
            simp only [jobArena, arenaNeeded] at available
            refine (WP.spec_ok _).mpr ⟨⟨_, produced, decoded, suffixAt, producedAt, validSink, arena,
              validTape, tapeExt, producedRoots, restProof, nextScopes, ?_, ?_, ?_⟩, ?_⟩
            · simp only [sum_work_cons, jobWork]; omega
            · simp only [sum_nodes_cons, jobNodes]; omega
            · simp only [sum_arena_cons, jobArena]; omega
            · change stackWork suffix < stackWork currentJobs; omega
        | Seq a b =>
          cases toFinish with
          | seq restProof =>
            step with schedule_expr_spec tailJobs tail (.Seq a b) left right tailJobsAt
              (by omega) (by omega) (by omega) as ⟨_, suffix, scheduled⟩
            obtain ⟨leftChild, rightChild, lChild, rChild, visit, suffixAt⟩ := scheduled
            simp only [visit]
            have leftMax := Nat.le_max_left (slotDemand a) (slotDemand b)
            have rightMax := Nat.le_max_right (slotDemand a) (slotDemand b)
            simp only [slotDemand] at leftScope rightScope
            simp only [work] at leftWork rightWork
            have nextScopes : JobsFit (.Visit a leftChild 0#usize :: .Visit b 0#usize rightChild :: .Both 0#usize :: .Hide :: tail) := by
              simp only [jobs_fit_cons, JobFit, show (0#usize).val = 0 from rfl, Nat.zero_add]
              exact ⟨⟨by omega, by omega, termsScope.1, by omega, by omega⟩,
                ⟨by omega, by omega, termsScope.2, by omega, by omega⟩, trivial, trivial, tailScopes⟩
            have m := stack_work_eq suffixAt
            simp only [sum_work_cons, jobWork, work] at m workRoom workBefore
            simp only [jobNodes, requiredNodes] at tapeSize
            simp only [jobArena, arenaNeeded] at available
            refine (WP.spec_ok _).mpr ⟨⟨_, produced, decoded, suffixAt, producedAt, validSink, arena,
              validTape, tapeExt, producedRoots, restProof leftChild rightChild lChild rChild, nextScopes, ?_, ?_, ?_⟩, ?_⟩
            · simp only [sum_work_cons, jobWork]; omega
            · simp only [sum_nodes_cons, jobNodes]; omega
            · simp only [sum_arena_cons, jobArena]; omega
            · change stackWork suffix < stackWork currentJobs; omega
        | Conv body =>
          cases toFinish with
          | conv restProof =>
            step with schedule_expr_spec tailJobs tail (.Conv body) left right tailJobsAt
              (by omega) (by omega) (by omega) as ⟨_, suffix, scheduled⟩
            obtain ⟨visit, suffixAt⟩ := scheduled
            simp only [visit]
            have nextScopes : JobsFit (.Visit body right left :: tail) := by
              simp only [jobs_fit_cons, JobFit]
              simp only [work] at leftWork rightWork
              exact ⟨⟨rightScope, leftScope, termsScope, by omega, by omega⟩, tailScopes⟩
            have m := stack_work_eq suffixAt
            simp only [sum_work_cons, jobWork, work] at m workRoom workBefore
            simp only [jobNodes, requiredNodes] at tapeSize
            simp only [jobArena, arenaNeeded] at available
            refine (WP.spec_ok _).mpr ⟨⟨_, produced, decoded, suffixAt, producedAt, validSink, arena,
              validTape, tapeExt, producedRoots, restProof, nextScopes, ?_, ?_, ?_⟩, ?_⟩
            · simp only [sum_work_cons, jobWork]; omega
            · simp only [sum_nodes_cons, jobNodes]; omega
            · simp only [sum_arena_cons, jobArena]; omega
            · change stackWork suffix < stackWork currentJobs; omega
      | Choice =>
        cases toFinish with
        | @sealChoice a b _ stack _ restProof =>
          obtain ⟨right, rightTail, rightAt, rightRest, rfl⟩ := List.forall₂_cons_right_iff.mp producedRoots
          obtain ⟨left, remaining, leftAt, previous, rfl⟩ := List.forall₂_cons_right_iff.mp rightRest
          simp only [jobWork, List.length_cons] at workBefore workRoom
          simp only [jobNodes] at tapeSize
          simp only [jobArena, Nat.zero_add] at available
          step with pop_operands_spec currentResults left right remaining producedAt
            as ⟨leftCode, rightCode, tailResults, matchL, matchR, restAt⟩
          subst leftCode; subst rightCode
          step with emit_spec currentTape.nodes (.Choice left right) (by omega) as ⟨root, grown, address, appended⟩
          step with stack_push_spec tailResults root remaining restAt (by omega) as ⟨nextResults, nextResultsAt⟩
          let nextTape : Tape := ⟨grown, currentTape.calls⟩
          have extra : currentTape.nodes.val <+: grown.val := ⟨_, appended.symm⟩
          have tapeStep : TapeExtends currentTape nextTape := ⟨extra, ⟨[], by simp [nextTape]⟩⟩
          have keep := Preserves.refl rep currentSink
          have read : OpenAt rep currentSink nextTape root (.choice a b) := by
            refine ⟨(List.getElem?_eq_some_iff.mp (lookup_appended _ appended root address)).1, ?_⟩
            intro term d
            exact .choice (lookup_appended _ appended root address)
              ((leftAt.extend keep tapeStep).encoded term d) ((rightAt.extend keep tapeStep).encoded term d)
          have grew : grown.val.length = currentTape.nodes.val.length + 1 := by simp [appended]
          refine ⟨⟨tail, root :: remaining, _, tailJobsAt, nextResultsAt, validSink, arena,
            validTape.extend_nodes grown extra (validTape.ordered.snoc appended ⟨leftAt.inBounds, rightAt.inBounds⟩)
              ((CallsBefore.refl _).snoc appended (by simp)), tapeExt.trans tapeStep,
            .cons read (List.Forall₂.imp (fun _ _ earlier => earlier.extend keep tapeStep) previous),
            restProof, tailScopes, ?_, ?_, ?_⟩, ?_⟩
          · simp only [List.length_cons]; omega
          · change grown.val.length + sumNodes tail = nodeBound; omega
          · omega
          · omega
      | Both slot =>
        cases toFinish with
        | @sealBoth a b _ _ stack _ restProof =>
          obtain ⟨right, rightTail, rightAt, rightRest, rfl⟩ := List.forall₂_cons_right_iff.mp producedRoots
          obtain ⟨left, remaining, leftAt, previous, rfl⟩ := List.forall₂_cons_right_iff.mp rightRest
          simp only [jobWork, List.length_cons] at workBefore workRoom
          simp only [jobNodes] at tapeSize
          simp only [jobArena] at available
          step with pop_operands_spec currentResults left right remaining producedAt
            as ⟨leftCode, rightCode, tailResults, matchL, matchR, restAt⟩
          subst leftCode; subst rightCode
          step with emit_spec currentTape.nodes (.Both left right) (by omega) as ⟨root, grown, address, appended⟩
          step with correct.note_join roots currentSink root slot validSink (by omega) as ⟨nextSink, validNext, keep, keepsSize⟩
          step with stack_push_spec tailResults root remaining restAt (by omega) as ⟨nextResults, nextResultsAt⟩
          let nextTape : Tape := ⟨grown, currentTape.calls⟩
          have extra : currentTape.nodes.val <+: grown.val := ⟨_, appended.symm⟩
          have tapeStep : TapeExtends currentTape nextTape := ⟨extra, ⟨[], by simp [nextTape]⟩⟩
          have read : OpenAt rep nextSink nextTape root (.both a b) := by
            refine ⟨(List.getElem?_eq_some_iff.mp (lookup_appended _ appended root address)).1, ?_⟩
            intro term d
            exact .both (lookup_appended _ appended root address)
              ((leftAt.extend keep tapeStep).encoded term d) ((rightAt.extend keep tapeStep).encoded term d)
          have grew : grown.val.length = currentTape.nodes.val.length + 1 := by simp [appended]
          refine ⟨⟨tail, root :: remaining, _, tailJobsAt, nextResultsAt, validNext, arena.trans keep,
            validTape.extend_nodes grown extra (validTape.ordered.snoc appended ⟨leftAt.inBounds, rightAt.inBounds⟩)
              ((CallsBefore.refl _).snoc appended (by simp)), tapeExt.trans tapeStep,
            .cons read (List.Forall₂.imp (fun _ _ earlier => earlier.extend keep tapeStep) previous),
            restProof, tailScopes, ?_, ?_, ?_⟩, ?_⟩
          · simp only [List.length_cons]; omega
          · change grown.val.length + sumNodes tail = nodeBound; omega
          · omega
          · omega
      | Hide =>
        cases toFinish with
        | @sealHide graph _ stack _ restProof =>
          obtain ⟨body, remaining, bodyAt, previous, rfl⟩ := List.forall₂_cons_right_iff.mp producedRoots
          simp only [jobWork, List.length_cons] at workBefore workRoom
          simp only [jobNodes] at tapeSize
          simp only [jobArena, Nat.zero_add] at available
          step with stack_pop_spec currentResults (body :: remaining) producedAt as ⟨_, tailResults, poppedBody⟩
          obtain ⟨bodyRead, restAt⟩ := poppedBody
          simp only [bodyRead, core.option.Option.expect, Result.ofOption, Std.bind_ok]
          step with emit_spec currentTape.nodes (.Hide 1#usize body) (by omega) as ⟨root, grown, address, appended⟩
          step with stack_push_spec tailResults root remaining restAt (by omega) as ⟨nextResults, nextResultsAt⟩
          let nextTape : Tape := ⟨grown, currentTape.calls⟩
          have extra : currentTape.nodes.val <+: grown.val := ⟨_, appended.symm⟩
          have tapeStep : TapeExtends currentTape nextTape := ⟨extra, ⟨[], by simp [nextTape]⟩⟩
          have keep := Preserves.refl rep currentSink
          have read : OpenAt rep currentSink nextTape root (.hide 1 graph) := by
            refine ⟨(List.getElem?_eq_some_iff.mp (lookup_appended _ appended root address)).1, ?_⟩
            intro term d
            exact .hide (lookup_appended _ appended root address) ((bodyAt.extend keep tapeStep).encoded term d)
          have grew : grown.val.length = currentTape.nodes.val.length + 1 := by simp [appended]
          refine ⟨⟨tail, root :: remaining, _, tailJobsAt, nextResultsAt, validSink, arena,
            validTape.extend_nodes grown extra (validTape.ordered.snoc appended bodyAt.inBounds)
              ((CallsBefore.refl _).snoc appended (by simp)), tapeExt.trans tapeStep,
            .cons read (List.Forall₂.imp (fun _ _ earlier => earlier.extend keep tapeStep) previous),
            restProof, tailScopes, ?_, ?_, ?_⟩, ?_⟩
          · simp only [List.length_cons]; omega
          · change grown.val.length + sumNodes tail = nodeBound; omega
          · omega
          · omega
  · exact ⟨todo, ids, graphs, jobsAt, resultAt, stateAt, Preserves.refl rep state, tapeAt,
      TapeExtends.refl tape, recorded, finish, scopes, fits, size, Nat.le_refl _⟩

/-- The live expression driver emits one open root for the full scopesAt source expression. -/
theorem compile_expression_spec {S : Type} (adapter : driver.PlanAdapter S) (valid : Roots → S → Prop)
    (rep : S → Usize → Pat → Prop) (scope : Roots → source.Span → S → List Usize → Prop)
    (footprint : S → Nat) (correct : CorrectAdapter adapter valid rep scope footprint) (roots : Roots) (state : S) (tape : Tape)
    (query : source.Expr) (stateAt : valid roots state) (tapeAt : TapeAt tape)
    (terms : termsFit query) (slots : 1 + slotDemand query ≤ Usize.max)
    (workCap : work query + 4 ≤ Usize.max) (nodesCap : tape.nodes.val.length + requiredNodes query ≤ Usize.max)
    (arenaRoom : footprint state + arenaNeeded query ≤ Usize.max) :
    driver.compile_expression adapter state tape query ⦃ out =>
      valid roots out.2.1 ∧ Preserves rep state out.2.1 ∧ footprint out.2.1 ≤ footprint state + arenaNeeded query ∧ TapeAt out.2.2 ∧ TapeExtends tape out.2.2 ∧
        out.2.2.nodes.val.length = tape.nodes.val.length + requiredNodes query ∧
        OpenAt rep out.2.1 out.2.2 out.1 (compileGraph (decodeExpr query)) ⦄ := by
  unfold driver.compile_expression
  let emptyJobs : Stack Job := ⟨Vec.new (Option Job), 0#usize⟩
  let emptyRoots : Stack Usize := ⟨Vec.new (Option Usize), 0#usize⟩
  have emptyJobsAt : StackAt emptyJobs [] := ⟨rfl, 0, rfl⟩
  have emptyRootsAt : StackAt emptyRoots [] := ⟨rfl, 0, rfl⟩
  let first := lowering.ExprJob.Visit query 0#usize 1#usize
  have firstScope : JobsFit [first] := by
    rw [jobs_fit_cons]
    refine ⟨?_, ?_⟩
    · change 0 + slotDemand query ≤ Usize.max ∧ 1 + slotDemand query ≤ Usize.max ∧
        termsFit query ∧ 0 + work query + 1 ≤ Usize.max ∧ 1 + work query + 1 ≤ Usize.max
      exact ⟨by omega, slots, terms, by omega, by omega⟩
    · intro _ noJob
      exact (List.not_mem_nil noJob).elim
  have enough : 0 < Usize.max := by omega
  step with stack_push_spec emptyJobs first [] emptyJobsAt enough as ⟨jobs, command⟩
  have finish : Finishes [first] [] (compileGraph (decodeExpr query)) := Finishes.visit query 0#usize 1#usize .done
  step with expression_loop_spec adapter valid rep scope footprint correct roots jobs state tape emptyRoots [first] [] []
    (compileGraph (decodeExpr query)) command emptyRootsAt stateAt tapeAt .nil finish firstScope
    (work query) (tape.nodes.val.length + requiredNodes query) workCap nodesCap (by simp [first, sumWork, jobWork])
    (by simp [first, sumNodes, jobNodes]) (by simpa [first, sumArena, jobArena] using arenaRoom)
    as ⟨nextSink, nextTape, resultStack, root, rootStackAt, nextValid,
      preserve, allocation, finalTape, prefixTape, emitCount, openRoot⟩
  step with stack_pop_spec resultStack [root] rootStackAt as ⟨_, _, popped⟩
  obtain ⟨returned, _⟩ := popped
  have arenaSize : footprint nextSink ≤ footprint state + arenaNeeded query := by
    simpa [first, sumArena, jobArena] using allocation
  simp [returned, core.option.Option.expect, Std.bind_ok, nextValid, preserve, arenaSize, finalTape, prefixTape, emitCount, openRoot]

end RwLogVerified.GraphExprDriver
