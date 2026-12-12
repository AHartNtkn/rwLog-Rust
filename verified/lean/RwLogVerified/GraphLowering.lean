import RwlogNativeGraph.Funs
import RwLogVerified.GraphStack
import RwLog.Runtime.PlanSemantics

/-! Refinement of the indexed graph emission operations called by `Plan::compile`. -/

open Aeneas Aeneas.Std Result ControlFlow alloc.vec rwlog_native_graph
open RwLog RwLog.Optimized RwLog.Runtime

namespace RwLogVerified.GraphLowering

open GraphStack

abbrev Instruction := plan.Instruction

def OperandsBefore (pc : Nat) : Instruction → Prop
  | .Choice left right | .Both left right => left.val < pc ∧ right.val < pc
  | .Hide _ body => body.val < pc
  | _ => True

/-- Structural dependencies precede their uses. Resolved calls may cross the tape. -/
def Postorder (nodes : List Instruction) : Prop :=
  ∀ pc instruction, nodes[pc]? = some instruction → OperandsBefore pc instruction

theorem Postorder.snoc {nodes next : List Instruction} {instruction : Instruction}
    (ordered : Postorder nodes) (appended : next = nodes ++ [instruction])
    (operands : OperandsBefore nodes.length instruction) : Postorder next := by
  intro pc stored read
  rw [appended] at read
  by_cases earlier : pc < nodes.length
  · exact ordered pc stored ((List.getElem?_append_left earlier).symm.trans read)
  · have inBounds := (List.getElem?_eq_some_iff.mp read).1
    simp at inBounds
    have last : pc = nodes.length := by omega
    subst pc
    rw [List.getElem?_concat_length] at read
    obtain rfl := Option.some.inj read
    exact operands

/-- Every call in the extended tape was already present at that address. -/
def CallsBefore (before after : List Instruction) : Prop :=
  ∀ (pc : Nat) (target left right : Usize), after[pc]? = some (.Call target left right) →
    before[pc]? = some (.Call target left right)

def CallTargetsAt (nodes : List Instruction) : Prop :=
  ∀ (pc : Nat) (target left right : Usize), nodes[pc]? = some (.Call target left right) → target.val < nodes.length

theorem CallsBefore.refl (nodes : List Instruction) : CallsBefore nodes nodes := fun _ _ _ _ read => read

theorem CallsBefore.trans {a b c : List Instruction} (first : CallsBefore a b) (second : CallsBefore b c) :
    CallsBefore a c := fun p t l r read => first p t l r (second p t l r read)

theorem CallsBefore.snoc {before nodes next : List Instruction} {instruction : Instruction}
    (kept : CallsBefore before nodes) (stored : next = nodes ++ [instruction])
    (ordinary : ∀ target left right, instruction ≠ .Call target left right) : CallsBefore before next := by
  intro pc target left right read
  rw [stored] at read
  by_cases earlier : pc < nodes.length
  · exact kept pc target left right ((List.getElem?_append_left earlier).symm.trans read)
  · have inside := (List.getElem?_eq_some_iff.mp read).1
    simp at inside
    have last : pc = nodes.length := by omega
    subst pc
    rw [List.getElem?_concat_length] at read
    exact (ordinary _ _ _ (Option.some.inj read)).elim

/-- Emission extends the tape by exactly one instruction and returns its address. -/
theorem emit_spec {T : Type} (nodes : Vec T) (instruction : T)
    (room : nodes.val.length < Usize.max) :
    lowering.emit nodes instruction ⦃ out =>
      out.1.val = nodes.val.length ∧ out.2.val = nodes.val ++ [instruction] ⦄ := by
  unfold lowering.emit
  step with Vec.push_spec nodes instruction room as ⟨next, appended⟩
  exact ⟨by simp [Vec.len], appended⟩

theorem composition_slots_spec (left right : Usize)
    (leftBound : left.val + 1 ≤ Usize.max) (rightBound : right.val + 1 ≤ Usize.max) :
    lowering.composition_slots left right ⦃ out =>
      out.1.1.val = left.val + 1 ∧ out.1.2.val = 0 ∧
      out.2.1.val = 0 ∧ out.2.2.val = right.val + 1 ⦄ := by
  unfold lowering.composition_slots
  step with Usize.add_spec (x := left) (y := 1#usize) (by scalar_tac)
  step with Usize.add_spec (x := right) (y := 1#usize) (by scalar_tac)
  simp_all

theorem span_slots_spec (left right locals : Usize)
    (leftBound : left.val + locals.val ≤ Usize.max)
    (rightBound : right.val + locals.val ≤ Usize.max) :
    lowering.span_slots left right locals ⦃ out =>
      out.1.val = left.val + locals.val ∧ out.2.val = right.val + locals.val ⦄ := by
  unfold lowering.span_slots
  step with Usize.add_spec (x := left) (y := locals) leftBound
  step with Usize.add_spec (x := right) (y := locals) rightBound
  simp_all

theorem resolved_call_spec (target : Option Usize) (left right : Usize) :
    lowering.resolved_call target left right =
      ok (.Call (target.getD 0#usize) left right) := by
  cases target <;> simp [lowering.resolved_call, lowering.EMPTY]

/-- A recorded call changes only at its fixup address and keeps its boundary slots. -/
theorem patch_call_spec (nodes : Vec Instruction) (index : Usize) (target : Option Usize)
    (old left right : Usize) (read : nodes.val[index.val]? = some (.Call old left right)) :
    lowering.patch_call nodes index target ⦃ out =>
      out.1 = true ∧ out.2.val = nodes.val.set index.val (.Call (target.getD 0#usize) left right) ⦄ := by
  obtain ⟨hi, atCall⟩ := List.getElem?_eq_some_iff.mp read
  unfold lowering.patch_call
  step with Vec.index_mut_usize_spec nodes index hi as ⟨instruction, write, hInst, hWrite⟩
  simp only [hInst, atCall, resolved_call_spec, hWrite]
  simp [Std.bind_ok]

/-- Exact native work stack for each surface constructor, with the next job at the head. -/
theorem schedule_expr_spec (jobs : Stack lowering.ExprJob) (pending : List lowering.ExprJob)
    (expression : source.Expr) (l r : Usize) (jobsAt : StackAt jobs pending)
    (room : pending.length + 4 ≤ Usize.max) (leftBound : l.val + 1 ≤ Usize.max)
    (rightBound : r.val + 1 ≤ Usize.max) :
    lowering.schedule_expr jobs expression l r ⦃ out =>
      match expression with
      | .Zero => out.1 = .Empty ∧ StackAt out.2 pending
      | .Span span => out.1 = .Span span ∧ StackAt out.2 pending
      | .Call relationName => out.1 = .Call relationName ∧ StackAt out.2 pending
      | .Or a b => out.1 = .Descend ∧ StackAt out.2 (.Visit a l r :: .Visit b l r :: .Choice :: pending)
      | .And a b => out.1 = .Descend ∧ StackAt out.2 (.Visit a l r :: .Visit b l r :: .Both l :: pending)
      | .Seq a b => ∃ l' r' : Usize, l'.val = l.val + 1 ∧ r'.val = r.val + 1 ∧ out.1 = .Descend ∧
          StackAt out.2 (.Visit a l' 0#usize :: .Visit b 0#usize r' :: .Both 0#usize :: .Hide :: pending)
      | .Conv body => out.1 = .Descend ∧ StackAt out.2 (.Visit body r l :: pending) ⦄ := by
  cases expression with
  | Zero => exact (WP.spec_ok _).mpr ⟨rfl, jobsAt⟩
  | Span _ => exact (WP.spec_ok _).mpr ⟨rfl, jobsAt⟩
  | Call _ => exact (WP.spec_ok _).mpr ⟨rfl, jobsAt⟩
  | Or a b =>
    unfold lowering.schedule_expr
    simp only [native_storage.unbox, Std.bind_ok]
    step with stack_push_spec jobs .Choice pending jobsAt (by omega) as ⟨one, hOne⟩
    step with stack_push_spec one (.Visit b l r) (.Choice :: pending) hOne (by simp; omega) as ⟨two, hTwo⟩
    step with stack_push_spec two (.Visit a l r) (.Visit b l r :: .Choice :: pending) hTwo (by simp; omega)
    assumption
  | And a b =>
    unfold lowering.schedule_expr
    simp only [native_storage.unbox, Std.bind_ok]
    step with stack_push_spec jobs (.Both l) pending jobsAt (by omega) as ⟨one, hOne⟩
    step with stack_push_spec one (.Visit b l r) (.Both l :: pending) hOne (by simp; omega) as ⟨two, hTwo⟩
    step with stack_push_spec two (.Visit a l r) (.Visit b l r :: .Both l :: pending) hTwo (by simp; omega)
    assumption
  | Seq a b =>
    unfold lowering.schedule_expr
    simp only [native_storage.unbox, Std.bind_ok]
    step with composition_slots_spec l r leftBound rightBound as ⟨aL, aR, bL, bR, hAL, hAR, hBL, hBR⟩
    have hA : aR = 0#usize := by scalar_tac
    have hB : bL = 0#usize := by scalar_tac
    step with stack_push_spec jobs .Hide pending jobsAt (by omega) as ⟨one, hOne⟩
    step with stack_push_spec one (.Both 0#usize) (.Hide :: pending) hOne (by simp; omega) as ⟨two, hTwo⟩
    step with stack_push_spec two (.Visit b bL bR) (.Both 0#usize :: .Hide :: pending) hTwo (by simp; omega)
      as ⟨three, hThree⟩
    step with stack_push_spec three (.Visit a aL aR) (.Visit b bL bR :: .Both 0#usize :: .Hide :: pending)
      hThree (by simp; omega) as ⟨four, hFour⟩
    exact ⟨aL, bR, hAL, hBR, by simpa only [hA, hB] using hFour⟩
  | Conv body =>
    unfold lowering.schedule_expr
    simp only [native_storage.unbox, Std.bind_ok]
    step with stack_push_spec jobs (.Visit body r l) pending jobsAt (by omega)
    assumption

/-- The variable-slot map boundary. An occupied key preserves its old index. Inserting a
fresh key at the current map size assigns the next dense index and preserves every prior slot. -/
theorem local_slot_first_occurrence (seen : List Nat) (key : Nat) :
    let before := seen.eraseDups
    let after := (seen ++ [key]).eraseDups
    after = (if key ∈ seen then before else before ++ [key]) ∧
    after.idxOf key = before.idxOf key ∧
    ∀ previous ∈ seen, after.idxOf previous = before.idxOf previous := by
  dsimp only
  have layout : (seen ++ [key]).eraseDups =
      if key ∈ seen then seen.eraseDups else seen.eraseDups ++ [key] := by
    rw [List.eraseDups_append]
    by_cases h : key ∈ seen <;> simp [List.removeAll, h, List.eraseDups_cons]
  refine ⟨layout, ?_, ?_⟩
  · rw [layout]
    split <;> rename_i found
    · rfl
    · have miss : key ∉ seen.eraseDups := fun h => found (List.mem_eraseDups.mp h)
      rw [List.idxOf_append_of_notMem miss, List.idxOf_eq_length miss]
      simp
  · intro previous present
    rw [layout]
    split
    · rfl
    · exact List.idxOf_append_of_mem (List.mem_eraseDups.mpr present)

private theorem prefix_read {α : Type} {nodes next : List α}
    (ext : nodes <+: next) {addr : Nat} {instruction : α}
    (read : nodes[addr]? = some instruction) : next[addr]? = some instruction := by
  obtain ⟨suffix, rfl⟩ := ext
  rw [List.getElem?_append_left, read]
  exact (List.getElem?_eq_some_iff.mp read).choose

private theorem read_appended {α : Type} {nodes next : List α} (instruction : α)
    (appended : next = nodes ++ [instruction]) {addr : Usize}
    (position : addr.val = nodes.length) : next[addr.val]? = some instruction := by
  rw [appended, position, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- The constraint instructions retain their source order although they are appended backwards. -/
inductive ConstraintsAt (nodes : List Instruction) : Usize → List Usize → Prop where
  | unit {root : Usize} : nodes[root.val]? = some .Unit → ConstraintsAt nodes root []
  | cons {root domain tail term : Usize} {terms : List Usize} :
      nodes[root.val]? = some (.Both domain tail) →
      nodes[domain.val]? = some (.Domain term) → ConstraintsAt nodes tail terms →
      ConstraintsAt nodes root (term :: terms)

theorem ConstraintsAt.extend {nodes next : List Instruction} {
    root : Usize} {terms : List Usize} (layout : ConstraintsAt nodes root terms)
    (ext : nodes <+: next) : ConstraintsAt next root terms := by
  induction layout with
  | unit read => exact .unit (prefix_read ext read)
  | cons both domain _ ih => exact .cons (prefix_read ext both) (prefix_read ext domain) ih

theorem ConstraintsAt.inBounds {nodes : List Instruction} {root : Usize} {terms : List Usize}
    (layout : ConstraintsAt nodes root terms) : root.val < nodes.length := by
  cases layout with
  | unit read => exact (List.getElem?_eq_some_iff.mp read).1
  | cons read _ _ => exact (List.getElem?_eq_some_iff.mp read).1

private theorem emit_span_loop_spec (nodes : Vec Instruction) (constraints : Slice Usize)
    (tail remaining : Usize) (bound : remaining.val ≤ constraints.val.length)
    (room : nodes.val.length + 2 * remaining.val ≤ Usize.max)
    (layout : ConstraintsAt nodes.val tail (constraints.val.drop remaining.val)) :
    lowering.emit_span_loop nodes constraints tail remaining ⦃ out =>
      nodes.val <+: out.1.val ∧ out.1.val.length = nodes.val.length + 2 * remaining.val ∧
      (Postorder nodes.val → Postorder out.1.val) ∧
      CallsBefore nodes.val out.1.val ∧
      ConstraintsAt out.1.val out.2 constraints.val ⦄ := by
  unfold lowering.emit_span_loop
  apply loop.spec_decr_nat (fun state : Vec Instruction × Usize × Usize => state.2.2.val)
    (fun state => state.2.2.val ≤ constraints.val.length ∧ nodes.val <+: state.1.val ∧
      state.1.val.length + 2 * state.2.2.val = nodes.val.length + 2 * remaining.val ∧
      (Postorder nodes.val → Postorder state.1.val) ∧
      CallsBefore nodes.val state.1.val ∧
      ConstraintsAt state.1.val state.2.1 (constraints.val.drop state.2.2.val))
  · rintro ⟨tape, cursor, pending⟩ ⟨hbound, hprefix, hlen, ordered, calls, hlayout⟩
    unfold lowering.emit_span_loop.body
    dsimp only at hbound hprefix hlen hlayout ⊢
    split
    · rename_i positive
      have hn : 0 < pending.val := by scalar_tac
      step with Usize.sub_spec (x := pending) (y := 1#usize) (by scalar_tac) as ⟨after, hafter⟩
      have hi : after.val < constraints.val.length := by omega
      step with Slice.index_usize_spec constraints after hi as ⟨term, hterm⟩
      step with emit_spec tape (.Domain term) (by omega) as ⟨domain, afterDomain, domainId, domainTape⟩
      have domainLen : afterDomain.val.length = tape.val.length + 1 := by simp [domainTape]
      step with emit_spec afterDomain (.Both domain cursor) (by omega) as ⟨root, afterBoth, rootId, rootTape⟩
      have rootLen : afterBoth.val.length = tape.val.length + 2 := by simp [rootTape, domainLen]
      have domainPrefix : tape.val <+: afterDomain.val := ⟨_, domainTape.symm⟩
      have rootPrefix : afterDomain.val <+: afterBoth.val := ⟨_, rootTape.symm⟩
      have cursorInside := hlayout.inBounds
      have nextOrder (prior : Postorder nodes.val) : Postorder afterBoth.val :=
        ((ordered prior).snoc domainTape trivial).snoc rootTape
          (show domain.val < afterDomain.val.length ∧ cursor.val < afterDomain.val.length from ⟨by omega, by omega⟩)
      have oldCalls := (calls.snoc domainTape (by simp)).snoc rootTape (by simp)
      refine ⟨hi.le, hprefix.trans (domainPrefix.trans rootPrefix), by omega, nextOrder, oldCalls, ?_, by omega⟩
      have drop : constraints.val.drop after.val = term :: constraints.val.drop pending.val := by
        rw [hterm, ← List.getElem_cons_drop hi, show after.val + 1 = pending.val by omega]
      rw [drop]
      exact .cons (read_appended _ rootTape rootId)
        (prefix_read rootPrefix (read_appended _ domainTape domainId))
        (hlayout.extend (domainPrefix.trans rootPrefix))
    · have zero : pending.val = 0 := by scalar_tac
      exact (WP.spec_ok _).mpr ⟨hprefix, by change tape.val.length = _; omega, ordered, calls, by simpa [zero] using hlayout⟩
  · exact ⟨bound, ⟨[], by simp⟩, rfl, id, CallsBefore.refl _, layout⟩

/-- A complete span points to its private scope, endpoint equations and ordered constraints. -/
inductive SpanAt (nodes : List Instruction) (left right : Usize × Usize)
    (constraints : List Usize) (locals : Usize) : Usize → Prop where
  | span {root body rest leftEq rightEq tail : Usize} :
      nodes[root.val]? = some (.Hide locals body) →
      nodes[body.val]? = some (.Both leftEq rest) →
      nodes[rest.val]? = some (.Both rightEq tail) →
      nodes[leftEq.val]? = some (.Equation left.1 left.2) →
      nodes[rightEq.val]? = some (.Equation right.1 right.2) →
      ConstraintsAt nodes tail constraints → SpanAt nodes left right constraints locals root

theorem SpanAt.inBounds {nodes : List Instruction} {left right : Usize × Usize} {constraints : List Usize}
    {locals root : Usize} (layout : SpanAt nodes left right constraints locals root) : root.val < nodes.length := by
  cases layout with
  | span read _ _ _ _ _ => exact (List.getElem?_eq_some_iff.mp read).1

/-- For each constraint this appends one domain and one conjunction. Six further instructions
capture the two endpoint equations, empty constraint tail, conjunctions and local binder. -/
theorem emit_span_spec (nodes : Vec Instruction) (left right : Usize × Usize)
    (constraints : Slice Usize) (locals : Usize)
    (room : nodes.val.length + 6 + 2 * constraints.val.length ≤ Usize.max) :
    lowering.emit_span nodes left right constraints locals ⦃ out =>
      nodes.val <+: out.2.val ∧ out.2.val.length = nodes.val.length + 6 + 2 * constraints.val.length ∧
      (Postorder nodes.val → Postorder out.2.val) ∧
      CallsBefore nodes.val out.2.val ∧
      SpanAt out.2.val left right constraints.val locals out.1 ⦄ := by
  obtain ⟨leftSlot, leftPat⟩ := left
  obtain ⟨rightSlot, rightPat⟩ := right
  unfold lowering.emit_span
  step with emit_spec nodes (.Equation leftSlot leftPat) (by omega) as ⟨leftEq, one, il, hl⟩
  have l1 : one.val.length = nodes.val.length + 1 := by simp [hl]
  step with emit_spec one (.Equation rightSlot rightPat) (by omega) as ⟨rightEq, two, ir, hr⟩
  have l2 : two.val.length = nodes.val.length + 2 := by simp [hr, l1]
  step with emit_spec two .Unit (by omega) as ⟨unit, three, iu, hu⟩
  have l3 : three.val.length = nodes.val.length + 3 := by simp [hu, l2]
  have allRemaining : (Slice.len constraints).val = constraints.val.length := by simp [Slice.len]
  have initial : ConstraintsAt three.val unit
      (constraints.val.drop (Slice.len constraints).val) := by
    rw [allRemaining, List.drop_length]
    exact .unit (read_appended _ hu iu)
  step with emit_span_loop_spec three constraints unit (Slice.len constraints)
    (by rw [allRemaining]) (by rw [allRemaining]; omega) initial as ⟨closed, tail, spanExt, spanLen, spanOrder, spanCalls, spine⟩
  rw [allRemaining] at spanLen
  step with emit_spec closed (.Both rightEq tail) (by omega) as ⟨rest, four, irest, hrest⟩
  have l4 : four.val.length = closed.val.length + 1 := by simp [hrest]
  step with emit_spec four (.Both leftEq rest) (by omega) as ⟨body, five, ibody, hbody⟩
  have l5 : five.val.length = closed.val.length + 2 := by simp [hbody, l4]
  step with emit_spec five (.Hide locals body) (by omega) as ⟨result, iroot, hroot⟩
  obtain ⟨root, six⟩ := result
  have l6 : six.val.length = closed.val.length + 3 := by simp [hroot, l5]
  have h01 : nodes.val <+: one.val := ⟨_, hl.symm⟩
  have h12 : one.val <+: two.val := ⟨_, hr.symm⟩
  have h23 : two.val <+: three.val := ⟨_, hu.symm⟩
  have h34 : closed.val <+: four.val := ⟨_, hrest.symm⟩
  have h45 : four.val <+: five.val := ⟨_, hbody.symm⟩
  have h56 : five.val <+: six.val := ⟨_, hroot.symm⟩
  have tailExt := h34.trans (h45.trans h56)
  have eqExt := h23.trans (spanExt.trans tailExt)
  refine ⟨h01.trans (h12.trans eqExt), by change six.val.length = _; omega, ?_, ?_, ?_⟩
  · intro prior
    have closedOrder := spanOrder (((prior.snoc hl trivial).snoc hr trivial).snoc hu trivial)
    have tailInside := spine.inBounds
    have restOrder := closedOrder.snoc hrest
      (show rightEq.val < closed.val.length ∧ tail.val < closed.val.length from ⟨by omega, tailInside⟩)
    have bodyOrder := restOrder.snoc hbody
      (show leftEq.val < four.val.length ∧ rest.val < four.val.length from ⟨by omega, by omega⟩)
    exact bodyOrder.snoc hroot (show body.val < five.val.length from by omega)
  · have initialCalls := (((CallsBefore.refl nodes.val).snoc hl (by simp)).snoc hr (by simp)).snoc hu (by simp)
    exact ((((initialCalls.trans spanCalls).snoc hrest (by simp)).snoc hbody (by simp)).snoc hroot (by simp))
  · exact .span (read_appended _ hroot iroot)
      (prefix_read h56 (read_appended _ hbody ibody))
      (prefix_read (h45.trans h56) (read_appended _ hrest irest))
      (prefix_read (h12.trans eqExt) (read_appended _ hl il))
      (prefix_read eqExt (read_appended _ hr ir)) (spine.extend tailExt)

/-- Interpret tape operands under a fixed term decoding. A separate arena refinement
supplies the patterns represented by the IDs. -/
def decodeInstruction (term : Usize → Pat) : Instruction → DecodedInstruction
  | .Empty => .empty
  | .Unit => .unit
  | .Equation l r => .equation (term l) (term r)
  | .Domain c => .domain (term c)
  | .Call target l r => .call target.val l.val r.val
  | .Choice l r => .choice l.val r.val
  | .Both l r => .both l.val r.val
  | .Hide n g => .hide n.val g.val

def DecodesTape (plan : DecodedPlan) (term : Usize → Pat) (nodes : List Instruction) : Prop :=
  ∀ (address : Nat) instruction, nodes[address]? = some instruction →
    plan.nodes[address]? = some (decodeInstruction term instruction)

/-- A patched call enters the mathematical graph only when the checked name directory
supplies the same source definition root. -/
theorem encoded_patched_call {plan : DecodedPlan} {term : Usize → Pat}
    (nodes : List Instruction) (index left right : Usize) (target : Option Usize) (decl : Name)
    (inBounds : index.val < nodes.length)
    (address : (target.getD 0#usize).val = plan.body decl)
    (decodes : DecodesTape plan term
      (nodes.set index.val (.Call (target.getD 0#usize) left right))) :
    plan.Encoded index.val (.call decl left.val right.val) := by
  apply DecodedPlan.Encoded.call
  have changed := decodes _ _ (List.getElem?_set_self inBounds)
  simpa only [decodeInstruction, address] using changed

theorem ConstraintsAt.encoded {plan : DecodedPlan} {term : Usize → Pat}
    {nodes : List Instruction} {root : Usize} {constraints : List Usize}
    (decodes : DecodesTape plan term nodes) (layout : ConstraintsAt nodes root constraints) :
    plan.Encoded root.val
      ((constraints.map term).foldr (fun c tail => .both (.domain c) tail) .unit) := by
  induction layout with
  | unit read => exact .unit (decodes _ _ read)
  | cons both domain _ ih => exact .both (decodes _ _ both) (.domain (decodes _ _ domain)) ih

theorem SpanAt.encoded {plan : DecodedPlan} {term : Usize → Pat}
    {nodes : List Instruction} {root locals : Usize} {left right : Usize × Usize}
    {constraints : List Usize} (decodes : DecodesTape plan term nodes)
    (layout : SpanAt nodes left right constraints locals root) :
    plan.Encoded root.val (.hide locals.val (.both (.equation (term left.1) (term left.2))
      (.both (.equation (term right.1) (term right.2))
        ((constraints.map term).foldr (fun c tail => .both (.domain c) tail) .unit)))) := by
  cases layout with
  | span hide body rest leftEq rightEq spine =>
    exact .hide (decodes _ _ hide) (.both (decodes _ _ body) (.equation (decodes _ _ leftEq))
      (.both (decodes _ _ rest) (.equation (decodes _ _ rightEq)) (spine.encoded decodes)))

/-- Transfer a span emitted with the first-occurrence local term map to the existing compiler. -/
theorem SpanAt.source_encoded {plan : DecodedPlan} {term : Usize → Pat}
    {nodes : List Instruction} {root locals : Usize} {left right : Usize × Usize}
    {constraints : List Usize} (decodes : DecodesTape plan term nodes)
    (layout : SpanAt nodes left right constraints locals root) (source : Span) (l r : Nat)
    (slots : List Nat) (slotsEq : slots = (source.l.vars ++ source.r.vars ++ source.c.flatMap Term.vars).eraseDups)
    (countEq : locals.val = slots.length)
    (leftSlot : term left.1 = .var (l + slots.length))
    (rightSlot : term right.1 = .var (r + slots.length))
    (leftPat : term left.2 = source.l.rename slots.idxOf)
    (rightPat : term right.2 = source.r.rename slots.idxOf)
    (constraintPats : constraints.map term = source.c.map (fun c => c.rename slots.idxOf)) :
    plan.Encoded root.val (compileWith l r (.span source)) := by
  have encoded := layout.encoded decodes
  rw [countEq, leftSlot, rightSlot, leftPat, rightPat, constraintPats, List.foldr_map, slotsEq] at encoded
  rw [compileWith_span_eq]
  exact encoded

end RwLogVerified.GraphLowering
