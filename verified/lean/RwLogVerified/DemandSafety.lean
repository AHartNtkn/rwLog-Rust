import RwLogVerified.DemandKeys
import RwLogVerified.DemandSemantics

/-! A pending request has typed, bounded endpoints. A continuation carries a
semantic implication, so the same proof justifies immediate replay and a
wake-up after later publication. -/
namespace RwLogVerified.Closure

open Aeneas Aeneas.Std RwLog rwlog_certificate rwlog_driver demand closure
open SourceCertificate (RawExpr RawProgram ExprAt sourceRel)
open DirectReference (sourceProgram source_call_body)
open Factor (Context InputAt Ground)

variable {ctx : Context} {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {input : machine.Input} {s t : Tables}

private def Typed (tape : source.SourceTape) (input : machine.Input) (k : Key) :=
  inside input k ∧ ∃ e, ExprAt tape k.1 e

private def Holds (ctx : Context) (raw : RawProgram) (tape : source.SourceTape) (k : Key) :=
  ∀ e, ExprAt tape k.1 e →
    ∃ l r, Ground ctx k.2.1 l ∧ Ground ctx k.2.2 r ∧
      (l,r) ∈ (sourceProgram raw).pairs (sourceRel e)

private def Continuation (ctx : Context) (raw : RawProgram) (tape : source.SourceTape)
    (input : machine.Input) (k : Key) (c : Resume) :=
  Typed tape input c.1 ∧ (Holds ctx raw tape k →
    match c.2 with
    | none => Holds ctx raw tape c.1
    | some b => Typed tape input b ∧ (Holds ctx raw tape b → Holds ctx raw tape c.1))

private inductive Authorized (ctx : Context) (raw : RawProgram) (tape : source.SourceTape)
    (input : machine.Input) : Job → Prop where
  | roots {x y} (root : Typed tape input (input.root,x,y)) : Authorized ctx raw tape input (.Roots x y)
  | expand {k m} (goal : Typed tape input k) (digit : m.val < width input) :
      Authorized ctx raw tape input (.Expand k m)
  | need {k c} (goal : Typed tape input k)
      (follow : ∀ r, c = some r → Continuation ctx raw tape input k r) :
      Authorized ctx raw tape input (.Need k c)
  | emit {k} (goal : Typed tape input k) (proof : Holds ctx raw tape k) :
      Authorized ctx raw tape input (.Emit k)
  | wake {k i} (goal : Typed tape input k) (proof : Holds ctx raw tape k) :
      Authorized ctx raw tape input (.Wake k i)

structure Safety (ctx : Context) (raw : RawProgram) (tape : source.SourceTape)
    (input : machine.Input) (s : Tables) : Prop where
  layout : tape.expressions.val.length = nodes input
  facts : ∀ k, inside input k → s.store.bits.val[address input k]? = some true → Holds ctx raw tape k
  waiting : ∀ k, inside input k → ∀ slot, s.slots.val[address input k]? = some slot →
    ∀ r ∈ slot.listeners.val, Continuation ctx raw tape input k r
  jobs : ∀ j ∈ pending s, Authorized ctx raw tape input j

private theorem typed_goal (valid : InputAt ctx raw query tape input) {i x y : Usize} {e : RawExpr}
    (typed : ExprAt tape i e) (left : x.val < width input) (right : y.val < width input) :
    Typed tape input (i,x,y) := by
  refine ⟨⟨?_, left, right⟩, _, typed⟩
  change i.val < input.instructions.val.length
  rw [valid.typed.instructions]
  cases typed with
  | zero h | span h _ | or h _ _ _ _ | and h _ _ _ _ | seq h _ _ _ _ | conv h _ _ | call h _ _ =>
    exact (List.getElem?_eq_some_iff.mp h).choose

private theorem root_goal (valid : InputAt ctx raw query tape input) {x y : Usize}
    (left : x.val < width input) (right : y.val < width input) :
    Typed tape input (input.root,x,y) := by
  rw [valid.root]
  exact typed_goal valid valid.accepted.queryAt left right

theorem init_safety (valid : InputAt ctx raw query tape input) (_selected : Selected input)
    (fresh : Fresh s) : Safety ctx raw tape input s := by
  refine ⟨by rw [nodes, valid.typed.instructions], by simp [fresh.bits], by simp [fresh.slots], ?_⟩
  simp only [pending, fresh.jobs, fresh.pos, List.drop_zero, List.mem_singleton]
  rintro _ rfl
  exact .roots (root_goal valid (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))

theorem Safety.task (safe : Safety ctx raw tape input s) :
    ∀ j ∈ pending s, inside input (focus input j) ∧ ∀ k m, j = .Expand k m → m.val < width input := by
  intro j mem
  cases safe.jobs j mem with
  | expand goal digit =>
    refine ⟨goal.1, ?_⟩
    rintro _ _ eq
    cases eq
    exact digit
  | roots goal | need goal _ | emit goal _ | wake goal _ => exact ⟨goal.1, by simp⟩

private theorem replay {k : Key} {r : Resume} (follow : Continuation ctx raw tape input k r)
    (proof : Holds ctx raw tape k) : Authorized ctx raw tape input (resume r) := by
  obtain ⟨head, _ | b⟩ := r
  · exact .emit follow.1 (follow.2 proof)
  · obtain ⟨typed, rule⟩ := follow.2 proof
    refine .need typed ?_
    rintro _ eq
    cases eq
    exact ⟨follow.1, rule⟩

private structure Outputs (ctx : Context) (raw : RawProgram) (tape : source.SourceTape)
    (input : machine.Input) (k : Key) (e : Effect) : Prop where
  emit : e.emit = true → Holds ctx raw tape k
  listen : ∀ r, e.listen = some r → Continuation ctx raw tape input k r
  jobs : ∀ j ∈ added e, Authorized ctx raw tape input j

private theorem spawn_safe {a b : Option Job} {k : Key}
    (first : ∀ j, a = some j → Authorized ctx raw tape input j)
    (second : ∀ j, b = some j → Authorized ctx raw tape input j) :
    Outputs ctx raw tape input k (spawn a b) := by
  refine ⟨by simp [spawn], by simp [spawn], ?_⟩
  simp only [added, spawn, List.mem_append, Option.mem_toList]
  exact fun j h => h.elim (first j) (second j)

private theorem single {k h : Key} (goal : Typed tape input h) (child : Typed tape input k)
    (rule : Holds ctx raw tape k → Holds ctx raw tape h) :
    Authorized ctx raw tape input (demandRule h k none) := by
  refine .need child ?_
  rintro _ eq
  cases eq
  exact ⟨goal, rule⟩

private theorem double {k b h : Key} (goal : Typed tape input h) (first : Typed tape input k)
    (second : Typed tape input b) (rule : Holds ctx raw tape k → Holds ctx raw tape b → Holds ctx raw tape h) :
    Authorized ctx raw tape input (demandRule h k (some b)) := by
  refine .need first ?_
  rintro _ eq
  cases eq
  exact ⟨goal, fun seen => ⟨second, rule seen⟩⟩

private theorem ordered {k b h : Key} {rev : Bool} (goal : Typed tape input h)
    (first : Typed tape input k) (second : Typed tape input b)
    (rule : Holds ctx raw tape k → Holds ctx raw tape b → Holds ctx raw tape h) :
    Authorized ctx raw tape input
      (if rev then demandRule h b (some k) else demandRule h k (some b)) := by
  split
  · exact double goal second first (fun r l => rule l r)
  · exact double goal first second rule

private theorem expand_safe (valid : InputAt ctx raw query tape input) (selected : Selected input)
    {k : Key} {m : Usize} {more : Option Usize} {r : RelationalSource.Record} {leafHit : Bool}
    (goal : Typed tape input k) (digit : m.val < width input) (read : recordAt input k.1 = some r)
    (next : Digit (width input) m more)
    (leafAt : r.1 = 1#u8 → leaf.accepts input.terms.deref input.term_ground.deref
      r.2.1 r.2.2.1 k.2.1 k.2.2 = .ok leafHit) :
    Outputs ctx raw tape input k (expansion input k m more r leafHit) := by
  obtain ⟨i,x,y⟩ := k
  obtain ⟨node, lx, ly⟩ := goal.1
  obtain ⟨expr, typed⟩ := goal.2
  obtain ⟨_, record, supported⟩ := selected.2.1 _ node
  cases Option.some.inj (record.symm.trans read)
  let facts : Facts := fun p a b => Holds ctx raw tape (p,a,b)
  have sound : Sound ctx raw tape facts := fun {_ e _ _} atExpr present => present e atExpr
  have derives (hit : trigger input facts r x y m) : Holds ctx raw tape (i,x,y) :=
    fun _ atExpr => trigger_sound valid sound atExpr read supported hit
  rw [recordAt, valid.typed.instructions] at read
  cases typed with
  | zero inst =>
    simp [inst, RelationalSource.encode] at read
    subst r
    simp [expansion]
    exact spawn_safe (by simp) (by simp)
  | span inst _ =>
    simp [inst, RelationalSource.encode] at read
    subst r
    simp [expansion]
    refine spawn_safe ?_ (by simp)
    cases leafHit
    · simp
    · intro j eq
      cases eq
      exact .emit goal (derives (leafAt rfl))
  | or inst _ _ left right =>
    simp [inst, RelationalSource.encode] at read
    subst r
    simp [expansion]
    apply spawn_safe
    · intro j eq
      cases eq
      exact single goal (typed_goal valid left lx ly) (fun h => derives (by simp [trigger, fires]; exact .inl h))
    · intro j eq
      cases eq
      exact single goal (typed_goal valid right lx ly) (fun h => derives (by simp [trigger, fires]; exact .inr h))
  | and inst _ _ left right =>
    simp [inst, RelationalSource.encode] at read
    subst r
    simp [expansion]
    refine spawn_safe ?_ (by simp)
    intro j eq
    cases eq
    exact ordered goal (typed_goal valid left lx ly) (typed_goal valid right lx ly)
      (fun a b => derives (by simp [trigger, fires]; exact ⟨a,b⟩))
  | seq inst _ _ left right =>
    simp [inst, RelationalSource.encode] at read
    subst r
    simp [expansion]
    apply spawn_safe
    · intro j eq
      cases eq
      exact ordered goal (typed_goal valid left lx digit) (typed_goal valid right digit ly)
        (fun a b => derives (by simp [trigger, fires]; exact ⟨a,b⟩))
    · cases more with
      | none => simp
      | some n =>
        intro j eq
        cases eq
        exact .expand goal next.2
  | conv inst _ child =>
    simp [inst, RelationalSource.encode] at read
    subst r
    simp [expansion]
    refine spawn_safe ?_ (by simp)
    intro j eq
    cases eq
    exact single goal (typed_goal valid child ly lx) (fun h => derives (by simpa [trigger, fires] using h))
  | call inst named spelled =>
    obtain ⟨_, _, body, bodyAt, _⟩ := source_call_body valid.accepted (.call inst named spelled) inst
    simp [inst, RelationalSource.encode, valid.bodies, body] at read
    subst r
    simp [expansion]
    refine spawn_safe ?_ (by simp)
    intro j eq
    cases eq
    exact single goal (typed_goal valid bodyAt lx ly) (fun h => derives (by simpa [trigger, fires] using h))

theorem Safety.sound (safe : Safety ctx raw tape input s) :
    Sound ctx raw tape (present (width input) s.store) := by
  rintro i e x y typed ⟨left, right, found⟩
  have node : i.val < nodes input := by
    rw [← safe.layout]
    cases typed with
    | zero h | span h _ | or h _ _ _ _ | and h _ _ _ _ | seq h _ _ _ _ | conv h _ _ | call h _ _ =>
      exact (List.getElem?_eq_some_iff.mp h).choose
  exact safe.facts (i,x,y) ⟨node,left,right⟩ found e typed

private theorem event_safe (valid : InputAt ctx raw query tape input) (selected : Selected input)
    (safe : Safety ctx raw tape input s) {slot : Slot} {known : Bool} {j : Job} {e : Effect}
    (task : Authorized ctx raw tape input j)
    (stored : s.slots.val[index input j]? = some slot)
    (found : s.store.bits.val[index input j]? = some known)
    (event : Event input slot known j e) :
    Outputs ctx raw tape input (focus input j) e := by
  cases event with
  | roots next =>
    cases task with
    | roots goal =>
      apply spawn_safe
      · intro j eq
        cases eq
        exact .need goal (by simp)
      · rename_i x y more
        cases more with
        | none => simp
        | some other =>
          cases other <;> try contradiction
          intro j eq
          cases eq
          exact .roots (root_goal valid next.1 next.2.1)
  | expand read next leafAt =>
    cases task with
    | expand goal digit => exact expand_safe valid selected goal digit read next leafAt
  | need k c =>
    cases task with
    | need goal follow =>
      refine ⟨by simp, ?_, ?_⟩
      · cases known
        · exact follow
        · simp
      · intro j mem
        rcases List.mem_append.mp mem with expansion | ready
        · cases asked : slot.asked
          · simp [asked] at expansion
            subst j
            exact .expand goal (Nat.zero_lt_succ _)
          · simp [asked] at expansion
        · cases known
          · simp at ready
          · obtain ⟨r, isResume, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp ready)
            exact replay (follow r isResume) (safe.facts k goal.1 found)
  | emit k =>
    cases task with
    | emit goal proof =>
      cases known
      · refine ⟨fun _ => proof, by simp, ?_⟩
        simp [added]
        exact .wake goal proof
      · exact spawn_safe (by simp) (by simp)
  | wake listen _ =>
    cases task with
    | wake goal proof =>
      apply spawn_safe
      · intro j eq
        cases eq
        exact replay (safe.waiting _ goal.1 _ stored _ (List.mem_of_getElem? listen)) proof
      · intro j eq
        cases eq
        exact .wake goal proof
  | endWake => exact spawn_safe (by simp) (by simp)

private theorem grow_safe (safe : Safety ctx raw tape input s)
    (bits : t.store.bits.val = s.store.bits.val ++ [false])
    (slots : t.slots.val = s.slots.val ++ [blank]) (jobs : t.jobs = s.jobs) (pos : t.next = s.next) :
    Safety ctx raw tape input t := by
  refine ⟨safe.layout, ?_, ?_, by simpa only [pending, jobs, pos] using safe.jobs⟩
  · intro k ok seen
    rw [bits] at seen
    by_cases old : address input k < s.store.bits.val.length
    · rw [List.getElem?_append_left old] at seen
      exact safe.facts _ ok seen
    · rw [List.getElem?_append_right (Nat.le_of_not_lt old)] at seen
      have impossible := List.mem_of_getElem? seen
      simp at impossible
  · intro k ok slot read r listen
    rw [slots] at read
    by_cases old : address input k < s.slots.val.length
    · rw [List.getElem?_append_left old] at read
      exact safe.waiting _ ok _ read r listen
    · rw [List.getElem?_append_right (Nat.le_of_not_lt old)] at read
      obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? read)
      simp [blank, alloc.vec.Vec.new] at listen

theorem tick_safety (valid : InputAt ctx raw query tape input) (selected : Selected input)
    (safe : Safety ctx raw tape input s) (tick : Tick input s t) : Safety ctx raw tape input t := by
  cases tick with
  | idle => exact safe
  | grow _ _ bits slots jobs pos _ => exact grow_safe safe bits slots jobs pos
  | @work t j slot known e _ _ read loc _ update action =>
    obtain ⟨head, tail⟩ := update.pending_eq read
    have tasks := safe.jobs
    rw [head] at tasks
    have result := event_safe valid selected safe (tasks _ (List.mem_cons_self ..))
      update.slotAt update.knownAt action
    refine ⟨safe.layout, ?_, ?_, ?_⟩
    · intro k ok seen
      rw [update.bits, List.getElem?_set] at seen
      by_cases same : address input k = index input j
      · obtain rfl := address_inj ok loc same
        have within := (List.getElem?_eq_some_iff.mp update.knownAt).choose
        unfold index at within
        have either : known = true ∨ e.emit = true := by
          simpa [index, within] using seen
        exact either.elim (fun prior => safe.facts _ loc (prior ▸ update.knownAt)) result.emit
      · exact safe.facts _ ok (by simpa [same, Ne.symm same] using seen)
    · intro k ok listener found r member
      obtain ⟨updated, _, append, write⟩ := update.write
      rw [write, List.getElem?_set] at found
      by_cases same : address input k = index input j
      · obtain rfl := address_inj ok loc same
        have within := (List.getElem?_eq_some_iff.mp update.slotAt).choose
        unfold index at within
        obtain rfl : updated = listener := by simpa [index, within] using found
        rw [append] at member
        rcases List.mem_append.mp member with old | new
        · exact safe.waiting _ loc _ update.slotAt r old
        · exact result.listen r (Option.mem_toList.mp new)
      · exact safe.waiting _ ok _ (by simpa [same, Ne.symm same] using found) r member
    · rw [tail]
      intro job mem
      rcases List.mem_append.mp mem with old | new
      · exact tasks _ (List.mem_cons_of_mem _ old)
      · exact result.jobs _ new

end RwLogVerified.Closure
