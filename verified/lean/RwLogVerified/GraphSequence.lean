import RwLogVerified.GraphExprDriver
import RwLog.Runtime.Inference

/-! Composition grouping preserves the order of witnesses in the source
chain. The Rust compiler chooses its association before graph lowering. -/

namespace RwLogVerified.GraphSequence

open Aeneas Aeneas.Std Result ControlFlow rwlog_graph RwLog
open GraphExprDriver (decodeExpr work)
open GraphStack (StackAt stack_push_spec stack_pop_spec)

abbrev Expr := source.Expr

private def identity : PRel := {pair | pair.1 = pair.2}

private theorem identity_comp (relation : PRel) : identity.comp relation = relation := by
  ext pair
  constructor
  · rintro ⟨mid, same, paired⟩
    change pair.1 = mid at same
    simpa only [← same] using paired
  · intro paired
    exact ⟨pair.1, rfl, paired⟩

private theorem comp_identity (relation : PRel) : relation.comp identity = relation := by
  ext pair
  constructor
  · rintro ⟨mid, paired, same⟩
    change mid = pair.2 at same
    simpa only [same] using paired
  · intro paired
    exact ⟨pair.2, paired, rfl⟩

private theorem comp_assoc (first second third : PRel) :
    (first.comp second).comp third = first.comp (second.comp third) := by
  ext pair
  exact ⟨fun ⟨b, ⟨a, ha, hab⟩, hb⟩ => ⟨a, ha, b, hab, hb⟩,
    fun ⟨a, ha, b, hab, hb⟩ => ⟨b, ⟨a, ha, hab⟩, hb⟩⟩

def relation (M : Interp) (calls : Name → PRel) (expr : Expr) : PRel :=
  denoteAt M calls (decodeExpr expr)

def chain (M : Interp) (calls : Name → PRel) : List Expr → PRel
  | [] => identity
  | expr :: tail => (relation M calls expr).comp (chain M calls tail)

private theorem chain_append (M : Interp) (calls : Name → PRel) (first second : List Expr) :
    chain M calls (first ++ second) = (chain M calls first).comp (chain M calls second) := by
  induction first with
  | nil => simp [chain, identity_comp]
  | cons expr rest ih => simp [chain, ih, comp_assoc]

private def factors : Expr → List Expr
  | .Seq left right => factors left ++ factors right
  | other => [other]

private theorem factors_relation (M : Interp) (calls : Name → PRel) (expr : Expr) :
    chain M calls (factors expr) = relation M calls expr := by
  induction expr <;> simp [factors, chain, comp_identity, chain_append, *, relation, decodeExpr, denoteAt]

private abbrev weight (pending : List Expr) : Nat := (pending.map work).sum

private theorem positive (expr : Expr) : 0 < work expr := by
  cases expr <;> simp [work]

private theorem length_le_weight (pending : List Expr) : pending.length ≤ weight pending := by
  induction pending with
  | nil => decide
  | cons first tail bound =>
    have := positive first
    change tail.length + 1 ≤ work first + weight tail
    omega

private theorem factors_weight (expr : Expr) : weight (factors expr) ≤ work expr := by
  induction expr <;> simp [factors, weight, work] at *
  case Seq left right lh rh => omega

private theorem factors_nonempty (expr : Expr) : factors expr ≠ [] := by
  induction expr <;> simp [factors, *]

private def stackWeight (pending : lowering.Stack Expr) : Nat :=
  (pending.slots.val.map (Option.elim · 0 work)).sum

private theorem stackWeight_eq {stack : lowering.Stack Expr} {pending : List Expr}
    (atStack : StackAt stack pending) : stackWeight stack = weight pending := by
  obtain ⟨_, _, stored⟩ := atStack
  unfold stackWeight
  rw [stored]
  simp [List.map_map, Function.comp_def, List.map_reverse]

private theorem flatten_loop_spec (pending saved : lowering.Stack Expr) (left prior : List Expr)
    (pendingAt : StackAt pending left) (savedAt : StackAt saved prior)
    (fits : prior.length + weight left ≤ Usize.max) :
    sequence.schedule_sequence_loop0 pending saved ⦃ output =>
      StackAt output (prior.reverse ++ left.flatMap factors).reverse ⦄ := by
  let Invariant (state : lowering.Stack Expr × lowering.Stack Expr) : Prop :=
    ∃ (todo stored : List Expr), StackAt state.1 todo ∧ StackAt state.2 stored ∧
      stored.reverse ++ todo.flatMap factors = prior.reverse ++ left.flatMap factors ∧
      stored.length + weight todo ≤ Usize.max
  unfold sequence.schedule_sequence_loop0
  apply loop.spec_decr_nat (fun state : lowering.Stack Expr × lowering.Stack Expr => stackWeight state.1) Invariant
  · rintro ⟨waiting, ready⟩ ⟨todo, stored, waitingAt, readyAt, accumulated, room⟩
    unfold sequence.schedule_sequence_loop0.body
    dsimp only
    cases todo with
    | nil =>
      step with stack_pop_spec waiting [] waitingAt as ⟨_, _, popped⟩
      obtain ⟨noneFound, _⟩ := popped
      simp only [noneFound, WP.spec_ok]
      have same : stored = (prior.reverse ++ left.flatMap factors).reverse := by
        simp only [List.flatMap_nil, List.append_nil] at accumulated
        rw [← accumulated, List.reverse_reverse]
      exact same ▸ readyAt
    | cons first rest =>
      step with stack_pop_spec waiting (first :: rest) waitingAt as ⟨_, next, popped⟩
      obtain ⟨found, nextAt⟩ := popped
      simp only [found]
      have firstPositive := positive first
      have oldWeight := stackWeight_eq waitingAt
      have nextWeight := stackWeight_eq nextAt
      change stored.length + (work first + weight rest) ≤ Usize.max at room
      cases first
      case Seq lhs rhs =>
        have len := length_le_weight rest
        have lpos := positive lhs
        have rpos := positive rhs
        simp only [work] at room
        step with stack_push_spec next rhs rest nextAt (by omega) as ⟨right, rightAt⟩
        step with stack_push_spec right lhs (rhs :: rest) rightAt (by simp; omega) as ⟨both, bothAt⟩
        have newWeight := stackWeight_eq bothAt
        refine ⟨⟨lhs :: rhs :: rest, stored, bothAt, readyAt, ?_, ?_⟩, ?_⟩
        · simpa [factors, List.append_assoc] using accumulated
        · change stored.length + (work lhs + (work rhs + weight rest)) ≤ Usize.max
          omega
        · rw [newWeight, oldWeight]
          change work lhs + (work rhs + weight rest) < work lhs + work rhs + 3 + weight rest
          omega
      all_goals
        step with stack_push_spec ready _ stored readyAt (by omega) as ⟨pushed, pushedAt⟩
        refine ⟨⟨rest, _, nextAt, pushedAt, ?_, ?_⟩, ?_⟩
        · simpa [factors, List.append_assoc] using accumulated
        · simp only [List.length_cons]
          omega
        · rw [nextWeight, oldWeight]
          exact Nat.lt_add_of_pos_left firstPositive
  · exact ⟨left, prior, pendingAt, savedAt, rfl, fits⟩

private theorem schedule_visits_spec (pending : lowering.Stack Expr) (jobs : lowering.Stack sequence.Job)
    (items : List Expr) (prior : List sequence.Job)
    (pendingAt : StackAt pending items) (jobsAt : StackAt jobs prior)
    (room : items.length + prior.length ≤ Usize.max) :
    sequence.schedule_sequence_loop1 pending jobs ⦃ next =>
      StackAt next (items.reverse.map sequence.Job.Visit ++ prior) ⦄ := by
  let Invariant (state : lowering.Stack Expr × lowering.Stack sequence.Job) : Prop :=
    ∃ (todo ready : List Expr), StackAt state.1 todo ∧ StackAt state.2 (ready.map sequence.Job.Visit ++ prior) ∧
      ready.reverse ++ todo = items ∧ todo.length + ready.length + prior.length ≤ Usize.max
  unfold sequence.schedule_sequence_loop1
  apply loop.spec_decr_nat (fun state : lowering.Stack Expr × lowering.Stack sequence.Job => state.1.used.val) Invariant
  · rintro ⟨waiting, current⟩ ⟨todo, ready, waitingAt, currentAt, combined, fits⟩
    unfold sequence.schedule_sequence_loop1.body
    dsimp only
    cases todo with
    | nil =>
      step with stack_pop_spec waiting [] waitingAt as ⟨_, _, popped⟩
      obtain ⟨empty, _⟩ := popped
      simp only [empty, WP.spec_ok]
      have all : ready = items.reverse := by simpa using congrArg List.reverse combined
      subst ready
      exact currentAt
    | cons first rest =>
      step with stack_pop_spec waiting (first :: rest) waitingAt as ⟨_, more, popped⟩
      obtain ⟨found, moreAt⟩ := popped
      simp only [found]
      have pushRoom : (ready.map sequence.Job.Visit ++ prior).length < Usize.max := by
        simp only [List.length_cons] at fits
        simp only [List.length_append, List.length_map]
        omega
      step with stack_push_spec current (.Visit first) _ currentAt pushRoom as ⟨after, afterAt⟩
      refine ⟨⟨rest, first :: ready, moreAt, afterAt, ?_, ?_⟩, ?_⟩
      · simpa [List.reverse_cons, List.append_assoc] using combined
      · simp only [List.length_cons] at fits ⊢
        omega
      · rw [moreAt.1, waitingAt.1, List.length_cons]
        omega
  · exact ⟨items, [], pendingAt, jobsAt, rfl, by simpa using room⟩

private theorem emptyStack (T : Type) : StackAt (⟨alloc.vec.Vec.new (Option T), 0#usize⟩ : lowering.Stack T) [] :=
  ⟨rfl, 0, rfl⟩

theorem schedule_sequence_spec (jobs : lowering.Stack sequence.Job) (prior : List sequence.Job)
    (left right : Expr) (known : StackAt jobs prior)
    (room : prior.length + (work left + work right) + 1 ≤ Usize.max) :
    sequence.schedule_sequence jobs left right ⦃ next =>
      ∃ count : Usize, count.val = (factors (.Seq left right)).length ∧
        StackAt next ((factors (.Seq left right)).map sequence.Job.Visit ++ .Sequence count :: prior) ⦄ := by
  unfold sequence.schedule_sequence
  have leftAt := positive left
  have rightAt := positive right
  step with stack_push_spec _ right [] (emptyStack Expr) (by simp; omega) as ⟨one, stored⟩
  step with stack_push_spec one left [right] stored (by simp; omega) as ⟨both, queued⟩
  have fits : ([] : List Expr).length + weight [left, right] ≤ Usize.max := by
    change 0 + (work left + (work right + 0)) ≤ Usize.max
    omega
  step with flatten_loop_spec both _ [left, right] [] queued (emptyStack Expr) fits as ⟨ordered, layout⟩
  have exactOrder : StackAt ordered (factors (.Seq left right)).reverse := by
    simpa [factors] using layout
  have count : ordered.used.val = (factors (.Seq left right)).length := by simpa using exactOrder.1
  step with stack_push_spec jobs (.Sequence ordered.used) prior known (by omega) as ⟨marked, markerAt⟩
  have lbound := (length_le_weight (factors left)).trans (factors_weight left)
  have rbound := (length_le_weight (factors right)).trans (factors_weight right)
  have additional : (factors (.Seq left right)).reverse.length + (.Sequence ordered.used :: prior).length ≤ Usize.max := by
    simp only [List.length_reverse, factors, List.length_append, List.length_cons]
    omega
  step with schedule_visits_spec ordered marked _ _ exactOrder markerAt additional as ⟨after, scheduled⟩
  exact ⟨ordered.used, count, by simpa using scheduled⟩

private def optional (M : Interp) (calls : Name → PRel) : Option Expr → PRel
  | none => identity
  | some expr => relation M calls expr

theorem append_spec (M : Interp) (calls : Name → PRel) (first second : Option Expr) :
    sequence.append first second ⦃ out =>
      optional M calls out = (optional M calls first).comp (optional M calls second) ∧
      out.isSome = (first.isSome || second.isSome) ⦄ := by
  cases first <;> cases second <;>
    simp [sequence.append, WP.spec_ok, optional, identity_comp, comp_identity, relation, decodeExpr, denoteAt]

private abbrev GroupState := lowering.Stack sequence.Factor × Option Expr × Option Expr × Bool × Usize

private theorem group_loop_spec (M : Interp) (calls : Name → PRel) (results : lowering.Stack sequence.Factor)
    (factors prior : List sequence.Factor) (count : Usize) (length : count.val = factors.length)
    (stack : StackAt results (factors ++ prior)) :
    sequence.group_sequence_loop results none none true count ⦃ (remaining, run, suffix, free) =>
      StackAt remaining prior ∧
      (optional M calls run).comp (optional M calls suffix) = chain M calls (factors.reverse.map (·.expr)) ∧
      (run.isSome || suffix.isSome) = !factors.isEmpty ∧ free = factors.all (·.call_free) ⦄ := by
  unfold sequence.group_sequence_loop
  let Invariant : GroupState → Prop := fun (current, run, suffix, free, left) =>
    ∃ (pending visited : List sequence.Factor), StackAt current (pending ++ prior) ∧ left.val = pending.length ∧
      visited.reverse ++ pending = factors ∧
      (optional M calls run).comp (optional M calls suffix) = chain M calls (visited.map (·.expr)) ∧
      (run.isSome || suffix.isSome) = !visited.isEmpty ∧ free = visited.all (·.call_free)
  apply loop.spec_decr_nat (fun state : GroupState => state.2.2.2.2.val) Invariant
  · rintro ⟨current, run, suffix, free, left⟩ ⟨pending, visited, stackAt, leftCount, read, combined, flags, finite⟩
    unfold sequence.group_sequence_loop.body
    dsimp only
    split
    · rename_i nonzero
      cases pending with
      | nil =>
        have empty : left.val = 0 := leftCount
        have zero : left = 0#usize := UScalar.val_eq_imp _ _ empty
        simp [zero] at nonzero
      | cons first tail =>
        step with stack_pop_spec current (first :: (tail ++ prior)) stackAt as ⟨_, remaining, popped⟩
        obtain ⟨exactTop, leftAt⟩ := popped
        simp only [exactTop, core.option.Option.expect, Result.ofOption, Std.bind_ok]
        have visitedNow : (first :: visited).reverse ++ tail = factors := by
          simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using read
        cases closed : first.call_free with
        | true =>
          simp only [ite_true]
          step with append_spec M calls (some first.expr) run as ⟨newRun, meaning, nonempty⟩
          step with Usize.sub_spec (x := left) (y := 1#usize) (by simp at leftCount; scalar_tac)
            as ⟨next, advanced⟩
          refine ⟨⟨tail, first :: visited, leftAt, ?_, visitedNow, ?_, ?_, ?_⟩, ?_⟩
          · simp at leftCount
            scalar_tac
          · rw [meaning, comp_assoc, combined]
            rfl
          · change (newRun.isSome || suffix.isSome) = _
            simp [nonempty]
          · simpa [closed] using finite
          · simp at leftCount
            scalar_tac
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          step with append_spec M calls run suffix as ⟨joined, exactJoin, _⟩
          step with append_spec M calls (some first.expr) joined as ⟨newSuffix, observed, nonempty⟩
          step with Usize.sub_spec (x := left) (y := 1#usize) (by simp at leftCount; scalar_tac)
            as ⟨next, advanced⟩
          refine ⟨⟨tail, first :: visited, leftAt, ?_, visitedNow, ?_, ?_, ?_⟩, ?_⟩
          · simp at leftCount
            scalar_tac
          · change identity.comp (optional M calls newSuffix) = _
            rw [identity_comp, observed, exactJoin, combined]
            rfl
          · simpa using nonempty
          · simp [closed]
          · simp at leftCount
            scalar_tac
    · rename_i zero
      have done : left.val = 0 := by simpa using zero
      have noneLeft : pending = [] := List.length_eq_zero_iff.mp (leftCount.symm.trans done)
      subst pending
      have visitedAll : visited = factors.reverse := by
        simpa using congrArg List.reverse read
      subst visited
      exact (WP.spec_ok _).mpr ⟨stackAt, combined, by simpa using flags, by simpa [List.all_reverse] using finite⟩
  · exact ⟨factors, [], stack, length, rfl, identity_comp identity, by simp, rfl⟩

/-- The factor grouping consumes a prefix of the result stack, keeps the
older entries, and changes only the parentheses of the composed relation. -/
theorem group_sequence_spec (M : Interp) (calls : Name → PRel) (results : lowering.Stack sequence.Factor)
    (factors prior : List sequence.Factor) (count : Usize) (length : count.val = factors.length)
    (nonempty : factors ≠ []) (stack : StackAt results (factors ++ prior)) :
    sequence.group_sequence results count ⦃ (factor, remaining) =>
      StackAt remaining prior ∧ relation M calls factor.expr = chain M calls (factors.reverse.map (·.expr)) ∧
      factor.call_free = factors.all (·.call_free) ⦄ := by
  unfold sequence.group_sequence
  step with group_loop_spec M calls results factors prior count length stack
    as ⟨remaining, run, suffix, free, leftAt, meaning, flags, finite⟩
  step with append_spec M calls run suffix as ⟨joined, joinedMeaning, someJoined⟩
  cases result : joined with
  | none => simp [result, flags, nonempty] at someJoined
  | some expr =>
    simp only [core.option.Option.expect, Result.ofOption, Std.bind_ok, WP.spec_ok]
    exact ⟨leftAt, (result ▸ joinedMeaning).trans meaning, finite⟩

private def compose (values : List PRel) : PRel := values.foldr PRel.comp identity

private theorem chain_eq_compose (M : Interp) (calls : Name → PRel) (items : List Expr) :
    chain M calls items = compose (items.map (relation M calls)) := by
  induction items <;> simp [chain, compose, *]

private def combine (kind : sequence.Connective) (left right : PRel) : PRel :=
  match kind with
  | .Union => left ∪ right
  | .Intersection => left ∩ right

private inductive Finishes (M : Interp) (calls : Name → PRel) : List sequence.Job → List PRel → PRel → Prop
  | done {meaning} : Finishes M calls [] [meaning] meaning
  | visit {expr next stack meaning} : Finishes M calls next (relation M calls expr :: stack) meaning →
      Finishes M calls (.Visit expr :: next) stack meaning
  | binary {kind next left right stack meaning} : Finishes M calls next (combine kind left right :: stack) meaning →
      Finishes M calls (.Binary kind :: next) (right :: left :: stack) meaning
  | converse {next part stack meaning} : Finishes M calls next (part.inv :: stack) meaning →
      Finishes M calls (.Converse :: next) (part :: stack) meaning
  | sequence {count : Usize} {next stack meaning} : 0 < count.val → count.val ≤ stack.length →
      Finishes M calls next (compose (stack.take count.val).reverse :: stack.drop count.val) meaning →
      Finishes M calls (.Sequence count :: next) stack meaning

private theorem Finishes.visits {M : Interp} {calls : Name → PRel} {next : List sequence.Job}
    {meaning : PRel} (parts : List Expr) (stack : List PRel)
    (thenRun : Finishes M calls next ((parts.map (relation M calls)).reverse ++ stack) meaning) :
    Finishes M calls (parts.map sequence.Job.Visit ++ next) stack meaning := by
  induction parts generalizing stack with
  | nil => exact thenRun
  | cons part rest ih =>
    apply Finishes.visit
    apply ih
    simpa [List.reverse_cons, List.append_assoc] using thenRun

private def mass : sequence.Job → Nat
  | .Visit expr => 2 * work expr
  | .Binary _ | .Converse | .Sequence _ => 1

private abbrev jobsMass (jobs : List sequence.Job) : Nat := (jobs.map mass).sum

private theorem mass_positive (job : sequence.Job) : 0 < mass job := by
  cases job with
  | Visit expr => simpa [mass] using positive expr
  | _ => simp [mass]

private theorem job_count_le_mass (jobs : List sequence.Job) : jobs.length ≤ jobsMass jobs := by
  induction jobs with
  | nil => decide
  | cons first rest older =>
    have head := mass_positive first
    change rest.length + 1 ≤ mass first + jobsMass rest
    omega

private def jobStackMass (pending : lowering.Stack sequence.Job) : Nat :=
  (pending.slots.val.map (Option.elim · 0 mass)).sum

private theorem jobStackMass_eq {stack : lowering.Stack sequence.Job} {todo : List sequence.Job}
    (known : StackAt stack todo) : jobStackMass stack = jobsMass todo := by
  obtain ⟨_, _, stored⟩ := known
  unfold jobStackMass
  rw [stored]
  simp [List.map_map, Function.comp_def, List.map_reverse]

private theorem visit_mass (parts : List Expr) : jobsMass (parts.map sequence.Job.Visit) = 2 * weight parts := by
  induction parts with
  | nil => rfl
  | cons first rest ih =>
    change 2 * work first + jobsMass (rest.map sequence.Job.Visit) = 2 * (work first + weight rest)
    rw [ih]
    omega

private abbrev Factor := sequence.Factor
private abbrev Job := sequence.Job
private abbrev values (M : Interp) (calls : Name → PRel) (stack : List Factor) : List PRel :=
  stack.map fun factor => relation M calls factor.expr

private theorem schedule_finishes {M : Interp} {calls : Name → PRel} {left right : Expr} {count : Usize}
    {prior : List Job} {stack : List PRel} {meaning : PRel}
    (length : count.val = (factors (.Seq left right)).length)
    (suffix : Finishes M calls prior (relation M calls (.Seq left right) :: stack) meaning) :
    Finishes M calls ((factors (.Seq left right)).map .Visit ++ .Sequence count :: prior) stack meaning := by
  apply Finishes.visits
  let ordered := factors (.Seq left right)
  have countAt : count.val = (ordered.map (relation M calls)).reverse.length := by simpa [ordered] using length
  have positiveCount : 0 < count.val := by
    rw [length]
    exact List.length_pos_iff.mpr (factors_nonempty _)
  apply Finishes.sequence positiveCount (by simp [countAt, ordered])
  rw [countAt, List.take_append_length, List.drop_append_length, List.reverse_reverse]
  rw [← chain_eq_compose, factors_relation]
  exact suffix

private theorem normalize_loop_spec (M : Interp) (calls : Name → PRel)
    (jobs : lowering.Stack Job) (results : lowering.Stack Factor) (todo : List Job) (produced : List Factor)
    (meaning : PRel) (todoAt : StackAt jobs todo) (producedAt : StackAt results produced)
    (pending : Finishes M calls todo (values M calls produced) meaning)
    (room : produced.length + jobsMass todo ≤ Usize.max) :
    sequence.group_finite_sequences_loop jobs results ⦃ out =>
      ∃ factor, StackAt out [factor] ∧ relation M calls factor.expr = meaning ⦄ := by
  let Invariant (state : lowering.Stack Job × lowering.Stack Factor) : Prop :=
    ∃ (todo : List Job) (produced : List Factor), StackAt state.1 todo ∧ StackAt state.2 produced ∧
      Finishes M calls todo (values M calls produced) meaning ∧ produced.length + jobsMass todo ≤ Usize.max
  unfold sequence.group_finite_sequences_loop
  apply loop.spec_decr_nat (fun state : lowering.Stack Job × lowering.Stack Factor => jobStackMass state.1) Invariant
  · rintro ⟨waiting, ready⟩ ⟨todo, produced, waitingAt, readyAt, remaining, fits⟩
    unfold sequence.group_finite_sequences_loop.body
    dsimp only
    cases todo with
    | nil =>
      step with stack_pop_spec waiting [] waitingAt as ⟨_, _, popped⟩
      obtain ⟨empty, _⟩ := popped
      simp only [empty, WP.spec_ok]
      cases produced with
      | nil => cases remaining
      | cons factor rest =>
        cases rest with
        | nil =>
          cases remaining
          exact ⟨factor, readyAt, rfl⟩
        | cons _ _ => cases remaining
    | cons job tail =>
      step with stack_pop_spec waiting (job :: tail) waitingAt as ⟨_, after, popped⟩
      obtain ⟨found, afterAt⟩ := popped
      simp only [found]
      have oldWeight := jobStackMass_eq waitingAt
      have tailWeight := jobStackMass_eq afterAt
      have cost := mass_positive job
      have tailCount := job_count_le_mass tail
      change produced.length + (mass job + jobsMass tail) ≤ Usize.max at fits
      have outputRoom : produced.length < Usize.max := by omega
      cases job with
      | Visit expr =>
        cases remaining with
        | visit resume =>
          cases expr
          case Seq left right =>
            have scheduleRoom : tail.length + (work left + work right) + 1 ≤ Usize.max := by
              simp only [mass, work] at fits
              omega
            step with schedule_sequence_spec after tail left right afterAt scheduleRoom
              as ⟨newJobs, count, size, scheduled⟩
            have scheduledCost : jobsMass ((factors (.Seq left right)).map .Visit ++ .Sequence count :: tail) =
                2 * weight (factors (.Seq left right)) + (1 + jobsMass tail) := by
              have distribute (a b : List Job) : jobsMass (a ++ b) = jobsMass a + jobsMass b := by
                change ((a ++ b).map mass).sum = (a.map mass).sum + (b.map mass).sum
                rw [List.map_append, List.sum_append]
              rw [distribute, visit_mass]
              rfl
            have bounded : weight (factors (.Seq left right)) ≤ work left + work right := by
              change ((factors left ++ factors right).map work).sum ≤ work left + work right
              rw [List.map_append, List.sum_append]
              exact Nat.add_le_add (factors_weight left) (factors_weight right)
            have newWeight := jobStackMass_eq scheduled
            have fitsOriginal : produced.length + (2 * (work left + work right + 3) + jobsMass tail) ≤ Usize.max := fits
            rw [scheduledCost] at newWeight
            refine ⟨⟨_, produced, scheduled, readyAt, schedule_finishes size resume, ?_⟩, ?_⟩
            · rw [scheduledCost]
              omega
            · rw [newWeight, oldWeight]
              change 2 * weight (factors (.Seq left right)) + (1 + jobsMass tail) <
                2 * (work left + work right + 3) + jobsMass tail
              omega
          case Conv body =>
            simp only [mass, work] at fits
            have bpos := positive body
            step with stack_push_spec after .Converse tail afterAt (by omega) as ⟨withConv, convAt⟩
            step with stack_push_spec withConv (.Visit body) _ convAt (by simp; omega) as ⟨next, scheduled⟩
            have nextWeight := jobStackMass_eq scheduled
            refine ⟨⟨_, produced, scheduled, readyAt, .visit (.converse resume), ?_⟩, ?_⟩
            · change produced.length + (2 * work body + (1 + jobsMass tail)) ≤ Usize.max
              omega
            · rw [nextWeight, oldWeight]
              change 2 * work body + (1 + jobsMass tail) < 2 * (work body + 1) + jobsMass tail
              omega
          case Or left right =>
            simp only [mass, work] at fits
            have lpos := positive left
            have rpos := positive right
            step with stack_push_spec after (.Binary .Union) tail afterAt (by omega) as ⟨withOp, opAt⟩
            step with stack_push_spec withOp (.Visit right) _ opAt (by simp; omega) as ⟨withRight, rightAt⟩
            step with stack_push_spec withRight (.Visit left) _ rightAt (by simp; omega) as ⟨next, scheduled⟩
            have nextWeight := jobStackMass_eq scheduled
            refine ⟨⟨_, produced, scheduled, readyAt, .visit (.visit (.binary resume)), ?_⟩, ?_⟩
            · change produced.length + (2 * work left + (2 * work right + (1 + jobsMass tail))) ≤ Usize.max
              omega
            · rw [nextWeight, oldWeight]
              change 2 * work left + (2 * work right + (1 + jobsMass tail)) <
                2 * (work left + work right + 2) + jobsMass tail
              omega
          case And left right =>
            simp only [mass, work] at fits
            have lpos := positive left
            have rpos := positive right
            step with stack_push_spec after (.Binary .Intersection) tail afterAt (by omega) as ⟨withOp, opAt⟩
            step with stack_push_spec withOp (.Visit right) _ opAt (by simp; omega) as ⟨withRight, rightAt⟩
            step with stack_push_spec withRight (.Visit left) _ rightAt (by simp; omega) as ⟨next, scheduled⟩
            have nextWeight := jobStackMass_eq scheduled
            refine ⟨⟨_, produced, scheduled, readyAt, .visit (.visit (.binary resume)), ?_⟩, ?_⟩
            · change produced.length + (2 * work left + (2 * work right + (1 + jobsMass tail))) ≤ Usize.max
              omega
            · rw [nextWeight, oldWeight]
              change 2 * work left + (2 * work right + (1 + jobsMass tail)) <
                2 * (work left + work right + 2) + jobsMass tail
              omega
          all_goals
            step with stack_push_spec ready _ produced readyAt outputRoom as ⟨pushed, pushedAt⟩
            refine ⟨⟨tail, _, afterAt, pushedAt, resume, ?_⟩, ?_⟩
            · simp only [List.length_cons]
              omega
            · rw [tailWeight, oldWeight]
              exact Nat.lt_add_of_pos_left cost
      | Binary connective =>
        cases produced with
        | nil => cases remaining
        | cons right rest =>
          cases rest with
          | nil => cases remaining
          | cons left older =>
            cases remaining with
            | binary resume =>
              step with stack_pop_spec ready (right :: left :: older) readyAt as ⟨_, leftReady, poppedRight⟩
              obtain ⟨rightRead, leftAt⟩ := poppedRight
              simp only [rightRead, core.option.Option.expect, Result.ofOption, Std.bind_ok]
              step with stack_pop_spec leftReady (left :: older) leftAt as ⟨_, olderReady, poppedLeft⟩
              obtain ⟨leftRead, olderAt⟩ := poppedLeft
              simp only [leftRead, Std.bind_ok]
              have pushRoom : older.length < Usize.max := by simp at fits; omega
              cases connective <;> cases free : left.call_free <;> simp only [Bool.false_eq_true, ite_true, ite_false, Std.bind_ok]
              all_goals
                step with stack_push_spec olderReady _ older olderAt pushRoom as ⟨pushed, pushedAt⟩
                refine ⟨⟨tail, _, afterAt, pushedAt, resume, ?_⟩, ?_⟩
                · simp at fits ⊢
                  omega
                · rw [tailWeight, oldWeight]
                  exact Nat.lt_add_of_pos_left cost
      | Converse =>
        cases produced with
        | nil => cases remaining
        | cons factor older =>
          cases remaining with
          | converse resume =>
            step with stack_pop_spec ready (factor :: older) readyAt as ⟨_, afterPop, poppedFactor⟩
            obtain ⟨factorRead, olderAt⟩ := poppedFactor
            simp only [factorRead, core.option.Option.expect, Result.ofOption, Std.bind_ok]
            have pushRoom : older.length < Usize.max := by simp at fits; omega
            step with stack_push_spec afterPop _ older olderAt pushRoom as ⟨pushed, pushedAt⟩
            refine ⟨⟨tail, _, afterAt, pushedAt, resume, ?_⟩, ?_⟩
            · simp at fits ⊢
              omega
            · rw [tailWeight, oldWeight]
              exact Nat.lt_add_of_pos_left cost
      | Sequence count =>
        cases remaining with
        | sequence nonzero enough resume =>
          let first := produced.take count.val
          let older := produced.drop count.val
          have split : first ++ older = produced := List.take_append_drop _ _
          have countAt : count.val = first.length := by
            have inside : count.val ≤ produced.length := by simpa using enough
            simp [first, Nat.min_eq_left inside]
          have atLeastOne : first ≠ [] := by
            apply List.length_pos_iff.mp
            rwa [← countAt]
          have pushRoom : older.length < Usize.max := by
            have length := congrArg List.length split
            simp only [List.length_append, ← countAt] at length
            omega
          step with group_sequence_spec M calls ready first older count countAt atLeastOne (split.symm ▸ readyAt)
            as ⟨factor, grouped, olderAt, exactMeaning, _⟩
          step with stack_push_spec grouped factor older olderAt pushRoom as ⟨pushed, pushedAt⟩
          have preserved : Finishes M calls tail (values M calls (factor :: older)) meaning := by
            change Finishes M calls tail (relation M calls factor.expr :: values M calls older) meaning
            rw [exactMeaning, chain_eq_compose]
            simpa [first, older, List.map_map, Function.comp_def, List.map_reverse, List.map_take, List.map_drop] using resume
          refine ⟨⟨tail, _, afterAt, pushedAt, preserved, ?_⟩, ?_⟩
          · have length := congrArg List.length split
            simp only [List.length_append, ← countAt] at length
            change older.length + 1 + jobsMass tail ≤ Usize.max
            omega
          · rw [tailWeight, oldWeight]
            exact Nat.lt_add_of_pos_left cost
  · exact ⟨todo, produced, todoAt, producedAt, pending, room⟩

/-- The source expression passed to lowering after grouping denotes the
same relation for every interpretation of its named calls and constraints. -/
theorem group_finite_sequences_spec (M : Interp) (calls : Name → PRel) (query : Expr)
    (room : 2 * work query ≤ Usize.max) :
    sequence.group_finite_sequences query ⦃ out => relation M calls out = relation M calls query ⦄ := by
  unfold sequence.group_finite_sequences
  step with stack_push_spec _ (.Visit query) [] (emptyStack Job) (by scalar_tac) as ⟨jobs, todoAt⟩
  have initial : Finishes M calls [.Visit query] [] (relation M calls query) := .visit .done
  step with normalize_loop_spec M calls jobs _ [.Visit query] [] _ todoAt (emptyStack Factor)
    initial (by simpa [mass, jobsMass] using room) as ⟨results, factor, factorAt, preserved⟩
  step with stack_pop_spec results [factor] factorAt as ⟨_, _, popped⟩
  obtain ⟨found, _⟩ := popped
  simp [found, core.option.Option.expect, Result.ofOption, WP.spec_ok, preserved]

open Aeneas.Data.Coinductive in
unseal Result in
theorem group_finite_sequences_uniform (query : Expr) (room : 2 * work query ≤ Usize.max) :
    sequence.group_finite_sequences query ⦃ out => ∀ M env, relation M env out = relation M env query ⦄ := by
  let meaning (M : Interp) (env : Name → PRel) (out : Expr) := relation M env out = relation M env query
  have known (M : Interp) (env : Name → PRel) :
      DWP WP.effectWP (sequence.group_finite_sequences query) (fun out _ => meaning M env out) () :=
    group_finite_sequences_spec M env query room
  unfold WP.spec
  refine (known ∅ fun _ => ∅).induction
    (P := fun computation state =>
      (∀ M env, DWP WP.effectWP computation (fun out _ => meaning M env out) state) →
      DWP WP.effectWP computation (fun out _ => ∀ M env, meaning M env out) state) ?_ ?_ known
  · intro value state _ agrees
    exact DWP.ret_iff.mpr fun M env => DWP.ret_iff.mp (agrees M env)
  · intro effect _ _ impossible _
    cases effect
    exact False.elim impossible

private theorem same_lookup {before after : List (Name × Rel)}
    (related : List.Forall₂ (fun first next : Name × Rel =>
      first.1 = next.1 ∧ ∀ M env, denoteAt M env first.2 = denoteAt M env next.2) before after)
    (callee : Name) (M : Interp) (env : Name → PRel) :
    denoteAt M env ((before.lookup callee).getD .zero) = denoteAt M env ((after.lookup callee).getD .zero) := by
  induction related with
  | nil => rfl
  | @cons first next old new agrees _ prior =>
    obtain ⟨firstName, firstBody⟩ := first
    obtain ⟨nextName, nextBody⟩ := next
    obtain ⟨nameAgrees, meaningAgrees⟩ := agrees
    change firstName = nextName at nameAgrees
    by_cases same : callee == firstName
    · have equal : (callee == nextName) = true := by simpa only [← nameAgrees] using same
      simpa [List.lookup_cons, same, equal] using meaningAgrees M env
    · have different : ¬(callee == nextName) := by simpa only [← nameAgrees] using same
      simpa [List.lookup_cons, same, different] using prior

def DefinitionsAgree (before after : Program) : Prop := List.Forall₂ (fun first next : Name × Rel =>
  first.1 = next.1 ∧ ∀ M env, denoteAt M env first.2 = denoteAt M env next.2) before.defs after.defs

private theorem grouped_step {before after : Program} (definitions : DefinitionsAgree before after)
    (M : Interp) : before.stepAt M = after.stepAt M := by
  apply DFunLike.ext
  intro env
  funext callee
  exact same_lookup definitions callee M env

/-- Grouping every definition preserves first-match lookup and the least
fixed point in the original sort interpretation. -/
theorem grouped_program_pairs {before after : Program} {source grouped : Rel}
    (sorts : before.sorts = after.sorts) (definitions : DefinitionsAgree before after)
    (query : ∀ M env, denoteAt M env source = denoteAt M env grouped) :
    before.pairs source = after.pairs grouped := by
  unfold ProgramOf.pairs ProgramOf.semAt ProgramOf.meaningAt
  rw [grouped_step definitions, ← sorts]
  exact query _ _

open RwLog.Runtime

theorem grouped_callStage {before after : Program} (definitions : DefinitionsAgree before after)
    (M : Interp) (depth : Nat) : Inference.callStage before M depth = Inference.callStage after M depth := by
  induction depth with
  | zero => rfl
  | succ depth prior => rw [Inference.callStage, Inference.callStage, grouped_step definitions, prior]

/-- A finite observation covering a stage of the grouped graph also covers
the entire corresponding source stage, including symbolic spans. -/
theorem grouped_stage_coverage {before after : Program} {source grouped : Rel} {observed : Nat → PRel}
    (sorts : before.sorts = after.sorts) (definitions : DefinitionsAgree before after)
    (query : ∀ M env, denoteAt M env source = denoteAt M env grouped)
    (covered : Inference.CoversStages after grouped observed) : Inference.CoversStages before source observed := by
  intro depth
  obtain ⟨fuel, coverage⟩ := covered depth
  refine ⟨fuel, ?_⟩
  rw [Optimized.compileGraph_paired, grouped_callStage definitions, query, sorts]
  simpa only [Optimized.compileGraph_paired] using coverage

end RwLogVerified.GraphSequence
