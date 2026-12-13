import RwLogVerified.DirectReference.ReadFamily
import RwLogVerified.SpanBindings

/-! The extracted table checker verifies a span against its kernel readback.
The pending stack and the memo share the obligations for each matched node. -/
namespace RwLogVerified.TableSpanCompare

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open DirectReference (RowSpanAt)
open Runtime.Term (Node View HeadAt TermAt deref_list slice_get_list term_unique)
open SourceCertificate (StackAt returnedBind stack_pop_sound stack_push_sound)
open rwlog_graph.lowering (Stack stack_pop stack_push)

private abbrev Pair := Usize × Usize
private abbrev Memo := Nat → Option family_membership.Port

private def memoKey (firstNode width : Nat) (pair : Pair) : Nat :=
  (pair.1.val - firstNode) * width + pair.2.val

private def Visited (firstNode width : Nat) (memo : Memo) (pair : Pair) : Prop :=
  firstNode ≤ pair.1.val ∧ pair.2.val < width ∧ memo (memoKey firstNode width pair) ≠ none

private def Tracked (firstNode width : Nat) (memo : Memo) (pending : List Pair) (pair : Pair) : Prop :=
  Visited firstNode width memo pair ∨ pair ∈ pending

private theorem memoKey_injective {firstNode width : Nat} {left right : Pair}
    (leftFirst : firstNode ≤ left.1.val) (rightFirst : firstNode ≤ right.1.val)
    (leftSecond : left.2.val < width) (rightSecond : right.2.val < width)
    (same : memoKey firstNode width left = memoKey firstNode width right) : left = right := by
  have endpoints := congrArg (· % width) same
  simp only [memoKey, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt leftSecond,
    Nat.mod_eq_of_lt rightSecond] at endpoints
  have products : (left.1.val - firstNode) * width = (right.1.val - firstNode) * width := by
    have aligned := same
    unfold memoKey at aligned
    omega
  have origins := Nat.mul_right_cancel (by omega : 0 < width) products
  exact Prod.ext (UScalar.eq_of_val_eq (by omega)) (UScalar.eq_of_val_eq endpoints)

private inductive Shape (expected advertised : List Node) (tracks : Pair → Prop)
    (pair : Pair) : Prop where
  | sym {symbol : Usize}
      (left : expected[pair.1.val]? = some (.Sym symbol))
      (right : advertised[pair.2.val]? = some (.Sym symbol)) :
      Shape expected advertised tracks pair
  | var {slot : Usize}
      (left : expected[pair.1.val]? = some (.Var slot))
      (right : advertised[pair.2.val]? = some (.Var slot)) :
      Shape expected advertised tracks pair
  | app {leftFn leftArg rightFn rightArg : Usize}
      (left : expected[pair.1.val]? = some (.App leftFn leftArg))
      (right : advertised[pair.2.val]? = some (.App rightFn rightArg))
      (leftFnBefore : leftFn.val < pair.1.val) (leftArgBefore : leftArg.val < pair.1.val)
      (rightFnBefore : rightFn.val < pair.2.val) (rightArgBefore : rightArg.val < pair.2.val)
      (fn : tracks (leftFn, rightFn)) (arg : tracks (leftArg, rightArg)) :
      Shape expected advertised tracks pair

private theorem Shape.map {expected advertised : List Node} {tracks more : Pair → Prop} {pair : Pair}
    (shape : Shape expected advertised tracks pair) (lift : ∀ p, tracks p → more p) :
    Shape expected advertised more pair := by
  cases shape with
  | sym lhs rhs => exact .sym lhs rhs
  | var lhs rhs => exact .var lhs rhs
  | app lhs rhs lf la rf ra fn arg => exact .app lhs rhs lf la rf ra (lift _ fn) (lift _ arg)

private theorem Shape.flip {expected advertised : List Node} {tracks : Pair → Prop} {pair : Pair}
    (shape : Shape expected advertised tracks pair) :
    Shape advertised expected (fun p => tracks (p.2, p.1)) (pair.2, pair.1) := by
  cases shape with
  | sym lhs rhs => exact .sym rhs lhs
  | var lhs rhs => exact .var rhs lhs
  | app lhs rhs lf la rf ra fn arg => exact .app rhs lhs rf ra lf la fn arg

private theorem transfer_term {expected advertised : Slice Node} {spell : Nat → Sym} {width : Nat}
    {tracks : Pair → Prop} {v : View} {term : Pat} {right : Usize}
    (shapes : ∀ p, tracks p → Shape expected.val advertised.val tracks p)
    (original : TermAt expected spell width v term) (matched : tracks (v.term, right)) :
    TermAt advertised spell width ⟨right, v.offset⟩ term := by
  induction original generalizing right with
  | @var v slot atRoot =>
    obtain ⟨raw, read, offset, inside⟩ := atRoot
    cases shapes _ matched with
    | var lhs rhs =>
      obtain rfl := rwlog_term.view.Node.Var.inj (Option.some.inj (read.symm.trans lhs))
      exact .var ⟨_, rhs, offset, inside⟩
    | sym lhs _ | app lhs _ _ _ _ _ _ _ => cases Option.some.inj (read.symm.trans lhs)
  | @sym v code read =>
    cases shapes _ matched with
    | sym lhs rhs =>
      obtain rfl := rwlog_term.view.Node.Sym.inj (Option.some.inj (read.symm.trans lhs))
      exact .sym rhs
    | var lhs _ | app lhs _ _ _ _ _ _ _ => cases Option.some.inj (read.symm.trans lhs)
  | @app v f a first second atRoot _ _ ihFn ihArg =>
    obtain ⟨read, offsetFn, offsetArg, _, _⟩ := atRoot
    cases shapes _ matched with
    | @app lf la rf ra lhs rhs _ _ fnBefore argBefore fn arg =>
      obtain ⟨sameFn, sameArg⟩ := rwlog_term.view.Node.App.inj (Option.some.inj (read.symm.trans lhs))
      have typedFn := ihFn (sameFn.symm ▸ fn)
      have typedArg := ihArg (sameArg.symm ▸ arg)
      exact .app (left := ⟨rf, f.offset⟩) (right := ⟨ra, a.offset⟩)
        ⟨rhs, offsetFn, offsetArg, fnBefore, argBefore⟩ typedFn typedArg
    | sym lhs _ | var lhs _ => cases Option.some.inj (read.symm.trans lhs)

private structure Progress (expected : table.Replay) (advertised : table.TableArena) (first second : machine.Row)
    (firstNode guard : Nat) (memo : Memo) (pending : List Pair) : Prop where
  left : Tracked firstNode advertised.nodes.val.length memo pending (first.left, second.left)
  right : Tracked firstNode advertised.nodes.val.length memo pending (first.right, second.right)
  guards : ∀ i, i < guard → ∃ p : Pair,
    expected.guards.val[first.first_guard.val + i]? = some p.1 ∧
    advertised.guards.val[second.first_guard.val + i]? = some p.2 ∧
    Tracked firstNode advertised.nodes.val.length memo pending p
  shapes : ∀ p, Visited firstNode advertised.nodes.val.length memo p →
    Shape expected.nodes.val advertised.nodes.val (Tracked firstNode advertised.nodes.val.length memo pending) p

private theorem Progress.update {expected advertised first second firstNode guard memo pending newer more}
    (before : Progress expected advertised first second firstNode guard memo pending)
    (keep : ∀ p, Tracked firstNode advertised.nodes.val.length memo pending p →
      Tracked firstNode advertised.nodes.val.length newer more p)
    (shape : ∀ p, Visited firstNode advertised.nodes.val.length newer p →
      Visited firstNode advertised.nodes.val.length memo p ∨
        Shape expected.nodes.val advertised.nodes.val (Tracked firstNode advertised.nodes.val.length newer more) p) :
    Progress expected advertised first second firstNode guard newer more := by
  refine ⟨keep _ before.left, keep _ before.right, ?_, ?_⟩
  · intro i inside
    obtain ⟨p, firstAt, secondAt, old⟩ := before.guards i inside
    exact ⟨p, firstAt, secondAt, keep _ old⟩
  · intro p matched
    rcases shape p matched with old | new
    · exact (before.shapes p old).map keep
    · exact new

private theorem Progress.next_guard {expected advertised first second firstNode guard memo pending}
    {p : Pair} (before : Progress expected advertised first second firstNode guard memo pending)
    (leftAt : expected.guards.val[first.first_guard.val + guard]? = some p.1)
    (rightAt : advertised.guards.val[second.first_guard.val + guard]? = some p.2) :
    Progress expected advertised first second firstNode (guard + 1) memo (p :: pending) := by
  have keep (q : Pair) : Tracked firstNode advertised.nodes.val.length memo pending q →
      Tracked firstNode advertised.nodes.val.length memo (p :: pending) q :=
    fun h => h.imp_right (List.mem_cons_of_mem p)
  refine ⟨keep _ before.left, keep _ before.right, ?_, fun q seen => (before.shapes q seen).map keep⟩
  intro i inside
  by_cases prev : i < guard
  · obtain ⟨q, lhs, rhs, tracked⟩ := before.guards i prev
    exact ⟨q, lhs, rhs, keep q tracked⟩
  · have same : i = guard := by omega
    subst i
    exact ⟨p, leftAt, rightAt, .inr List.mem_cons_self⟩

private theorem Progress.drop_seen {expected advertised first second firstNode guard memo pending} {p : Pair}
    (before : Progress expected advertised first second firstNode guard memo (p :: pending))
    (seen : Visited firstNode advertised.nodes.val.length memo p) :
    Progress expected advertised first second firstNode guard memo pending := by
  apply before.update _ (fun _ h => .inl h)
  intro q tracked
  rcases tracked with known | listed
  · exact .inl known
  · rcases List.mem_cons.mp listed with same | rest
    · exact .inl (same ▸ seen)
    · exact .inr rest

private theorem Progress.record {expected advertised first second firstNode guard memo pending children}
    {p : Pair}
    (before : Progress expected advertised first second firstNode guard memo (p :: pending))
    (inRegion : firstNode ≤ p.1.val)
    (inWidth : p.2.val < advertised.nodes.val.length)
    (unseen : memo (memoKey firstNode advertised.nodes.val.length p) = none)
    (pShape : Shape expected.nodes.val advertised.nodes.val
      (Tracked firstNode advertised.nodes.val.length
        (SpanBindings.insert memo (memoKey firstNode advertised.nodes.val.length p) (some (.Term p.2)))
        (children ++ pending)) p) :
    Progress expected advertised first second firstNode guard
      (SpanBindings.insert memo (memoKey firstNode advertised.nodes.val.length p) (some (.Term p.2)))
      (children ++ pending) := by
  apply before.update
  · intro q old
    rcases old with visited | listed
    · have ⟨region, bounded, known⟩ := visited
      by_cases same : memoKey firstNode advertised.nodes.val.length q = memoKey firstNode advertised.nodes.val.length p
      · simp [same, unseen] at known
      · exact .inl ⟨region, bounded, by simpa [SpanBindings.insert, same] using known⟩
    · rcases List.mem_cons.mp listed with same | rest
      · subst q
        exact .inl ⟨inRegion, inWidth, by simp [SpanBindings.insert, unseen]⟩
      · exact .inr (List.mem_append_right children rest)
  · intro q ⟨region, bounded, changed⟩
    by_cases same : memoKey firstNode advertised.nodes.val.length q = memoKey firstNode advertised.nodes.val.length p
    · exact .inr (memoKey_injective region inRegion bounded inWidth same ▸ pShape)
    · exact .inl ⟨region, bounded, by simpa [SpanBindings.insert, same] using changed⟩

private def guardLength (row : machine.Row) : Nat := row.end_guard.val - row.first_guard.val

private structure Limits (first second : machine.Row) : Prop where
  width : first.width = second.width
  firstOrdered : first.first_guard.val ≤ first.end_guard.val
  secondOrdered : second.first_guard.val ≤ second.end_guard.val
  same : guardLength first = guardLength second

/-- All obligations in a comparison belong to its two original rows. -/
def At (expected : table.Replay) (advertised : table.TableArena) (state : table.CompareSpan) : Prop :=
  Limits state.first state.second ∧ state.guard.val ≤ guardLength state.first ∧
  ∃ pending memo, StackAt state.pending pending ∧ SpanBindings.At state.matched memo ∧
    Progress expected advertised state.first state.second state.first_node.val state.guard.val memo pending

private theorem checked_sub {hi lo n : Usize} (returned : hi.checked_sub lo = some n) :
    lo.val ≤ hi.val ∧ n.val = hi.val - lo.val := by
  have spec := Usize.checked_sub_bv_spec hi lo
  rw [returned] at spec
  exact ⟨spec.1, spec.2.1⟩

private theorem empty_stack : StackAt (⟨alloc.vec.Vec.new (Option Pair), 0#usize⟩ : Stack Pair) [] :=
  ⟨rfl, [], rfl⟩

private theorem checked_new {expected : table.Replay} {advertised : table.TableArena} {first second : machine.Row}
    {state : table.CompareSpan} {firstNode : Usize}
    (returned : table.CompareSpan.new first second firstNode = .ok (some state)) :
    state.first = first ∧ state.second = second ∧ state.first_node = firstNode ∧
      At expected advertised state := by
  unfold table.CompareSpan.new at returned
  split at returned
  · simp at returned
  · rename_i widthEq
    split at returned
    · simp at returned
    · obtain ⟨length, lengthAt, more⟩ := returnedBind returned
      cases length with
      | none => simp at more
      | some length =>
        obtain ⟨other, otherAt, more⟩ := returnedBind more
        cases other with
        | none => simp at more
        | some other =>
          dsimp only at more
          split at more
          · simp at more
          · rename_i sameLength
            obtain ⟨rightStack, rightPushed, more⟩ := returnedBind more
            obtain ⟨stack, leftPushed, more⟩ := returnedBind more
            obtain ⟨memo, initialized, done⟩ := returnedBind more
            obtain rfl := (Option.some.inj (Result.ok_injective done)).symm
            have widths : first.width = second.width := UScalar.eq_of_val_eq (by simpa using widthEq)
            have lengths : length = other := UScalar.eq_of_val_eq (by simpa using sameLength)
            obtain ⟨firstOrdered, firstLength⟩ := checked_sub (Result.ok_injective (by simpa [lift] using lengthAt))
            obtain ⟨secondOrdered, secondLength⟩ := checked_sub (Result.ok_injective (by simpa [lift] using otherAt))
            refine ⟨rfl, rfl, rfl, ⟨widths, firstOrdered, secondOrdered, ?_⟩, Nat.zero_le _, _, _,
              stack_push_sound (stack_push_sound empty_stack rightPushed) leftPushed,
              SpanBindings.memo_initial initialized, ?_⟩
            · rw [guardLength, guardLength, ← firstLength, ← secondLength, lengths]
            · refine ⟨.inr (by simp), .inr (by simp), ?_, ?_⟩
              · intro i impossible
                exact (Nat.not_lt_zero _ impossible).elim
              · intro p impossible
                simp [Visited] at impossible

/-- Initialization schedules both endpoints and starts with an empty memo. -/
theorem new_at {expected : table.Replay} {advertised : table.TableArena} {first second : machine.Row}
    {state : table.CompareSpan} {firstNode : Usize}
    (returned : table.CompareSpan.new first second firstNode = .ok (some state)) :
    state.first = first ∧ state.second = second ∧ At expected advertised state :=
  let ⟨lhs, rhs, _, work⟩ := checked_new returned
  ⟨lhs, rhs, work⟩

/-- The comparison uses the replay's node and guard arrays. -/
def replayArena (replay : table.Replay) : table.TableArena :=
  ⟨replay.nodes, replay.guards, alloc.vec.Vec.new machine.Row⟩

/-- The term comparison retains the original scope and uses the selected term at both endpoints. -/
def termRow (row : machine.Row) (handle : Usize) : machine.Row :=
  {row with left := handle, right := handle, first_guard := 0#usize, end_guard := 0#usize}

theorem term_comparison_at {replay : table.Replay} {row : machine.Row}
    {firstNode left right : Usize} {comparison : table.CompareSpan}
    (returned : table.term_comparison row firstNode left right = .ok (some comparison)) :
    comparison.first = termRow row left ∧ comparison.second = termRow row right ∧
      comparison.first_node = firstNode ∧ At replay (replayArena replay) comparison :=
  checked_new (by simpa only [table.term_comparison, termRow] using returned)

private structure Closed (expected advertised : Slice Node) (expectedGuards advertisedGuards : List Usize)
    (first second : machine.Row) (tracks : Pair → Prop) : Prop where
  left : tracks (first.left, second.left)
  right : tracks (first.right, second.right)
  guards : ∀ i, i < guardLength first → ∃ p : Pair,
    expectedGuards[first.first_guard.val + i]? = some p.1 ∧
    advertisedGuards[second.first_guard.val + i]? = some p.2 ∧ tracks p
  shapes : ∀ p, tracks p → Shape expected.val advertised.val tracks p

private theorem Progress.closed {expected : table.Replay} {advertised : table.TableArena}
    {first second : machine.Row} {firstNode guard : Nat} {memo : Memo}
    (work : Progress expected advertised first second firstNode guard memo [])
    (guardCount : guard = guardLength first) :
    Closed expected.nodes.deref advertised.nodes.deref expected.guards.val advertised.guards.val
      first second (Visited firstNode advertised.nodes.val.length memo) := by
  have complete {p : Pair} (tracked : Tracked firstNode advertised.nodes.val.length memo [] p) :
      Visited firstNode advertised.nodes.val.length memo p := by
    simpa [Tracked] using tracked
  refine ⟨complete work.left, complete work.right, ?_, ?_⟩
  · intro i inRange
    obtain ⟨p, lhs, rhs, tracked⟩ := work.guards i (guardCount.symm ▸ inRange)
    exact ⟨p, lhs, rhs, complete tracked⟩
  · intro p seen
    simpa only [deref_list] using (work.shapes p seen).map (fun _ => complete)

private theorem Closed.flip {expected advertised : Slice Node} {lhsGuards rhsGuards : List Usize}
    {first second : machine.Row} {tracks : Pair → Prop}
    (closed : Closed expected advertised lhsGuards rhsGuards first second tracks)
    (same : guardLength first = guardLength second) :
    Closed advertised expected rhsGuards lhsGuards second first (fun p => tracks (p.2, p.1)) := by
  refine ⟨closed.left, closed.right, ?_, ?_⟩
  · intro i inRange
    obtain ⟨p, lhs, rhs, tracked⟩ := closed.guards i (same.symm ▸ inRange)
    exact ⟨(p.2, p.1), rhs, lhs, tracked⟩
  · intro p atPair
    exact (closed.shapes (p.2, p.1) atPair).flip

private theorem Closed.transfer {expected advertised : Slice Node} {lhsGuards rhsGuards : List Usize}
    {first second : machine.Row} {tracks : Pair → Prop} {spell : Nat → Sym} {span : Span}
    (work : Closed expected advertised lhsGuards rhsGuards first second tracks)
    (width : first.width = second.width) (same : guardLength first = guardLength second)
    (rightWindow : second.first_guard.val ≤ second.end_guard.val)
    (bound : second.end_guard.val ≤ rhsGuards.length)
    (source : RowSpanAt expected spell lhsGuards first span) :
    RowSpanAt advertised spell rhsGuards second span := by
  have left := transfer_term work.shapes source.left work.left
  have right := transfer_term work.shapes source.right work.right
  refine ⟨by simpa only [width] using left, by simpa only [width] using right, ?_, bound, ?_⟩
  · have guards := source.guardCount
    simp only [guardLength] at same
    omega
  · intro i pat read
    obtain ⟨id, seen, term⟩ := source.guardAt i pat read
    have inside := (List.getElem?_eq_some_iff.mp read).choose
    have n : i < guardLength first := by
      have count := source.guardCount
      unfold guardLength
      omega
    obtain ⟨p, lhs, rhs, tracked⟩ := work.guards i n
    obtain rfl := Option.some.inj (seen.symm.trans lhs)
    have exactTerm := transfer_term work.shapes term tracked
    exact ⟨p.2, rhs, by simpa only [width] using exactTerm⟩

private structure EqualAt (expected : table.Replay) (advertised : table.TableArena)
    (before after : table.CompareSpan) : Prop where
  first : after.first = before.first
  forward : ∀ {spell span}, RowSpanAt expected.nodes.deref spell expected.guards.val before.first span →
    RowSpanAt advertised.nodes.deref spell advertised.guards.val before.second span
  backwards : ∀ {spell span}, before.first.end_guard.val ≤ expected.guards.val.length →
    RowSpanAt advertised.nodes.deref spell advertised.guards.val before.second span →
    RowSpanAt expected.nodes.deref spell expected.guards.val before.first span
  left : ∀ {spell offset term},
    TermAt expected.nodes.deref spell before.first.width.val ⟨before.first.left, offset⟩ term →
    TermAt advertised.nodes.deref spell before.second.width.val ⟨before.second.left, offset⟩ term

private def StepAt (expected : table.Replay) (advertised : table.TableArena) (before : table.CompareSpan) :
    table.CompareSpanStep × table.CompareSpan → Prop
  | (.Pending, after) => after.first = before.first ∧ after.second = before.second ∧
      after.first_node = before.first_node ∧ At expected advertised after
  | (.Equal, after) => EqualAt expected advertised before after
  | (.Different, _) => True

private theorem pending_at {expected : table.Replay} {advertised : table.TableArena} {state : table.CompareSpan}
    {pending : List Pair} {stack : Stack Pair} {memo : Memo}
    {bindings : alloc.vec.Vec span_match.Binding}
    {guard : Usize} (limits : Limits state.first state.second)
    (inRange : guard.val ≤ guardLength state.first) (stackAt : StackAt stack pending)
    (memoAt : SpanBindings.At bindings memo)
    (proof : Progress expected advertised state.first state.second state.first_node.val guard.val memo pending) :
    StepAt expected advertised state (.Pending, {state with pending := stack, matched := bindings, guard := guard}) :=
  ⟨rfl, rfl, rfl, limits, inRange, pending, memo, stackAt, memoAt, proof⟩

private theorem added {a b result : Usize} (ran : (a + b : Result Usize) = .ok result) : result.val = a.val + b.val := by
  have spec := UScalar.add_equiv a b
  rw [ran] at spec
  exact spec.2.1

private theorem subtracted {a b result : Usize} (ran : (a - b : Result Usize) = .ok result) : result.val = a.val - b.val := by
  have spec := UScalar.sub_equiv a b
  rw [ran] at spec
  have count := spec.2.1
  omega

private theorem vec_get {T : Type} (v : alloc.vec.Vec T) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) v.deref i = .ok v.val[i.val]? := by
  rw [slice_get_list, deref_list]

private theorem rejected {expected : table.Replay} {advertised : table.TableArena} {before after : table.CompareSpan}
    {outcome : table.CompareSpanStep × table.CompareSpan}
    (returned : (ok (.Different, after) : Result (table.CompareSpanStep × table.CompareSpan)) = .ok outcome) :
    StepAt expected advertised before outcome := by
  obtain rfl := (Result.ok_injective returned).symm
  trivial

private theorem checked_step_in {expected : table.Replay} {advertised : table.TableArena} {state : table.CompareSpan}
    {outcome : table.CompareSpanStep × table.CompareSpan}
    (known : At expected advertised state)
    (returned : state.step_in expected.nodes.deref expected.guards.deref advertised.nodes.deref
      advertised.guards.deref = .ok outcome) : StepAt expected advertised state outcome := by
  obtain ⟨limits, guardIn, pending, memo, stackAt, memoAt, work⟩ := known
  unfold table.CompareSpan.step_in at returned
  obtain ⟨⟨current, stack⟩, popped, rest⟩ := returnedBind returned
  obtain ⟨currentAt, stackAfter⟩ := stack_pop_sound stackAt popped
  cases pending with
  | nil =>
    change current = none at currentAt
    subst current
    obtain ⟨count, spanLength, rest⟩ := returnedBind rest
    have countAt : count.val = guardLength state.first := subtracted spanLength
    split at rest
    · rename_i finished
      dsimp only at rest
      split at rest
      · obtain rfl := (Result.ok_injective rest).symm
        trivial
      · rename_i bounded
        obtain rfl := (Result.ok_injective rest).symm
        have all : state.guard.val = guardLength state.first := by scalar_tac
        have inside : state.second.end_guard.val ≤ advertised.guards.val.length := by
          have within : state.second.end_guard.val ≤ advertised.guards.deref.len.val := by scalar_tac
          simpa only [Slice.len_val, Slice.length, deref_list] using within
        have closed := work.closed all
        refine ⟨rfl, closed.transfer limits.width limits.same limits.secondOrdered inside,
          (closed.flip limits.same).transfer limits.width.symm limits.same.symm limits.firstOrdered, ?_⟩
        intro spell offset term source
        simpa only [limits.width] using transfer_term closed.shapes source closed.left
    · rename_i inside
      obtain ⟨first, firstAt, rest⟩ := returnedBind rest
      obtain ⟨second, secondAt, rest⟩ := returnedBind rest
      have leftAt := added firstAt
      have rightAt := added secondAt
      simp only [vec_get, bind_ok, leftAt, rightAt] at rest
      cases readLeft : expected.guards.val[state.first.first_guard.val + state.guard.val]? with
      | none =>
        rw [readLeft] at rest
        obtain rfl := (Result.ok_injective rest).symm
        trivial
      | some left =>
        cases readRight : advertised.guards.val[state.second.first_guard.val + state.guard.val]? with
        | none =>
          simp only [readLeft, readRight] at rest
          obtain rfl := (Result.ok_injective rest).symm
          trivial
        | some right =>
          simp only [readLeft, readRight] at rest
          obtain ⟨pushed, pushAt, rest⟩ := returnedBind rest
          obtain ⟨next, advanced, done⟩ := returnedBind rest
          obtain rfl := (Result.ok_injective done).symm
          have nextAt : next.val = state.guard.val + 1 := added advanced
          have fits : next.val ≤ guardLength state.first := by scalar_tac
          exact pending_at limits fits (stack_push_sound stackAfter pushAt) memoAt
            (nextAt.symm ▸ work.next_guard (p := (left, right)) readLeft readRight)
  | cons p pending =>
    change current = some p at currentAt
    subst current
    obtain ⟨left, right⟩ := p
    obtain ⟨leftNode, leftRead, rest⟩ := returnedBind rest
    obtain ⟨rightNode, rightRead, rest⟩ := returnedBind rest
    have leftAt := Result.ok_injective ((vec_get expected.nodes left).symm.trans leftRead)
    have rightAt := Result.ok_injective ((vec_get advertised.nodes right).symm.trans rightRead)
    cases leftNode with
    | none =>
      obtain rfl := (Result.ok_injective rest).symm
      trivial
    | some a =>
      cases rightNode with
      | none =>
        obtain rfl := (Result.ok_injective rest).symm
        trivial
      | some b =>
        obtain ⟨localIndex, computed, rest⟩ := returnedBind rest
        cases localIndex with
        | none => exact rejected rest
        | some localIndex =>
          have checked : left.checked_sub state.first_node = some localIndex :=
            Result.ok_injective (by simpa [lift] using computed)
          obtain ⟨inRegion, localAt⟩ := checked_sub checked
          have rightBound := (List.getElem?_eq_some_iff.mp rightAt).choose
          obtain ⟨⟨hit, bindings⟩, recorded, rest⟩ := returnedBind rest
          cases hit with
          | none => exact rejected rest
          | some hit =>
            have exactMemo := SpanBindings.memo_pair_exact memoAt recorded
            cases hit with
            | true =>
              obtain ⟨seen, nextMemoAt⟩ := exactMemo
              simp only [localAt, Slice.len_val, Slice.length, deref_list] at seen
              obtain rfl := (Result.ok_injective rest).symm
              exact pending_at limits guardIn stackAfter nextMemoAt
                (work.drop_seen ⟨inRegion, rightBound, seen⟩)
            | false =>
              obtain ⟨unseen, nextMemoAt⟩ := exactMemo
              simp only [localAt, Slice.len_val, Slice.length, deref_list] at unseen nextMemoAt
              cases a with
              | Var fromSlot =>
                cases b with
                | Var toSlot =>
                  dsimp only at rest
                  split at rest
                  · rename_i sameSlot
                    rw [← sameSlot] at rightAt
                    obtain rfl := (Result.ok_injective rest).symm
                    exact pending_at limits guardIn stackAfter nextMemoAt
                      (work.record (children := []) inRegion rightBound unseen (.var leftAt rightAt))
                  · exact rejected rest
                | Sym _ | App _ _ => exact rejected rest
              | Sym fromSymbol =>
                cases b with
                | Sym toSymbol =>
                  dsimp only at rest
                  split at rest
                  · rename_i sameSymbol
                    rw [← sameSymbol] at rightAt
                    obtain rfl := (Result.ok_injective rest).symm
                    exact pending_at limits guardIn stackAfter nextMemoAt
                      (work.record (children := []) inRegion rightBound unseen (.sym leftAt rightAt))
                  · exact rejected rest
                | Var _ | App _ _ => exact rejected rest
              | App fromFn fromArg =>
                cases b with
                | App toFn toArg =>
                  dsimp only at rest
                  split at rest <;> try exact rejected rest
                  rename_i firstFn
                  split at rest <;> try exact rejected rest
                  rename_i firstArg
                  split at rest <;> try exact rejected rest
                  rename_i secondFn
                  split at rest <;> try exact rejected rest
                  rename_i secondArg
                  obtain ⟨withArg, argPushed, rest⟩ := returnedBind rest
                  obtain ⟨withBoth, fnPushed, done⟩ := returnedBind rest
                  obtain rfl := (Result.ok_injective done).symm
                  have atBoth := stack_push_sound (stack_push_sound stackAfter argPushed) fnPushed
                  exact pending_at limits guardIn atBoth nextMemoAt
                    (work.record (children := [(fromFn, toFn), (fromArg, toArg)])
                      inRegion rightBound unseen
                      (.app leftAt rightAt firstFn firstArg secondFn secondArg
                        (.inr (by simp)) (.inr (by simp))))
                | Var _ | Sym _ => exact rejected rest

private theorem checked_step {expected : table.Replay} {advertised : table.TableArena} {state : table.CompareSpan}
    {outcome : table.CompareSpanStep × table.CompareSpan}
    (known : At expected advertised state)
    (returned : state.step expected advertised = .ok outcome) : StepAt expected advertised state outcome :=
  checked_step_in known (by simpa only [table.CompareSpan.step] using returned)

/-- A pending comparison preserves its descriptor pair and all checked obligations. -/
theorem step_pending {expected : table.Replay} {advertised : table.TableArena} {before after : table.CompareSpan}
    (known : At expected advertised before)
    (returned : before.step expected advertised = .ok (.Pending, after)) :
    after.first = before.first ∧ after.second = before.second ∧ At expected advertised after :=
  let ⟨lhs, rhs, _, work⟩ := checked_step known returned
  ⟨lhs, rhs, work⟩

/-- Acceptance preserves the replay row that will be recorded. -/
theorem step_equal_first {expected : table.Replay} {advertised : table.TableArena} {before after : table.CompareSpan}
    (known : At expected advertised before)
    (returned : before.step expected advertised = .ok (.Equal, after)) : after.first = before.first :=
  (show EqualAt expected advertised before after from checked_step known returned).first

/-- A successful comparison transfers the exact scoped span to the advertised arena. -/
theorem step_equal {expected : table.Replay} {advertised : table.TableArena} {before after : table.CompareSpan}
    (known : At expected advertised before)
    (returned : before.step expected advertised = .ok (.Equal, after))
    {spell : Nat → Sym} {span : Span}
    (original : RowSpanAt expected.nodes.deref spell expected.guards.val before.first span) :
    RowSpanAt advertised.nodes.deref spell advertised.guards.val before.second span :=
  (show EqualAt expected advertised before after from checked_step known returned).forward original

/-- The same accepted comparison transfers the advertised span back to its replay row. -/
theorem step_equal_backwards {expected : table.Replay} {advertised : table.TableArena}
    {before after : table.CompareSpan} (known : At expected advertised before)
    (returned : before.step expected advertised = .ok (.Equal, after))
    (bound : before.first.end_guard.val ≤ expected.guards.val.length)
    {spell : Nat → Sym} {span : Span}
    (original : RowSpanAt advertised.nodes.deref spell advertised.guards.val before.second span) :
    RowSpanAt expected.nodes.deref spell expected.guards.val before.first span :=
  (show EqualAt expected advertised before after from checked_step known returned).backwards bound original

/-- A pending comparison within one replay retains both selected terms and its memo origin. -/
theorem same_arena_pending {replay : table.Replay} {before after : table.CompareSpan}
    (known : At replay (replayArena replay) before)
    (returned : before.step_in replay.nodes.deref replay.guards.deref replay.nodes.deref
      replay.guards.deref = .ok (.Pending, after)) :
    after.first = before.first ∧ after.second = before.second ∧ after.first_node = before.first_node ∧
      At replay (replayArena replay) after :=
  checked_step_in known returned

/-- Equal terms read from the same replay denote the same scoped pattern. -/
theorem same_arena_equal_term {replay : table.Replay} {before after : table.CompareSpan}
    (known : At replay (replayArena replay) before)
    (returned : before.step_in replay.nodes.deref replay.guards.deref replay.nodes.deref
      replay.guards.deref = .ok (.Equal, after))
    {spell : Nat → Sym} {lhs rhs : Pat}
    (lhsAt : TermAt replay.nodes.deref spell before.first.width.val ⟨before.first.left, 0#usize⟩ lhs)
    (rhsAt : TermAt replay.nodes.deref spell before.second.width.val ⟨before.second.left, 0#usize⟩ rhs) :
    lhs = rhs :=
  let equal : EqualAt replay (replayArena replay) before after := checked_step_in known returned
  term_unique (equal.left lhsAt) rhsAt

end RwLogVerified.TableSpanCompare
