import RwLog.Optimized.CanonicalDemand

/-!
# Checked goal classes

Two goal classes on the same immutable program can share a representative
when their exact normalized goals agree up to converse. The destination's
published history must cover the source's whole history in the checked
orientation before any cursor can migrate. Every independent producer
continuation stays live.
-/

namespace RwLog.Optimized.GoalClasses

abbrev Pair := GTerm × GTerm

def orientPair (flipped : Bool) (pair : Pair) : Pair :=
  if flipped then pair.swap else pair

def orient (flipped : Bool) (relation : PRel) : PRel :=
  if flipped then relation.inv else relation

theorem orient_xor (left right : Bool) (relation : PRel) :
    orient left (orient right relation) = orient (Bool.xor left right) relation := by
  cases left <;> cases right <;> rfl

theorem orientPair_mem (flipped : Bool) (relation : PRel) (pair : Pair) :
    orientPair flipped pair ∈ orient flipped relation ↔ pair ∈ relation := by
  cases flipped <;> rfl

/-- Compare exact canonical syntax. The result is the map from the target
orientation into the source orientation. -/
def check (source target : Rel) : Option Bool :=
  let left := CanonicalDemand.choose source
  let right := CanonicalDemand.choose target
  if left.goal = right.goal then some (Bool.xor left.flipped right.flipped) else none

theorem check_exact (program : Program) {source target : Rel} {flipped : Bool}
    (h : check source target = some flipped) :
    program.pairs source = orient flipped (program.pairs target) := by
  let left := CanonicalDemand.choose source
  let right := CanonicalDemand.choose target
  change (if left.goal = right.goal then some (Bool.xor left.flipped right.flipped) else none) =
    some flipped at h
  split at h
  · rename_i he
    have hleft : program.pairs source = orient left.flipped (program.pairs left.goal) :=
      (CanonicalDemand.choose_exact program source).symm
    have hright : program.pairs target = orient right.flipped (program.pairs right.goal) :=
      (CanonicalDemand.choose_exact program target).symm
    cases h
    rw [hleft, he, hright, orient_xor]
    cases left.flipped <;> cases right.flipped <;> rfl
  · contradiction

structure Entry where
  id : Nat
  pair : Pair
  deriving DecidableEq, Repr

def Entry.orient (flipped : Bool) (entry : Entry) : Entry :=
  { entry with pair := orientPair flipped entry.pair }

@[simp] theorem Entry.orient_id (flipped : Bool) (entry : Entry) :
    (entry.orient flipped).id = entry.id := rfl

theorem Entry.orient_xor (left right : Bool) (entry : Entry) :
    (entry.orient right).orient left = entry.orient (Bool.xor left right) := by
  cases left <;> cases right <;> cases entry <;> rfl

structure Subscriber where
  id : Nat
  request : Rel
  flipped : Bool
  cursor : Nat
  deriving DecidableEq, Repr

structure Producer (Work : Type) where
  id : Nat
  goal : Rel
  flipped : Bool
  continuation : Work
  deriving DecidableEq, Repr

/-- A class carries one immutable program index. Each producer's opaque work
remains in its original orientation and uses its view for publication. -/
structure GoalClass (program : Program) (Work : Type) where
  goal : Rel
  published : List Entry
  subscribers : List Subscriber
  producers : List (Producer Work)

variable {program : Program} {Work : Type}

def Subscriber.reorient (flipped : Bool) (sub : Subscriber) : Subscriber :=
  { sub with flipped := Bool.xor sub.flipped flipped }

def Producer.reorient (flipped : Bool) (job : Producer Work) : Producer Work :=
  { job with flipped := Bool.xor job.flipped flipped }

/-- A producer resumes in its original execution state. Translate any new
result into the representative's orientation before publication. -/
def Producer.publication (job : Producer Work) (entry : Entry) : Entry :=
  entry.orient job.flipped

def Subscriber.consumed (sub : Subscriber) (state : GoalClass program Work) : List Entry :=
  (state.published.take sub.cursor).map (Entry.orient sub.flipped)

def Subscriber.unread (sub : Subscriber) (state : GoalClass program Work) : List Entry :=
  (state.published.drop sub.cursor).map (Entry.orient sub.flipped)

def Subscriber.resume (sub : Subscriber) (state : GoalClass program Work) (budget : Nat) :
    List Entry × Subscriber :=
  let batch := ((state.published.drop sub.cursor).take budget).map (Entry.orient sub.flipped)
  (batch, { sub with cursor := sub.cursor + batch.length })

theorem Subscriber.resume_spec (sub : Subscriber) (state : GoalClass program Work) (budget : Nat) :
    sub.resume state budget =
      let batch := (sub.unread state).take budget
      (batch, { sub with cursor := sub.cursor + batch.length }) := by
  simp only [Subscriber.resume, Subscriber.unread, List.map_take]

def Subscriber.Valid (program : Program) (goal : Rel) (size : Nat) (sub : Subscriber) : Prop :=
  sub.cursor ≤ size ∧ program.pairs sub.request = orient sub.flipped (program.pairs goal)

def Producer.Valid (program : Program) (goal : Rel) (job : Producer Work) : Prop :=
  program.pairs job.goal = orient job.flipped (program.pairs goal)

theorem Producer.publication_sound {goal : Rel} {job : Producer Work} (hjob : job.Valid program goal)
    {entry : Entry} (hentry : entry.pair ∈ program.pairs job.goal) :
    (job.publication entry).pair ∈ program.pairs goal := by
  rw [Producer.Valid] at hjob
  rw [hjob] at hentry
  have hout := (orientPair_mem job.flipped (orient job.flipped (program.pairs goal)) entry.pair).2 hentry
  rw [orient_xor] at hout
  have hflip : Bool.xor job.flipped job.flipped = false := by cases job.flipped <;> rfl
  rw [hflip] at hout
  exact hout

def GoalClass.Valid (state : GoalClass program Work) : Prop :=
  (∀ entry ∈ state.published, entry.pair ∈ program.pairs state.goal) ∧
  (∀ sub ∈ state.subscribers, sub.Valid program state.goal state.published.length) ∧
  (∀ job ∈ state.producers, job.Valid program state.goal)

private def hasBoundedCursors (state : GoalClass program Work) : Bool :=
  state.subscribers.all fun sub => decide (sub.cursor ≤ state.published.length)

private theorem hasBoundedCursors_iff {state : GoalClass program Work} :
    hasBoundedCursors state = true ↔ ∀ sub ∈ state.subscribers, sub.cursor ≤ state.published.length := by
  simp only [hasBoundedCursors, List.all_eq_true, decide_eq_true_eq]

private def attach (source target : GoalClass program Work) (flipped : Bool) : GoalClass program Work :=
  { target with
    subscribers := target.subscribers ++ source.subscribers.map (Subscriber.reorient flipped)
    producers := target.producers ++ source.producers.map (Producer.reorient flipped) }

inductive MergeResult (program : Program) (Work : Type) where
  | distinctGoals
  | replayRequired
  | invalidCursor
  | merged (flipped : Bool) (state : GoalClass program Work)

/-- Certify the goals, then compare the required destination prefix by
fact ID and full pair. -/
def merge (source target : GoalClass program Work) : MergeResult program Work :=
  match check source.goal target.goal with
  | none => .distinctGoals
  | some flipped =>
    if source.published = (target.published.take source.published.length).map (Entry.orient flipped) then
      if hasBoundedCursors source && hasBoundedCursors target then
        .merged flipped (attach source target flipped)
      else .invalidCursor
    else .replayRequired

structure MergeExact (source target : GoalClass program Work) (flipped : Bool)
    (state : GoalClass program Work) : Prop where
  checked : check source.goal target.goal = some flipped
  history : source.published = (target.published.take source.published.length).map (Entry.orient flipped)
  goal : state.goal = target.goal
  published : state.published = target.published
  subscribers : state.subscribers = target.subscribers ++ source.subscribers.map (Subscriber.reorient flipped)
  producers : state.producers = target.producers ++ source.producers.map (Producer.reorient flipped)
  source_cursors : ∀ sub ∈ source.subscribers, sub.cursor ≤ source.published.length
  target_cursors : ∀ sub ∈ target.subscribers, sub.cursor ≤ target.published.length

theorem merge_exact {source target : GoalClass program Work} {flipped : Bool}
    {state : GoalClass program Work} (h : merge source target = .merged flipped state) :
    MergeExact source target flipped state := by
  unfold merge at h
  cases hc : check source.goal target.goal with
  | none => simp [hc] at h
  | some turn =>
    simp only [hc] at h
    split at h
    · rename_i hh
      split at h
      · rename_i hb
        have hbounds : hasBoundedCursors source = true ∧ hasBoundedCursors target = true := by
          simpa only [Bool.and_eq_true] using hb
        obtain ⟨hs, ht⟩ := hbounds
        cases h
        exact ⟨hc, hh, rfl, rfl, rfl, rfl, hasBoundedCursors_iff.mp hs, hasBoundedCursors_iff.mp ht⟩
      · contradiction
    · contradiction

theorem MergeExact.source_length_le {source target : GoalClass program Work} {flipped : Bool}
    {state : GoalClass program Work} (h : MergeExact source target flipped state) :
    source.published.length ≤ state.published.length := by
  have hl := congrArg List.length h.history
  rw [List.length_map, List.length_take] at hl
  rw [h.published]
  exact hl.le.trans (Nat.min_le_right _ _)

theorem MergeExact.valid {source target : GoalClass program Work} {flipped : Bool}
    {state : GoalClass program Work} (h : MergeExact source target flipped state)
    (hs : source.Valid) (ht : target.Valid) : state.Valid := by
  rcases hs with ⟨_, hsubs, hprods⟩
  rcases ht with ⟨hpub, hsubt, hprodt⟩
  have he := check_exact program h.checked
  refine ⟨?_, ?_, ?_⟩
  · rw [h.published, h.goal]
    exact hpub
  · intro sub hm
    rw [h.subscribers, List.mem_append, List.mem_map] at hm
    rcases hm with hm | ⟨old, hm, rfl⟩
    · rw [h.goal, h.published]
      exact hsubt _ hm
    · obtain ⟨hc, hv⟩ := hsubs old hm
      refine ⟨hc.trans h.source_length_le, ?_⟩
      simp only [Subscriber.reorient, h.goal]
      rw [hv, he, orient_xor]
  · intro job hm
    rw [h.producers, List.mem_append, List.mem_map] at hm
    rcases hm with hm | ⟨old, hm, rfl⟩
    · rw [h.goal]
      exact hprodt _ hm
    · have hv := hprods old hm
      simp only [Producer.Valid, Producer.reorient, h.goal] at hv ⊢
      rw [hv, he, orient_xor]


/-- The source's complete ordered history, in the subscriber's requested
orientation, is precisely the corresponding prefix of the merged history. -/
theorem MergeExact.oriented_history {source target : GoalClass program Work} {flipped : Bool}
    {state : GoalClass program Work} (h : MergeExact source target flipped state) (sub : Subscriber) :
    source.published.map (Entry.orient sub.flipped) =
      (state.published.map (Entry.orient (sub.reorient flipped).flipped)).take source.published.length := by
  calc
    _ = ((target.published.take source.published.length).map (Entry.orient flipped)).map
        (Entry.orient sub.flipped) := congrArg (List.map (Entry.orient sub.flipped)) h.history
    _ = _ := by
      rw [h.published, ← List.map_take, List.map_map]
      apply List.map_congr_left
      intro entry _
      exact Entry.orient_xor sub.flipped flipped entry

/-- A migrated subscriber keeps its identity, request, and absolute position.
Every consumed entry is unchanged and the unread suffix contains every
previous obligation in the same order. -/
theorem MergeExact.subscriber_migrates {source target : GoalClass program Work} {flipped : Bool}
    {state : GoalClass program Work} (h : MergeExact source target flipped state)
    {sub : Subscriber} (hsub : sub ∈ source.subscribers) :
    let migrated := sub.reorient flipped
    migrated ∈ state.subscribers ∧ migrated.id = sub.id ∧ migrated.request = sub.request ∧
      migrated.cursor = sub.cursor ∧ migrated.consumed state = sub.consumed source ∧
      sub.unread source <+: migrated.unread state := by
  refine ⟨?_, rfl, rfl, rfl, ?_, ?_⟩
  · rw [h.subscribers]
    exact List.mem_append_right _ (List.mem_map.2 ⟨sub, hsub, rfl⟩)
  · have hc := h.source_cursors sub hsub
    simp only [Subscriber.consumed, List.map_take]
    rw [h.oriented_history sub, List.take_take, Nat.min_eq_left hc]
    rfl
  · simp only [Subscriber.unread, List.map_drop]
    rw [h.oriented_history sub]
    exact (List.take_prefix _ _).drop _

theorem MergeExact.producer_migrates {source target : GoalClass program Work} {flipped : Bool}
    {state : GoalClass program Work} (h : MergeExact source target flipped state)
    {job : Producer Work} (hjob : job ∈ source.producers) :
    let migrated := job.reorient flipped
    migrated ∈ state.producers ∧ migrated.id = job.id ∧ migrated.goal = job.goal ∧
      migrated.continuation = job.continuation := by
  refine ⟨?_, rfl, rfl, rfl⟩
  rw [h.producers]
  exact List.mem_append_right _ (List.mem_map.2 ⟨job, hjob, rfl⟩)

theorem MergeExact.target_subscriber {source target : GoalClass program Work} {flipped : Bool}
    {state : GoalClass program Work} (h : MergeExact source target flipped state)
    {sub : Subscriber} (hsub : sub ∈ target.subscribers) :
    sub ∈ state.subscribers ∧ sub.consumed state = sub.consumed target ∧ sub.unread state = sub.unread target := by
  refine ⟨by rw [h.subscribers]; exact List.mem_append_left _ hsub, ?_, ?_⟩
  · simp only [Subscriber.consumed, h.published]
  · simp only [Subscriber.unread, h.published]

theorem Subscriber.resume_valid {state : GoalClass program Work} {sub : Subscriber}
    (h : sub.Valid program state.goal state.published.length) (budget : Nat) :
    (sub.resume state budget).2.Valid program state.goal state.published.length := by
  rw [Subscriber.resume_spec]
  refine ⟨?_, h.2⟩
  have hread : ((sub.unread state).take budget).length ≤ (sub.unread state).length := by
    simp only [List.length_take]
    exact Nat.min_le_right _ _
  have hlength : (sub.unread state).length = state.published.length - sub.cursor := by
    simp [Subscriber.unread]
  change sub.cursor + ((sub.unread state).take budget).length ≤ state.published.length
  have hc := h.1
  omega

theorem Subscriber.resume_sound {state : GoalClass program Work} {sub : Subscriber}
    (h : state.Valid) (hsub : sub ∈ state.subscribers) (budget : Nat)
    {entry : Entry} (he : entry ∈ (sub.resume state budget).1) :
    entry.pair ∈ program.pairs sub.request := by
  rw [Subscriber.resume_spec] at he
  have hread : entry ∈ sub.unread state := List.mem_of_mem_take he
  simp only [Subscriber.unread, List.mem_map] at hread
  obtain ⟨raw, hraw, rfl⟩ := hread
  have hrel := (h.2.1 sub hsub).2
  rw [hrel]
  exact (orientPair_mem sub.flipped (program.pairs state.goal) raw.pair).2
    (h.1 raw (List.mem_of_mem_drop hraw))

/-- A resumed read covering positions already published in the source
returns the identical batch and advances to the identical position. -/
theorem MergeExact.resume_commutes {source target : GoalClass program Work} {flipped : Bool}
    {state : GoalClass program Work} (h : MergeExact source target flipped state)
    {sub : Subscriber} (hsub : sub ∈ source.subscribers) (budget : Nat)
    (hbudget : budget ≤ (sub.unread source).length) :
    let old := sub.resume source budget
    let new := (sub.reorient flipped).resume state budget
    new.1 = old.1 ∧ new.2 = old.2.reorient flipped := by
  obtain ⟨suffix, hs⟩ := (h.subscriber_migrates hsub).2.2.2.2.2
  have hbatch : ((sub.reorient flipped).unread state).take budget = (sub.unread source).take budget := by
    rw [← hs, List.take_append_of_le_length hbudget]
  simp only [Subscriber.resume_spec]
  rw [hbatch]
  exact ⟨rfl, rfl⟩


private def testProgram : Program := ⟨[], []⟩

private def rule (left right : String) : Rel := RelOf.rw (.sym left) (.sym right)

private def targetGoal : Rel :=
  .or (rule "a" "b") (.or (rule "c" "d") (rule "e" "f"))

private def sourceGoal : Rel :=
  .conv (.seq (.span Span.idSpan) (.or (rule "e" "f") (.or (rule "a" "b") (rule "c" "d"))))

private def event (id : Nat) (left right : String) : Entry := ⟨id, .sym left, .sym right⟩

private def sourceSubscriber : Subscriber := ⟨10, sourceGoal, false, 1⟩
private def targetSubscriber : Subscriber := ⟨11, targetGoal, false, 1⟩
private def sourceProducer : Producer Nat := ⟨20, sourceGoal, false, 72⟩
private def targetProducer : Producer Nat := ⟨21, targetGoal, false, 41⟩

private def sourceState : GoalClass testProgram Nat where
  goal := sourceGoal
  published := [event 3 "b" "a", event 7 "d" "c"]
  subscribers := [sourceSubscriber]
  producers := [sourceProducer]

private def targetState : GoalClass testProgram Nat where
  goal := targetGoal
  published := [event 3 "a" "b", event 7 "c" "d", event 8 "e" "f"]
  subscribers := [targetSubscriber]
  producers := [targetProducer]

#guard decide (check sourceGoal targetGoal = some true)

#guard
  match merge sourceState targetState with
  | .merged true state =>
    match state.subscribers with
    | [prior, moved] =>
      let (entries, resumed) := moved.resume state 2
      decide (prior = targetSubscriber ∧
        moved = sourceSubscriber.reorient true ∧
        moved.consumed state = [event 3 "b" "a"] ∧
        entries = [event 7 "d" "c", event 8 "f" "e"] ∧ resumed.cursor = 3 ∧
        state.published = targetState.published ∧
        state.producers = [targetProducer, sourceProducer.reorient true] ∧
        state.producers.map Producer.continuation = [41, 72])
    | _ => false
  | _ => false

private def prefixOnly : GoalClass testProgram Nat :=
  ⟨rule "a" "b", [event 3 "a" "b"], [], []⟩

private def distinctWithSamePrefix : GoalClass testProgram Nat :=
  { prefixOnly with goal := .or (rule "a" "b") (rule "c" "d") }

#guard
  match merge prefixOnly distinctWithSamePrefix with
  | .distinctGoals => true
  | _ => false

#guard
  match merge { sourceState with published := [event 99 "b" "a", event 7 "d" "c"] } targetState with
  | .replayRequired => true
  | _ => false

#guard
  match merge { sourceState with published := [event 3 "a" "b", event 7 "d" "c"] } targetState with
  | .replayRequired => true
  | _ => false

#guard
  match merge { sourceState with subscribers := [{ sourceSubscriber with cursor := 4 }] } targetState with
  | .invalidCursor => true
  | _ => false

end RwLog.Optimized.GoalClasses
