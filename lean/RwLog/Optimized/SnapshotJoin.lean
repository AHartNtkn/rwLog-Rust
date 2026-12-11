import RwLog.Optimized.ProducerStreams
import RwLog.Optimized.RequiredSchedule

/-!
# Resumable indexed joins over producer snapshots

A snapshot identifies two immutable producer prefixes. The index is built
from the right prefix one read at a time. Each left read retains the selected
index row, and a candidate visit consumes one premise pair from that row.
-/

namespace RwLog.Optimized.SnapshotJoin

open ProducerStreams

variable {Fact Answer : Type} {facts keys producers : Nat}

structure Prefix (producers : Nat) where
  producer : Fin producers
  limit : Nat
  deriving DecidableEq

structure Snapshot (producers : Nat) where
  left : Prefix producers
  right : Prefix producers
  deriving DecidableEq

variable {snapshot : Snapshot producers}

def capture (s : ProducerStreams.Store Fact facts producers) (left : Fin producers) (leftLimit : Nat)
    (right : Fin producers) (rightLimit : Nat) : Snapshot producers :=
  ⟨⟨left, min leftLimit (s.stream left).length⟩, ⟨right, min rightLimit (s.stream right).length⟩⟩

def Fits (s : ProducerStreams.Store Fact facts producers) (snapshot : Snapshot producers) : Prop :=
  snapshot.left.limit ≤ (s.stream snapshot.left.producer).length ∧
    snapshot.right.limit ≤ (s.stream snapshot.right.producer).length

theorem capture_fits (s : ProducerStreams.Store Fact facts producers) (left right : Fin producers)
    (l r : Nat) : Fits s (capture s left l right r) :=
  ⟨Nat.min_le_right _ _, Nat.min_le_right _ _⟩

/-- This list specifies the captured prefix. The executable cursor uses
the budget-one reader to access individual producer positions. -/
def selected (s : ProducerStreams.Store Fact facts producers) (range : Prefix producers) :
    List (Entry Fact facts) :=
  ((s.stream range.producer).history s.catalog).toList.take range.limit

theorem selected_length (s : ProducerStreams.Store Fact facts producers) (range : Prefix producers)
    (h : range.limit ≤ (s.stream range.producer).length) :
    (selected s range).length = range.limit := by
  simp [selected, Nat.min_eq_left h]

def peek (s : ProducerStreams.Store Fact facts producers) (producer : Fin producers) (pos : Nat) :
    Option (Entry Fact facts) :=
  (((s.stream producer).slice pos 1).entries s.catalog)[0]?

theorem peek_history (s : ProducerStreams.Store Fact facts producers) (producer : Fin producers) (pos : Nat) :
    peek s producer pos = ((s.stream producer).history s.catalog)[pos]? := by
  unfold peek
  rw [Stream.slice_exact, Array.getElem?_extract]
  split
  · simp
  · rename_i h
    have hp : ¬ pos < ((s.stream producer).history s.catalog).size := by
      omega
    exact (Array.getElem?_eq_none (Nat.le_of_not_gt hp)).symm

/-- Budget one decodes at most one payload, whether it resides in the
live suffix or the replayable retained prefix. -/
theorem peek_read_bound (s : ProducerStreams.Store Fact facts producers) (producer : Fin producers)
    (pos : Nat) : (((s.stream producer).slice pos 1).entries s.catalog).size ≤ 1 := by
  rw [Stream.slice_exact, Array.size_extract]
  omega

theorem peek_selected (s : ProducerStreams.Store Fact facts producers) (range : Prefix producers)
    {pos : Nat} (h : pos < range.limit) :
    peek s range.producer pos = (selected s range)[pos]? := by
  rw [peek_history]
  simp [selected, h]

structure Plan (Fact Answer : Type) (keys : Nat) where
  leftKey : Fact → Fin keys
  rightKey : Fact → Fin keys
  combine : Fact → Fact → Option Answer

structure Attempt (Answer : Type) (facts : Nat) where
  left : FactId facts
  right : FactId facts
  result : Option Answer
  deriving Repr, DecidableEq

def Plan.attempt (plan : Plan Fact Answer keys) (left right : Entry Fact facts) :
    Attempt Answer facts :=
  ⟨left.1, right.1, plan.combine left.2 right.2⟩

/-- Buckets are reversed by insertion. Keeping this order in the
specification makes the audit exact even for repeated publications. -/
def rightRow (plan : Plan Fact Answer keys) (right : List (Entry Fact facts)) (key : Fin keys) :
    List (Entry Fact facts) :=
  right.reverse.filter (fun entry => plan.rightKey entry.2 == key)

def expected (plan : Plan Fact Answer keys) (left right : List (Entry Fact facts)) :
    List (Attempt Answer facts) :=
  left.flatMap fun entry => (rightRow plan right (plan.leftKey entry.2)).map (plan.attempt entry)

inductive Pending (Fact : Type) (facts : Nat) where
  | empty
  | row (left head : Entry Fact facts) (tail : List (Entry Fact facts))

def Pending.load (left : Entry Fact facts) : List (Entry Fact facts) → Pending Fact facts
  | [] => .empty
  | head :: tail => .row left head tail

def Pending.attempts (plan : Plan Fact Answer keys) : Pending Fact facts → List (Attempt Answer facts)
  | .empty => []
  | .row left head tail => (head :: tail).map (plan.attempt left)

@[simp] theorem Pending.attempts_load (plan : Plan Fact Answer keys) (left : Entry Fact facts)
    (row : List (Entry Fact facts)) :
    (Pending.load left row).attempts plan = row.map (plan.attempt left) := by
  cases row <;> rfl

structure Cursor (Fact Answer : Type) (facts keys : Nat) {producers : Nat}
    (snapshot : Snapshot producers) where
  leftPos : Nat
  rightPos : Nat
  rightIndex : Vector (List (Entry Fact facts)) keys
  active : Pending Fact facts
  tried : List (Attempt Answer facts)

def Cursor.start (snapshot : Snapshot producers) : Cursor Fact Answer facts keys snapshot :=
  ⟨0, 0, Vector.replicate keys [], .empty, []⟩

def Cursor.reports (cursor : Cursor Fact Answer facts keys snapshot) : List (Attempt Answer facts) :=
  cursor.tried.reverse

def Cursor.answers (cursor : Cursor Fact Answer facts keys snapshot) : List Answer :=
  cursor.reports.filterMap Attempt.result

def Cursor.complete (cursor : Cursor Fact Answer facts keys snapshot) : Bool :=
  cursor.leftPos == snapshot.left.limit && cursor.rightPos == snapshot.right.limit &&
    match cursor.active with
    | .empty => true
    | .row .. => false

structure Source (Fact : Type) (facts : Nat) where
  left : Nat → Option (Entry Fact facts)
  right : Nat → Option (Entry Fact facts)

def storeSource (s : ProducerStreams.Store Fact facts producers) (snapshot : Snapshot producers) : Source Fact facts :=
  ⟨peek s snapshot.left.producer, peek s snapshot.right.producer⟩

def listSource (left right : List (Entry Fact facts)) : Source Fact facts :=
  ⟨fun i => left[i]?, fun i => right[i]?⟩

def Source.Agrees (snapshot : Snapshot producers) (a b : Source Fact facts) : Prop :=
  (∀ i < snapshot.left.limit, a.left i = b.left i) ∧
    (∀ i < snapshot.right.limit, a.right i = b.right i)

theorem store_agrees_selected (s : ProducerStreams.Store Fact facts producers) (snapshot : Snapshot producers) :
    (storeSource s snapshot).Agrees snapshot
      (listSource (selected s snapshot.left) (selected s snapshot.right)) :=
  ⟨fun _ h => peek_selected s _ h, fun _ h => peek_selected s _ h⟩

inductive Action where
  | indexRight
  | readLeft
  | candidate
  | finishedSnapshot
  | missingPremise
  deriving DecidableEq, Repr

def act (plan : Plan Fact Answer keys) (source : Source Fact facts)
    (cursor : Cursor Fact Answer facts keys snapshot) :
    Action × Cursor Fact Answer facts keys snapshot :=
  if cursor.rightPos < snapshot.right.limit then
    match source.right cursor.rightPos with
    | none => (.missingPremise, cursor)
    | some entry =>
      let key := plan.rightKey entry.2
      let index := cursor.rightIndex.set key.val (entry :: cursor.rightIndex.get key) key.isLt
      (.indexRight, { cursor with rightIndex := index, rightPos := cursor.rightPos + 1 })
  else
    match cursor.active with
    | .row left head tail =>
      let tried := plan.attempt left head :: cursor.tried
      (.candidate, { cursor with active := .load left tail, tried })
    | .empty =>
      if cursor.leftPos < snapshot.left.limit then
        match source.left cursor.leftPos with
        | none => (.missingPremise, cursor)
        | some entry =>
          let row := cursor.rightIndex.get (plan.leftKey entry.2)
          (.readLeft, { cursor with active := .load entry row, leftPos := cursor.leftPos + 1 })
      else
        (.finishedSnapshot, cursor)

/-- Counts of indexed right reads, left row lookups, and candidate
checks. Each operation's cost is charged separately from its count. -/
structure Work where
  indexReads : Nat
  rowLookups : Nat
  candidates : Nat
  deriving DecidableEq, Repr

def Cursor.work (cursor : Cursor Fact Answer facts keys snapshot) : Work :=
  ⟨cursor.rightPos, cursor.leftPos, cursor.tried.length⟩

def Work.add (left right : Work) : Work :=
  ⟨left.indexReads + right.indexReads, left.rowLookups + right.rowLookups,
    left.candidates + right.candidates⟩

def Action.work : Action → Work
  | .indexRight => ⟨1, 0, 0⟩
  | .readLeft => ⟨0, 1, 0⟩
  | .candidate => ⟨0, 0, 1⟩
  | .finishedSnapshot | .missingPremise => ⟨0, 0, 0⟩

theorem act_work (plan : Plan Fact Answer keys) (source : Source Fact facts)
    (cursor : Cursor Fact Answer facts keys snapshot) :
    let out := act plan source cursor
    out.2.work = cursor.work.add out.1.work := by
  by_cases hr : cursor.rightPos < snapshot.right.limit
  · rw [act, ite_eq_left hr]
    cases source.right cursor.rightPos <;> simp [Cursor.work, Work.add, Action.work]
  · rw [act, ite_eq_right hr]
    cases ha : cursor.active with
    | row left head tail => simp [Cursor.work, Work.add, Action.work]
    | empty =>
      by_cases hl : cursor.leftPos < snapshot.left.limit
      · cases source.left cursor.leftPos <;> simp [hl, Cursor.work, Work.add, Action.work]
      · simp [hl, Cursor.work, Work.add, Action.work]

abbrev tick (plan : Plan Fact Answer keys) (s : ProducerStreams.Store Fact facts producers)
    (cursor : Cursor Fact Answer facts keys snapshot) :
    Action × Cursor Fact Answer facts keys snapshot :=
  act plan (storeSource s snapshot) cursor

def run (plan : Plan Fact Answer keys) (source : Source Fact facts)
    (cursor : Cursor Fact Answer facts keys snapshot) : Nat → Cursor Fact Answer facts keys snapshot
  | 0 => cursor
  | n + 1 => run plan source (act plan source cursor).2 n

theorem act_congr (plan : Plan Fact Answer keys) {a b : Source Fact facts}
    (h : a.Agrees snapshot b) (cursor : Cursor Fact Answer facts keys snapshot) :
    act plan a cursor = act plan b cursor := by
  unfold act
  split
  · rename_i hr
    rw [h.2 _ hr]
  · cases cursor.active <;> simp
    split
    · rename_i hl
      rw [h.1 _ hl]
    · rfl

theorem run_congr (plan : Plan Fact Answer keys) {a b : Source Fact facts}
    (h : a.Agrees snapshot b) (cursor : Cursor Fact Answer facts keys snapshot) (n : Nat) :
    run plan a cursor n = run plan b cursor n := by
  induction n generalizing cursor with
  | zero => rfl
  | succ n ih => rw [run, run, act_congr plan h, ih]

private def future (plan : Plan Fact Answer keys) (left right : List (Entry Fact facts))
    (cursor : Cursor Fact Answer facts keys snapshot) : List (Attempt Answer facts) :=
  cursor.active.attempts plan ++ expected plan (left.drop cursor.leftPos) right

/-- The reader positions respect their limits, each indexed row names exactly
the right entries read so far, and past plus pending attempts form the
complete ordered finite join. -/
structure Valid (plan : Plan Fact Answer keys) (left right : List (Entry Fact facts))
    (cursor : Cursor Fact Answer facts keys snapshot) : Prop where
  leftBound : cursor.leftPos ≤ left.length
  rightBound : cursor.rightPos ≤ right.length
  rows : ∀ key, cursor.rightIndex.get key = rightRow plan (right.take cursor.rightPos) key
  ledger : cursor.reports ++ future plan left right cursor = expected plan left right

theorem start_valid (plan : Plan Fact Answer keys) (left right : List (Entry Fact facts)) :
    Valid plan left right (Cursor.start snapshot) := by
  exact ⟨Nat.zero_le _, Nat.zero_le _, fun _ => by simp [Cursor.start, rightRow, Vector.get], rfl⟩

def todo (plan : Plan Fact Answer keys) (left right : List (Entry Fact facts))
    (cursor : Cursor Fact Answer facts keys snapshot) : Nat :=
  (right.length - cursor.rightPos) + (left.length - cursor.leftPos) +
    (future plan left right cursor).length

@[simp] theorem todo_start (plan : Plan Fact Answer keys) (left right : List (Entry Fact facts)) :
    todo plan left right (Cursor.start snapshot) = right.length + left.length +
      (expected plan left right).length := by
  simp [todo, Cursor.start, future, Pending.attempts]

private theorem rows_add (plan : Plan Fact Answer keys) (right : List (Entry Fact facts))
    (index : Vector (List (Entry Fact facts)) keys) {pos : Nat} (h : pos < right.length)
    (hi : ∀ key, index.get key = rightRow plan (right.take pos) key) (key : Fin keys) :
    let entry := right[pos]
    let row := plan.rightKey entry.2
    (index.set row.val (entry :: index.get row) row.isLt).get key =
      rightRow plan (right.take (pos + 1)) key := by
  dsimp only
  rw [List.take_succ_eq_append_getElem h]
  simp only [rightRow, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.filter_cons]
  let row := plan.rightKey right[pos].2
  change (index.set row.val (right[pos] :: index.get row) row.isLt)[key.val] =
    if row == key then right[pos] :: rightRow plan (right.take pos) key
    else rightRow plan (right.take pos) key
  by_cases eq : row = key
  · subst key
    rw [Vector.getElem_set_self, hi]
    simp
  · have hne : row.val ≠ key.val := fun e => eq (Fin.ext e)
    rw [Vector.getElem_set_ne _ _ hne]
    simpa [eq, Vector.get] using hi key

private theorem act_list_spec (plan : Plan Fact Answer keys)
    (left right : List (Entry Fact facts))
    (hl : left.length = snapshot.left.limit) (hr : right.length = snapshot.right.limit)
    (cursor : Cursor Fact Answer facts keys snapshot) (h : Valid plan left right cursor) :
    let out := act plan (listSource left right) cursor
    Valid plan left right out.2 ∧
      ((out.1 = .finishedSnapshot ∧ out.2 = cursor ∧ todo plan left right cursor = 0) ∨
        (out.1 ≠ .finishedSnapshot ∧ out.1 ≠ .missingPremise ∧
          todo plan left right out.2 + 1 = todo plan left right cursor)) := by
  by_cases hright : cursor.rightPos < snapshot.right.limit
  · have hin : cursor.rightPos < right.length := by rwa [hr]
    have hget : right[cursor.rightPos]? = some right[cursor.rightPos] :=
      List.getElem?_eq_getElem hin
    simp only [act, hright, ite_true, listSource, hget]
    refine ⟨⟨h.leftBound, by change cursor.rightPos + 1 ≤ right.length; omega, rows_add plan right _ hin h.rows, h.ledger⟩, .inr ⟨by decide,
      by decide, ?_⟩⟩
    simp only [todo, future]
    omega
  · have hrEq : cursor.rightPos = right.length := by have := h.rightBound; omega
    cases ha : cursor.active with
    | row entry head tail =>
      simp only [act, hright, ite_false, ha]
      refine ⟨⟨h.leftBound, h.rightBound, h.rows, ?_⟩, .inr ⟨by decide, by decide, ?_⟩⟩
      · simp only [future, Pending.attempts_load]
        simpa [Cursor.reports, future, ha, Pending.attempts, List.append_assoc] using h.ledger
      · simp only [todo, future, Pending.attempts_load]
        simp only [ha, Pending.attempts, List.map_cons, List.cons_append, List.length_cons]
        omega
    | empty =>
      by_cases hleft : cursor.leftPos < snapshot.left.limit
      · have hin : cursor.leftPos < left.length := by rwa [hl]
        have hget : left[cursor.leftPos]? = some left[cursor.leftPos] :=
          List.getElem?_eq_getElem hin
        have hrow := h.rows (plan.leftKey left[cursor.leftPos].2)
        rw [hrEq, List.take_length] at hrow
        have he :
            expected plan (left.drop cursor.leftPos) right =
              (cursor.rightIndex.get (plan.leftKey left[cursor.leftPos].2)).map
                (plan.attempt left[cursor.leftPos]) ++ expected plan (left.drop (cursor.leftPos + 1)) right := by
          rw [List.drop_eq_getElem_cons hin]
          simp only [expected, List.flatMap_cons, hrow]
        simp only [act, hright, ite_false, ha, hleft, ite_true, listSource, hget]
        refine ⟨⟨by change cursor.leftPos + 1 ≤ left.length; omega, h.rightBound, h.rows, ?_⟩, .inr ⟨by decide, by decide, ?_⟩⟩
        · simp only [future, Pending.attempts_load]
          simpa only [Cursor.reports, future, ha, Pending.attempts, List.nil_append, he] using h.ledger
        · simp only [todo, future, Pending.attempts_load]
          simp only [ha, Pending.attempts, List.nil_append, he]
          omega
      · have hdrop : left.drop cursor.leftPos = [] := by apply List.drop_eq_nil_of_le; omega
        simp only [act, hright, ite_false, ha, hleft]
        refine ⟨h, .inl ⟨trivial, trivial, ?_⟩⟩
        have hbound := h.leftBound
        simp [todo, future, ha, hdrop, hrEq, expected, Pending.attempts]
        omega

theorem tick_spec (plan : Plan Fact Answer keys) (s : ProducerStreams.Store Fact facts producers)
    (hs : Fits s snapshot) (cursor : Cursor Fact Answer facts keys snapshot)
    (h : Valid plan (selected s snapshot.left) (selected s snapshot.right) cursor) :
    let left := selected s snapshot.left
    let right := selected s snapshot.right
    let out := tick plan s cursor
    Valid plan left right out.2 ∧
      ((out.1 = .finishedSnapshot ∧ out.2 = cursor ∧ todo plan left right cursor = 0) ∨
        (out.1 ≠ .finishedSnapshot ∧ out.1 ≠ .missingPremise ∧
          todo plan left right out.2 + 1 = todo plan left right cursor)) := by
  simp only [tick]
  rw [act_congr plan (store_agrees_selected s snapshot) cursor]
  exact act_list_spec plan _ _ (selected_length s _ hs.1) (selected_length s _ hs.2) cursor h

theorem run_list_spec (plan : Plan Fact Answer keys)
    (left right : List (Entry Fact facts))
    (hl : left.length = snapshot.left.limit) (hr : right.length = snapshot.right.limit)
    (cursor : Cursor Fact Answer facts keys snapshot) (h : Valid plan left right cursor) (n : Nat) :
    let next := run plan (listSource left right) cursor n
    Valid plan left right next ∧ todo plan left right next = todo plan left right cursor - n := by
  induction n generalizing cursor with
  | zero => exact ⟨h, by simp [run]⟩
  | succ n ih =>
    obtain ⟨hn, hstep⟩ := act_list_spec plan left right hl hr cursor h
    rw [run]
    obtain ⟨hv, he⟩ := ih _ hn
    refine ⟨hv, ?_⟩
    rcases hstep with ⟨_, hs, hz⟩ | ⟨_, _, hs⟩
    · rw [he, hs, hz]
      simp
    · omega

theorem run_spec (plan : Plan Fact Answer keys) (s : ProducerStreams.Store Fact facts producers)
    (hs : Fits s snapshot) (cursor : Cursor Fact Answer facts keys snapshot)
    (h : Valid plan (selected s snapshot.left) (selected s snapshot.right) cursor) (n : Nat) :
    let left := selected s snapshot.left
    let right := selected s snapshot.right
    let next := run plan (storeSource s snapshot) cursor n
    Valid plan left right next ∧ todo plan left right next = todo plan left right cursor - n := by
  rw [run_congr plan (store_agrees_selected s snapshot) cursor n]
  exact run_list_spec plan _ _ (selected_length s _ hs.1) (selected_length s _ hs.2) cursor h n

theorem Valid.prefix_reports {plan : Plan Fact Answer keys} {left right : List (Entry Fact facts)}
    {cursor : Cursor Fact Answer facts keys snapshot} (h : Valid plan left right cursor) :
    cursor.reports <+: expected plan left right :=
  ⟨future plan left right cursor, h.ledger⟩

theorem Valid.report_sound {plan : Plan Fact Answer keys} {left right : List (Entry Fact facts)}
    {cursor : Cursor Fact Answer facts keys snapshot} (h : Valid plan left right cursor)
    {attempt : Attempt Answer facts} (ha : attempt ∈ cursor.reports) :
    ∃ l ∈ left, ∃ r ∈ right, plan.rightKey r.2 = plan.leftKey l.2 ∧ plan.attempt l r = attempt := by
  have hem := h.prefix_reports.subset ha
  simpa [expected, rightRow, and_assoc] using hem

theorem Valid.answer_sound {plan : Plan Fact Answer keys} {left right : List (Entry Fact facts)}
    {cursor : Cursor Fact Answer facts keys snapshot} (h : Valid plan left right cursor)
    {answer : Answer} (ha : answer ∈ cursor.answers) :
    ∃ l ∈ left, ∃ r ∈ right, plan.rightKey r.2 = plan.leftKey l.2 ∧
      plan.combine l.2 r.2 = some answer := by
  obtain ⟨attempt, hp, he⟩ := List.mem_filterMap.mp ha
  obtain ⟨l, hl, r, hr, hk, rfl⟩ := h.report_sound hp
  exact ⟨l, hl, r, hr, hk, he⟩

theorem Valid.done_iff {plan : Plan Fact Answer keys} {left right : List (Entry Fact facts)}
    {cursor : Cursor Fact Answer facts keys snapshot}
    (h : Valid plan left right cursor) (hl : left.length = snapshot.left.limit)
    (hr : right.length = snapshot.right.limit) :
    cursor.complete = true ↔ todo plan left right cursor = 0 := by
  have hleft := h.leftBound
  have hright := h.rightBound
  cases ha : cursor.active with
  | empty =>
    constructor
    · intro hd
      simp [Cursor.complete, ha, ← hl, ← hr] at hd
      simp [todo, future, ha, hd.1, hd.2, List.drop_length, Pending.attempts, expected]
    · intro hd
      unfold todo at hd
      have hle : cursor.leftPos = left.length := by omega
      have hre : cursor.rightPos = right.length := by omega
      simp [Cursor.complete, ha, hle, hre, hl, hr]
  | row entry head tail =>
    simp [Cursor.complete, todo, future, ha, Pending.attempts]

theorem Valid.complete_reports {plan : Plan Fact Answer keys} {left right : List (Entry Fact facts)}
    {cursor : Cursor Fact Answer facts keys snapshot}
    (h : Valid plan left right cursor) (hl : left.length = snapshot.left.limit)
    (hr : right.length = snapshot.right.limit) (hd : cursor.complete = true) :
    cursor.reports = expected plan left right := by
  have hn := (h.done_iff hl hr).mp hd
  unfold todo at hn
  have hi : (future plan left right cursor).length = 0 := by omega
  have he : future plan left right cursor = [] := List.length_eq_zero_iff.mp hi
  simpa [he] using h.ledger

/-- One visit reads one right entry, reads one left entry, or tries a
candidate from the selected row. Failed combinations also consume visits. -/
theorem run_from_start (plan : Plan Fact Answer keys) (s : ProducerStreams.Store Fact facts producers)
    (hs : Fits s snapshot) (fuel : Nat) :
    let left := selected s snapshot.left
    let right := selected s snapshot.right
    let cursor := run plan (storeSource s snapshot) (Cursor.start snapshot) fuel
    Valid plan left right cursor ∧
      (cursor.complete = true ↔ right.length + left.length + (expected plan left right).length ≤ fuel) := by
  obtain ⟨hv, ht⟩ := run_spec plan s hs (Cursor.start snapshot) (start_valid plan _ _) fuel
  dsimp only
  refine ⟨hv, ?_⟩
  rw [hv.done_iff (selected_length s _ hs.1) (selected_length s _ hs.2), ht, todo_start]
  exact Nat.sub_eq_zero_iff_le

/-- At completion the per-side read counts reach exactly their captured
limits. The candidate count includes failed combinations and has no
cartesian scans over unrelated index rows. -/
theorem complete_work (plan : Plan Fact Answer keys) (s : ProducerStreams.Store Fact facts producers)
    (hs : Fits s snapshot) (fuel : Nat)
    (h : (run plan (storeSource s snapshot) (Cursor.start snapshot) fuel).complete = true) :
    let left := selected s snapshot.left
    let right := selected s snapshot.right
    let cursor := run plan (storeSource s snapshot) (Cursor.start snapshot) fuel
    cursor.rightPos = snapshot.right.limit ∧ cursor.leftPos = snapshot.left.limit ∧
      cursor.reports = expected plan left right := by
  have ha := (run_from_start plan s hs fuel).1
  have he := ha.complete_reports (selected_length s _ hs.1) (selected_length s _ hs.2) h
  generalize run plan (storeSource s snapshot) (Cursor.start snapshot) fuel = cursor at h he
  simp only [Cursor.complete, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.2, h.1.1, he⟩

theorem Source.Agrees.refl (snapshot : Snapshot producers) (source : Source Fact facts) :
    source.Agrees snapshot source :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem Source.Agrees.symm {a b : Source Fact facts} (h : a.Agrees snapshot b) :
    b.Agrees snapshot a :=
  ⟨fun i hi => (h.1 i hi).symm, fun i hi => (h.2 i hi).symm⟩

theorem Source.Agrees.trans {a b c : Source Fact facts} (h : a.Agrees snapshot b)
    (h' : b.Agrees snapshot c) : a.Agrees snapshot c :=
  ⟨fun i hi => (h.1 i hi).trans (h'.1 i hi), fun i hi => (h.2 i hi).trans (h'.2 i hi)⟩

/-- Later configurations preserve both the captured identities and all
reads within the selected lengths. Catalog equality keeps the identifiers
in reports resolvable after payload reclamation. -/
structure Retains (snapshot : Snapshot producers)
    (before after : ProducerStreams.Store Fact facts producers) : Prop where
  fits : Fits after snapshot
  sameCatalog : before.catalog = after.catalog
  samePrefix : (storeSource before snapshot).Agrees snapshot (storeSource after snapshot)

theorem Retains.refl {s : ProducerStreams.Store Fact facts producers} (h : Fits s snapshot) :
    Retains snapshot s s :=
  ⟨h, rfl, Source.Agrees.refl _ _⟩

theorem Retains.trans {a b c : ProducerStreams.Store Fact facts producers}
    (h : Retains snapshot a b) (h' : Retains snapshot b c) : Retains snapshot a c :=
  ⟨h'.fits, h.sameCatalog.trans h'.sameCatalog, h.samePrefix.trans h'.samePrefix⟩

private theorem publish_length_mono (s : ProducerStreams.Store Fact facts producers)
    (p q : Fin producers) (id : FactId facts) :
    (s.stream q).length ≤ ((s.publish p id).stream q).length := by
  by_cases h : q = p
  · subst q
    rw [← Stream.history_size ((s.publish p id).stream p) (s.publish p id).catalog,
      ProducerStreams.Store.history_publish, Array.size_push, Stream.history_size]
    exact Nat.le_succ _
  · rw [ProducerStreams.Store.stream_publish_other s h id]

private theorem peek_publish (s : ProducerStreams.Store Fact facts producers) (p q : Fin producers)
    (id : FactId facts) (pos : Nat) (hpos : pos < (s.stream q).length) :
    peek (s.publish p id) q pos = peek s q pos := by
  rw [peek_history, peek_history]
  by_cases h : q = p
  · subst q
    rw [ProducerStreams.Store.history_publish]
    have hsize : pos < ((s.stream p).history s.catalog).size := by rwa [Stream.history_size]
    rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt hsize)]
  · rw [ProducerStreams.Store.stream_publish_other s h id]
    rfl

theorem retains_publish {s : ProducerStreams.Store Fact facts producers} (h : Fits s snapshot)
    (p : Fin producers) (id : FactId facts) : Retains snapshot s (s.publish p id) := by
  refine ⟨⟨h.1.trans (publish_length_mono s p _ id), h.2.trans (publish_length_mono s p _ id)⟩,
    rfl, ?_⟩
  exact ⟨fun i hi => (peek_publish s p _ id i (hi.trans_le h.1)).symm,
    fun i hi => (peek_publish s p _ id i (hi.trans_le h.2)).symm⟩

private theorem reclaim_length {s : ProducerStreams.Store Fact facts producers} (h : s.Valid)
    (p q : Fin producers) (count : Nat) :
    ((s.reclaim p count).stream q).length = (s.stream q).length := by
  have he := congrArg Array.size (ProducerStreams.Store.history_reclaim h p q count)
  simpa using he

theorem retains_reclaim {s : ProducerStreams.Store Fact facts producers}
    (h : Fits s snapshot) (hv : s.Valid) (p : Fin producers) (count : Nat) :
    Retains snapshot s (s.reclaim p count) := by
  refine ⟨⟨by rw [reclaim_length hv]; exact h.1, by rw [reclaim_length hv]; exact h.2⟩, rfl, ?_⟩
  constructor
  · intro i hi
    simp only [storeSource, peek_history, ProducerStreams.Store.history_reclaim hv]
  · intro i hi
    simp only [storeSource, peek_history, ProducerStreams.Store.history_reclaim hv]

theorem Retains.tick_eq {before after : ProducerStreams.Store Fact facts producers}
    (h : Retains snapshot before after) (plan : Plan Fact Answer keys)
    (cursor : Cursor Fact Answer facts keys snapshot) :
    tick plan before cursor = tick plan after cursor :=
  act_congr plan h.samePrefix cursor

theorem Retains.run_eq {before after : ProducerStreams.Store Fact facts producers}
    (h : Retains snapshot before after) (plan : Plan Fact Answer keys)
    (cursor : Cursor Fact Answer facts keys snapshot) (fuel : Nat) :
    run plan (storeSource before snapshot) cursor fuel =
      run plan (storeSource after snapshot) cursor fuel :=
  run_congr plan h.samePrefix cursor fuel

theorem Retains.selected_eq {before after : ProducerStreams.Store Fact facts producers}
    (h : Retains snapshot before after) (hfits : Fits before snapshot) :
    selected before snapshot.left = selected after snapshot.left ∧
      selected before snapshot.right = selected after snapshot.right := by
  constructor
  · apply List.ext_getElem
    · rw [selected_length before _ hfits.1, selected_length after _ h.fits.1]
    · intro i hi₁ hi₂
      have hi : i < snapshot.left.limit := by simpa [selected_length before _ hfits.1] using hi₁
      have he := (store_agrees_selected before snapshot).symm.trans
        (h.samePrefix.trans (store_agrees_selected after snapshot))
      have hx := he.1 i hi
      change (selected before snapshot.left)[i]? = (selected after snapshot.left)[i]? at hx
      rw [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] at hx
      exact Option.some.inj hx
  · apply List.ext_getElem
    · rw [selected_length before _ hfits.2, selected_length after _ h.fits.2]
    · intro i hi₁ hi₂
      have hi : i < snapshot.right.limit := by simpa [selected_length before _ hfits.2] using hi₁
      have he := (store_agrees_selected before snapshot).symm.trans
        (h.samePrefix.trans (store_agrees_selected after snapshot))
      have hx := he.2 i hi
      change (selected before snapshot.right)[i]? = (selected after snapshot.right)[i]? at hx
      rw [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] at hx
      exact Option.some.inj hx

theorem selected_resolves {s : ProducerStreams.Store Fact facts producers}
    (hs : s.Valid) (range : Prefix producers) {entry : Entry Fact facts}
    (h : entry ∈ selected s range) : resolve s.catalog entry.1 = entry := by
  apply Stream.history_resolves (hs range.producer)
  exact Array.mem_toList_iff.mp (List.mem_of_mem_take h)

/-- An audited attempt retains stable IDs, including when those IDs
identify payloads replayed from the reclaimed part of a producer history. -/
theorem run_attempt_resolves (plan : Plan Fact Answer keys) (s : ProducerStreams.Store Fact facts producers)
    (h : Fits s snapshot) (hv : s.Valid) (fuel : Nat)
    {attempt : Attempt Answer facts}
    (ha : attempt ∈ (run plan (storeSource s snapshot) (Cursor.start snapshot) fuel).reports) :
    ∃ l ∈ selected s snapshot.left, ∃ r ∈ selected s snapshot.right,
      plan.rightKey r.2 = plan.leftKey l.2 ∧ plan.attempt l r = attempt ∧
      resolve s.catalog attempt.left = l ∧ resolve s.catalog attempt.right = r := by
  obtain ⟨l, hl, r, hr, hk, rfl⟩ := (run_from_start plan s h fuel).1.report_sound ha
  exact ⟨l, hl, r, hr, hk, rfl, selected_resolves hv _ hl, selected_resolves hv _ hr⟩

/-- Serve the snapshot in its reserved slots while the store changes
independently. Every skipped slot leaves the continuation untouched. -/
def service (plan : Plan Fact Answer keys) (stores : Nat → ProducerStreams.Store Fact facts producers) :
    Nat → Cursor Fact Answer facts keys snapshot → Nat → Cursor Fact Answer facts keys snapshot
  | _, cursor, 0 => cursor
  | slot, cursor, fuel + 1 =>
    if (Portfolio.select slot).1 = 0 then
      service plan stores (slot + 1) (tick plan (stores slot) cursor).2 fuel
    else service plan stores (slot + 1) cursor fuel

theorem service_eq_reserved (plan : Plan Fact Answer keys)
    (stores : Nat → ProducerStreams.Store Fact facts producers)
    (initial : ProducerStreams.Store Fact facts producers)
    (h : ∀ slot, Retains snapshot initial (stores slot))
    (slot fuel : Nat) (cursor : Cursor Fact Answer facts keys snapshot) :
    service plan stores slot cursor fuel =
      run plan (storeSource initial snapshot) cursor (RequiredSchedule.requiredVisits slot fuel) := by
  induction fuel generalizing slot cursor with
  | zero => rfl
  | succ fuel ih =>
    rw [service, RequiredSchedule.requiredVisits]
    change _ =
      run plan (storeSource initial snapshot) cursor
        ((if (Portfolio.select slot).1 = 0 then 1 else 0) +
          RequiredSchedule.requiredVisits (slot + 1) fuel)
    split
    · rw [Nat.one_add, run, ← (h slot).tick_eq plan cursor, ih]
    · rw [Nat.zero_add, ih]

theorem service_completes (plan : Plan Fact Answer keys)
    (stores : Nat → ProducerStreams.Store Fact facts producers)
    (initial : ProducerStreams.Store Fact facts producers) (hi : Fits initial snapshot)
    (h : ∀ slot, Retains snapshot initial (stores slot)) :
    let left := selected initial snapshot.left
    let right := selected initial snapshot.right
    let visits := right.length + left.length + (expected plan left right).length
    let cursor := service plan stores 0 (Cursor.start snapshot) (2 * visits)
    cursor.complete = true ∧ cursor.reports = expected plan left right := by
  dsimp only
  rw [service_eq_reserved plan stores initial h, RequiredSchedule.requiredVisits_even]
  have hf := run_from_start plan initial hi
    ((selected initial snapshot.right).length + (selected initial snapshot.left).length +
      (expected plan (selected initial snapshot.left) (selected initial snapshot.right)).length)
  have hd := hf.2.mpr (Nat.le_refl _)
  exact ⟨hd, hf.1.complete_reports (selected_length initial _ hi.1)
    (selected_length initial _ hi.2) hd⟩

theorem mem_expected_iff (plan : Plan Fact Answer keys) (left right : List (Entry Fact facts))
    (attempt : Attempt Answer facts) :
    attempt ∈ expected plan left right ↔
      ∃ l ∈ left, ∃ r ∈ right, plan.rightKey r.2 = plan.leftKey l.2 ∧ plan.attempt l r = attempt := by
  simp [expected, rightRow, and_assoc]

theorem mem_answers_iff (plan : Plan Fact Answer keys) (left right : List (Entry Fact facts))
    (answer : Answer) :
    answer ∈ (expected plan left right).filterMap Attempt.result ↔
      ∃ l ∈ left, ∃ r ∈ right, plan.rightKey r.2 = plan.leftKey l.2 ∧
        plan.combine l.2 r.2 = some answer := by
  constructor
  · intro h
    obtain ⟨attempt, ha, hh⟩ := List.mem_filterMap.mp h
    obtain ⟨l, hl, r, hr, hk, rfl⟩ := (mem_expected_iff plan left right attempt).mp ha
    exact ⟨l, hl, r, hr, hk, hh⟩
  · rintro ⟨l, hl, r, hr, hk, ha⟩
    refine List.mem_filterMap.mpr ⟨plan.attempt l r, ?_, ha⟩
    exact (mem_expected_iff plan left right _).mpr ⟨l, hl, r, hr, hk, rfl⟩

abbrev Edge (keys : Nat) := Fin keys × Fin keys

def composition (keys : Nat) : Plan (Edge keys) (Edge keys) keys :=
  ⟨Prod.snd, Prod.fst, fun left right => some (left.1, right.2)⟩

theorem composition_answers_exact (left right : List (Entry (Edge keys) facts)) (x z : Fin keys) :
    (x, z) ∈ (expected (composition keys) left right).filterMap Attempt.result ↔
      ∃ y, (∃ l ∈ left, l.2 = (x, y)) ∧ (∃ r ∈ right, r.2 = (y, z)) := by
  rw [mem_answers_iff]
  constructor
  · rintro ⟨l, hl, r, hr, hk, ha⟩
    change r.2.1 = l.2.2 at hk
    have hp : (l.2.1, r.2.2) = (x, z) := Option.some.inj ha
    obtain ⟨hx, hz⟩ := Prod.mk.inj hp
    exact ⟨l.2.2, ⟨l, hl, Prod.ext hx rfl⟩, ⟨r, hr, Prod.ext hk hz⟩⟩
  · rintro ⟨y, ⟨l, hl, hle⟩, ⟨r, hr, hre⟩⟩
    exact ⟨l, hl, r, hr, by simp [composition, hle, hre], by simp [composition, hle, hre]⟩

/-- Reading the unrestricted current contents uses both full producer
lengths. Later publications can be captured separately. -/
def allCurrent (s : ProducerStreams.Store Fact facts producers) (left right : Fin producers) :
    Snapshot producers :=
  ⟨⟨left, (s.stream left).length⟩, ⟨right, (s.stream right).length⟩⟩

theorem allCurrent_fits (s : ProducerStreams.Store Fact facts producers) (left right : Fin producers) :
    Fits s (allCurrent s left right) :=
  ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem allCurrent_selected (s : ProducerStreams.Store Fact facts producers) (left right : Fin producers) :
    selected s (allCurrent s left right).left = ((s.stream left).history s.catalog).toList ∧
      selected s (allCurrent s left right).right = ((s.stream right).history s.catalog).toList := by
  have h (producer : Fin producers) :
      selected s ⟨producer, (s.stream producer).length⟩ =
        ((s.stream producer).history s.catalog).toList := by
    unfold selected
    apply List.take_of_length_le
    simp
  exact ⟨h left, h right⟩

theorem allCurrent_completes (plan : Plan Fact Answer keys)
    (s : ProducerStreams.Store Fact facts producers) (p q : Fin producers) :
    ∃ fuel, let selection := allCurrent s p q
      let cursor := run plan (storeSource s selection) (Cursor.start selection) fuel
      cursor.complete = true ∧ cursor.reports =
        expected plan ((s.stream p).history s.catalog).toList ((s.stream q).history s.catalog).toList := by
  let selection := allCurrent s p q
  let left := selected s selection.left
  let right := selected s selection.right
  refine ⟨right.length + left.length + (expected plan left right).length, ?_⟩
  have hi := allCurrent_fits s p q
  have hv := run_from_start plan s hi (right.length + left.length + (expected plan left right).length)
  have hd := hv.2.mpr (Nat.le_refl _)
  refine ⟨hd, ?_⟩
  have he := (complete_work plan s hi _ hd).2.2
  obtain ⟨hl, hr⟩ := allCurrent_selected s p q
  rwa [hl, hr] at he

theorem selected_answer_sound_full (plan : Plan Fact Answer keys)
    (s : ProducerStreams.Store Fact facts producers)
    (h : Fits s snapshot) (fuel : Nat) {answer : Answer}
    (ha : answer ∈ (run plan (storeSource s snapshot) (Cursor.start snapshot) fuel).answers) :
    let full := allCurrent s snapshot.left.producer snapshot.right.producer
    answer ∈ (expected plan (selected s full.left) (selected s full.right)).filterMap Attempt.result := by
  obtain ⟨l, hl, r, hr, hk, he⟩ := (run_from_start plan s h fuel).1.answer_sound ha
  apply (mem_answers_iff plan _ _ answer).mpr
  have hfull := allCurrent_selected s snapshot.left.producer snapshot.right.producer
  rw [hfull.1, hfull.2]
  exact ⟨l, List.mem_of_mem_take hl, r, List.mem_of_mem_take hr, hk, he⟩

theorem Retains.answer_in_full {before after : ProducerStreams.Store Fact facts producers}
    (h : Retains snapshot before after) (plan : Plan Fact Answer keys) (fuel : Nat)
    {answer : Answer}
    (ha : answer ∈ (run plan (storeSource before snapshot) (Cursor.start snapshot) fuel).answers) :
    let full := allCurrent after snapshot.left.producer snapshot.right.producer
    answer ∈ (expected plan (selected after full.left) (selected after full.right)).filterMap Attempt.result := by
  rw [h.run_eq plan (Cursor.start snapshot) fuel] at ha
  exact selected_answer_sound_full plan after h.fits fuel ha

namespace Regression

private def catalog : Vector (Edge 4) 6 :=
  #v[(0, 1), (2, 3), (1, 2), (3, 0), (1, 3), (0, 0)]

private def initial : ProducerStreams.Store (Edge 4) 6 2 :=
  ((ProducerStreams.Store.empty catalog).publish 0 0).publish 1 2

private def beforeMatch : ProducerStreams.Store (Edge 4) 6 2 :=
  ((ProducerStreams.Store.empty catalog).publish 0 0).publish 1 3

private def grown : ProducerStreams.Store (Edge 4) 6 2 :=
  ((((initial.reclaim 0 1).reclaim 1 1).publish 0 1).publish 1 3).publish 1 4

private def view : Snapshot 2 := capture initial 0 1 1 1

private def suspended : Cursor (Edge 4) (Edge 4) 6 4 view :=
  (tick (composition 4) initial (Cursor.start view)).2

private def results (s : ProducerStreams.Store (Edge 4) 6 2) (selection : Snapshot 2)
    (fuel : Nat) : Bool × List (Edge 4) :=
  let cursor := run (composition 4) (storeSource s selection) (Cursor.start selection) fuel
  (cursor.complete, cursor.answers)

#guard (tick (composition 4) initial (Cursor.start view)).1 = .indexRight
#guard (tick (composition 4) grown suspended).1 = .readLeft

#guard (run (composition 4) (storeSource grown view) suspended 1).answers = []
#guard (run (composition 4) (storeSource grown view) suspended 2).answers = [(0, 2)]
#guard results grown (allCurrent grown 0 1) 8 = (true, [(0, 3), (0, 2), (2, 0)])

private def publications (slot : Nat) : ProducerStreams.Store (Edge 4) 6 2 :=
  if slot = 0 then initial else grown

#guard (service (composition 4) publications 0 (Cursor.start view) 4).complete = false
#guard (service (composition 4) publications 0 (Cursor.start view) 6).answers = [(0, 2)]

private def laterMatch : ProducerStreams.Store (Edge 4) 6 2 :=
  (beforeMatch.publish 1 2).publish 0 1

#guard results laterMatch (capture beforeMatch 0 1 1 1) 2 = (true, [])
#guard results laterMatch (capture beforeMatch 0 0 1 1) 1 = (true, [])
#guard results laterMatch (allCurrent laterMatch 0 1) 6 = (true, [(0, 2), (2, 0)])

private def rejectsCandidate : Plan (Edge 4) (Edge 4) 4 :=
  {composition 4 with combine := fun _ _ => none }

#guard (run rejectsCandidate (storeSource initial view) (Cursor.start view) 2).complete = false
#guard (run rejectsCandidate (storeSource initial view) (Cursor.start view) 3).reports =
  [⟨0, 2, none⟩]

end Regression

end RwLog.Optimized.SnapshotJoin
