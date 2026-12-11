import RwLogVerified.Graded
import RwLog.Optimized.GradeFrontier

/-!
# Refinement of the Rust grade frontier

Rust cursors index immutable right-hand chunks. The exact source grade is a
natural number, even when a pair cannot fit within a machine-word budget.
-/

open Aeneas Aeneas.Std Result

namespace RwLogVerified.GradeFrontier

open rwlog_core RwLog alloc.vec
open scoped List

variable {nm : Option Nat → Sym}

abbrev Proof := grade_frontier.Proof
abbrev Row := grade_frontier.Row
abbrev Attempt := grade_frontier.Attempt
abbrev Queue := grade_frontier.Queue
abbrev Chunk := Vec Proof
abbrev Premise := RwLog.Optimized.GradeFrontier.Premise Span
abbrev Pair := RwLog.Optimized.GradeFrontier.Candidate Span Span
abbrev Outcome := RwLog.Optimized.GradeFrontier.Attempt Span Span Span

/-- A missing machine rank represents an exact sum outside every machine cap. -/
def RankAt (rank : Option Usize) (exactRank : Nat) : Prop :=
  match rank with
  | none => Usize.max < exactRank
  | some v => v.val = exactRank

theorem combine_grade_spec (a b : Usize) :
    grade_frontier.combine_grade a b ⦃ rank => RankAt rank (a.val + b.val) ⦄ := by
  rw [grade_frontier.combine_grade]
  have hmax : core.num.Usize.MAX.val = Usize.max := rfl
  step with Usize.sub_spec (x := core.num.Usize.MAX) (y := b) (by scalar_tac) as ⟨remaining, hr⟩
  split
  · rw [WP.spec_ok]
    show Usize.max < a.val + b.val
    scalar_tac
  · step with Usize.add_spec (x := a) (y := b) (by scalar_tac) as ⟨grade, hgrade⟩
    exact hgrade

theorem within_budget_spec (rank : Option Usize) (budget : Usize) (n : Nat)
    (h : RankAt rank n) :
    grade_frontier.within_budget rank budget ⦃ result => result = decide (n ≤ budget.val) ⦄ := by
  cases rank with
  | none =>
    rw [grade_frontier.within_budget, WP.spec_ok]
    have hmax : budget.val ≤ Usize.max := by scalar_tac
    have hn : ¬ n ≤ budget.val := by unfold RankAt at h; omega
    simp [hn]
  | some rank =>
    rw [grade_frontier.within_budget, WP.spec_ok]
    have e : rank.val = n := h
    change decide (rank.val ≤ budget.val) = _
    rw [e]

/-- Clip only the queue ordering. Ranks above the machine limit remain exact
in the logical source candidate and are never sent to a span operation. -/
def queueRank (n : Nat) : Nat :=
  min n (Usize.max + 1)

theorem no_later_spec (a b : Option Usize) (x y : Nat)
    (ha : RankAt a x) (hb : RankAt b y) :
    grade_frontier.no_later a b ⦃ result =>
      result = decide (queueRank x ≤ queueRank y) ⦄ := by
  rw [grade_frontier.no_later.eq_def]
  cases b with
  | none =>
    rw [WP.spec_ok]
    have hmax : Usize.max + 1 ≤ y := by unfold RankAt at hb; omega
    simp [queueRank, Nat.min_eq_right hmax]
  | some b =>
    have hb' : y = b.val := hb.symm
    refine WP.spec_mono (within_budget_spec a b x ha) ?_
    intro result he
    have hmax : b.val < Usize.max + 1 := by scalar_tac
    have hclip : queueRank x ≤ queueRank y ↔ x ≤ b.val := by
      dsimp [queueRank]
      rw [hb', Nat.min_eq_left (by omega : b.val ≤ Usize.max + 1)]
      omega
    simp [he, hclip]

structure ProofAt (nm : Option Nat → Sym) (s : store.Store) (raw : Proof)
    (p : Premise) : Prop where
  id : raw.id.val = p.id
  grade : raw.grade.val = p.grade
  value : SpanAt nm s.nodes.val raw.value p.value

theorem ProofAt.extends {s s' : store.Store} {raw : Proof} {p : Premise}
    (h : ProofAt nm s raw p) (he : Extends s s') : ProofAt nm s' raw p :=
  ⟨h.id, h.grade, h.value.extends he⟩

def ProofsAt (nm : Option Nat → Sym) (s : store.Store) (raw : List Proof)
    (premises : List Premise) : Prop :=
  List.Forall₂ (ProofAt nm s) raw premises

theorem ProofsAt.extends {s s' : store.Store} {raw : List Proof} {ps : List Premise}
    (h : ProofsAt nm s raw ps) (he : Extends s s') : ProofsAt nm s' raw ps :=
  List.Forall₂.imp (fun _ _ h => h.extends he) h

structure AttemptAt (nm : Option Nat → Sym) (s : store.Store) (raw : Attempt)
    (result : Outcome) : Prop where
  left : raw.left_id.val = result.candidate.1.id
  right : raw.right_id.val = result.candidate.2.id
  grade : raw.grade.val = RwLog.Optimized.GradeFrontier.threshold result.candidate
  result : OptSpanAt nm s.nodes.val raw.result result.result

theorem AttemptAt.extends {s s' : store.Store} {raw : Attempt} {out : Outcome}
    (h : AttemptAt nm s raw out) (he : Extends s s') : AttemptAt nm s' raw out := by
  refine ⟨h.left, h.right, h.grade, ?_⟩
  have hresult := h.result
  rcases raw with ⟨_, _, _, rawResult⟩
  rcases out with ⟨_, expected⟩
  cases rawResult <;> cases expected <;> simp only [OptSpanAt] at hresult ⊢
  exact SpanAt.extends hresult he

def AttemptsAt (nm : Option Nat → Sym) (s : store.Store) (raw : List Attempt)
    (outcomes : List Outcome) : Prop :=
  List.Forall₂ (AttemptAt nm s) raw outcomes

def joinOp : grade_frontier.Join → Span → Span → Option Span
  | .Compose => Span.compose
  | .Meet => Span.meet

def joinCost : grade_frontier.Join → Sym → Span → Span → Nat
  | .Compose => composeCost
  | .Meet => meetCost

abbrev LogicalRow := RwLog.Optimized.GradeFrontier.Row Span Span

/-- A cursor refers to a nonempty suffix of a right chunk, with its head rank
stored using the machine representation. -/
structure RowAt (nm : Option Nat → Sym) (s : store.Store) (chunks : List Chunk)
    (row : Row) (logical : LogicalRow) : Prop where
  left : ProofAt nm s row.left logical.left
  indexed : ∃ chunk, chunks[row.stream.val]? = some chunk ∧
    ProofsAt nm s (chunk.val.drop row.position.val) logical.rights
  rank : RankAt row.next_grade logical.headThreshold
  ordered : logical.Ordered

inductive QueueAt (nm : Option Nat → Sym) (s : store.Store) (chunks : List Chunk) :
    Queue → List LogicalRow → Prop where
  | empty : QueueAt nm s chunks .Empty []
  | entry {row : Row} {logical : LogicalRow} {queue : Queue} {rows : List LogicalRow} :
      RowAt nm s chunks row logical → QueueAt nm s chunks queue rows →
      QueueAt nm s chunks (.Entry row queue) (logical :: rows)

theorem RowAt.extends {s s' : store.Store} {chunks : List Chunk} {row : Row} {r : LogicalRow}
    (h : RowAt nm s chunks row r) (he : Extends s s') : RowAt nm s' chunks row r := by
  obtain ⟨chunk, hindex, hproof⟩ := h.indexed
  exact ⟨h.left.extends he, ⟨chunk, hindex, hproof.extends he⟩, h.rank, h.ordered⟩

theorem QueueAt.extends {s s' : store.Store} {chunks : List Chunk} {queue : Queue}
    {rows : List LogicalRow} (h : QueueAt nm s chunks queue rows) (he : Extends s s') :
    QueueAt nm s' chunks queue rows := by
  induction h with
  | empty => exact .empty
  | entry h _ ih => exact .entry (h.extends he) ih

def QueueOrdered (rows : List LogicalRow) : Prop :=
  rows.Pairwise (fun a b => queueRank a.headThreshold ≤ queueRank b.headThreshold)

theorem insert_spec {s : store.Store} {chunks : List Chunk} {queue : Queue} {rows : List LogicalRow}
    {row : Row} {r : LogicalRow} (hq : QueueAt nm s chunks queue rows)
    (hs : QueueOrdered rows) (hr : RowAt nm s chunks row r) :
    grade_frontier.insert queue row ⦃ out =>
      ∃ next, QueueAt nm s chunks out next ∧ QueueOrdered next ∧ next.Perm (r :: rows) ⦄ := by
  induction hq with
  | empty =>
    rw [grade_frontier.insert, WP.spec_ok]
    exact ⟨[r], .entry hr .empty, by simp [QueueOrdered], .refl _⟩
  | @entry head h tail rs hhead htail ih =>
    rw [grade_frontier.insert]
    step with no_later_spec head.next_grade row.next_grade _ _ hhead.rank hr.rank as ⟨prior, hprior⟩
    by_cases hbefore : queueRank h.headThreshold ≤ queueRank r.headThreshold
    · simp only [hbefore, decide_true] at hprior
      subst prior
      simp only [ite_true]
      have hrest : QueueOrdered rs := hs.tail
      step with ih hrest as ⟨out, inserted, hins, hsorted, hperm⟩
      have hordered : QueueOrdered (h :: inserted) := by
        apply List.Pairwise.cons ?_ hsorted
        intro x hx
        rcases List.mem_cons.mp (hperm.mem_iff.mp hx) with rfl | hm
        · exact hbefore
        · exact List.rel_of_pairwise_cons hs hm
      exact ⟨h :: inserted, .entry hhead hins, hordered,
        (List.Perm.cons h hperm).trans (.swap r h rs)⟩
    · simp only [hbefore, decide_false] at hprior
      subst prior
      simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
      have hle := Nat.le_of_lt (Nat.lt_of_not_ge hbefore)
      have hsorted : QueueOrdered (r :: h :: rs) := by
        apply List.Pairwise.cons ?_ hs
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hle
        · exact hle.trans (List.rel_of_pairwise_cons hs hx)
      exact ⟨r :: h :: rs, .entry hr (.entry hhead htail), hsorted, .refl _⟩

def affordable (cap : Nat) (a b : Premise) : Bool :=
  decide (a.grade + b.grade ≤ cap)

def rowReady (cap : Nat) (left : Premise) (right : List Premise) : List Premise :=
  right.takeWhile (affordable cap left)

def rowWaiting (cap : Nat) (left : Premise) (right : List Premise) : List Premise :=
  right.dropWhile (affordable cap left)

def rowCost (op : grade_frontier.Join) (nil : Sym) (cap : Nat) (left : Premise)
    (right : List Premise) : Nat :=
  ((rowReady cap left right).map fun r => joinCost op nil left.value r.value).sum

@[reducible] private def execJoin (op : grade_frontier.Join) (arena : store.Store) (a b : span.Span) :
    Result (store.Store × Option span.Span) := do
  match op with
  | .Compose =>
    let (out, after) ← span.compose arena a b
    ok (after, out)
  | .Meet =>
    let (out, after) ← span.meet arena a b
    ok (after, out)

private theorem execJoin_spec (hnm : Function.Injective nm) (op : grade_frontier.Join)
    (s : store.Store) {a b : span.Span} {x y : Span} (hi : Inv s)
    (ha : SpanAt nm s.nodes.val a x) (hb : SpanAt nm s.nodes.val b y)
    (hr : Room s (joinCost op (nm none) x y)) :
    execJoin op s a b ⦃ after out =>
      Inv after ∧ Extends s after ∧ OptSpanAt nm after.nodes.val out (joinOp op x y) ∧
      after.ticks.val ≤ s.ticks.val + joinCost op (nm none) x y ⦄ := by
  cases op
  · rw [execJoin]
    step with compose_spec hnm s a b hi ha hb hr as ⟨out, after, hI, he, hAnswer, hT⟩
    exact ⟨hI, he, hAnswer, hT⟩
  · rw [execJoin]
    step with meet_spec hnm s a b hi ha hb hr as ⟨out, after, hI, he, hAnswer, hT⟩
    exact ⟨hI, he, hAnswer, hT⟩

/-- A returned cursor skips exactly the processed prefix. -/
def ResidualAt (row : Row) (left : Premise) (count : Nat) :
    Option Row → List Premise → Prop
  | none, [] => True
  | some next, head :: _ =>
    next.left = row.left ∧ next.stream = row.stream ∧
      next.position.val = row.position.val + count ∧
      RankAt next.next_grade (left.grade + head.grade)
  | _, _ => False

private theorem residual_shift (row : Row) (left : Premise) (count : Nat)
    (pos : Usize) (hp : pos.val = row.position.val + 1) (out : Option Row)
    (pending : List Premise)
    (h : ResidualAt { row with position := pos } left count out pending) :
    ResidualAt row left (count + 1) out pending := by
  cases out <;> cases pending <;> simp only [ResidualAt] at h ⊢
  obtain ⟨hl, hs, hpos, hgrade⟩ := h
  exact ⟨hl, hs, by omega, hgrade⟩

structure ReleasedRow (nm : Option Nat → Sym) (op : grade_frontier.Join) (cap : Nat)
    (s : store.Store) (row : Row) (left : Premise) (right : List Premise)
    (before : Vec Attempt) (out : Option Row × store.Store × Vec Attempt) : Prop where
  inv : Inv out.2.1
  extendsArena : Extends s out.2.1
  attempts : ∃ added, out.2.2.val = before.val ++ added ∧
    AttemptsAt nm out.2.1 added
      (RwLog.Optimized.GradeFrontier.tryCandidates (joinOp op)
        ((rowReady cap left right).map (left, ·)))
  pending : ResidualAt row left (rowReady cap left right).length out.1 (rowWaiting cap left right)
  ticks : out.2.1.ticks.val ≤ s.ticks.val + rowCost op (nm none) cap left right

private theorem empty_row_post (op : grade_frontier.Join) (budget : Usize)
    (s : store.Store) (row : Row) (left : Premise) (attempted : Vec Attempt)
    (hi : Inv s) :
    ReleasedRow nm op budget.val s row left [] attempted (none, s, attempted) :=
  ⟨hi, Extends.refl s, ⟨[], List.append_nil _ |>.symm, .nil⟩, trivial, Nat.le_refl _⟩

private theorem blocked_row_post (op : grade_frontier.Join) (budget : Usize)
    (s : store.Store) (row : Row) (left head : Premise) (tail : List Premise)
    (attempted : Vec Attempt) (rank : Option Usize) (hi : Inv s)
    (hgrade : ¬ left.grade + head.grade ≤ budget.val)
    (hrank : RankAt rank (left.grade + head.grade)) :
    ReleasedRow nm op budget.val s row left (head :: tail) attempted
      (some { row with next_grade := rank }, s, attempted) := by
  have hready : rowReady budget.val left (head :: tail) = [] := by
    simp [rowReady, affordable, hgrade]
  have hwaiting : rowWaiting budget.val left (head :: tail) = head :: tail := by
    simp [rowWaiting, affordable, hgrade]
  refine ⟨hi, Extends.refl s, ?_, ?_, ?_⟩
  · rw [hready]
    exact ⟨[], List.append_nil _ |>.symm, .nil⟩
  · rw [hready, hwaiting]
    exact ⟨rfl, rfl, by simp, hrank⟩
  · simp [rowCost, hready]

/-- The extracted row walker emits exactly one typed outcome for every
admitted premise in the prefix. A failed span operation is not discarded. -/
theorem release_row_spec (hnm : Function.Injective nm) (op : grade_frontier.Join)
    (budget : Usize) (s : store.Store) (row : Row) (rights : Slice Proof)
    (attempted : Vec Attempt) (left : Premise) (right : List Premise)
    (hi : Inv s) (hl : ProofAt nm s row.left left)
    (hr : ProofsAt nm s (rights.val.drop row.position.val) right)
    (hspace : attempted.val.length + (rowReady budget.val left right).length ≤ Usize.max)
    (hroom : Room s (rowCost op (nm none) budget.val left right)) :
    grade_frontier.release_row s op budget row rights attempted ⦃ out =>
      ReleasedRow nm op budget.val s row left right attempted out ⦄ := by
  have hlength := List.Forall₂.length_eq hr
  rw [List.length_drop] at hlength
  rw [grade_frontier.release_row, grade_frontier.release_row_loop, loop]
  simp only [grade_frontier.release_row_loop.body]
  cases right with
  | nil =>
    have hout : ¬ row.position < Slice.len rights := by simp at hlength; scalar_tac
    rw [ite_eq_right hout]
    simp only [bind_ok, WP.spec_ok]
    exact empty_row_post op budget s row left attempted hi
  | cons y ys =>
    have hpos : row.position.val < rights.val.length := by simp at hlength; omega
    have htest : row.position < Slice.len rights := by scalar_tac
    rw [ite_eq_left htest]
    rw [List.drop_eq_getElem_cons hpos] at hr
    obtain ⟨hy, hys⟩ := List.forall₂_cons.mp hr
    step with Slice.index_usize_spec rights row.position hpos as ⟨rawRight, he⟩
    have hy' : ProofAt nm s rawRight y := by rwa [he]
    step with combine_grade_spec row.left.grade rawRight.grade as ⟨rank, hrank⟩
    rw [hl.grade, hy'.grade] at hrank
    cases rank with
    | none =>
      simp only [bind_ok, WP.spec_ok]
      have hover : Usize.max < left.grade + y.grade := hrank
      have hmax : budget.val ≤ Usize.max := by scalar_tac
      exact blocked_row_post op budget s row left y ys attempted none hi (by omega) hrank
    | some joint =>
      dsimp only
      have hgrades : joint.val = left.grade + y.grade := hrank
      by_cases hfit : joint ≤ budget
      · rw [ite_eq_left hfit]
        have hadmit : left.grade + y.grade ≤ budget.val := by scalar_tac
        have hready : rowReady budget.val left (y :: ys) = y :: rowReady budget.val left ys := by
          simp [rowReady, affordable, hadmit]
        have hpending : rowWaiting budget.val left (y :: ys) = rowWaiting budget.val left ys := by
          simp [rowWaiting, affordable, hadmit]
        have hroom' : Room s (joinCost op (nm none) left.value y.value) := hroom.mono (by
          simp [rowCost, hready])
        step with execJoin_spec hnm op s hi hl.value hy'.value hroom'
          as ⟨joinResult, hi', he', hjoined, ht'⟩
        rcases joinResult with ⟨after, joined⟩
        dsimp only at hi' he' hjoined ht' ⊢
        let entry : Attempt := ⟨row.left.id, rawRight.id, joint, joined⟩
        have hcapacity : attempted.val.length < Usize.max := by
          rw [hready] at hspace
          simp only [List.length_cons] at hspace
          omega
        step with Vec.push_spec attempted entry hcapacity as ⟨appended, happended⟩
        have hlimit := Slice.length_ineq rights
        step with Usize.add_spec (x := row.position) (y := 1#usize) (by scalar_tac) as ⟨pos, hpos'⟩
        have hadd : pos.val = row.position.val + 1 := by scalar_tac
        have hspace' : appended.val.length + (rowReady budget.val left ys).length ≤ Usize.max := by
          simp only [hready, List.length_cons] at hspace
          simp only [happended, List.length_append, List.length_cons, List.length_nil]
          omega
        have hroom'' : Room after (rowCost op (nm none) budget.val left ys) := by
          unfold Room at hroom ⊢
          simp only [rowCost, hready, List.map_cons, List.sum_cons] at hroom ⊢
          omega
        have hys' : ProofsAt nm after (rights.val.drop pos.val) ys := by
          rw [hadd]
          exact ProofsAt.extends hys he'
        have hrec := release_row_spec hnm op budget after { row with position := pos } rights
          appended left ys hi' (hl.extends he') hys' hspace' hroom''
        refine WP.spec_mono hrec ?_
        intro out hout
        refine ⟨hout.inv, he'.trans hout.extendsArena, ?_, ?_, ?_⟩
        · obtain ⟨added, e, hadded⟩ := hout.attempts
          refine ⟨entry :: added, ?_, ?_⟩
          · rw [e, happended, List.append_assoc]
            rfl
          · rw [hready]
            apply List.Forall₂.cons ?_ hadded
            exact (show AttemptAt nm after entry
              ⟨(left, y), joinOp op left.value y.value⟩ from
                ⟨hl.id, hy'.id, hgrades, hjoined⟩).extends hout.extendsArena
        · rw [hready, hpending, List.length_cons]
          exact residual_shift row left _ pos hadd _ _ hout.pending
        · have ht := hout.ticks
          simp only [rowCost, hready, List.map_cons, List.sum_cons] at ht ⊢
          omega
      · rw [ite_eq_right hfit]
        simp only [bind_ok, WP.spec_ok]
        have hgrade : ¬ left.grade + y.grade ≤ budget.val := by scalar_tac
        exact blocked_row_post op budget s row left y ys attempted (some joint) hi hgrade hrank
termination_by right.length

abbrev logicalPairs (rows : List LogicalRow) : List Pair :=
  rows.flatMap RwLog.Optimized.GradeFrontier.Row.candidates

def readyPairs (cap : Nat) (rows : List LogicalRow) : List Pair :=
  rows.flatMap fun r => (rowReady cap r.left r.rights).map (r.left, ·)

def waitingPairs (cap : Nat) (rows : List LogicalRow) : List Pair :=
  rows.flatMap fun r => (rowWaiting cap r.left r.rights).map (r.left, ·)

def queueCost (op : grade_frontier.Join) (nil : Sym) (cap : Nat) (rows : List LogicalRow) : Nat :=
  (rows.map fun r => rowCost op nil cap r.left r.rights).sum

private theorem blocked_row_lists (cap : Nat) (r : LogicalRow) (hb : cap < r.headThreshold) :
    rowReady cap r.left r.rights = [] ∧ rowWaiting cap r.left r.rights = r.rights := by
  have hn : ¬ r.left.grade + r.next.grade ≤ cap := Nat.not_le_of_gt hb
  simp [rowReady, rowWaiting, RwLog.Optimized.GradeFrontier.Row.rights, affordable, hn]

private theorem blocked_queue_lists (cap : Usize) (rs : List LogicalRow)
    (hb : ∀ r ∈ rs, cap.val < r.headThreshold) (op : grade_frontier.Join) (nil : Sym) :
    readyPairs cap.val rs = [] ∧ waitingPairs cap.val rs = logicalPairs rs ∧
    queueCost op nil cap.val rs = 0 := by
  induction rs with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons r rs ih =>
    have ⟨he, hw⟩ := blocked_row_lists cap.val r (hb r (List.mem_cons_self ..))
    have ⟨he', hw', hc'⟩ := ih (fun r hr => hb r (List.mem_cons_of_mem _ hr))
    change (rowReady cap.val r.left r.rights).map (r.left, ·) ++ readyPairs cap.val rs = [] ∧
      (rowWaiting cap.val r.left r.rights).map (r.left, ·) ++ waitingPairs cap.val rs =
        r.candidates ++ logicalPairs rs ∧
      rowCost op nil cap.val r.left r.rights + queueCost op nil cap.val rs = 0
    rw [he, he', hw, hw', hc']
    simp [rowCost, he, RwLog.Optimized.GradeFrontier.Row.candidates]

private theorem suffix_map {γ δ : Type} {F : γ → δ → Prop}
    {xs : List γ} {ys : List δ} (h : List.Forall₂ F xs ys) (n : Nat) :
    List.Forall₂ F (xs.drop n) (ys.drop n) := by
  induction h generalizing n with
  | nil => simp
  | cons _ _ ih =>
    cases n with
    | zero => exact List.Forall₂.cons ‹F _ _› ‹List.Forall₂ F _ _›
    | succ k => exact ih k

private theorem cursor_pending {s s' : store.Store} {chunks : List Chunk} {row : Row}
    {r : LogicalRow} (cap : Nat) (h : RowAt nm s chunks row r) (he : Extends s s')
    {pending : Option Row}
    (hr : ResidualAt row r.left (rowReady cap r.left r.rights).length pending
      (rowWaiting cap r.left r.rights)) :
    match pending with
    | none => rowWaiting cap r.left r.rights = []
    | some raw => ∃ rest, RowAt nm s' chunks raw rest ∧
        rest.candidates = (rowWaiting cap r.left r.rights).map (r.left, ·) := by
  cases pending with
  | none =>
    change rowWaiting cap r.left r.rights = []
    cases hb : rowWaiting cap r.left r.rights with
    | nil => rfl
    | cons a tail => simp only [hb, ResidualAt] at hr
  | some raw =>
    change ∃ rest, RowAt nm s' chunks raw rest ∧
      rest.candidates = (rowWaiting cap r.left r.rights).map (r.left, ·)
    cases hw : rowWaiting cap r.left r.rights with
    | nil => simp only [hw, ResidualAt] at hr
    | cons a tail =>
      rw [hw] at hr
      obtain ⟨hleft, hstream, hpos, hgrade⟩ := hr
      let rest : LogicalRow := ⟨r.left, a, tail⟩
      have hrights : rest.rights = rowWaiting cap r.left r.rights := hw.symm
      have hhead : rest.headThreshold = r.left.grade + a.grade := rfl
      obtain ⟨chunk, hindex, hproofs⟩ := h.indexed
      have hsuffix : (r.rights.drop (rowReady cap r.left r.rights).length) =
          rowWaiting cap r.left r.rights := by
        have hap : rowReady cap r.left r.rights ++ rowWaiting cap r.left r.rights = r.rights :=
          List.takeWhile_append_dropWhile
        calc
          _ = (rowReady cap r.left r.rights ++ rowWaiting cap r.left r.rights).drop
              (rowReady cap r.left r.rights).length := congrArg (List.drop _) hap.symm
          _ = _ := List.drop_left
      have hsub : rest.rights <+ r.rights := by
        rw [hrights, ← hsuffix]
        exact List.drop_sublist _ _
      refine ⟨rest, ⟨?_, ?_, by rwa [hhead], List.Pairwise.sublist hsub h.ordered⟩, ?_⟩
      · rw [hleft]
        exact h.left.extends he
      · refine ⟨chunk, by rwa [hstream], ?_⟩
        rw [hpos, ← List.drop_drop, hrights, ← hsuffix]
        exact suffix_map (hproofs.extends he) _
      · rfl

private theorem attempts_append {s : store.Store} {a b : List Attempt}
    {xs ys : List Outcome} (ha : AttemptsAt nm s a xs) (hb : AttemptsAt nm s b ys) :
    AttemptsAt nm s (a ++ b) (xs ++ ys) := by
  induction ha with
  | nil => exact hb
  | cons h _ ih => exact .cons h ih

private theorem attempts_extends {s s' : store.Store} {a : List Attempt}
    {xs : List Outcome} (ha : AttemptsAt nm s a xs) (he : Extends s s') :
    AttemptsAt nm s' a xs :=
  List.Forall₂.imp (fun _ _ h => h.extends he) ha

structure ReleasedQueue (nm : Option Nat → Sym) (op : grade_frontier.Join) (cap : Nat)
    (s : store.Store) (chunks : List Chunk) (rows : List LogicalRow) (before : Vec Attempt)
    (out : Queue × store.Store × Vec Attempt) : Prop where
  inv : Inv out.2.1
  extendsArena : Extends s out.2.1
  attempts : ∃ added, out.2.2.val = before.val ++ added ∧
    AttemptsAt nm out.2.1 added (RwLog.Optimized.GradeFrontier.tryCandidates
      (joinOp op) (readyPairs cap rows))
  pending : ∃ next, QueueAt nm out.2.1 chunks out.1 next ∧ QueueOrdered next ∧
    (logicalPairs next).Perm (waitingPairs cap rows)
  ticks : out.2.1.ticks.val ≤ s.ticks.val + queueCost op (nm none) cap rows

/-- The queue walker attempts exactly the affordable prefixes in the existing
indexed rows and returns an ordered permutation of their untouched suffixes. -/
theorem release_spec (hnm : Function.Injective nm) (op : grade_frontier.Join)
    (budget : Usize) (s : store.Store) (streams : Slice Chunk) (queue : Queue)
    (rows : List LogicalRow) (attempted : Vec Attempt) (hi : Inv s)
    (hq : QueueAt nm s streams.val queue rows) (hs : QueueOrdered rows)
    (hspace : attempted.val.length + (readyPairs budget.val rows).length ≤ Usize.max)
    (hroom : Room s (queueCost op (nm none) budget.val rows)) :
    grade_frontier.release s op budget queue streams attempted ⦃ out =>
      ReleasedQueue nm op budget.val s streams.val rows attempted out ⦄ := by
  cases hq with
  | empty =>
    rw [grade_frontier.release, WP.spec_ok]
    exact ⟨hi, Extends.refl s, ⟨[], List.append_nil _ |>.symm, .nil⟩,
      ⟨[], .empty, .nil, .refl _⟩, Nat.le_refl _⟩
  | @entry raw r tail rs hrow htail =>
    rw [grade_frontier.release]
    step with within_budget_spec raw.next_grade budget r.headThreshold hrow.rank
      as ⟨available, he⟩
    by_cases hb : r.headThreshold ≤ budget.val
    · simp only [hb, decide_true] at he
      subst available
      simp only [ite_true]
      obtain ⟨chunk, hc, hchunk⟩ := hrow.indexed
      obtain ⟨hidx, hlookup⟩ := List.getElem?_eq_some_iff.mp hc
      step with Slice.index_usize_spec streams raw.stream hidx as ⟨found, good⟩
      have hfound : found = chunk := good.trans hlookup
      have htotal : queueCost op (nm none) budget.val (r :: rs) =
          rowCost op (nm none) budget.val r.left r.rights + queueCost op (nm none) budget.val rs := rfl
      have hlen : (readyPairs budget.val (r :: rs)).length =
          (rowReady budget.val r.left r.rights).length + (readyPairs budget.val rs).length := by
        simp only [readyPairs, List.flatMap_cons, List.length_append, List.length_map]
      have hroomRow : Room s (rowCost op (nm none) budget.val r.left r.rights) :=
        hroom.mono (by rw [htotal]; omega)
      have hspaceRow : attempted.val.length + (rowReady budget.val r.left r.rights).length ≤ Usize.max := by
        omega
      have hchunk' : ProofsAt nm s (found.deref.val.drop raw.position.val) r.rights := by
        rw [hfound]
        simpa [Vec.deref] using hchunk
      step with release_row_spec hnm op budget s raw found.deref attempted r.left r.rights
        hi hrow.left hchunk' hspaceRow hroomRow as ⟨pending, s₁, attempted₁, hrowResult⟩
      obtain ⟨extra₁, he₁, hlog₁⟩ := hrowResult.attempts
      have hsize₁ := List.Forall₂.length_eq hlog₁
      have hsize₁' : extra₁.length = (rowReady budget.val r.left r.rights).length := by
        simpa only [RwLog.Optimized.GradeFrontier.tryCandidates, List.length_map] using hsize₁
      have hspaceTail : attempted₁.val.length + (readyPairs budget.val rs).length ≤ Usize.max := by
        rw [he₁, List.length_append, hsize₁']
        omega
      have hroomTail : Room s₁ (queueCost op (nm none) budget.val rs) := by
        have ht := hrowResult.ticks
        change s₁.ticks.val ≤ s.ticks.val + rowCost op (nm none) budget.val r.left r.rights at ht
        unfold Room at hroom ⊢
        rw [htotal] at hroom
        omega
      step with release_spec hnm op budget s₁ streams tail rs attempted₁ hrowResult.inv
        (htail.extends hrowResult.extendsArena) hs.tail hspaceTail hroomTail
        as ⟨rest, s₂, attempted₂, htailResult⟩
      obtain ⟨extra₂, he₂, hlog₂⟩ := htailResult.attempts
      obtain ⟨rs', hrest, hsorted, hwaiting⟩ := htailResult.pending
      have harena := hrowResult.extendsArena.trans htailResult.extendsArena
      have hlog : ∃ added, attempted₂.val = attempted.val ++ added ∧
          AttemptsAt nm s₂ added (RwLog.Optimized.GradeFrontier.tryCandidates
            (joinOp op) (readyPairs budget.val (r :: rs))) := by
        refine ⟨extra₁ ++ extra₂, ?_, ?_⟩
        · rw [he₂, he₁, List.append_assoc]
        · simpa only [readyPairs, List.flatMap_cons,
            RwLog.Optimized.GradeFrontier.tryCandidates, List.map_append] using
            attempts_append (attempts_extends hlog₁ htailResult.extendsArena) hlog₂
      have hcursor := cursor_pending (nm := nm) budget.val hrow harena hrowResult.pending
      have ht : s₂.ticks.val ≤ s.ticks.val + queueCost op (nm none) budget.val (r :: rs) := by
        have ht₁ := hrowResult.ticks
        have ht₂ := htailResult.ticks
        change s₁.ticks.val ≤ s.ticks.val + rowCost op (nm none) budget.val r.left r.rights at ht₁
        change s₂.ticks.val ≤ s₁.ticks.val + queueCost op (nm none) budget.val rs at ht₂
        rw [htotal]
        omega
      cases pending with
      | none =>
        rw [WP.spec_ok]
        refine ⟨htailResult.inv, harena, hlog, ⟨rs', hrest, hsorted, ?_⟩, ht⟩
        change (logicalPairs rs').Perm ((rowWaiting _ r.left r.rights).map (r.left, ·) ++ waitingPairs _ rs)
        change rowWaiting budget.val r.left r.rights = [] at hcursor
        simpa only [hcursor, List.map_nil, List.nil_append] using hwaiting
      | some row =>
        obtain ⟨r', hrow', heq⟩ := hcursor
        step with insert_spec hrest hsorted hrow' as ⟨out, next, hnext, hsorted', hperm⟩
        refine ⟨htailResult.inv, harena, hlog, ⟨next, hnext, hsorted', ?_⟩, ht⟩
        exact (hperm.flatMap_right _).trans (by
          change (r'.candidates ++ logicalPairs rs').Perm
            ((rowWaiting _ r.left r.rights).map (r.left, ·) ++ waitingPairs _ rs)
          rw [heq]
          exact hwaiting.append_left _)
    · simp only [hb, decide_false] at he
      subst available
      simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
      have hmax : budget.val ≤ Usize.max := by scalar_tac
      have hclip : budget.val < queueRank r.headThreshold := by unfold queueRank; omega
      have hblocked : ∀ x ∈ r :: rs, budget.val < x.headThreshold := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · have hordered := List.rel_of_pairwise_cons hs hx
          unfold queueRank at hordered hclip
          omega
      obtain ⟨hready, hwait, hcost⟩ := blocked_queue_lists budget (r :: rs) hblocked op (nm none)
      refine ⟨hi, Extends.refl s, ?_, ⟨r :: rs, .entry hrow htail, hs, ?_⟩, ?_⟩
      · rw [hready]
        exact ⟨[], List.append_nil _ |>.symm, .nil⟩
      · rw [hwait]
      · simp [hcost]
termination_by rows.length

private theorem rowReady_filter (cap : Nat) (left : Premise) (right : List Premise)
    (hs : right.Pairwise (fun a b => a.grade ≤ b.grade)) :
    rowReady cap left right = right.filter (affordable cap left) := by
  induction right with
  | nil => rfl
  | cons x xs ih =>
    unfold rowReady at ih ⊢
    by_cases hx : affordable cap left x
    · rw [List.takeWhile_cons_of_pos hx, List.filter_cons_of_pos hx, ih hs.tail]
    · rw [List.takeWhile_cons_of_neg hx, List.filter_cons_of_neg hx]
      symm
      apply List.filter_eq_nil_iff.mpr
      intro y hy
      have hxy := List.rel_of_pairwise_cons hs hy
      simp only [affordable, decide_eq_true_eq] at hx ⊢
      omega

private theorem rowWaiting_filter (cap : Nat) (left : Premise) (right : List Premise)
    (hs : right.Pairwise (fun a b => a.grade ≤ b.grade)) :
    rowWaiting cap left right = right.filter (fun b => !affordable cap left b) := by
  induction right with
  | nil => rfl
  | cons x xs ih =>
    unfold rowWaiting at ih ⊢
    by_cases hx : affordable cap left x
    · have hn : ¬ (!affordable cap left x) = true := by simp [hx]
      rw [List.dropWhile_cons_of_pos hx,
        List.filter_cons_of_neg (p := fun b : Premise => !affordable cap left b) hn, ih hs.tail]
    · rw [List.dropWhile_cons_of_neg hx]
      symm
      apply List.filter_eq_self.mpr
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · simp [hx]
      · have hxy := List.rel_of_pairwise_cons hs hy
        simp only [affordable, decide_eq_true_eq] at hx
        have hny : ¬ left.grade + y.grade ≤ cap := by omega
        simp [affordable, hny]

theorem QueueAt.ready_filter {s : store.Store} {chunks : List Chunk} {queue : Queue}
    {rows : List LogicalRow} (h : QueueAt nm s chunks queue rows) (cap : Nat) :
    readyPairs cap rows = (logicalPairs rows).filter (RwLog.Optimized.GradeFrontier.admitted cap) := by
  induction h with
  | empty => rfl
  | @entry raw r rest rs hr hrest ih =>
    change (rowReady cap r.left r.rights).map (r.left, ·) ++ readyPairs cap rs =
      (r.candidates ++ logicalPairs rs).filter (RwLog.Optimized.GradeFrontier.admitted cap)
    rw [rowReady_filter cap r.left r.rights hr.ordered, ih, List.filter_append]
    simp only [RwLog.Optimized.GradeFrontier.Row.candidates, List.filter_map]
    rfl

theorem QueueAt.waiting_filter {s : store.Store} {chunks : List Chunk} {queue : Queue}
    {rows : List LogicalRow} (h : QueueAt nm s chunks queue rows) (cap : Nat) :
    waitingPairs cap rows =
      (logicalPairs rows).filter (fun p => !RwLog.Optimized.GradeFrontier.admitted cap p) := by
  induction h with
  | empty => rfl
  | @entry raw r rest rs hr hrest ih =>
    change (rowWaiting cap r.left r.rights).map (r.left, ·) ++ waitingPairs cap rs =
      (r.candidates ++ logicalPairs rs).filter (fun p => !RwLog.Optimized.GradeFrontier.admitted cap p)
    rw [rowWaiting_filter cap r.left r.rights hr.ordered, ih, List.filter_append]
    simp only [RwLog.Optimized.GradeFrontier.Row.candidates, List.filter_map]
    rfl

def attemptKey (attempt : Attempt) : Nat × Nat :=
  (attempt.left_id.val, attempt.right_id.val)

private theorem attempts_keys {s : store.Store} {attempted : List Attempt} {outcomes : List Outcome}
    (h : AttemptsAt nm s attempted outcomes) :
    attempted.map attemptKey =
      outcomes.map (fun a => RwLog.Optimized.GradeFrontier.candidateKey a.candidate) := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    simp only [List.map_cons, attemptKey, RwLog.Optimized.GradeFrontier.candidateKey, h.left, h.right, ih]

/-- A prepared agenda attempts its exact admitted candidates and preserves
uniqueness of ordered proof IDs across the earlier and newly returned logs. -/
theorem release_unique_spec (hnm : Function.Injective nm) (op : grade_frontier.Join)
    (budget : Usize) (s : store.Store) (streams : Slice Chunk) (queue : Queue)
    (rows : List LogicalRow) (attempted : Vec Attempt) (history : List Pair) (hi : Inv s)
    (hq : QueueAt nm s streams.val queue rows) (hs : QueueOrdered rows)
    (historyAt : attempted.val.map attemptKey = history.map RwLog.Optimized.GradeFrontier.candidateKey)
    (hkeys : ((history ++ logicalPairs rows).map RwLog.Optimized.GradeFrontier.candidateKey).Nodup)
    (hspace : attempted.val.length + (readyPairs budget.val rows).length ≤ Usize.max)
    (hroom : Room s (queueCost op (nm none) budget.val rows)) :
    grade_frontier.release s op budget queue streams attempted ⦃ out =>
      ReleasedQueue nm op budget.val s streams.val rows attempted out ∧
      (out.2.2.val.map attemptKey).Nodup ⦄ := by
  refine WP.spec_mono (release_spec hnm op budget s streams queue rows attempted hi hq hs hspace hroom) ?_
  intro out h
  obtain ⟨added, he, ha⟩ := h.attempts
  refine ⟨h, ?_⟩
  have hk := attempts_keys ha
  simp only [RwLog.Optimized.GradeFrontier.tryCandidates, List.map_map, Function.comp_def] at hk
  rw [he, List.map_append, historyAt, hk, ← List.map_append]
  have hsub : history ++ readyPairs budget.val rows <+ history ++ logicalPairs rows := by
    rw [hq.ready_filter]
    exact List.filter_sublist.append_left _
  exact hkeys.sublist (hsub.map _)

structure ChunkAt (nm : Option Nat → Sym) (s : store.Store) (chunk : Chunk)
    (right : List Premise) : Prop where
  entries : ProofsAt nm s chunk.val right
  nonempty : right ≠ []
  ordered : right.Pairwise (fun a b => a.grade ≤ b.grade)

def ChunksAt (nm : Option Nat → Sym) (s : store.Store) (chunks : List Chunk)
    (rights : List (List Premise)) : Prop :=
  List.Forall₂ (ChunkAt nm s) chunks rights

theorem RowAt.append_chunks {s : store.Store} {chunks : List Chunk}
    {raw : Row} {r : LogicalRow} (h : RowAt nm s chunks raw r) (added : List Chunk) :
    RowAt nm s (chunks ++ added) raw r := by
  obtain ⟨chunk, hlookup, hr⟩ := h.indexed
  have hi := (List.getElem?_eq_some_iff.mp hlookup).1
  exact ⟨h.left, ⟨chunk, by rwa [List.getElem?_append_left hi], hr⟩, h.rank, h.ordered⟩

theorem QueueAt.append_chunks {s : store.Store} {chunks : List Chunk}
    {q : Queue} {rs : List LogicalRow} (h : QueueAt nm s chunks q rs) (added : List Chunk) :
    QueueAt nm s (chunks ++ added) q rs := by
  induction h with
  | empty => exact .empty
  | entry hr _ ih => exact .entry (hr.append_chunks added) ih

private theorem chunk_head_at {s : store.Store} {chunk : Chunk} {right : List Premise}
    {first : Proof} (h : ChunkAt nm s chunk right) (hf : chunk.val[0]? = some first) :
    ∃ x xs, right = x :: xs ∧ ProofAt nm s first x := by
  cases right with
  | nil => exact (h.nonempty rfl).elim
  | cons x xs =>
    obtain ⟨raw, tail, hraw, _, hval⟩ := List.forall₂_cons_right_iff.mp h.entries
    rw [hval] at hf
    have he : raw = first := Option.some.inj hf
    exact ⟨x, xs, rfl, he ▸ hraw⟩

/-- Inserting a chunk's initial cursor schedules the entire row once. -/
theorem add_row_spec {s : store.Store} {chunks : List Chunk} {q : Queue} {rows : List LogicalRow}
    (hq : QueueAt nm s chunks q rows) (hs : QueueOrdered rows)
    (rawLeft : Proof) (left : Premise) (hl : ProofAt nm s rawLeft left)
    (stream : Usize) (chunk : Chunk) (hc : chunks[stream.val]? = some chunk)
    (right : List Premise) (hr : ChunkAt nm s chunk right)
    (first : Proof) (hf : chunk.val[0]? = some first) :
    grade_frontier.add_row q rawLeft stream first ⦃ out =>
      ∃ next, QueueAt nm s chunks out next ∧ QueueOrdered next ∧
        (logicalPairs next).Perm (right.map (left, ·) ++ logicalPairs rows) ⦄ := by
  rw [grade_frontier.add_row]
  step with combine_grade_spec rawLeft.grade first.grade as ⟨rank, hgrade⟩
  obtain ⟨head, tail, hright, hfirst⟩ := chunk_head_at hr hf
  subst right
  let row : Row := ⟨rawLeft, stream, 0#usize, rank⟩
  let logical : LogicalRow := ⟨left, head, tail⟩
  have hrow : RowAt nm s chunks row logical := by
    refine ⟨hl, ⟨chunk, hc, ?_⟩, ?_, hr.ordered⟩
    · simpa [row, logical, RwLog.Optimized.GradeFrontier.Row.rights] using hr.entries
    · simpa only [row, logical, RwLog.Optimized.GradeFrontier.Row.headThreshold,
        RwLog.Optimized.GradeFrontier.threshold, hl.grade, hfirst.grade] using hgrade
  refine WP.spec_mono (insert_spec hq hs hrow) ?_
  rintro out ⟨next, hnext, hsort, hp⟩
  exact ⟨next, hnext, hsort, hp.flatMap_right _⟩

/-- The initializer creates an empty queue and empty immutable premise tables. -/
theorem new_spec (op : grade_frontier.Join) :
    grade_frontier.Frontier.new op ⦃ out =>
      out.op = op ∧ out.left.val = [] ∧ out.streams.val = [] ∧ out.waiting = .Empty ⦄ := by
  rw [grade_frontier.Frontier.new, WP.spec_ok]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem product_ids (left right : List Premise) :
    (left ×ˢ right).map RwLog.Optimized.GradeFrontier.candidateKey =
      (left.map RwLog.Optimized.GradeFrontier.Premise.id) ×ˢ
        (right.map RwLog.Optimized.GradeFrontier.Premise.id) := by
  induction left with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.product_cons, List.map_append, List.map_map, List.map_cons,
      RwLog.Optimized.GradeFrontier.candidateKey, Function.comp_def] at ih ⊢
    rw [ih]

private theorem product_nodup {γ δ : Type} {left : List γ} {right : List δ}
    (hl : left.Nodup) (hr : right.Nodup) : (left ×ˢ right).Nodup := by
  induction left with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.product_cons, List.nodup_append']
    refine ⟨hr.map (fun _ _ h => congrArg Prod.snd h), ih hl.tail, ?_⟩
    intro p hp hq
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp
    exact (List.nodup_cons.mp hl).1 (List.mem_product.mp hq).1

/-- Given a complete partition into processed and queued pairs, Rust releases
the exact Lean attempts for the budget and never repeats a pair of proof IDs.
The queue representation need not impose the same tie order as Lean. -/
theorem release_exact_spec (hnm : Function.Injective nm) (op : grade_frontier.Join)
    (budget : Usize) (s : store.Store) (streams : Slice Chunk) (queue : Queue)
    (rows : List LogicalRow) (attempted : Vec Attempt) (history : List Pair)
    (left right : List Premise) (hi : Inv s)
    (hq : QueueAt nm s streams.val queue rows) (hs : QueueOrdered rows)
    (hprior : AttemptsAt nm s attempted.val (RwLog.Optimized.GradeFrontier.tryCandidates
      (joinOp op) history))
    (historyBudget : ∀ p ∈ history, RwLog.Optimized.GradeFrontier.threshold p ≤ budget.val)
    (hpartition : (history ++ logicalPairs rows).Perm (left ×ˢ right))
    (hleft : (left.map RwLog.Optimized.GradeFrontier.Premise.id).Nodup)
    (hright : (right.map RwLog.Optimized.GradeFrontier.Premise.id).Nodup)
    (hspace : attempted.val.length + (readyPairs budget.val rows).length ≤ Usize.max)
    (hroom : Room s (queueCost op (nm none) budget.val rows)) :
    grade_frontier.release s op budget queue streams attempted ⦃ out =>
      ReleasedQueue nm op budget.val s streams.val rows attempted out ∧
      (out.2.2.val.map attemptKey).Nodup ∧
      ∃ outcomes, AttemptsAt nm out.2.1 out.2.2.val outcomes ∧
        outcomes.Perm (RwLog.Optimized.GradeFrontier.tryCandidates (joinOp op)
          ((left ×ˢ right).filter (RwLog.Optimized.GradeFrontier.admitted budget.val))) ⦄ := by
  have hkeys := hpartition.map RwLog.Optimized.GradeFrontier.candidateKey
  have hunique : ((history ++ logicalPairs rows).map RwLog.Optimized.GradeFrontier.candidateKey).Nodup := by
    apply hkeys.nodup_iff.mpr
    rw [product_ids]
    exact product_nodup hleft hright
  have hpriorKeys := attempts_keys hprior
  simp only [RwLog.Optimized.GradeFrontier.tryCandidates, List.map_map, Function.comp_def] at hpriorKeys
  refine WP.spec_mono (release_unique_spec hnm op budget s streams queue rows attempted history
    hi hq hs hpriorKeys hunique hspace hroom) ?_
  rintro out ⟨h, hn⟩
  obtain ⟨added, he, ha⟩ := h.attempts
  refine ⟨h, hn, RwLog.Optimized.GradeFrontier.tryCandidates (joinOp op)
    (history ++ readyPairs budget.val rows), ?_, ?_⟩
  · rw [he]
    simpa only [RwLog.Optimized.GradeFrontier.tryCandidates, List.map_append] using
      attempts_append (attempts_extends hprior h.extendsArena) ha
  · have hhist : history.filter (RwLog.Optimized.GradeFrontier.admitted budget.val) = history :=
      List.filter_eq_self.mpr (fun p hp => by
        simpa [RwLog.Optimized.GradeFrontier.admitted] using historyBudget p hp)
    have hexact := hpartition.filter (RwLog.Optimized.GradeFrontier.admitted budget.val)
    rw [List.filter_append, hhist, ← hq.ready_filter] at hexact
    exact hexact.map _

end RwLogVerified.GradeFrontier
