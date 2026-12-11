import RwLog.Optimized.Graded
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.ProdSigma

/-!
# Budget frontiers for graded joins

Each proof carries an identity, its exact grade, and its retained premise.
Rows share grade-ordered right streams. A row's next eligible pair is
indexed by the sum of its left grade and the next right grade.
-/

namespace RwLog.Optimized.GradeFrontier

open scoped List

variable {α β : Type}

/-- A stable identity distinguishes derivations of the same symbolic span,
including a fresh derivation at a lower grade than a prior derivation. -/
structure Premise (α : Type) where
  id : Nat
  grade : Nat
  value : α
  deriving DecidableEq, Repr

abbrev Candidate (α β : Type) := Premise α × Premise β

def threshold (p : Candidate α β) : Nat :=
  p.1.grade + p.2.grade

def candidateKey (p : Candidate α β) : Nat × Nat :=
  (p.1.id, p.2.id)

/-- A nonempty suffix of one row. The rest of the right stream is shared. -/
structure Row (α β : Type) where
  left : Premise α
  next : Premise β
  rest : List (Premise β)
  deriving Repr

def Row.rights (row : Row α β) : List (Premise β) :=
  row.next :: row.rest

def Row.candidates (row : Row α β) : List (Candidate α β) :=
  row.rights.map (row.left, ·)

def Row.headThreshold (r : Row α β) : Nat :=
  threshold (r.left, r.next)

private def gradeLE (a b : Premise α) : Bool :=
  decide (a.grade ≤ b.grade)

private def rowLE (a b : Row α β) : Bool :=
  decide (a.headThreshold ≤ b.headThreshold)

private theorem gradeLE_trans (a b c : Premise α)
    (hab : gradeLE a b) (hbc : gradeLE b c) : gradeLE a c := by
  simp only [gradeLE, decide_eq_true_eq] at *
  exact hab.trans hbc

private theorem gradeLE_total (a b : Premise α) : gradeLE a b || gradeLE b a := by
  simp [gradeLE, Nat.le_total]

private theorem rowLE_trans (a b c : Row α β)
    (hab : rowLE a b) (hbc : rowLE b c) : rowLE a c := by
  simp only [rowLE, decide_eq_true_eq] at *
  exact hab.trans hbc

private theorem rowLE_total (a b : Row α β) : rowLE a b || rowLE b a := by
  simp [rowLE, Nat.le_total]

def Row.Ordered (row : Row α β) : Prop :=
  row.rights.Pairwise (fun a b => a.grade ≤ b.grade)

private def rowsFor (left : List (Premise α)) : List (Premise β) → List (Row α β)
  | [] => []
  | next :: rest => left.map fun l => ⟨l, next, rest⟩

private def candidates (rows : List (Row α β)) : List (Candidate α β) :=
  rows.flatMap Row.candidates

private theorem candidates_append (a b : List (Row α β)) :
    candidates (a ++ b) = candidates a ++ candidates b := List.flatMap_append

private theorem candidates_cons (row : Row α β) (tail : List (Row α β)) :
    candidates (row :: tail) = row.candidates ++ candidates tail := rfl

private theorem candidates_rowsFor (left : List (Premise α)) (right : List (Premise β)) :
    candidates (rowsFor left right) = left ×ˢ right := by
  cases right with
  | nil => simp [rowsFor, candidates]
  | cons r rs =>
    induction left with
    | nil => rfl
    | cons l ls ih =>
      simp [rowsFor, candidates, Row.candidates, Row.rights] at ih ⊢
      exact ih

private theorem ordered_rowsFor (left : List (Premise α)) (right : List (Premise β))
    (hr : right.Pairwise (fun a b => a.grade ≤ b.grade)) :
    ∀ row ∈ rowsFor left right, Row.Ordered row := by
  cases right with
  | nil => simp [rowsFor]
  | cons r rs =>
    intro row hm
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
    exact hr

/-- Split a sorted right stream at the first unaffordable premise. -/
private def takeRights (cap grade : Nat) :
    List (Premise β) → List (Premise β) × List (Premise β)
  | [] => ([], [])
  | b :: tail =>
    if grade + b.grade ≤ cap then
      let (ready, blocked) := takeRights cap grade tail
      (b :: ready, blocked)
    else ([], b :: tail)

private theorem takeRights_spec (cap grade : Nat) (right : List (Premise β))
    (hr : right.Pairwise (fun a b => a.grade ≤ b.grade)) :
    let (ready, blocked) := takeRights cap grade right
    ready ++ blocked = right ∧
      (∀ b ∈ ready, grade + b.grade ≤ cap) ∧
      (∀ b ∈ blocked, cap < grade + b.grade) ∧
      blocked.Pairwise (fun a b => a.grade ≤ b.grade) := by
  induction right with
  | nil => simp [takeRights]
  | cons b tail ih =>
    rw [takeRights]
    by_cases h : grade + b.grade ≤ cap
    · rw [ite_eq_left h]
      have ht := ih hr.tail
      cases he : takeRights cap grade tail with
      | mk ready blocked =>
        rw [he] at ht
        have ⟨hparts, hready, hblocked, horder⟩ := ht
        refine ⟨by simp [hparts], ?_, hblocked, horder⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | ht
        · exact h
        · exact hready x ht
    · rw [ite_eq_right h]
      refine ⟨rfl, by simp, ?_, hr⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · omega
      · have hle := List.rel_of_pairwise_cons hr hm
        omega

/-- Consume consecutive ready rows. Keep partially consumed rows separate
from the untouched suffix so that only those rows need to be reordered. -/
private def releaseRows (cap : Nat) :
    List (Row α β) → List (Candidate α β) × List (Row α β) × List (Row α β)
  | [] => ([], [], [])
  | row :: tail =>
    if row.headThreshold ≤ cap then
      let (ready, blocked) := takeRights cap row.left.grade row.rights
      let (more, residual, untouched) := releaseRows cap tail
      (ready.map (row.left, ·) ++ more, rowsFor [row.left] blocked ++ residual, untouched)
    else ([], [], row :: tail)

private structure ReleaseSpec (cap : Nat) (before : List (Row α β))
    (result : List (Candidate α β) × List (Row α β) × List (Row α β)) : Prop where
  parts : (result.1 ++ candidates result.2.1 ++ candidates result.2.2).Perm (candidates before)
  ready : ∀ p ∈ result.1, threshold p ≤ cap
  blocked : ∀ p ∈ candidates (result.2.1 ++ result.2.2), cap < threshold p
  rowsOrdered : ∀ row ∈ result.2.1 ++ result.2.2, row.Ordered
  untouchedOrdered : result.2.2.Pairwise (fun a b => a.headThreshold ≤ b.headThreshold)

private theorem releaseRows_spec (cap : Nat) (rows : List (Row α β))
    (hsort : rows.Pairwise (fun a b => a.headThreshold ≤ b.headThreshold))
    (hrows : ∀ row ∈ rows, row.Ordered) : ReleaseSpec cap rows (releaseRows cap rows) := by
  induction rows with
  | nil =>
    refine ⟨.refl _, ?_, ?_, ?_, .nil⟩ <;> simp [releaseRows, candidates]
  | cons row tail ih =>
    rw [releaseRows]
    by_cases h : row.headThreshold ≤ cap
    · rw [ite_eq_left h]
      have hr := takeRights_spec cap row.left.grade row.rights (hrows row (List.mem_cons_self ..))
      have ht := ih hsort.tail (fun r hr => hrows r (List.mem_cons_of_mem _ hr))
      generalize takeRights cap row.left.grade row.rights = split at hr ⊢
      rcases split with ⟨ready, blocked⟩
      generalize releaseRows cap tail = next at ht ⊢
      rcases next with ⟨more, residual, untouched⟩
      change ready ++ blocked = row.rights ∧ _ at hr
      obtain ⟨hparts, hready, hblocked, hblockedSorted⟩ := hr
      have hrowParts :
          ready.map (row.left, ·) ++ candidates (rowsFor [row.left] blocked) = row.candidates := by
        rw [candidates_rowsFor]
        simp only [List.product_cons, List.nil_product, List.append_nil, Row.candidates]
        rw [← List.map_append, hparts]
      refine ⟨?_, ?_, ?_, ?_, ht.untouchedOrdered⟩
      · change List.Perm
          ((ready.map (row.left, ·) ++ more) ++ candidates (rowsFor [row.left] blocked ++ residual)
            ++ candidates untouched) _
        simp only [candidates_append, candidates_cons]
        calc
          _ ~ (ready.map (row.left, ·) ++ candidates (rowsFor [row.left] blocked)) ++
              (more ++ candidates residual ++ candidates untouched) := by
            simpa only [List.append_assoc] using
              ((List.perm_append_comm (l₁ := more)
                (l₂ := candidates (rowsFor [row.left] blocked))).append_right
                (candidates residual ++ candidates untouched)).append_left
                  (ready.map (row.left, ·))
          _ ~ _ := hrowParts ▸ ht.parts.append_left row.candidates
      · intro p hp
        rcases List.mem_append.mp hp with hm | hm
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
          exact hready b hb
        · exact ht.ready p hm
      · intro p hp
        change p ∈ candidates ((rowsFor [row.left] blocked ++ residual) ++ untouched) at hp
        rw [List.append_assoc, candidates_append] at hp
        rcases List.mem_append.mp hp with hfresh | hrest
        · rw [candidates_rowsFor] at hfresh
          obtain ⟨a, b⟩ := p
          obtain ⟨ha, hb⟩ := List.mem_product.mp hfresh
          rcases List.mem_singleton.mp ha with rfl
          exact hblocked b hb
        · exact ht.blocked p hrest
      · intro r hr
        rcases List.mem_append.mp hr with hactive | hparked
        · rcases List.mem_append.mp hactive with hfresh | hresidual
          · exact ordered_rowsFor _ _ hblockedSorted r hfresh
          · exact ht.rowsOrdered r (List.mem_append_left _ hresidual)
        · exact ht.rowsOrdered r (List.mem_append_right _ hparked)
    · rw [ite_eq_right h]
      refine ⟨.refl _, by simp, ?_, ?_, hsort⟩
      · intro p hp
        change p ∈ candidates (row :: tail) at hp
        obtain ⟨r, hr, hm⟩ := List.mem_flatMap.mp hp
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
        have hhead : row.headThreshold ≤ r.headThreshold := by
          rcases List.mem_cons.mp hr with rfl | hr
          · rfl
          · exact List.rel_of_pairwise_cons hsort hr
        have hright : r.next.grade ≤ b.grade := by
          rcases List.mem_cons.mp hb with rfl | hb
          · rfl
          · exact List.rel_of_pairwise_cons (hrows r hr) hb
        simp only [threshold, Row.headThreshold] at hhead h ⊢
        omega
      · exact hrows

private theorem product_append_left {γ δ : Type} (l₁ l₂ : List γ) (r : List δ) :
    (l₁ ++ l₂) ×ˢ r = l₁ ×ˢ r ++ l₂ ×ˢ r := by
  change (l₁ ++ l₂).flatMap _ = l₁.flatMap _ ++ l₂.flatMap _
  rw [List.flatMap_append]

private theorem product_append_right {γ δ : Type} (l : List γ) (r₁ r₂ : List δ) :
    l ×ˢ (r₁ ++ r₂) ~ l ×ˢ r₁ ++ l ×ˢ r₂ := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.product_cons, List.map_append]
    refine (ih.append_left _).trans ?_
    simpa only [List.append_assoc] using
      ((List.perm_append_comm (l₁ := r₂.map (a, ·)) (l₂ := l ×ˢ r₁)).append_right
        (l ×ˢ r₂)).append_left (r₁.map (a, ·))

private theorem product_perm_right {γ δ : Type} {r₁ r₂ : List δ} (h : r₁.Perm r₂)
    (l : List γ) : l ×ˢ r₁ ~ l ×ˢ r₂ := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.product_cons]
    exact (h.map (a, ·)).append ih

private theorem nodup_product {γ δ : Type} {l : List γ} {r : List δ}
    (hl : l.Nodup) (hr : r.Nodup) : (l ×ˢ r).Nodup := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    rw [List.product_cons, List.nodup_append']
    refine ⟨hr.map (fun _ _ h => congrArg Prod.snd h), ih hl.tail, ?_⟩
    intro p hp hq
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp
    exact (List.nodup_cons.mp hl).1 (List.mem_product.mp hq).1

/-- The two premise snapshots and the queues of unprocessed row suffixes.
Released candidates do not remain in the executable state. -/
structure Frontier (α β : Type) where
  left : List (Premise α)
  right : List (Premise β)
  waiting : List (Row α β)
  deriving Repr

def Frontier.empty : Frontier α β := ⟨[], [], []⟩

/-- Admit a batch of exact premise records and return the pair attempts due
at the requested budget. Fresh-right records pair with old-left records;
fresh-left records pair with the entire right snapshot. -/
def Frontier.advance (f : Frontier α β) (cap : Nat)
    (freshLeft : List (Premise α)) (freshRight : List (Premise β)) :
    List (Candidate α β) × Frontier α β :=
  let newRight := freshRight.mergeSort gradeLE
  let right := f.right.merge newRight gradeLE
  let newRows := (rowsFor f.left newRight ++ rowsFor freshLeft right).mergeSort rowLE
  let queue := f.waiting.merge newRows rowLE
  let (ready, residual, untouched) := releaseRows cap queue
  let waiting := (residual.mergeSort rowLE).merge untouched rowLE
  (ready, ⟨f.left ++ freshLeft, right, waiting⟩)

/-- The history is a proof parameter. A partition retains the precise
multiplicity of each pair even when distinct derivations have equal spans. -/
structure Correct (cap : Nat) (f : Frontier α β) (history : List (Candidate α β)) : Prop where
  rightOrdered : f.right.Pairwise (fun a b => a.grade ≤ b.grade)
  waitingOrdered : f.waiting.Pairwise (fun a b => a.headThreshold ≤ b.headThreshold)
  rowsOrdered : ∀ row ∈ f.waiting, row.Ordered
  partition : (history ++ candidates f.waiting).Perm (f.left ×ˢ f.right)
  emitted : ∀ p ∈ history, threshold p ≤ cap
  blocked : ∀ p ∈ candidates f.waiting, cap < threshold p

theorem correct_empty : Correct 0 (Frontier.empty : Frontier α β) [] where
  rightOrdered := .nil
  waitingOrdered := .nil
  rowsOrdered := by simp [Frontier.empty]
  partition := .nil
  emitted := by simp
  blocked := by simp [Frontier.empty, candidates]

private theorem sorted_mergeGrades (a b : List (Premise α))
    (ha : a.Pairwise (fun x y => x.grade ≤ y.grade))
    (hb : b.Pairwise (fun x y => x.grade ≤ y.grade)) :
    (a.merge b gradeLE).Pairwise (fun x y => x.grade ≤ y.grade) := by
  simpa [gradeLE] using
    List.pairwise_merge gradeLE_trans gradeLE_total a b
      (by simpa [gradeLE] using ha) (by simpa [gradeLE] using hb)

private theorem sorted_newGrades (a : List (Premise α)) :
    (a.mergeSort gradeLE).Pairwise (fun x y => x.grade ≤ y.grade) := by
  simpa [gradeLE] using List.pairwise_mergeSort gradeLE_trans gradeLE_total a

private theorem sorted_mergeRows (a b : List (Row α β))
    (ha : a.Pairwise (fun x y => x.headThreshold ≤ y.headThreshold))
    (hb : b.Pairwise (fun x y => x.headThreshold ≤ y.headThreshold)) :
    (a.merge b rowLE).Pairwise (fun x y => x.headThreshold ≤ y.headThreshold) := by
  simpa [rowLE] using
    List.pairwise_merge rowLE_trans rowLE_total a b
      (by simpa [rowLE] using ha) (by simpa [rowLE] using hb)

private theorem sorted_newRows (a : List (Row α β)) :
    (a.mergeSort rowLE).Pairwise (fun x y => x.headThreshold ≤ y.headThreshold) := by
  simpa [rowLE] using List.pairwise_mergeSort rowLE_trans rowLE_total a

private theorem perm_queue (f : Frontier α β) (history : List (Candidate α β))
    (freshLeft : List (Premise α)) (newRight : List (Premise β))
    (h : (history ++ candidates f.waiting).Perm (f.left ×ˢ f.right)) :
    let right := f.right.merge newRight gradeLE
    let newRows := (rowsFor f.left newRight ++ rowsFor freshLeft right).mergeSort rowLE
    let queue := f.waiting.merge newRows rowLE
    (history ++ candidates queue).Perm ((f.left ++ freshLeft) ×ˢ right) := by
  dsimp only
  let right := f.right.merge newRight gradeLE
  let freshRows := rowsFor f.left newRight ++ rowsFor freshLeft right
  have hright : right.Perm (f.right ++ newRight) := List.merge_perm_append gradeLE
  have hnew := (List.mergeSort_perm freshRows rowLE).flatMap_right Row.candidates
  have hmerge : List.Perm (f.waiting.merge (freshRows.mergeSort rowLE) rowLE)
      (f.waiting ++ freshRows.mergeSort rowLE) := List.merge_perm_append rowLE
  have hqueued := (hmerge.flatMap_right Row.candidates).append_left history
  change (history ++ candidates (f.waiting.merge (freshRows.mergeSort rowLE) rowLE)).Perm _
  calc
    _ ~ (history ++ candidates f.waiting) ++ candidates (freshRows.mergeSort rowLE) := by
      simpa only [candidates, List.flatMap_append, List.append_assoc] using hqueued
    _ ~ (f.left ×ˢ f.right) ++ candidates freshRows := h.append hnew
    _ ~ ((f.left ×ˢ f.right) ++ (f.left ×ˢ newRight)) ++ (freshLeft ×ˢ right) := by
      simp only [freshRows, candidates_append,
        candidates_rowsFor, List.append_assoc]
      rfl
    _ ~ _ := by
      rw [product_append_left]
      refine List.Perm.append_right _ ?_
      exact (product_append_right f.left f.right newRight).symm.trans
        (product_perm_right hright.symm f.left)

/-- A batch releases exactly the admitted pairs still absent from the history.
The source records are immutable, and each operand's proof IDs are distinct. -/
theorem Frontier.advance_spec (f : Frontier α β) (history : List (Candidate α β))
    (oldCap cap : Nat) (freshLeft : List (Premise α)) (freshRight : List (Premise β))
    (h : Correct oldCap f history) (hc : oldCap ≤ cap)
    (hl : ((f.left ++ freshLeft).map Premise.id).Nodup)
    (hr : ((f.right ++ freshRight).map Premise.id).Nodup) :
    let (ready, next) := f.advance cap freshLeft freshRight
    Correct cap next (history ++ ready) ∧
      next.left = f.left ++ freshLeft ∧ next.right.Perm (f.right ++ freshRight) ∧
      (history ++ ready).Nodup ∧
      (∀ p, p ∈ ready ↔
        p.1 ∈ f.left ++ freshLeft ∧ p.2 ∈ f.right ++ freshRight ∧
          threshold p ≤ cap ∧ p ∉ history) := by
  let newRight := freshRight.mergeSort gradeLE
  let right := f.right.merge newRight gradeLE
  let rawRows := rowsFor f.left newRight ++ rowsFor freshLeft right
  let newRows := rawRows.mergeSort rowLE
  let queue := f.waiting.merge newRows rowLE
  have hnewRight := sorted_newGrades freshRight
  have hright := sorted_mergeGrades f.right newRight h.rightOrdered hnewRight
  have hrightPerm : right.Perm (f.right ++ freshRight) :=
    (List.merge_perm_append gradeLE).trans ((List.mergeSort_perm _ _).append_left f.right)
  have hqueue := sorted_mergeRows f.waiting newRows h.waitingOrdered (sorted_newRows rawRows)
  have hrows : ∀ row ∈ queue, row.Ordered := by
    intro row hm
    rcases List.mem_merge.mp hm with hold | hnew
    · exact h.rowsOrdered row hold
    · have hmem := (List.mergeSort_perm rawRows rowLE).mem_iff.mp hnew
      rcases List.mem_append.mp hmem with ha | hb
      · exact ordered_rowsFor _ _ hnewRight row ha
      · exact ordered_rowsFor _ _ hright row hb
  have hrelease := releaseRows_spec cap queue hqueue hrows
  change (let (ready, residual, untouched) := releaseRows cap queue
          let next : Frontier α β := ⟨f.left ++ freshLeft, right,
            (residual.mergeSort rowLE).merge untouched rowLE⟩
          Correct cap next (history ++ ready) ∧
          next.left = f.left ++ freshLeft ∧ next.right.Perm (f.right ++ freshRight) ∧
          (history ++ ready).Nodup ∧ _)
  generalize releaseRows cap queue = results at hrelease ⊢
  rcases results with ⟨ready, residual, untouched⟩
  let waiting := (residual.mergeSort rowLE).merge untouched rowLE
  have hwaiting : waiting.Perm (residual ++ untouched) :=
    (List.merge_perm_append rowLE).trans ((List.mergeSort_perm _ _).append_right untouched)
  have hwaitingFlat := hwaiting.flatMap_right Row.candidates
  have hflat : (candidates waiting).Perm (candidates residual ++ candidates untouched) := by
    simpa only [candidates, List.flatMap_append] using hwaitingFlat
  have hsplit : List.Perm (ready ++ candidates waiting)
      (ready ++ candidates residual ++ candidates untouched) := by
    simpa only [List.append_assoc] using hflat.append_left ready
  have hcut : List.Perm (ready ++ candidates waiting) (candidates queue) :=
    hsplit.trans hrelease.parts
  have hall : List.Perm ((history ++ ready) ++ candidates waiting)
      ((f.left ++ freshLeft) ×ˢ right) := by
    simpa only [List.append_assoc] using
      (hcut.append_left history).trans (perm_queue f history freshLeft newRight h.partition)
  have hnodup : ((history ++ ready) ++ candidates waiting).Nodup :=
    hall.nodup_iff.mpr
      (nodup_product (List.Nodup.of_map _ hl) (hrightPerm.nodup_iff.mpr (List.Nodup.of_map _ hr)))
  have hblocked : ∀ p ∈ candidates waiting, cap < threshold p :=
    fun p hp => hrelease.blocked p (hwaitingFlat.mem_iff.mp hp)
  have hemit : ∀ p ∈ history ++ ready, threshold p ≤ cap := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact (h.emitted p hp).trans hc
    · exact hrelease.ready p hp
  refine ⟨⟨hright, sorted_mergeRows _ _ (sorted_newRows residual) hrelease.untouchedOrdered,
    fun row hm => hrelease.rowsOrdered row (hwaiting.mem_iff.mp hm), hall, hemit, hblocked⟩,
    rfl, hrightPerm, hnodup.of_append_left, ?_⟩
  intro p
  have hbasic : p ∈ ((f.left ++ freshLeft) ×ˢ right) ↔
      p.1 ∈ f.left ++ freshLeft ∧ p.2 ∈ f.right ++ freshRight := by
    obtain ⟨a, b⟩ := p
    rw [List.mem_product, hrightPerm.mem_iff]
  constructor
  · intro hp
    have hacc : p ∈ history ++ ready := List.mem_append_right _ hp
    obtain ⟨hleft, hright⟩ := hbasic.mp (hall.mem_iff.mp (List.mem_append_left _ hacc))
    have hdisjoint := (List.nodup_append'.mp hnodup.of_append_left).2.2
    exact ⟨hleft, hright, hrelease.ready p hp, fun hmem => hdisjoint hmem hp⟩
  · rintro ⟨hleft, hright, hgrade, hnew⟩
    have hacc := hall.mem_iff.mpr (hbasic.mpr ⟨hleft, hright⟩)
    rcases List.mem_append.mp hacc with hseen | hpend
    · exact (List.mem_append.mp hseen).resolve_left hnew
    · exact (Nat.not_lt_of_ge hgrade (hblocked p hpend)).elim

def admitted (cap : Nat) (p : Candidate α β) : Bool :=
  decide (threshold p ≤ cap)

/-- The emitted history is exactly the admitted Cartesian product, with
multiplicity. Waiting rows may contain only later thresholds. -/
theorem Correct.history_perm {cap : Nat} {f : Frontier α β}
    {history : List (Candidate α β)} (h : Correct cap f history) :
    history.Perm ((f.left ×ˢ f.right).filter (admitted cap)) := by
  have hseen : history.filter (admitted cap) = history :=
    List.filter_eq_self.mpr (fun p hp => by simpa [admitted] using h.emitted p hp)
  have hfuture : (candidates f.waiting).filter (admitted cap) = [] :=
    List.filter_eq_nil_iff.mpr (fun p hp => by simpa [admitted] using h.blocked p hp)
  have hs := h.partition.filter (admitted cap)
  rwa [List.filter_append, hseen, hfuture, List.append_nil] at hs

/-- Each ordered pair of stable proof IDs is attempted at most once. -/
theorem Correct.history_keys_nodup {cap : Nat} {f : Frontier α β}
    {history : List (Candidate α β)} (h : Correct cap f history)
    (hl : (f.left.map Premise.id).Nodup) (hr : (f.right.map Premise.id).Nodup) :
    (history.map candidateKey).Nodup := by
  have hp := h.partition.nodup_iff.mpr
    (nodup_product (List.Nodup.of_map _ hl) (List.Nodup.of_map _ hr))
  apply hp.of_append_left.map_on
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd hkey
  have ha := List.mem_product.mp (h.partition.mem_iff.mp (List.mem_append_left _ hab))
  have hc := List.mem_product.mp (h.partition.mem_iff.mp (List.mem_append_left _ hcd))
  have eleft := List.inj_on_of_nodup_map hl ha.1 hc.1 (congrArg Prod.fst hkey)
  have eright := List.inj_on_of_nodup_map hr ha.2 hc.2 (congrArg Prod.snd hkey)
  simp only [eleft, eright]

/-- Record one attempted match, including rejected combinations. -/
structure Attempt (α β γ : Type) where
  candidate : Candidate α β
  result : Option γ
  deriving Repr

def tryCandidates {γ : Type} (op : α → β → Option γ) (ready : List (Candidate α β)) :
    List (Attempt α β γ) :=
  ready.map fun p => ⟨p, op p.1.value p.2.value⟩

/-- Apply the join operation only to the newly released candidates. The next
frontier contains no processed candidate, whether the attempt succeeds or fails. -/
def Frontier.advanceWith {γ : Type} (f : Frontier α β) (op : α → β → Option γ)
    (cap : Nat) (freshLeft : List (Premise α)) (freshRight : List (Premise β)) :
    List (Attempt α β γ) × Frontier α β :=
  let (ready, next) := f.advance cap freshLeft freshRight
  (tryCandidates op ready, next)

theorem tryCandidates_keys {γ : Type} (op : α → β → Option γ)
    (ready : List (Candidate α β)) :
    (tryCandidates op ready).map Attempt.candidate = ready := by
  simp [tryCandidates, List.map_map, Function.comp_def]

/-- The number of attempted joins is the count of admissible pair proofs
that have not previously been attempted. Failed joins count as one attempt. -/
theorem Frontier.advanceWith_count {γ : Type} (f : Frontier α β)
    (op : α → β → Option γ) (history : List (Candidate α β)) (oldCap cap : Nat)
    (freshLeft : List (Premise α)) (freshRight : List (Premise β))
    (h : Correct oldCap f history) (hc : oldCap ≤ cap)
    (hl : ((f.left ++ freshLeft).map Premise.id).Nodup)
    (hr : ((f.right ++ freshRight).map Premise.id).Nodup) :
    (f.advanceWith op cap freshLeft freshRight).1.length =
      (((f.left ++ freshLeft) ×ˢ (f.right ++ freshRight)).filter (admitted cap)).length -
        history.length := by
  have hs := f.advance_spec history oldCap cap freshLeft freshRight h hc hl hr
  unfold Frontier.advanceWith
  generalize f.advance cap freshLeft freshRight = step at hs ⊢
  rcases step with ⟨ready, next⟩
  have hs' : Correct cap next (history ++ ready) ∧ next.left = f.left ++ freshLeft ∧
      next.right.Perm (f.right ++ freshRight) ∧ _ := hs
  obtain ⟨hnext, hleft, hright, _, _⟩ := hs'
  have hperm := hnext.history_perm.trans ((product_perm_right hright next.left).filter (admitted cap))
  have hlen := hperm.length_eq
  rw [hleft, List.length_append] at hlen
  change (tryCandidates op ready).length = _
  simp only [tryCandidates, List.length_map, ← hlen, Nat.add_sub_cancel_left]

/-- Forget failed matches and retain the exact grade of each result. -/
def successful (attempts : List (Attempt Span Span Span)) : List GradedSpan :=
  attempts.filterMap fun a => a.result.map (threshold a.candidate, ·)

def gradedPremise (p : Premise Span) : GradedSpan :=
  (p.grade, p.value)

private theorem successful_product (op : Span → Span → Option Span) (cap : Nat)
    (left right : List (Premise Span)) :
    successful (tryCandidates op ((left ×ˢ right).filter (admitted cap))) =
      combineGraded cap op (left.map gradedPremise) (right.map gradedPremise) := by
  simp only [successful, tryCandidates, List.filterMap_map, Function.comp_def, List.filterMap_filter]
  induction left with
  | nil => rfl
  | cons a tail ih =>
    simp only [List.product_cons, List.filterMap_append, List.filterMap_map, Function.comp_def,
      List.map_cons, combineGraded, List.flatMap_cons] at ih ⊢
    rw [ih]
    congr 1
    apply List.filterMap_congr
    intro b _
    by_cases h : a.grade + b.grade ≤ cap <;> simp [admitted, gradedPremise, threshold, h]

/-- The accumulated successful attempts agree with the ordinary graded
composition or conjunction, preserving multiplicity and grade. -/
theorem Correct.successful_perm {cap : Nat} {f : Frontier Span Span}
    {history : List (Candidate Span Span)} (h : Correct cap f history)
    (op : Span → Span → Option Span) :
    (successful (tryCandidates op history)).Perm
      (combineGraded cap op (f.left.map gradedPremise) (f.right.map gradedPremise)) := by
  rw [← successful_product]
  exact (h.history_perm.map _).filterMap _

/-- A caller keeps earlier outcomes, including failures, and appends only the
attempts from this transition. The resulting products are exact. -/
theorem Frontier.advanceWith_successful (f : Frontier Span Span)
    (op : Span → Span → Option Span) (history : List (Candidate Span Span))
    (previous : List (Attempt Span Span Span)) (oldCap cap : Nat)
    (freshLeft freshRight : List (Premise Span))
    (h : Correct oldCap f history) (hc : oldCap ≤ cap)
    (hprevious : previous = tryCandidates op history)
    (hl : ((f.left ++ freshLeft).map Premise.id).Nodup)
    (hr : ((f.right ++ freshRight).map Premise.id).Nodup) :
    let (attempts, next) := f.advanceWith op cap freshLeft freshRight
    (successful (previous ++ attempts)).Perm
      (combineGraded cap op (next.left.map gradedPremise) (next.right.map gradedPremise)) := by
  have hs := f.advance_spec history oldCap cap freshLeft freshRight h hc hl hr
  unfold Frontier.advanceWith
  generalize f.advance cap freshLeft freshRight = step at hs ⊢
  rcases step with ⟨ready, next⟩
  have hnext : Correct cap next (history ++ ready) := hs.1
  simpa only [hprevious, tryCandidates, List.map_append] using hnext.successful_perm op

private def sampleLeft : Premise Nat := ⟨0, 2, 10⟩
private def sampleRight : Premise Nat := ⟨0, 3, 20⟩

private def frontierExample : List (List (Nat × Nat)) := Id.run do
  let ids := fun p : Candidate Nat Nat => (p.1.id, p.2.id)
  let (initial, frontier) := Frontier.empty.advance 4 [sampleLeft] [sampleRight]
  let (atFive, frontier) := frontier.advance 5 [] []
  let (atSix, frontier) := frontier.advance 6 [⟨1, 1, sampleLeft.value⟩] [⟨1, 4, 21⟩, ⟨2, 6, 22⟩]
  let (atSeven, _) := frontier.advance 7 [] []
  return [initial.map ids, atFive.map ids, atSix.map ids, atSeven.map ids]

-- Includes old-old budget growth, a later lower-grade proof, both-new
-- premises, and two blocked pairs with different future thresholds.
#guard frontierExample == [[], [(0, 0)], [(1, 0), (1, 1), (0, 1)], [(1, 2)]]

#guard
  let (attempts, frontier) := Frontier.empty.advanceWith (fun _ _ => (none : Option Nat))
    5 [sampleLeft] [sampleRight]
  attempts.length == 1 && (attempts.all fun entry => entry.result.isNone) &&
    (frontier.advanceWith (fun _ _ => (none : Option Nat)) 6 [] []).1.isEmpty

end RwLog.Optimized.GradeFrontier
