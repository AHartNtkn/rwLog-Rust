import RwLogVerified.FiniteClosure
import RwLog.Optimized.GuardedClosure

/-! The guarded native queue checks cells in later-insertion order. The
cursor separates completed rows from the checked prefix of its current row. -/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core
open RwLogVerified.FiniteClosure

namespace RwLogVerified.GuardedClosure

abbrev Reach (seeds guards : List Fact) :=
  RwLog.Optimized.GuardedClosure.Derives {p | p ∈ seeds} {p | p ∈ guards}

def Consequence (guards : List Fact) (left right pair : Fact) : Prop :=
  left.2 = right.1 ∧ pair = (left.1, right.2) ∧ pair ∈ guards

private theorem reach_join {seeds guards : List Fact} {left right pair : Fact}
    (original : Reach seeds guards left) (other : Reach seeds guards right)
    (h : Consequence guards left right pair) : Reach seeds guards pair := by
  obtain ⟨x, y⟩ := left
  obtain ⟨u, z⟩ := right
  change y = u ∧ pair = (x, z) ∧ pair ∈ guards at h
  obtain ⟨rfl, rfl, hg⟩ := h
  exact .join original other hg

structure MaskAt (vertices : Nat) (guards : List Fact) (mask : List Bool) : Prop where
  size : mask.length = vertices * vertices
  lookup : ∀ pair, Within vertices pair → (bit mask (slot vertices pair) = true ↔ pair ∈ guards)

private theorem no_adds (queue : List Fact) (prop : Fact → Prop) (none : ∀ p, ¬ prop p) :
    Adds queue prop queue :=
  ⟨⟨[], List.append_nil _⟩, fun p => by simp [none p]⟩

private theorem attempt_spec (vertices : Usize) (mask seen : Slice Bool)
    (left right : Fact) (queue : Vec Fact) (guards : List Fact)
    (hMask : MaskAt vertices.val guards mask.val)
    (hWork : WorklistAt vertices.val seen.val queue.val)
    (hLeft : Within vertices.val left) (hRight : Within vertices.val right) :
    guarded_closure.attempt vertices mask left right seen queue ⦃ out =>
      WorklistAt vertices.val out.1.val out.2.val ∧
      Adds queue.val (Consequence guards left right) out.2.val ⦄ := by
  obtain ⟨x, y⟩ := left
  obtain ⟨u, z⟩ := right
  unfold guarded_closure.attempt
  change WP.spec (if y = u then do
    let start ← x * vertices
    let offset ← start + z
    let present ← mask.index_usize offset
    if present then finite_closure.publish vertices (x, z) seen queue else ok (seen, queue)
    else ok (seen, queue)) _
  split
  · rename_i he
    have hPair : Within vertices.val (x, z) := ⟨hLeft.1, hRight.2⟩
    have hSlot := slot_bound hPair
    change x.val * vertices.val + z.val < vertices.val * vertices.val at hSlot
    have hSize : vertices.val * vertices.val ≤ Usize.max := by rw [← hMask.size]; scalar_tac
    step with Usize.mul_spec (x := x) (y := vertices) (by omega) as ⟨mul, hMul⟩
    step with Usize.add_spec (x := mul) (y := z) (by omega) as ⟨offset, hOffset⟩
    have hIndex : offset.val = slot vertices.val (x, z) := by simpa only [slot, hMul] using hOffset
    have hb : offset.val < mask.val.length := by rw [hMask.size, hIndex]; exact slot_bound hPair
    step with Slice.index_usize_spec mask offset hb as ⟨member, hMember⟩
    have hBit : bit mask.val (slot vertices.val (x, z)) = member := by
      rw [← hIndex, bit, List.getElem?_eq_getElem hb, Option.getD_some, ← hMember]
    cases member with
    | true =>
      rw [ite_eq_left (rfl : (true : Bool) = true)]
      have hGuard := (hMask.lookup _ hPair).mp hBit
      apply WP.spec_mono (publish_spec vertices (x, z) seen queue hWork hPair)
      rintro ⟨moreSeen, moreQueue⟩ ⟨hQueue, hAdds⟩
      refine ⟨hQueue, adds_equiv hAdds (fun p => ?_)⟩
      exact ⟨fun hp => ⟨he, hp, hp.symm ▸ hGuard⟩, fun hp => hp.2.1⟩
    | false =>
      rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
      have hGuard : (x, z) ∉ guards := by
        intro hg
        have hTrue := (hMask.lookup _ hPair).mpr hg
        rw [hBit] at hTrue
        contradiction
      exact ⟨hWork, no_adds _ _ (by rintro p ⟨_, rfl, hp⟩; exact hGuard hp)⟩
  · rename_i hne
    rw [WP.spec_ok]
    exact ⟨hWork, no_adds _ _ (by rintro p ⟨he, _, _⟩; exact hne he)⟩

/-- The ordered candidates checked before the cell at (pivot, partner). -/
def Settled (pivot partner left right : Nat) : Prop :=
  (left < pivot ∧ right < pivot) ∨
    (left = pivot ∧ right < partner) ∨ (right = pivot ∧ left < partner)

/-- Both orientations belong to this cell. The diagonal has one orientation. -/
def Cell (pivot partner left right : Nat) : Prop :=
  (left = pivot ∧ right = partner) ∨ (left = partner ∧ right = pivot)

def nextPivot (pivot partner : Nat) : Nat := if pivot = partner then pivot + 1 else pivot

def nextPartner (pivot partner : Nat) : Nat := if pivot = partner then 0 else partner + 1

theorem settled_next {pivot partner : Nat} (h : partner ≤ pivot) (left right : Nat) :
    Settled (nextPivot pivot partner) (nextPartner pivot partner) left right ↔
      Settled pivot partner left right ∨ Cell pivot partner left right := by
  unfold nextPivot nextPartner Settled Cell
  split <;> omega

theorem cell_unsettled {pivot partner left right : Nat} (h : partner ≤ pivot)
    (hc : Cell pivot partner left right) : ¬ Settled pivot partner left right := by
  unfold Cell at hc
  unfold Settled
  omega

private theorem settled_bounds {pivot partner left right : Nat} (h : partner ≤ pivot)
    (hs : Settled pivot partner left right) : left ≤ pivot ∧ right ≤ pivot := by
  unfold Settled at hs
  omega

def ClosedPrefix (guards queue : List Fact) (pivot partner : Nat) : Prop :=
  ∀ i j left right pair, queue[i]? = some left → queue[j]? = some right →
    Settled pivot partner i j → Consequence guards left right pair → pair ∈ queue

def triangle : Nat → Nat
  | 0 => 0
  | n + 1 => triangle n + (n + 1)

theorem twice_triangle (n : Nat) : 2 * triangle n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [triangle, Nat.mul_add, ih]
    ring

theorem triangle_mono : Monotone triangle := by
  apply monotone_nat_of_le_succ
  intro n
  exact Nat.le_add_right _ _

def charge (t : guarded_closure.Table) : Nat := triangle t.pivot.val + t.partner.val

/-- The first orientation always runs. The second only runs off the diagonal. -/
def candidates (t : guarded_closure.Table) : Nat :=
  t.pivot.val * t.pivot.val + 2 * t.partner.val

theorem candidates_charge (t : guarded_closure.Table) :
    candidates t + t.pivot.val = 2 * charge t := by
  rw [charge, Nat.mul_add, twice_triangle, candidates]
  ring

structure TableAt (vertices : Nat) (seeds guards : List Fact) (t : guarded_closure.Table) : Prop where
  width : t.vertices.val = vertices
  mask : MaskAt vertices guards t.guard.val
  worklist : WorklistAt vertices t.seen.val t.queue.val
  pivotBound : t.pivot.val ≤ t.queue.val.length
  partnerBound : t.partner.val ≤ t.pivot.val
  atEnd : t.pivot.val = t.queue.val.length → t.partner.val = 0
  sound : ∀ pair ∈ t.queue.val, Reach seeds guards pair
  seeded : ∀ pair ∈ seeds, pair ∈ t.queue.val
  settled : ClosedPrefix guards t.queue.val t.pivot.val t.partner.val

theorem TableAt.exact {vertices : Nat} {seeds guards : List Fact} {t : guarded_closure.Table}
    (h : TableAt vertices seeds guards t) (done : t.pivot.val = t.queue.val.length) (pair : Fact) :
    pair ∈ t.queue.val ↔ Reach seeds guards pair := by
  refine ⟨h.sound pair, ?_⟩
  intro hp
  induction hp with
  | seed old => exact h.seeded _ old
  | @join x y z _ _ hg hl hr =>
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hl
    obtain ⟨j, hj, hf⟩ := List.mem_iff_getElem.mp hr
    exact h.settled i j (x, y) (y, z) (x, z) (List.getElem?_eq_some_iff.mpr ⟨hi, he⟩)
      (List.getElem?_eq_some_iff.mpr ⟨hj, hf⟩) (Or.inl ⟨done.symm ▸ hi, done.symm ▸ hj⟩)
      ⟨rfl, rfl, hg⟩

theorem TableAt.charge_lt_of_open {vertices : Nat} {seeds guards : List Fact} {t : guarded_closure.Table}
    (h : TableAt vertices seeds guards t) (hOpen : t.pivot.val < t.queue.val.length) :
    charge t < triangle (vertices * vertices) := by
  have hlen := h.worklist.length_le
  unfold charge
  calc
    _ < triangle (t.pivot.val + 1) := by rw [triangle]; have := h.partnerBound; omega
    _ ≤ _ := triangle_mono (hOpen.trans_le hlen)

theorem TableAt.charge_le {vertices : Nat} {seeds guards : List Fact} {t : guarded_closure.Table}
    (h : TableAt vertices seeds guards t) : charge t ≤ triangle (vertices * vertices) := by
  rcases Nat.eq_or_lt_of_le h.pivotBound with he | hlt
  · unfold charge
    rw [h.atEnd he, Nat.add_zero]
    exact triangle_mono (h.pivotBound.trans h.worklist.length_le)
  · exact (h.charge_lt_of_open hlt).le

private theorem mem_of_get {queue : List Fact} {i : Nat} {p : Fact} (h : queue[i]? = some p) :
    p ∈ queue := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp h
  exact he ▸ List.getElem_mem hi

private theorem prefix_get {before after : List Fact} (h : before <+: after)
    {k : Nat} (hk : k < before.length) : after[k]? = before[k]? := by
  obtain ⟨more, rfl⟩ := h
  exact List.getElem?_append_left hk

private theorem TableAt.nextCell {vertices : Nat} {seeds guards : List Fact}
    {before after : guarded_closure.Table} (h : TableAt vertices seeds guards before)
    (hPivot : before.pivot.val < before.queue.val.length) {left right : Fact}
    (hLeft : before.queue.val[before.pivot.val]? = some left)
    (hRight : before.queue.val[before.partner.val]? = some right)
    (hW : WorklistAt vertices after.seen.val after.queue.val)
    (hAdd : Adds before.queue.val
      (fun f => Consequence guards left right f ∨ Consequence guards right left f) after.queue.val)
    (hMask : after.guard = before.guard) (hWidth : after.vertices = before.vertices)
    (hNextPivot : after.pivot.val = nextPivot before.pivot.val before.partner.val)
    (hNextPartner : after.partner.val = nextPartner before.pivot.val before.partner.val) :
    TableAt vertices seeds guards after := by
  have hGrow := hAdd.order.length_le
  have hBefore := h.partnerBound
  have hAfter (k : Nat) (hk : k ≤ before.pivot.val) :
      after.queue.val[k]? = before.queue.val[k]? := prefix_get hAdd.order (hk.trans_lt hPivot)
  have hKnown (p : Fact) (hp : p ∈ before.queue.val) : p ∈ after.queue.val := (hAdd.facts p).mpr (Or.inl hp)
  refine ⟨hWidth.symm ▸ h.width, hMask.symm ▸ h.mask, hW, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hNextPivot]
    unfold nextPivot
    split <;> omega
  · rw [hNextPartner, hNextPivot]
    by_cases he : before.pivot.val = before.partner.val
    · simp [nextPivot, nextPartner, he]
    · simp only [nextPivot, nextPartner, ite_eq_right he]
      omega
  · intro hEnd
    rw [hNextPivot] at hEnd
    rw [hNextPartner]
    by_cases he : before.pivot.val = before.partner.val
    · exact ite_eq_left he
    · rw [nextPivot, ite_eq_right he] at hEnd
      omega
  · intro p hp
    have l := h.sound left (mem_of_get hLeft)
    have r := h.sound right (mem_of_get hRight)
    rcases (hAdd.facts p).mp hp with own | forward | reverse
    · exact h.sound p own
    · exact reach_join l r forward
    · exact reach_join r l reverse
  · exact fun p hp => hKnown p (h.seeded p hp)
  · intro i j l r p hi hj hCovered hConsequence
    rw [hNextPivot, hNextPartner, settled_next hBefore] at hCovered
    rcases hCovered with old | cell
    · obtain ⟨hil, hjr⟩ := settled_bounds hBefore old
      rw [hAfter i hil] at hi
      rw [hAfter j hjr] at hj
      exact hKnown p (h.settled i j l r p hi hj old hConsequence)
    · rcases cell with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hAfter _ le_rfl, hLeft, Option.some.injEq] at hi
        rw [hAfter _ hBefore, hRight, Option.some.injEq] at hj
        exact (hAdd.facts p).mpr (Or.inr (Or.inl (hi ▸ hj ▸ hConsequence)))
      · rw [hAfter _ hBefore, hRight, Option.some.injEq] at hi
        rw [hAfter _ le_rfl, hLeft, Option.some.injEq] at hj
        exact (hAdd.facts p).mpr (Or.inr (Or.inr (hi ▸ hj ▸ hConsequence)))

private theorem next_charge {before after : guarded_closure.Table}
    (hp : after.pivot.val = nextPivot before.pivot.val before.partner.val)
    (hk : after.partner.val = nextPartner before.pivot.val before.partner.val) :
    charge after = charge before + 1 := by
  unfold charge
  rw [hp, hk]
  by_cases he : before.pivot.val = before.partner.val <;> simp [nextPivot, nextPartner, he, triangle] <;> omega

private theorem initialize_spec (vertices slots : Usize) (seeds guards : Slice Fact)
    (hSlots : slots.val = vertices.val * vertices.val)
    (hSeeds : ∀ p ∈ seeds.val, Within vertices.val p)
    (hGuards : ∀ p ∈ guards.val, Within vertices.val p) :
    guarded_closure.initialize vertices slots seeds guards ⦃ t =>
      TableAt vertices.val seeds.val guards.val t ∧ t.pivot.val = 0 ∧ t.partner.val = 0 ⦄ := by
  unfold guarded_closure.initialize
  step with empty_membership_spec slots as ⟨empty, hempty⟩
  simp only [Vec.deref_mut, lift, alloc.vec.Vec.with_capacity]
  have hFresh : WorklistAt vertices.val empty.val (Vec.new Fact).val := initial_worklist (hSlots ▸ hempty)
  step with publish_seeds_spec vertices guards hGuards empty.slice (Vec.new Fact) hFresh
    as ⟨guard, guardRows, hGuard, hGuardRows⟩
  step with publish_seeds_spec vertices seeds hSeeds empty.slice (Vec.new Fact) hFresh
    as ⟨seen, queue, hSeen, hQueue⟩
  have hm : MaskAt vertices.val guards.val guard.val := ⟨hGuard.size, fun p hp => by
    rw [hGuard.lookup p hp, hGuardRows.facts p]; simp⟩
  refine ⟨⟨rfl, hm, hSeen, by simp, by simp, by simp, ?_, ?_, ?_⟩, by simp, by simp⟩
  · intro p hp
    exact .seed (by simpa using (hQueue.facts p).mp hp)
  · intro p hp
    exact (hQueue.facts p).mpr (Or.inr hp)
  · simp [ClosedPrefix, Settled]

def StartAt (vertices capacity : Nat) (seeds guards : List Fact) : guarded_closure.Start → Prop
  | .Ready t => HasCapacity vertices capacity ∧
      TableAt vertices seeds guards t ∧ t.pivot.val = 0 ∧ t.partner.val = 0
  | .InvalidVertex => HasCapacity vertices capacity ∧
      ¬ ((∀ p ∈ seeds, Within vertices p) ∧ ∀ p ∈ guards, Within vertices p)
  | .CapacityLimit => ¬ HasCapacity vertices capacity

theorem start_spec (vertices : Usize) (seeds guards : Slice Fact) (capacity : Usize) :
    guarded_closure.Table.start vertices seeds guards capacity ⦃
      StartAt vertices.val capacity.val seeds.val guards.val ⦄ := by
  unfold guarded_closure.Table.start
  step with fits_capacity_spec vertices capacity as ⟨fits, hFits⟩
  cases fits with
  | false =>
    rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
    exact fun h => Bool.false_ne_true (hFits.mpr h.1)
  | true =>
    rw [ite_eq_left (rfl : (true : Bool) = true)]
    have hSoft := hFits.mp rfl
    step with Usize.mul_spec (x := vertices) (y := vertices) (by scalar_tac) as ⟨slots, hSlots⟩
    step with max_pair_slots_spec as ⟨maximum, hMax⟩
    split
    · rw [WP.spec_ok]
      intro h
      have hSize := h.2
      scalar_tac
    · have hSquare : slots.val = vertices.val * vertices.val := by scalar_tac
      have hCapacity : HasCapacity vertices.val capacity.val := ⟨hSoft, by scalar_tac⟩
      step with valid_facts_spec seeds vertices as ⟨seedsFit, hSeeds⟩
      cases seedsFit with
      | false =>
        rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
        exact ⟨hCapacity, fun h => Bool.false_ne_true (hSeeds.mpr h.1)⟩
      | true =>
        rw [ite_eq_left (rfl : (true : Bool) = true)]
        step with valid_facts_spec guards vertices as ⟨guardsFit, hGuards⟩
        cases guardsFit with
        | false =>
          rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
          exact ⟨hCapacity, fun h => Bool.false_ne_true (hGuards.mpr h.2)⟩
        | true =>
          rw [ite_eq_left (rfl : (true : Bool) = true)]
          step with initialize_spec vertices slots seeds guards hSquare (hSeeds.mp rfl) (hGuards.mp rfl)
            as ⟨t, hAt, hPivot, hPartner⟩
          exact ⟨hCapacity, hAt, hPivot, hPartner⟩

private structure CellAt (vertices : Nat) (seeds guards : List Fact)
    (before after : guarded_closure.Table) : Prop where
  table : TableAt vertices seeds guards after
  guard_eq : after.guard = before.guard
  published : before.queue.val <+: after.queue.val
  pivot_mono : before.pivot.val ≤ after.pivot.val
  paid : charge after = charge before + 1

private theorem process_cell_spec {vertices : Nat} {seeds guards : List Fact}
    (before : guarded_closure.Table) (h : TableAt vertices seeds guards before)
    (hPivot : before.pivot.val < before.queue.val.length) :
    before.process_cell ⦃ CellAt vertices seeds guards before ⦄ := by
  have hWidth := h.width
  subst vertices
  have hPart : before.partner.val < before.queue.val.length := h.partnerBound.trans_lt hPivot
  unfold guarded_closure.Table.process_cell
  step with Vec.index_usize_spec before.queue before.pivot hPivot as ⟨left, hLeft⟩
  step with Vec.index_usize_spec before.queue before.partner hPart as ⟨right, hRight⟩
  have hLeft' : before.queue.val[before.pivot.val]? = some left :=
    List.getElem?_eq_some_iff.mpr ⟨hPivot, hLeft.symm⟩
  have hRight' : before.queue.val[before.partner.val]? = some right :=
    List.getElem?_eq_some_iff.mpr ⟨hPart, hRight.symm⟩
  have hl := h.worklist.bounded left (mem_of_get hLeft')
  have hr := h.worklist.bounded right (mem_of_get hRight')
  simp only [Vec.deref_mut, lift]
  step with attempt_spec before.vertices before.guard.deref before.seen.slice left right before.queue
    guards (by simpa [Vec.deref] using h.mask) h.worklist hl hr as ⟨seen, queue, hw, hAdd⟩
  split
  · rename_i he
    have hp : before.pivot.val = before.partner.val := congrArg UScalar.val he
    step with Usize.add_spec (x := before.pivot) (y := 1#usize) (by scalar_tac) as ⟨p, hp'⟩
    have hNext : p.val = nextPivot before.pivot.val before.partner.val := by simp [nextPivot, hp]; scalar_tac
    have hPart' : (0#usize : Usize).val = nextPartner before.pivot.val before.partner.val :=
      by simp [nextPartner, hp]
    have he' : left = right := Option.some.inj (hLeft'.symm.trans (hp.symm ▸ hRight'))
    have hBoth : Adds before.queue.val
        (fun item => Consequence guards left right item ∨ Consequence guards right left item) queue.val :=
      adds_equiv hAdd (fun item => by simp [he'])
    refine ⟨h.nextCell hPivot hLeft' hRight' hw hBoth rfl rfl hNext hPart',
      rfl, hAdd.order, by scalar_tac, next_charge hNext hPart'⟩
  · rename_i hne
    have hp : before.pivot.val ≠ before.partner.val := fun he => hne (UScalar.eq_of_val_eq he)
    have hn := h.partnerBound
    step with attempt_spec before.vertices before.guard.deref seen right left queue
      guards (by simpa [Vec.deref] using h.mask) hw hr hl as ⟨seen', queue', hw', hAdd'⟩
    step with Usize.add_spec (x := before.partner) (y := 1#usize) (by scalar_tac) as ⟨k, hk⟩
    have hNext : before.pivot.val = nextPivot before.pivot.val before.partner.val := by simp [nextPivot, hp]
    have hOne : (1#usize : Usize).val = 1 := by decide
    have hk' : k.val = before.partner.val + 1 := by
      simpa only [hOne] using hk
    have hPart' : k.val = nextPartner before.pivot.val before.partner.val := by
      rw [nextPartner, ite_eq_right hp]
      exact hk'
    have hBoth := adds_merge hAdd hAdd'
    exact ⟨h.nextCell hPivot hLeft' hRight' hw' hBoth rfl rfl hNext hPart',
      rfl, hBoth.order, le_rfl, next_charge hNext hPart'⟩

private structure LoopAt (vertices : Nat) (seeds guards : List Fact) (before : guarded_closure.Table)
    (limit : Nat) (state : guarded_closure.Table × Usize) : Prop where
  table : TableAt vertices seeds guards state.1
  guard_eq : state.1.guard = before.guard
  published : before.queue.val <+: state.1.queue.val
  pivot_mono : before.pivot.val ≤ state.1.pivot.val
  room : state.2.val ≤ limit
  paid : charge state.1 = charge before + state.2.val

private theorem advance_loop_spec {vertices : Nat} {seeds guards : List Fact}
    (before : guarded_closure.Table) (limit cells : Usize)
    (h : LoopAt vertices seeds guards before limit.val (before, cells)) :
    before.advance_loop limit cells ⦃ out => LoopAt vertices seeds guards before limit.val out ∧
      (out.2.val = limit.val ∨ out.1.pivot.val = out.1.queue.val.length) ⦄ := by
  unfold guarded_closure.Table.advance_loop
  apply loop.spec_decr_nat (fun state : guarded_closure.Table × Usize => limit.val - state.2.val)
    (LoopAt vertices seeds guards before limit.val)
  · rintro ⟨table, count⟩ ht
    unfold guarded_closure.Table.advance_loop.body
    dsimp only
    split
    · have hCount : count.val < limit.val := by scalar_tac
      split
      · have hPivot : table.pivot.val < table.queue.val.length := by scalar_tac
        step with process_cell_spec table ht.table hPivot as ⟨after, ha⟩
        step with Usize.add_spec (x := count) (y := 1#usize) (by scalar_tac) as ⟨next, hNext⟩
        have hc : next.val = count.val + 1 := by scalar_tac
        have hp : charge table = charge before + count.val := ht.paid
        refine ⟨⟨ha.table, ha.guard_eq.trans ht.guard_eq, ht.published.trans ha.published,
          ht.pivot_mono.trans ha.pivot_mono, ?_, ?_⟩, ?_⟩
        · change next.val ≤ limit.val
          omega
        · change charge after = charge before + next.val
          rw [ha.paid, hp, hc, Nat.add_assoc]
        · omega
      · have hb := ht.table.pivotBound
        exact (WP.spec_ok _).2 ⟨ht, Or.inr (by scalar_tac)⟩
    · have hroom := ht.room
      exact (WP.spec_ok _).2 ⟨ht, Or.inl (by scalar_tac)⟩
  · exact h

structure ProgressAt (vertices : Nat) (seeds guards : List Fact) (before : guarded_closure.Table)
    (limit : Nat) (out : guarded_closure.Progress) : Prop where
  table : TableAt vertices seeds guards out.table
  guard_eq : out.table.guard = before.guard
  published : before.queue.val <+: out.table.queue.val
  cells_bound : out.cells.val ≤ limit
  paid : charge out.table = charge before + out.cells.val
  attempts_bound : candidates out.table ≤ candidates before + 2 * out.cells.val
  complete : out.complete = true ↔ out.table.pivot.val = out.table.queue.val.length
  paused : out.complete = false → out.cells.val = limit

theorem advance_spec {vertices : Nat} {seeds guards : List Fact}
    (before : guarded_closure.Table) (limit : Usize) (h : TableAt vertices seeds guards before) :
    before.advance limit ⦃ ProgressAt vertices seeds guards before limit.val ⦄ := by
  unfold guarded_closure.Table.advance
  step with advance_loop_spec before limit 0#usize
    (⟨h, rfl, ⟨[], List.append_nil _⟩, le_rfl, by simp, by simp⟩)
    as ⟨after, cells, hAfter, hStop⟩
  have hCheck : decide (after.pivot = after.queue.len) = true ↔ after.pivot.val = after.queue.val.length := by
    rw [decide_eq_true_eq]
    exact ⟨fun he => by scalar_tac, fun hv => UScalar.eq_of_val_eq (by scalar_tac)⟩
  have hCharge : charge after = charge before + cells.val := hAfter.paid
  have hAttempts : candidates after ≤ candidates before + 2 * cells.val := by
    have ha := candidates_charge after
    have hb := candidates_charge before
    have hp : before.pivot.val ≤ after.pivot.val := hAfter.pivot_mono
    omega
  refine ⟨hAfter.table, hAfter.guard_eq, hAfter.published, hAfter.room, hCharge,
    hAttempts, hCheck, ?_⟩
  intro hClosed
  refine hStop.resolve_right ?_
  intro hEq
  change decide (after.pivot = after.queue.len) = false at hClosed
  rw [hCheck.mpr hEq] at hClosed
  contradiction

theorem ProgressAt.complete_counts {vertices : Nat} {seeds guards : List Fact}
    {before : guarded_closure.Table} {limit : Nat} {out : guarded_closure.Progress}
    (h : ProgressAt vertices seeds guards before limit out)
    (hPivot : before.pivot.val = 0) (hPartner : before.partner.val = 0)
    (complete : out.complete = true) :
    out.cells.val = triangle out.table.queue.val.length ∧
      candidates out.table = out.table.queue.val.length * out.table.queue.val.length := by
  have hEnd := h.complete.mp complete
  have hZero := h.table.atEnd hEnd
  have hPaid := h.paid
  unfold charge at hPaid
  rw [hEnd, hZero, hPivot, hPartner] at hPaid
  simp [triangle] at hPaid
  refine ⟨hPaid.symm, ?_⟩
  simp [candidates, hEnd, hZero]

theorem published_spec (table : guarded_closure.Table) :
    table.published ⦃ out => out.val = table.queue.val ⦄ := by
  rw [guarded_closure.Table.published, WP.spec_ok]
  simp [Vec.deref]

theorem advance_enough {vertices : Nat} {seeds guards : List Fact}
    (before : guarded_closure.Table) (limit : Usize) (h : TableAt vertices seeds guards before)
    (hFuel : triangle (vertices * vertices) ≤ charge before + limit.val) :
    before.advance limit ⦃ out => ProgressAt vertices seeds guards before limit.val out ∧ out.complete = true ⦄ := by
  refine WP.spec_mono (advance_spec before limit h) ?_
  intro out hp
  refine ⟨hp, ?_⟩
  cases hd : out.complete with
  | true => rfl
  | false =>
    have hOpen : out.table.pivot.val < out.table.queue.val.length := by
      apply lt_of_le_of_ne hp.table.pivotBound
      intro he
      rw [hp.complete.mpr he] at hd
      contradiction
    have hb := hp.table.charge_lt_of_open hOpen
    have hv := hp.paused hd
    have hPaid := hp.paid
    omega

end RwLogVerified.GuardedClosure
