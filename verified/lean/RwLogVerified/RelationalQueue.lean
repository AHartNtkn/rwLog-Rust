import RwlogRelational.Funs

/-! The live linked slots and the reusable slots of the native planner queue. -/

namespace RwLogVerified.RelationalQueue

open Aeneas Aeneas.Std Result rwlog_relational
open alloc.vec (Vec)

private def firstId {B : Type} (cells : List (Usize × B)) : Option Usize :=
  cells.head?.map Prod.fst

private def lastId {B : Type} (cells : List (Usize × B)) : Option Usize :=
  cells.getLast?.map Prod.fst

private def Chain {A B : Type} (encode : B → Option A) (slots : List (queue.Slot A)) :
    List (Usize × B) → Prop
  | [] => True
  | (id, value) :: rest =>
    slots[id.val]? = some ⟨firstId rest, encode value⟩ ∧ Chain encode slots rest

private structure Layout {A : Type} (fifo : queue.Queue A)
    (live : List (Usize × A)) (vacant : List (Usize × Unit)) : Prop where
  first : fifo.first = firstId live
  last : fifo.last = lastId live
  free : fifo.free = firstId vacant
  liveChain : Chain some fifo.slots.val live
  freeChain : Chain (fun _ => none) fifo.slots.val vacant
  distinct : ((live.map Prod.fst) ++ (vacant.map Prod.fst)).Nodup

/-- The native queue represents `items` in next-pointer order. Reusable slots
are disjoint from live slots and carry no values. -/
def At {A : Type} (fifo : queue.Queue A) (items : List A) : Prop :=
  ∃ live vacant, Layout fifo live vacant ∧ live.map Prod.snd = items

private theorem read_slot {A : Type} {slots : Vec (queue.Slot A)} {id : Usize}
    {slot : queue.Slot A} (read : slots.val[id.val]? = some slot) :
    Vec.index (core.slice.index.SliceIndexUsizeSlice _) slots id = .ok slot := by
  rw [Vec.index_slice_index]
  simp [Vec.index_usize, read]

private theorem edit_slot {A : Type} {slots : Vec (queue.Slot A)} {id : Usize}
    {slot : queue.Slot A} (read : slots.val[id.val]? = some slot) :
    Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) slots id = .ok (slot, slots.set id) := by
  rw [Vec.index_mut_slice_index]
  simp [Vec.index_mut_usize, Vec.index_usize, read]

private theorem Chain.kept {A B : Type} {encode : B → Option A} {before after : List (queue.Slot A)}
    {cells : List (Usize × B)} (chain : Chain encode before cells)
    (keep : ∀ id ∈ cells.map Prod.fst, after[id.val]? = before[id.val]?) : Chain encode after cells := by
  induction cells with
  | nil => trivial
  | cons item rest ih =>
    obtain ⟨id, value⟩ := item
    exact ⟨(keep id (by simp)).trans chain.1,
      ih chain.2 (fun next appears => keep next (by simp [appears]))⟩

private theorem Chain.set_other {A B : Type} {encode : B → Option A} {slots : List (queue.Slot A)}
    {cells : List (Usize × B)} (chain : Chain encode slots cells) {edited : Usize}
    (fresh : edited ∉ cells.map Prod.fst) (slot : queue.Slot A) :
    Chain encode (slots.set edited.val slot) cells := by
  apply chain.kept
  intro id appears
  apply List.getElem?_set_ne
  intro equal
  obtain rfl := UScalar.eq_of_val_eq equal
  exact fresh appears

private theorem Chain.read_id {A B : Type} {encode : B → Option A} {slots : List (queue.Slot A)}
    {cells : List (Usize × B)} (chain : Chain encode slots cells) {id : Usize}
    (appears : id ∈ cells.map Prod.fst) : ∃ slot, slots[id.val]? = some slot := by
  induction cells with
  | nil => simp at appears
  | cons item rest ih =>
    obtain ⟨head, value⟩ := item
    rcases List.mem_cons.mp appears with rfl | later
    · exact ⟨_, chain.1⟩
    · exact ih chain.2 later

private theorem Chain.read_last {A B : Type} {encode : B → Option A} {slots : List (queue.Slot A)}
    {cells : List (Usize × B)} (chain : Chain encode slots cells) {item : Usize × B}
    (last : cells.getLast? = some item) : slots[item.1.val]? = some ⟨none, encode item.2⟩ := by
  induction cells with
  | nil => simp at last
  | cons first rest ih =>
    obtain ⟨head, value⟩ := first
    cases rest with
    | nil =>
      cases Option.some.inj last
      exact chain.1
    | cons next rest => exact ih chain.2 (by simpa using last)

theorem At.length_le_slots {A : Type} {fifo : queue.Queue A} {items : List A}
    (represented : At fifo items) : items.length ≤ fifo.slots.val.length := by
  obtain ⟨live, _, layout, rfl⟩ := represented
  have distinct := (List.nodup_append.mp layout.distinct).1
  have positions : ((live.map Prod.fst).map UScalar.val).Nodup :=
    List.Pairwise.map UScalar.val (fun _ _ different same => different (UScalar.eq_of_val_eq same)) distinct
  have within : (live.map Prod.fst).map UScalar.val ⊆ List.range fifo.slots.val.length := by
    intro index found
    obtain ⟨id, member, rfl⟩ := List.mem_map.mp found
    obtain ⟨_, read⟩ := layout.liveChain.read_id member
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp read
    exact List.mem_range.mpr bound
  simpa using positions.length_le_of_subset within

theorem new_spec {A : Type} (copy : core.marker.Copy A) :
    queue.Queue.new copy ⦃ fifo => At fifo [] ∧ fifo.slots.val = [] ⦄ := by
  simp only [queue.Queue.new, WP.spec_ok]
  exact ⟨⟨[], [], ⟨rfl, rfl, rfl, trivial, trivial, by simp⟩, rfl⟩, rfl⟩

theorem first_value_spec {A : Type} (copy : core.marker.Copy A) {fifo : queue.Queue A}
    {items : List A} (represented : At fifo items) : fifo.first_value copy = .ok items.head? := by
  obtain ⟨live, vacant, layout, rfl⟩ := represented
  cases live with
  | nil => simp [queue.Queue.first_value, layout.first, firstId]
  | cons item rest =>
    obtain ⟨id, value⟩ := item
    have atHead : fifo.first = some id := layout.first
    have read : fifo.slots.val[id.val]? = some ⟨firstId rest, some value⟩ := layout.liveChain.1
    simp [queue.Queue.first_value, atHead, read_slot read]

theorem take_first_spec {A : Type} (copy : core.marker.Copy A) {fifo : queue.Queue A}
    {items : List A} (represented : At fifo items) :
    fifo.take_first copy ⦃ item after =>
      item = items.head? ∧ At after items.tail ∧ after.slots.val.length = fifo.slots.val.length ⦄ := by
  obtain ⟨live, vacant, layout, rfl⟩ := represented
  cases live with
  | nil =>
    simp only [queue.Queue.take_first, layout.first, firstId, List.head?_nil, Option.map_none,
      List.map_nil, List.tail_nil, WP.spec_ok]
    exact ⟨rfl, ⟨[], vacant, layout, rfl⟩, rfl⟩
  | cons item rest =>
    obtain ⟨id, value⟩ := item
    have atHead : fifo.first = some id := layout.first
    have read : fifo.slots.val[id.val]? = some ⟨firstId rest, some value⟩ := layout.liveChain.1
    obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp read
    let freed : queue.Slot A := ⟨fifo.free, none⟩
    let slots := fifo.slots.set id freed
    have noDup : (id :: (rest.map Prod.fst ++ vacant.map Prod.fst)).Nodup := layout.distinct
    obtain ⟨fresh, _⟩ := List.nodup_cons.mp noDup
    have liveKept : Chain some slots.val rest := by
      simpa [slots] using Chain.set_other layout.liveChain.2
        (fun appears => fresh (List.mem_append_left _ appears)) freed
    have freeKept : Chain (fun _ => none) slots.val ((id, ()) :: vacant) := by
      change slots.val[id.val]? = some ⟨firstId vacant, none⟩ ∧ _
      refine ⟨?_, ?_⟩
      · simpa [slots, freed, layout.free] using
          (List.getElem?_set_self (l := fifo.slots.val) (a := freed) inside)
      · simpa [slots] using Chain.set_other layout.freeChain
          (fun appears => fresh (List.mem_append_right _ appears)) freed
    have unique : ((rest.map Prod.fst) ++ ((id, ()) :: vacant).map Prod.fst).Nodup :=
      (List.perm_middle (l₁ := rest.map Prod.fst) (l₂ := vacant.map Prod.fst)).symm.nodup noDup
    have returnedLast : (if core.option.Option.is_none (firstId rest) then ok none else ok fifo.last) =
        (.ok (lastId rest) : Result (Option Usize)) := by
      cases rest with
      | nil => rfl
      | cons head tail =>
        simpa [firstId, lastId, core.option.Option.is_none] using congrArg Result.ok layout.last
    simp only [queue.Queue.take_first, atHead, read_slot read, edit_slot read, bind_ok]
    rw [returnedLast, bind_ok]
    let after : queue.Queue A := { slots, first := firstId rest, last := lastId rest, free := some id }
    change WP.spec (.ok (some value, after)) _
    rw [WP.spec_ok]
    exact ⟨rfl, ⟨rest, (id, ()) :: vacant,
      ⟨rfl, rfl, rfl, liveKept, freeKept, unique⟩, rfl⟩, Vec.set_length fifo.slots id freed⟩

private theorem lastId_mem {B : Type} {cells : List (Usize × B)} {id : Usize}
    (last : lastId cells = some id) : id ∈ cells.map Prod.fst := by
  obtain ⟨item, read, equal⟩ := Option.map_eq_some_iff.mp last
  exact List.mem_map.mpr ⟨item, List.mem_of_getLast? read, equal⟩

private theorem Chain.append_link {A B : Type} {encode : B → Option A}
    {old next : List (queue.Slot A)} {cells : List (Usize × B)} (chain : Chain encode old cells)
    (distinct : (cells.map Prod.fst).Nodup) (fresh : Usize × B)
    (written : next[fresh.1.val]? = some ⟨none, encode fresh.2⟩)
    (keep : ∀ id, lastId cells ≠ some id → next[id.val]? = old[id.val]?)
    (linked : ∀ item, cells.getLast? = some item →
      next[item.1.val]? = some ⟨some fresh.1, encode item.2⟩) :
    Chain encode next (cells ++ [fresh]) := by
  obtain ⟨freshId, value⟩ := fresh
  induction cells with
  | nil => exact ⟨written, trivial⟩
  | cons item rest ih =>
    obtain ⟨id, oldValue⟩ := item
    obtain ⟨freshHead, distinctRest⟩ := List.nodup_cons.mp distinct
    cases rest with
    | nil => exact ⟨linked (id, oldValue) rfl, written, trivial⟩
    | cons second rest =>
      have different : lastId ((id, oldValue) :: second :: rest) ≠ some id := by
        intro same
        apply freshHead
        exact lastId_mem (by simpa [lastId] using same)
      refine ⟨(keep id different).trans chain.1, ih chain.2 distinctRest ?_ ?_⟩
      · simpa [lastId] using keep
      · simpa using linked

/-- The second half of the extracted insertion attaches the allocated slot. -/
private theorem attach_spec {A : Type} {fifo : queue.Queue A} {slots : Vec (queue.Slot A)}
    {live : List (Usize × A)} {vacant : List (Usize × Unit)} {fresh : Usize} {value : A}
    (first : fifo.first = firstId live) (last : fifo.last = lastId live)
    (liveChain : Chain some slots.val live) (freeChain : Chain (fun _ => none) slots.val vacant)
    (written : slots.val[fresh.val]? = some ⟨none, some value⟩)
    (distinct : (((live ++ [(fresh, value)]).map Prod.fst) ++ (vacant.map Prod.fst)).Nodup) :
    (match fifo.last with
    | none => ok { slots, first := some fresh, last := some fresh, free := firstId vacant }
    | some last => do
      let (slot, edit) ← slots.index_mut_usize last
      let updated := edit { slot with next := some fresh }
      ok { fifo with slots := updated, last := some fresh, free := firstId vacant }) ⦃ after =>
      At after (live.map Prod.snd ++ [value]) ∧ after.slots.val.length = slots.val.length ⦄ := by
  cases found : live.getLast? with
  | none =>
    have empty := List.getLast?_eq_none_iff.mp found
    subst live
    have noLast : fifo.last = none := last
    simp only [noLast, List.map_nil, List.nil_append, WP.spec_ok]
    exact ⟨⟨[(fresh, value)], vacant, ⟨rfl, rfl, rfl, ⟨written, trivial⟩, freeChain, distinct⟩,
      rfl⟩, trivial⟩
  | some item =>
    have atLast : fifo.last = some item.1 := by simpa [lastId, found] using last
    have read := liveChain.read_last found
    obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp read
    have member : item.1 ∈ live.map Prod.fst := List.mem_map.mpr
      ⟨item, List.mem_of_getLast? found, rfl⟩
    have lastDistinct := List.nodup_append.mp distinct
    obtain ⟨liveDistinct, _, separate⟩ := List.nodup_append.mp
      (by simpa using lastDistinct.1 : (live.map Prod.fst ++ [fresh]).Nodup)
    have freshLast : fresh ≠ item.1 := (separate item.1 member fresh (by simp)).symm
    let edited : queue.Slot A := ⟨some fresh, some item.2⟩
    let updated := slots.set item.1 edited
    have writtenStill : updated.val[fresh.val]? = some ⟨none, some value⟩ := by
      simpa [updated, List.getElem?_set_ne (fun equal => freshLast.symm (UScalar.eq_of_val_eq equal))]
        using written
    have liveAfter : Chain some updated.val (live ++ [(fresh, value)]) := by
      apply liveChain.append_link liveDistinct (fresh, value) writtenStill
      · intro id different
        have unequal : item.1.val ≠ id.val := by
          intro equal
          obtain rfl := UScalar.eq_of_val_eq equal
          exact different (by simp [lastId, found])
        simp [updated, List.getElem?_set_ne unequal]
      · intro other atLast
        obtain rfl := Option.some.inj (found.symm.trans atLast)
        simp [updated, edited, List.getElem?_set_self inside]
    have freeAfter : Chain (fun _ => none) updated.val vacant := by
      have fresh : item.1 ∉ vacant.map Prod.fst :=
        fun occurs => lastDistinct.2.2 item.1 (by simp [member]) item.1 occurs rfl
      simpa [updated] using freeChain.set_other fresh edited
    have firstAfter : fifo.first = firstId (live ++ [(fresh, value)]) := by
      rw [first]
      cases live with
      | nil => simp at found
      | cons => rfl
    have edit := edit_slot read
    rw [Vec.index_mut_slice_index] at edit
    simp only [atLast, edit, bind_ok]
    let after := { fifo with slots := updated, last := some fresh, free := firstId vacant }
    change WP.spec (.ok after) _
    rw [WP.spec_ok]
    have afterLast : after.last = lastId (live ++ [(fresh, value)]) := by
      change some fresh = lastId (live ++ [(fresh, value)])
      simp [lastId]
    refine ⟨⟨live ++ [(fresh, value)], vacant,
      ⟨firstAfter, afterLast, rfl, liveAfter, freeAfter, distinct⟩, by simp⟩,
      Vec.set_length slots item.1 edited⟩

/-- Insertion appends one logical item. Reusing a free slot needs no extra
capacity, while insertion without a free slot grows the arena by exactly one. -/
theorem push_last_spec {A : Type} (copy : core.marker.Copy A) {fifo : queue.Queue A}
    {items : List A} (represented : At fifo items) (value : A)
    (room : fifo.free = none → fifo.slots.val.length < Usize.max) :
    fifo.push_last copy value ⦃ after => At after (items ++ [value]) ∧
      after.slots.val.length = fifo.slots.val.length + (if fifo.free.isNone then 1 else 0) ⦄ := by
  obtain ⟨live, vacant, layout, rfl⟩ := represented
  let cell : queue.Slot A := ⟨none, some value⟩
  cases vacant with
  | nil =>
    have freeAt : fifo.free = none := layout.free
    let fresh := Vec.len fifo.slots
    have index : fresh.val = fifo.slots.val.length := Vec.len_val _
    have newId : fresh ∉ live.map Prod.fst := by
      intro appears
      obtain ⟨slot, found⟩ := layout.liveChain.read_id appears
      obtain ⟨within, _⟩ := List.getElem?_eq_some_iff.mp found
      omega
    have distinct : (((live ++ [(fresh, value)]).map Prod.fst) ++
        ([] : List (Usize × Unit)).map Prod.fst).Nodup := by
      have unique : (live.map Prod.fst).Nodup := by simpa using layout.distinct
      simp only [List.map_append, List.map_cons, List.map_nil, List.append_nil, List.nodup_append]
      exact ⟨unique, by simp, fun id occurs other equal => by
        obtain rfl := List.mem_singleton.mp equal
        rintro rfl
        exact newId occurs⟩
    simp only [queue.Queue.push_last, freeAt]
    step with Vec.push_spec fifo.slots cell (room freeAt) as ⟨slots, appended⟩
    have liveChain : Chain some slots.val live := by
      apply layout.liveChain.kept
      intro id appears
      obtain ⟨slot, found⟩ := layout.liveChain.read_id appears
      obtain ⟨within, _⟩ := List.getElem?_eq_some_iff.mp found
      rw [appended, List.getElem?_append_left within]
    have newCell : slots.val[fresh.val]? = some cell := by
      rw [appended, index, List.getElem?_append_right (by omega)]
      simp [cell]
    refine WP.spec_mono (attach_spec (vacant := []) layout.first layout.last liveChain trivial newCell distinct) ?_
    intro after answer
    exact ⟨answer.1, by simpa [appended] using answer.2⟩
  | cons item vacant =>
    obtain ⟨fresh, marker⟩ := item
    have freeAt : fifo.free = some fresh := layout.free
    have read : fifo.slots.val[fresh.val]? = some ⟨firstId vacant, none⟩ := layout.freeChain.1
    obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp read
    let slots := fifo.slots.set fresh cell
    have order := List.nodup_append.mp layout.distinct
    have liveChain : Chain some slots.val live := by
      have disjoint : fresh ∉ live.map Prod.fst :=
        fun appears => order.2.2 fresh appears fresh (by simp) rfl
      simpa [slots] using layout.liveChain.set_other disjoint cell
    have freeChain : Chain (fun _ => none) slots.val vacant := by
      simpa [slots] using layout.freeChain.2.set_other (List.nodup_cons.mp order.2.1).1 cell
    have newCell : slots.val[fresh.val]? = some cell := by
      simp [slots, List.getElem?_set_self inside]
    have distinct : (((live ++ [(fresh, value)]).map Prod.fst) ++ (vacant.map Prod.fst)).Nodup := by
      simpa [List.append_assoc] using layout.distinct
    simp only [queue.Queue.push_last, freeAt, read_slot read, edit_slot read, bind_ok,
      Vec.index_mut_slice_index]
    refine WP.spec_bind (Pₘ := fun output => output = (slots, firstId vacant, fresh)) ?_ ?_
    · exact (WP.spec_ok (slots, firstId vacant, fresh)).2 rfl
    · rintro _ rfl
      refine WP.spec_mono (attach_spec layout.first layout.last liveChain freeChain newCell distinct) ?_
      intro after answer
      exact ⟨answer.1, by simpa [slots] using answer.2⟩

end RwLogVerified.RelationalQueue
