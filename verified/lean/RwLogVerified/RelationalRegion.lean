import RwlogRelational.Funs

/-! Storage effects of the concrete extracted relational region builder. -/

namespace RwLogVerified.RelationalRegion

open Aeneas Aeneas.Std Result ControlFlow rwlog_relational

abbrev Bucket := alloc.vec.Vec Usize
abbrev Incidence := alloc.vec.Vec Bucket

/-- A binary region exposes its two allocated ports and has no factors. -/
theorem binary :
    planner.Region.binary ⦃ region =>
      region.interface.val = [0#usize, 1#usize] ∧
      region.factors.val = [] ∧
      region.incidence.val.map (·.val) = [[], []] ⦄ := by
  unfold planner.Region.binary
  step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) (0#usize)
    (by change 0 < Usize.max; scalar_tac) as ⟨first, addedFirst⟩
  step with alloc.vec.Vec.push_spec first (1#usize)
    (by rw [addedFirst]; change 1 < Usize.max; scalar_tac) as ⟨both, addedBoth⟩
  step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new Bucket) (alloc.vec.Vec.new Usize)
    (by change 0 < Usize.max; scalar_tac) as ⟨firstBucket, addedFirstBucket⟩
  step with alloc.vec.Vec.push_spec firstBucket (alloc.vec.Vec.new Usize)
    (by rw [addedFirstBucket]; change 1 < Usize.max; scalar_tac) as ⟨bothBuckets, addedBothBuckets⟩
  simp [addedBoth, addedFirst, addedBothBuckets, addedFirstBucket, alloc.vec.Vec.new]

/-- Fresh existential ports extend the index without changing the visible interface. -/
theorem fresh (region : planner.Region) (room : region.incidence.val.length < Usize.max) :
    region.fresh ⦃ port after =>
      port.val = region.incidence.val.length ∧
      after.interface = region.interface ∧
      after.factors = region.factors ∧
      after.incidence.val = region.incidence.val ++ [alloc.vec.Vec.new Usize] ⦄ := by
  unfold planner.Region.fresh
  step with alloc.vec.Vec.push_spec region.incidence (alloc.vec.Vec.new Usize) room as ⟨next, stored⟩
  exact ⟨alloc.vec.Vec.len_val _, stored⟩

/-- One copy of the new factor ID is appended for each occurrence of the port. -/
def copies (port : Nat) (factor : Usize) (arguments : List Usize) : List Usize :=
  arguments.filterMap fun argument => if argument.val = port then some factor else none

/-- Applying a factor preserves the port set and appends exactly its incidence entries. -/
def Added (before after : Incidence) (factor : Usize) (arguments : List Usize) : Prop :=
  after.val.length = before.val.length ∧
    ∀ {port bucket}, before.val[port]? = some bucket → ∃ next,
      after.val[port]? = some next ∧ next.val = bucket.val ++ copies port factor arguments

private theorem prefix_split {arguments : List Usize} {i : Nat} (inside : i < arguments.length) :
    arguments.take (i + 1) = arguments.take i ++ [arguments[i]] := by
  exact List.take_succ_eq_append_getElem inside

private theorem extended_copies {arguments : List Usize} {i port : Nat} {selected factor : Usize}
    (inside : i < arguments.length) (read : arguments[i] = selected) :
    copies port factor (arguments.take (i + 1)) =
      copies port factor (arguments.take i) ++
        (if selected.val = port then [factor] else []) := by
  rw [prefix_split inside, read]
  simp only [copies, List.filterMap_append]
  split <;> simp_all

private theorem factor_loop (base : Incidence) (arguments : alloc.vec.Vec Usize) (index : Usize)
    (inside : ∀ argument ∈ arguments.val, argument.val < base.val.length)
    (room : ∀ {port bucket}, base.val[port]? = some bucket →
      bucket.val.length + (copies port index arguments.val).length ≤ Usize.max) :
    planner.Region.factor_loop base arguments index 0#usize ⦃ result =>
      Added base result index arguments.val ⦄ := by
  unfold planner.Region.factor_loop
  apply loop.spec_decr_nat
    (fun (state : Incidence × Usize) => arguments.val.length - state.2.val)
    (fun state => state.2.val ≤ arguments.val.length ∧
      Added base state.1 index (arguments.val.take state.2.val))
  · rintro ⟨current, cursor⟩ ⟨upper, length, added⟩
    dsimp only at upper length added ⊢
    simp only [planner.Region.factor_loop.body]
    split
    · rename_i active
      have argumentIn : cursor.val < arguments.val.length := by scalar_tac
      step with alloc.vec.Vec.index_usize_spec arguments cursor argumentIn as ⟨selected, selectedAt⟩
      have selectedIn : selected.val < base.val.length :=
        inside selected (by rw [selectedAt]; exact List.getElem_mem argumentIn)
      have selectedNow : selected.val < current.val.length := by omega
      have initialAt : base.val[selected.val]? = some base.val[selected.val] :=
        List.getElem?_eq_getElem selectedIn
      obtain ⟨old, oldAt, oldVal⟩ := added initialAt
      step with alloc.vec.Vec.index_mut_usize_spec current selected selectedNow as ⟨bucket, write, read, update⟩
      have same : bucket = old := by
        rw [List.getElem?_eq_getElem selectedNow, ← read, Option.some.injEq] at oldAt
        exact oldAt
      have roomHere : bucket.val.length < Usize.max := by
        have bounded := room initialAt
        have allCopies :
            copies selected.val index arguments.val =
              copies selected.val index (arguments.val.take cursor.val) ++
                index :: copies selected.val index (arguments.val.drop (cursor.val + 1)) := by
          conv_lhs => rw [← List.take_append_drop cursor.val arguments.val]
          rw [List.drop_eq_getElem_cons argumentIn, ← selectedAt]
          simp [copies]
        rw [allCopies] at bounded
        rw [same, oldVal]
        simp only [List.length_append, List.length_cons] at bounded ⊢
        omega
      step with alloc.vec.Vec.push_spec bucket index roomHere as ⟨nextBucket, stored⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, moved⟩
      have nextAt : next.val = cursor.val + 1 := moved
      refine ⟨by omega, ?_, by omega⟩
      rw [update]
      refine ⟨by simpa [alloc.vec.Vec.set] using length, ?_⟩
      · intro port initial lookup
        rw [alloc.vec.Vec.set_val_eq]
        rw [nextAt, extended_copies argumentIn selectedAt.symm]
        by_cases selectedPort : selected.val = port
        · subst port
          have : initial = base.val[selected.val] := Option.some.inj (lookup.symm.trans initialAt)
          subst initial
          exact ⟨nextBucket, List.getElem?_set_self selectedNow, by
            simp [stored, same, oldVal, List.append_assoc]⟩
        · obtain ⟨previous, previousAt, previousVal⟩ := added lookup
          exact ⟨previous, by rw [List.getElem?_set_ne selectedPort, previousAt], by
            simp [selectedPort, previousVal]⟩
    · rename_i done
      have final : cursor.val = arguments.val.length := by scalar_tac
      rw [WP.spec_ok]
      refine ⟨length, ?_⟩
      intro port bucket lookup
      simpa only [final, List.take_length] using added (port := port) (bucket := bucket) lookup
  · exact ⟨by simp, ⟨rfl, fun lookup => ⟨_, lookup, by simp [copies]⟩⟩⟩

theorem factor (region : planner.Region) (predicate : planner.Predicate)
    (arguments : alloc.vec.Vec Usize)
    (inside : ∀ argument ∈ arguments.val, argument.val < region.incidence.val.length)
    (room : ∀ {port bucket}, region.incidence.val[port]? = some bucket →
      bucket.val.length + (copies port region.factors.len arguments.val).length ≤ Usize.max)
    (factorRoom : region.factors.val.length < Usize.max) :
    region.factor predicate arguments ⦃ after =>
      after.interface = region.interface ∧
      after.factors.val = region.factors.val ++ [⟨predicate, arguments⟩] ∧
      Added region.incidence after.incidence region.factors.len arguments.val ⦄ := by
  unfold planner.Region.factor
  step with factor_loop region.incidence arguments region.factors.len inside room as ⟨incidence, indexed⟩
  step with alloc.vec.Vec.push_spec region.factors (⟨predicate, arguments⟩ : planner.Factor)
    factorRoom as ⟨factors, appended⟩
  exact ⟨appended, indexed⟩

theorem Added.mem_iff {before after : Incidence} {factor : Usize} {arguments : List Usize}
    (added : Added before after factor arguments) {port : Nat} {bucket : Bucket}
    (old : before.val[port]? = some bucket) :
    ∃ next, after.val[port]? = some next ∧
      (factor ∈ next.val ↔ factor ∈ bucket.val ∨ ∃ argument ∈ arguments, argument.val = port) := by
  obtain ⟨next, found, content⟩ := added.2 old
  refine ⟨next, found, ?_⟩
  rw [content, List.mem_append]
  apply or_congr Iff.rfl
  simp only [copies, List.mem_filterMap]
  constructor
  · rintro ⟨argument, member, write⟩
    exact ⟨argument, member, by split at write <;> simp_all⟩
  · rintro ⟨argument, member, selected⟩
    exact ⟨argument, member, by simp [selected]⟩

abbrev WorkQueue := queue.Queue planner.Work
abbrev NativePlanner := planner.Planner index.Radix WorkQueue

abbrev workFifo : queue.Fifo WorkQueue planner.Work :=
  queue.Queue.Insts.Rwlog_relationalQueueFifo planner.Work.Insts.CoreMarkerCopy

abbrev regionIndex : index.Index index.Radix := index.Radix.Insts.Rwlog_relationalIndexIndex

/-- The leaf consumes its queued visit, appends one factor to the visited region,
and preserves every other region and the source index. -/
def LoweredLeaf (before after : NativePlanner) (rest : WorkQueue) (work : planner.Work)
    (original : planner.Region) (accepts : planner.Predicate → Prop) : Prop :=
  after.frontier = rest ∧ after.regions_at = before.regions_at ∧
    ∃ (updated : planner.Region) (factor : planner.Factor),
      after.regions.val = before.regions.val.set work.region.val updated ∧
      accepts factor.predicate ∧ factor.arguments.val = [work.first, work.last] ∧
      updated.interface = original.interface ∧
      updated.factors.val = original.factors.val ++ [factor] ∧
      Added original.incidence updated.incidence original.factors.len factor.arguments.val

private theorem lower_leaf_append (before : NativePlanner) (rest : WorkQueue) (work : planner.Work)
    (original : planner.Region) (predicate : planner.Predicate) (accepts : planner.Predicate → Prop)
    (accepted : accepts predicate)
    (regionAt : before.regions.val[work.region.val]? = some original)
    (firstIn : work.first.val < original.incidence.val.length)
    (lastIn : work.last.val < original.incidence.val.length)
    (room : ∀ {port bucket}, original.incidence.val[port]? = some bucket →
      bucket.val.length + (copies port original.factors.len [work.first, work.last]).length ≤ Usize.max)
    (factorRoom : original.factors.val.length < Usize.max) :
    (do
      let arguments ← alloc.vec.Vec.push (alloc.vec.Vec.new Usize) work.first
      let arguments ← alloc.vec.Vec.push arguments work.last
      let (region, write) ← alloc.vec.Vec.index_mut
        (core.slice.index.SliceIndexUsizeSlice planner.Region) before.regions work.region
      let updated ← region.factor predicate arguments
      ok { before with frontier := rest, regions := write updated }
    ) ⦃ result => LoweredLeaf before result rest work original accepts ⦄ := by
  step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) work.first
    (by change 0 < Usize.max; scalar_tac) as ⟨first, madeFirst⟩
  step with alloc.vec.Vec.push_spec first work.last
    (by rw [madeFirst]; change 1 < Usize.max; scalar_tac) as ⟨arguments, madeBoth⟩
  have argumentsAt : arguments.val = [work.first, work.last] := by
    simp [madeBoth, madeFirst, alloc.vec.Vec.new]
  obtain ⟨regionIn, readAt⟩ := List.getElem?_eq_some_iff.mp regionAt
  step with alloc.vec.Vec.index_mut_usize_spec before.regions work.region regionIn as
    ⟨region, write, read, update⟩
  rw [read, readAt]
  have inside : ∀ argument ∈ arguments.val, argument.val < original.incidence.val.length := by
    rw [argumentsAt]
    intro argument member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with eq | eq
    · simpa only [eq] using firstIn
    · simpa only [eq] using lastIn
  have currentRoom : ∀ {port bucket}, original.incidence.val[port]? = some bucket →
      bucket.val.length + (copies port original.factors.len arguments.val).length ≤ Usize.max := by
    intro port bucket lookup
    simpa only [argumentsAt] using room (port := port) (bucket := bucket) lookup
  step with factor original predicate arguments inside currentRoom
    factorRoom as ⟨updated, visible, appended, indexed⟩
  exact ⟨rfl, rfl, updated, ⟨predicate, arguments⟩, by simp only [update, alloc.vec.Vec.set_val_eq],
    accepted, argumentsAt, visible, appended, indexed⟩

theorem lower_empty (before : NativePlanner) (rest : WorkQueue) (work : planner.Work)
    (original : planner.Region) (left right firstGuard endGuard : Usize)
    (taken : queue.Queue.take_first planner.Work.Insts.CoreMarkerCopy before.frontier = .ok (some work, rest))
    (regionAt : before.regions.val[work.region.val]? = some original)
    (firstIn : work.first.val < original.incidence.val.length)
    (lastIn : work.last.val < original.incidence.val.length)
    (room : ∀ {port bucket}, original.incidence.val[port]? = some bucket →
      bucket.val.length + (copies port original.factors.len [work.first, work.last]).length ≤ Usize.max)
    (factorRoom : original.factors.val.length < Usize.max) :
    planner.Planner.lower regionIndex workFifo before (0#u8, left, right, firstGuard, endGuard)
      ⦃ after => LoweredLeaf before after rest work original (· = .Empty) ⦄ := by
  simp only [planner.Planner.lower, workFifo, queue.Queue.Insts.Rwlog_relationalQueueFifo,
    queue.Queue.Insts.Rwlog_relationalQueueFifo.take, taken, bind_ok]
  exact lower_leaf_append before rest work original .Empty _ rfl regionAt firstIn lastIn room factorRoom

theorem lower_pattern (before : NativePlanner) (rest : WorkQueue) (work : planner.Work)
    (original : planner.Region) (left right firstGuard endGuard : Usize)
    (taken : queue.Queue.take_first planner.Work.Insts.CoreMarkerCopy before.frontier = .ok (some work, rest))
    (regionAt : before.regions.val[work.region.val]? = some original)
    (firstIn : work.first.val < original.incidence.val.length)
    (lastIn : work.last.val < original.incidence.val.length)
    (room : ∀ {port bucket}, original.incidence.val[port]? = some bucket →
      bucket.val.length + (copies port original.factors.len [work.first, work.last]).length ≤ Usize.max)
    (factorRoom : original.factors.val.length < Usize.max) :
    planner.Planner.lower regionIndex workFifo before (1#u8, left, right, firstGuard, endGuard)
      ⦃ after => LoweredLeaf before after rest work original (fun predicate =>
        ∃ terms, predicate = .Pattern work.source terms firstGuard endGuard ∧ terms.val = [left, right]) ⦄ := by
  simp only [planner.Planner.lower, workFifo, queue.Queue.Insts.Rwlog_relationalQueueFifo,
    queue.Queue.Insts.Rwlog_relationalQueueFifo.take, taken, bind_ok]
  change (do
    let terms ← alloc.vec.Vec.push (alloc.vec.Vec.new Usize) left
    let terms ← alloc.vec.Vec.push terms right
    let arguments ← alloc.vec.Vec.push (alloc.vec.Vec.new Usize) work.first
    let arguments ← alloc.vec.Vec.push arguments work.last
    let (region, write) ← alloc.vec.Vec.index_mut
      (core.slice.index.SliceIndexUsizeSlice planner.Region) before.regions work.region
    let updated ← region.factor (.Pattern work.source terms firstGuard endGuard) arguments
    ok { before with frontier := rest, regions := write updated }
  ) ⦃ after => LoweredLeaf before after rest work original (fun predicate =>
    ∃ terms, predicate = .Pattern work.source terms firstGuard endGuard ∧ terms.val = [left, right]) ⦄
  step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) left
    (by change 0 < Usize.max; scalar_tac) as ⟨first, madeFirst⟩
  step with alloc.vec.Vec.push_spec first right
    (by rw [madeFirst]; change 1 < Usize.max; scalar_tac) as ⟨terms, madeBoth⟩
  have pair : terms.val = [left, right] := by simp [madeBoth, madeFirst, alloc.vec.Vec.new]
  simpa only [alloc.vec.Vec.index_mut_slice_index] using
    lower_leaf_append before rest work original (.Pattern work.source terms firstGuard endGuard)
    (fun predicate => ∃ fields, predicate = .Pattern work.source fields firstGuard endGuard ∧ fields.val = [left, right])
    ⟨terms, rfl, pair⟩ regionAt firstIn lastIn room factorRoom

abbrev pushWork := queue.Queue.push_last planner.Work.Insts.CoreMarkerCopy
abbrev takeWork := queue.Queue.take_first planner.Work.Insts.CoreMarkerCopy

/-- Both sides of conjunction retain the exact same visible variables. -/
theorem lower_and (before : NativePlanner) (rest first next : WorkQueue) (work : planner.Work)
    (left right firstGuard endGuard : Usize)
    (taken : takeWork before.frontier = .ok (some work, rest))
    (leftQueued : pushWork rest { work with source := left } = .ok first)
    (rightQueued : pushWork first { work with source := right } = .ok next) :
    planner.Planner.lower regionIndex workFifo before (3#u8, left, right, firstGuard, endGuard) =
      .ok { before with frontier := next } := by
  simp only [planner.Planner.lower, workFifo, queue.Queue.Insts.Rwlog_relationalQueueFifo,
    queue.Queue.Insts.Rwlog_relationalQueueFifo.take, taken, bind_ok]
  change (do
    let first ← pushWork rest { work with source := left }
    let next ← pushWork first { work with source := right }
    ok { before with frontier := next }) = _
  simp only [leftQueued, rightQueued, bind_tc_eq, bind_ok]

/-- Converse transports the queued visit by exchanging its two visible ports. -/
theorem lower_conv (before : NativePlanner) (rest next : WorkQueue) (work : planner.Work)
    (body unused firstGuard endGuard : Usize)
    (taken : takeWork before.frontier = .ok (some work, rest))
    (queued : pushWork rest { work with source := body, first := work.last, last := work.first } = .ok next) :
    planner.Planner.lower regionIndex workFifo before (5#u8, body, unused, firstGuard, endGuard) =
      .ok { before with frontier := next } := by
  simp only [planner.Planner.lower, workFifo, queue.Queue.Insts.Rwlog_relationalQueueFifo,
    queue.Queue.Insts.Rwlog_relationalQueueFifo.take, taken, bind_ok]
  change (do
    let next ← pushWork rest { work with source := body, first := work.last, last := work.first }
    ok { before with frontier := next }) = _
  simp only [queued, bind_tc_eq, bind_ok]

/-- Both visits use the same freshly allocated existential port. The source
index, other regions, visible interface, and existing factors are preserved. -/
theorem lower_seq (before : NativePlanner) (rest first next : WorkQueue) (work : planner.Work)
    (original : planner.Region) (left right firstGuard endGuard : Usize)
    (taken : takeWork before.frontier = .ok (some work, rest))
    (regionAt : before.regions.val[work.region.val]? = some original)
    (room : original.incidence.val.length < Usize.max)
    (leftQueued : pushWork rest { work with source := left, last := original.incidence.len } = .ok first)
    (rightQueued : pushWork first { work with source := right, first := original.incidence.len } = .ok next) :
    planner.Planner.lower regionIndex workFifo before (4#u8, left, right, firstGuard, endGuard)
      ⦃ after => ∃ updated,
        after = { before with frontier := next, regions := before.regions.set work.region updated } ∧
        updated.interface = original.interface ∧
        updated.factors = original.factors ∧
        updated.incidence.val = original.incidence.val ++ [alloc.vec.Vec.new Usize] ⦄ := by
  simp only [planner.Planner.lower, workFifo, queue.Queue.Insts.Rwlog_relationalQueueFifo,
    queue.Queue.Insts.Rwlog_relationalQueueFifo.take, taken, bind_ok, alloc.vec.Vec.index_mut_slice_index]
  change (do
    let (original, write) ← before.regions.index_mut_usize work.region
    let (middle, updated) ← original.fresh
    let first ← pushWork rest { work with source := left, last := middle }
    let next ← pushWork first { work with source := right, first := middle }
    ok { before with frontier := next, regions := write updated }) ⦃ after => _ ⦄
  obtain ⟨regionIn, readAt⟩ := List.getElem?_eq_some_iff.mp regionAt
  step with alloc.vec.Vec.index_mut_usize_spec before.regions work.region regionIn as
    ⟨region, write, read, update⟩
  rw [read, readAt]
  step with fresh original room as ⟨middle, updated, newAt, visible, factors, incidence⟩
  have exactPort : middle = original.incidence.len :=
    UScalar.eq_of_val_eq (newAt.trans (alloc.vec.Vec.len_val _).symm)
  rw [exactPort, leftQueued, bind_ok, rightQueued, bind_ok, WP.spec_ok]
  exact ⟨updated, by rw [update], visible, factors, incidence⟩

/-- A call factor uses the region ID returned by reserving its target. -/
theorem lower_call (before reserved : NativePlanner) (rest : WorkQueue) (work : planner.Work)
    (original : planner.Region) (source unused firstGuard endGuard target : Usize)
    (taken : takeWork before.frontier = .ok (some work, rest))
    (allocated : planner.Planner.reserve regionIndex workFifo { before with frontier := rest } source =
      .ok (target, reserved))
    (regionAt : reserved.regions.val[work.region.val]? = some original)
    (firstIn : work.first.val < original.incidence.val.length)
    (lastIn : work.last.val < original.incidence.val.length)
    (room : ∀ {port bucket}, original.incidence.val[port]? = some bucket →
      bucket.val.length + (copies port original.factors.len [work.first, work.last]).length ≤ Usize.max)
    (factorRoom : original.factors.val.length < Usize.max) :
    planner.Planner.lower regionIndex workFifo before (6#u8, source, unused, firstGuard, endGuard)
      ⦃ after => LoweredLeaf reserved after reserved.frontier work original (· = .Call target) ⦄ := by
  simp only [planner.Planner.lower, workFifo, queue.Queue.Insts.Rwlog_relationalQueueFifo,
    queue.Queue.Insts.Rwlog_relationalQueueFifo.take, taken, bind_ok]
  change (do
    let (target, reserved) ←
      planner.Planner.reserve regionIndex workFifo { before with frontier := rest } source
    let arguments ← alloc.vec.Vec.push (alloc.vec.Vec.new Usize) work.first
    let arguments ← alloc.vec.Vec.push arguments work.last
    let (region, write) ← alloc.vec.Vec.index_mut
      (core.slice.index.SliceIndexUsizeSlice planner.Region) reserved.regions work.region
    let updated ← region.factor (.Call target) arguments
    ok { reserved with regions := write updated }
  ) ⦃ after => _ ⦄
  simp only [allocated, bind_ok]
  exact lower_leaf_append reserved reserved.frontier work original (.Call target) _ rfl
    regionAt firstIn lastIn room factorRoom

/-- A choice factor keeps its alternatives in source order, including when
both source branches reserve the same region. -/
theorem lower_choice (before first reserved : NativePlanner) (rest : WorkQueue) (work : planner.Work)
    (original : planner.Region) (left right firstGuard endGuard leftID rightID : Usize)
    (taken : takeWork before.frontier = .ok (some work, rest))
    (leftAllocated : planner.Planner.reserve regionIndex workFifo { before with frontier := rest } left =
      .ok (leftID, first))
    (rightAllocated : planner.Planner.reserve regionIndex workFifo first right = .ok (rightID, reserved))
    (regionAt : reserved.regions.val[work.region.val]? = some original)
    (firstIn : work.first.val < original.incidence.val.length)
    (lastIn : work.last.val < original.incidence.val.length)
    (room : ∀ {port bucket}, original.incidence.val[port]? = some bucket →
      bucket.val.length + (copies port original.factors.len [work.first, work.last]).length ≤ Usize.max)
    (factorRoom : original.factors.val.length < Usize.max) :
    planner.Planner.lower regionIndex workFifo before (2#u8, left, right, firstGuard, endGuard)
      ⦃ after => LoweredLeaf reserved after reserved.frontier work original (fun predicate =>
        ∃ alternatives, predicate = .Choice alternatives ∧ alternatives.val = [leftID, rightID]) ⦄ := by
  simp only [planner.Planner.lower, workFifo, queue.Queue.Insts.Rwlog_relationalQueueFifo,
    queue.Queue.Insts.Rwlog_relationalQueueFifo.take, taken, bind_ok]
  change (do
    let (leftID, first) ←
      planner.Planner.reserve regionIndex workFifo { before with frontier := rest } left
    let (rightID, reserved) ← planner.Planner.reserve regionIndex workFifo first right
    let alternatives ← alloc.vec.Vec.push (alloc.vec.Vec.new Usize) leftID
    let alternatives ← alloc.vec.Vec.push alternatives rightID
    let arguments ← alloc.vec.Vec.push (alloc.vec.Vec.new Usize) work.first
    let arguments ← alloc.vec.Vec.push arguments work.last
    let (region, write) ← alloc.vec.Vec.index_mut
      (core.slice.index.SliceIndexUsizeSlice planner.Region) reserved.regions work.region
    let updated ← region.factor (.Choice alternatives) arguments
    ok { reserved with regions := write updated }
  ) ⦃ after => _ ⦄
  simp only [leftAllocated, bind_ok]
  change (do
    let (rightID, reserved) ← planner.Planner.reserve regionIndex workFifo first right
    let alternatives ← alloc.vec.Vec.push (alloc.vec.Vec.new Usize) leftID
    let alternatives ← alloc.vec.Vec.push alternatives rightID
    let arguments ← alloc.vec.Vec.push (alloc.vec.Vec.new Usize) work.first
    let arguments ← alloc.vec.Vec.push arguments work.last
    let (region, write) ← alloc.vec.Vec.index_mut
      (core.slice.index.SliceIndexUsizeSlice planner.Region) reserved.regions work.region
    let updated ← region.factor (.Choice alternatives) arguments
    ok { reserved with regions := write updated }
  ) ⦃ after => _ ⦄
  simp only [rightAllocated, bind_ok]
  step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) leftID
    (by change 0 < Usize.max; scalar_tac) as ⟨leftRef, madeLeft⟩
  step with alloc.vec.Vec.push_spec leftRef rightID
    (by rw [madeLeft]; change 1 < Usize.max; scalar_tac) as ⟨alternatives, madeBoth⟩
  have ordered : alternatives.val = [leftID, rightID] := by
    simp [madeBoth, madeLeft, alloc.vec.Vec.new]
  simpa only [alloc.vec.Vec.index_mut_slice_index] using
    lower_leaf_append reserved reserved.frontier work original (.Choice alternatives)
      (fun predicate => ∃ choices, predicate = .Choice choices ∧ choices.val = [leftID, rightID])
      ⟨alternatives, rfl, ordered⟩ regionAt firstIn lastIn room factorRoom

end RwLogVerified.RelationalRegion
