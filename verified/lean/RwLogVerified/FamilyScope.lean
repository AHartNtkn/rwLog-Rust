import RwLogVerified.FamilyPorts
import RwLogVerified.RegionArena
import RwLogVerified.RelationalIndex

/-! Region ports have stable arena identities. Each imported factor owns its
descriptor memo, while equations route through the shared ports. -/
namespace RwLogVerified.FamilyScope

open Aeneas Aeneas.Std Result rwlog_family
open rwlog_certificate.rwlog_term.direct (System)
open rwlog_certificate.rwlog_term.view (Node)
open rwlog_relational.index (Radix)
open alloc.vec (Vec)
open FamilyPorts (Joint arena radix)

abbrev Records := Slice (U8 × Usize × Usize)

private theorem returned {α : Type} {run : Result α} {post : α → Prop}
    (checked : WP.spec run post) : ∃ value, run = .ok value ∧ post value := by
  cases run using Result.cases with
  | ret value => exact ⟨value, rfl, (WP.spec_ok value).mp checked⟩
  | vis _ _ => simp at checked
  | div => simp at checked

private theorem read {α : Type} {slice : Slice α} {i : Usize} {value : α}
    (found : slice.val[i.val]? = some value) : slice.index_usize i = .ok value := by
  simp [Slice.index_usize, found]

private theorem is_empty {stack : Vec Visit} (empty : stack.val = []) :
    stack.is_empty = .ok true := by
  simp [Vec.is_empty, empty]

private theorem memo_lookup {store : Radix} {memo : Nat → Option Usize}
    (known : RelationalIndex.At store memo) (key : Usize) :
    radix.get store key = .ok (memo key.val) := RelationalIndex.get_exact known key

/-- A port is the variable node at that same natural-numbered arena address. -/
def PortsAt (state : Joint) : Prop :=
  ∀ port : Usize, port.val < state.ports.val → state.arena.nodes.val[port.val]? = some (.Var port)

structure Allocating (state : Joint) : Prop where
  length : state.arena.nodes.val.length = state.ports.val
  width : state.arena.solver.width = state.ports
  portsAt : PortsAt state

theorem new_allocating : Product.new arena radix ⦃ state =>
    Allocating state ∧ state.walk.stack.val = [] ∧ RelationalIndex.At state.walk.memo (fun _ => none) ⦄ := by
  obtain ⟨system, started, nodes, width, _⟩ := returned RegionArena.new_spec
  obtain ⟨store, initialized, known, _⟩ := RelationalIndex.new_at
  have startArena : arena.new = .ok system := started
  have startIndex : radix.new = .ok store := initialized
  simp only [Product.new, Walk.new, Output.new, startArena, startIndex, bind_ok, WP.spec_ok]
  exact ⟨⟨by simp [nodes], width, fun port inside => by scalar_tac⟩, rfl, known⟩

/-- Each native allocation installs the next distinct port at the same slot
and arena address. Reaching the requested width leaves the state unchanged. -/
theorem allocate_exact (before : Joint) (width : Usize) (layout : Allocating before)
    (bounded : before.ports.val ≤ width.val) :
    Product.allocate arena radix before width ⦃ ready after => Allocating after ∧
      if ready then after = before ∧ before.ports = width
      else after.ports.val = before.ports.val + 1 ∧
        after.arena.nodes.val = before.arena.nodes.val ++ [.Var before.ports] ∧
        after = { before with arena := after.arena, ports := after.ports } ⦄ := by
  unfold Product.allocate
  by_cases done : before.ports = width
  · rw [ite_eq_left done, WP.spec_ok]
    exact ⟨layout, rfl, done⟩
  · rw [ite_eq_right done]
    have grows : before.ports.val < width.val := by
      apply Nat.lt_of_le_of_ne bounded
      exact fun same => done (UScalar.eq_of_val_eq same)
    have room : before.ports.val < Usize.max := by scalar_tac
    have arenaRoom : before.arena.nodes.val.length < Usize.max := by rwa [layout.length]
    have slotRoom : before.arena.solver.width.val < Usize.max := by rwa [layout.width]
    have fresh : arena.fresh before.arena ⦃ id after =>
        RegionArena.Added before.arena after id (.Var before.arena.solver.width) ∧
          after.solver.width.val = before.arena.solver.width.val + 1 ∧
          (RegionArena.Dense before.arena → RegionArena.Dense after) ⦄ :=
      RegionArena.fresh_spec before.arena arenaRoom slotRoom
    obtain ⟨⟨id, nextArena⟩, allocated, added, widened, _⟩ := returned fresh
    obtain ⟨next, advanced, raised⟩ := returned (Usize.add_spec (x := before.ports) (y := 1#usize)
      (by simpa using room))
    have nextAt : next.val = before.ports.val + 1 := by simpa using raised
    have nodesAt : nextArena.nodes.val = before.arena.nodes.val ++ [.Var before.ports] := by
      simpa only [layout.width] using added.nodes
    have nextLength : nextArena.nodes.val.length = next.val := by
      simp [nodesAt, layout.length, nextAt]
    have nextWidth : nextArena.solver.width = next :=
      UScalar.eq_of_val_eq (by simpa only [layout.width, nextAt] using widened)
    rw [allocated, bind_ok]
    change WP.spec (Std.bind (before.ports + 1#usize) _) _
    rw [advanced, bind_ok, WP.spec_ok]
    refine ⟨⟨nextLength, nextWidth, ?_⟩, nextAt, nodesAt, rfl⟩
    intro port inside
    change port.val < next.val at inside
    change nextArena.nodes.val[port.val]? = some (.Var port)
    by_cases previous : port.val < before.ports.val
    · have insideOld : port.val < before.arena.nodes.val.length := by rwa [layout.length]
      exact (added.read_old insideOld).trans (layout.portsAt port previous)
    · have same : port = before.ports := UScalar.eq_of_val_eq (by omega)
      have idAt : id = before.ports := UScalar.eq_of_val_eq (added.index.trans layout.length)
      subst port
      simpa only [idAt, layout.width] using added.read_new

/-- A ready descriptor in the column prefix queues exactly one zero-offset
equation using the corresponding argument. The original memo is retained. -/
theorem include_ready_column {before : Joint} {terms : Records}
    {columns guards arguments : Slice Usize} {first last root id port : Usize}
    {memo : Nat → Option Usize} (known : RelationalIndex.At before.walk.memo memo)
    (empty : before.walk.stack.val = []) (rootAt : columns.val[before.cursor.val]? = some root)
    (portAt : arguments.val[before.cursor.val]? = some port) (cached : memo root.val = some id)
    (room : before.arena.solver.state.pending.val.length < Usize.max) :
    ∃ after, Product.include arena radix before terms columns guards first last arguments = .ok (false, after) ∧
      RegionArena.Equated before.arena after.arena port id ∧ after.cursor.val = before.cursor.val + 1 ∧
      after = { before with arena := after.arena, cursor := after.cursor } := by
  have inside := (List.getElem?_eq_some_iff.mp portAt).1
  have inColumns : before.cursor < arguments.len := by scalar_tac
  have spare : before.cursor.val < Usize.max := inside.trans_le arguments.property
  have equate : arena.equate before.arena port id ⦃ after => RegionArena.Equated before.arena after port id ⦄ :=
    RegionArena.equate_spec before.arena port id room
  obtain ⟨stored, pushed, exactEquation⟩ := returned equate
  obtain ⟨next, moved, nextAt⟩ := returned (Usize.add_spec (x := before.cursor) (y := 1#usize)
    (by simpa using spare))
  refine ⟨{ before with arena := stored, cursor := next }, ?_, exactEquation, nextAt, rfl⟩
  simp [Product.include, is_empty empty, inColumns, read rootAt, read portAt,
    memo_lookup known, cached, pushed, moved]

private theorem remainder {cursor first last : Usize} {arguments : Slice Usize}
    (afterPorts : arguments.val.length ≤ cursor.val) (range : first.val ≤ last.val) :
    ∃ offset count : Usize, (cursor - arguments.len : Result Usize) = .ok offset ∧
      (last - first : Result Usize) = .ok count ∧
      offset.val = cursor.val - arguments.val.length ∧ count.val = last.val - first.val := by
  obtain ⟨offset, removed, offsetAt⟩ := returned (Usize.sub_spec (x := cursor) (y := arguments.len)
    (by scalar_tac))
  obtain ⟨count, measured, countAt⟩ := returned (Usize.sub_spec (x := last) (y := first) range)
  exact ⟨offset, count, removed, measured, by simpa using offsetAt.1, countAt.1⟩

/-- A ready guard is appended to the shared residual store without adding an
equation or changing the factor memo. -/
theorem include_ready_guard {before : Joint} {terms : Records}
    {columns guards arguments : Slice Usize} {first last root id : Usize}
    {memo : Nat → Option Usize} (known : RelationalIndex.At before.walk.memo memo)
    (empty : before.walk.stack.val = []) (afterPorts : arguments.val.length ≤ before.cursor.val)
    (inRange : before.cursor.val - arguments.val.length < last.val - first.val)
    (rootAt : guards.val[first.val + (before.cursor.val - arguments.val.length)]? = some root)
    (cached : memo root.val = some id) (cursorRoom : before.cursor.val < Usize.max)
    (guardRoom : before.guards.val.length < Usize.max) :
    ∃ after, Product.include arena radix before terms columns guards first last arguments = .ok (false, after) ∧
      after.guards.val = before.guards.val ++ [id] ∧ after.cursor.val = before.cursor.val + 1 ∧
      after = { before with guards := after.guards, cursor := after.cursor } := by
  have past : ¬ before.cursor < arguments.len := by scalar_tac
  obtain ⟨offset, count, removed, measured, offsetAt, countAt⟩ :=
    remainder afterPorts (by omega : first.val ≤ last.val)
  have more : offset ≠ count := fun same => by rw [same, countAt] at offsetAt; omega
  have inside := (List.getElem?_eq_some_iff.mp rootAt).1
  have room : first.val + offset.val ≤ Usize.max := by
    rw [offsetAt]
    exact inside.le.trans guards.property
  obtain ⟨position, located, positionAt⟩ := returned (Usize.add_spec (x := first) (y := offset) room)
  have physical : guards.val[position.val]? = some root := by rwa [positionAt, offsetAt]
  obtain ⟨stored, pushed, exactGuards⟩ := returned (Vec.push_spec before.guards id guardRoom)
  obtain ⟨next, moved, nextAt⟩ := returned (Usize.add_spec (x := before.cursor) (y := 1#usize)
    (by simpa using cursorRoom))
  refine ⟨{ before with guards := stored, cursor := next }, ?_, exactGuards, nextAt, rfl⟩
  simp [Product.include, is_empty empty, past, removed, measured, more, located, read physical,
    memo_lookup known, cached, pushed, moved]

/-- Finishing one factor starts the next with an empty descriptor memo and
cursor zero. The joint arena, ports, equations and collected guards are kept. -/
theorem include_done {before : Joint} {terms : Records}
    {columns guards arguments : Slice Usize} {first last : Usize}
    (empty : before.walk.stack.val = []) (afterPorts : arguments.val.length ≤ before.cursor.val)
    (range : first.val ≤ last.val)
    (finished : before.cursor.val - arguments.val.length = last.val - first.val) :
    ∃ after, Product.include arena radix before terms columns guards first last arguments = .ok (true, after) ∧
      after.walk.stack.val = [] ∧ RelationalIndex.At after.walk.memo (fun _ => none) ∧
      after = { before with walk := after.walk, cursor := 0#usize } := by
  have past : ¬ before.cursor < arguments.len := by scalar_tac
  obtain ⟨offset, count, removed, measured, offsetAt, countAt⟩ := remainder afterPorts range
  have complete : offset = count := UScalar.eq_of_val_eq (offsetAt.trans (finished.trans countAt.symm))
  obtain ⟨store, initialized, known, _⟩ := RelationalIndex.new_at
  have fresh : radix.new = .ok store := initialized
  refine ⟨{ before with walk := ⟨Vec.new Visit, store⟩, cursor := 0#usize }, ?_, rfl, known, rfl⟩
  simp [Product.include, is_empty empty, past, removed, measured, complete, Walk.new, fresh]

private theorem take_enter {before : Walk Radix} {key : Usize} {earlier : List Visit}
    (top : before.stack.val = earlier ++ [.Enter key]) :
    ∃ after, Walk.next radix before = .ok (some (.Enter key), after) ∧
      after.stack.val = earlier ∧ after.memo = before.memo := by
  have lengthAt : before.stack.len.val = earlier.length + 1 := by simp [top]
  have nonempty : before.stack.len ≠ 0#usize := fun zero => by
    rw [zero] at lengthAt
    simp at lengthAt
  obtain ⟨position, backed, positionAt⟩ := returned (Usize.sub_spec (x := before.stack.len) (y := 1#usize)
    (by simp [lengthAt]))
  have lastAt : position.val = earlier.length := by simpa [lengthAt] using positionAt.1
  have readTop : before.stack.index_usize position = .ok (.Enter key) := by
    simp [Vec.index_usize, top, lastAt]
  obtain ⟨stack, resized, contents⟩ := returned
    (Vec.resize_spec Visit.Insts.CoreCloneClone before.stack position (.Enter key) rfl)
  refine ⟨{ before with stack }, ?_, ?_, rfl⟩
  · simp [Walk.next, nonempty, backed, readTop, resized]
  · simpa [List.resize, top, lastAt] using contents

/-- An uncached variable descriptor allocates the next node and records it in
this factor's memo. Its source slot is never used as a joint arena address. -/
theorem import_fresh {before : Walk Radix} {system : System} {terms : Records}
    {key slot unused : Usize} {earlier : List Visit} {memo : Nat → Option Usize}
    (top : before.stack.val = earlier ++ [.Enter key])
    (variableAt : terms.val[key.val]? = some (0#u8, slot, unused))
    (known : RelationalIndex.At before.memo memo) (uncached : memo key.val = none)
    (indexRoom : before.memo.nodes.val.length + RelationalIndex.keyWidth key.val ≤ Usize.max)
    (keyRoom : before.memo.keys.val < Usize.max) (arenaRoom : system.nodes.val.length < Usize.max)
    (slotRoom : system.solver.width.val < Usize.max) :
    ∃ after joint, Walk.import radix arena before system terms = .ok (after, joint) ∧
      after.stack.val = earlier ∧
      RelationalIndex.At after.memo (RelationalIndex.updated memo key.val system.nodes.len) ∧
      RegionArena.Added system joint system.nodes.len (.Var system.solver.width) ∧
      joint.solver.width.val = system.solver.width.val + 1 := by
  obtain ⟨next, popped, stackAt, memoKept⟩ := take_enter top
  have absent : radix.get next.memo key = .ok none := by rw [memoKept, memo_lookup known, uncached]
  have fresh : arena.fresh system ⦃ id joint =>
      RegionArena.Added system joint id (.Var system.solver.width) ∧
        joint.solver.width.val = system.solver.width.val + 1 ∧
        (RegionArena.Dense system → RegionArena.Dense joint) ⦄ :=
    RegionArena.fresh_spec system arenaRoom slotRoom
  obtain ⟨⟨id, joint⟩, allocated, added, widened, _⟩ := returned fresh
  have idAt : id = system.nodes.len := UScalar.eq_of_val_eq (added.index.trans (Vec.len_val _).symm)
  subst id
  have capacity : before.memo.keys.val + (if (memo key.val).isNone then 1 else 0) ≤ Usize.max := by
    simp only [uncached, Option.isNone_none, ite_true]
    omega
  obtain ⟨store, written, indexed, _, _⟩ :=
    RelationalIndex.insert_exact known key system.nodes.len indexRoom capacity
  have set : radix.set next.memo key system.nodes.len = .ok store := by
    rw [memoKept]
    change Std.bind (before.memo.insert_value key system.nodes.len) _ = .ok store
    rw [written, bind_ok]
    rfl
  refine ⟨{ next with memo := store }, joint, ?_, stackAt, indexed, added, widened⟩
  simp [Walk.import, popped, absent, core.option.Option.is_some, read variableAt, allocated, set]
  rfl

end RwLogVerified.FamilyScope
