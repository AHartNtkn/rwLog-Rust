module
public import RwlogNativeGraph.Funs
public import RwlogNativeGraph.StorageLaw
@[expose] public section

open Aeneas Aeneas.Std Result rwlog_native_graph

namespace RwLogVerified.NativeGraph

theorem intern_symbol_existing (before : arena.Arena) (spelling : Str) (id : Usize)
    (found : native_storage.Model.lookup spelling before.symbol_ids.entries.val = some id) :
    arena.Arena.intern_symbol before spelling = .ok (id, before) := by
  simp [arena.Arena.intern_symbol, interning.intern_name,
    native_storage.IndexSharedNameUsize.Insts.Rwlog_graphInterningSymbolIndexSharedName.find_symbol,
    native_storage.IndexSharedNameUsize.get_spelling, native_storage.Model.get, found]

/-- A fresh spelling appends exactly one record at its stable handle. -/
theorem intern_symbol_new (before : arena.Arena) (spelling : Str)
    (fresh : native_storage.Model.lookup spelling before.symbol_ids.entries.val = none)
    (nameRoom : before.symbols.val.length < Usize.max)
    (indexRoom : before.symbol_ids.entries.val.length < Usize.max) :
    arena.Arena.intern_symbol before spelling ⦃ out =>
      out.1.val = before.symbols.val.length ∧
      out.2.symbols.val = before.symbols.val ++ [spelling] ∧
      out.2.nodes = before.nodes ∧ out.2.widths = before.widths ∧ out.2.ids = before.ids ∧
      ∀ read, native_storage.Model.lookup read out.2.symbol_ids.entries.val =
        if spelling = read then some out.1 else
          native_storage.Model.lookup read before.symbol_ids.entries.val ⦄ := by
  unfold arena.Arena.intern_symbol interning.intern_name
  simp only [native_storage.IndexSharedNameUsize.Insts.Rwlog_graphInterningSymbolIndexSharedName.find_symbol,
    native_storage.IndexSharedNameUsize.get_spelling, native_storage.Model.get, fresh,
    native_storage.IndexSharedNameUsize.Insts.Rwlog_graphInterningSymbolIndexSharedName.allocate_symbol,
    native_storage.SharedName.new,
    native_storage.IndexSharedNameUsize.Insts.Rwlog_graphInterningSymbolIndexSharedName.share_symbol,
    native_storage.SharedName.share, Std.bind_ok]
  unfold lowering.emit
  step with alloc.vec.Vec.push_spec before.symbols spelling nameRoom as ⟨names, appended⟩
  obtain ⟨updated, inserted, exactLookup⟩ := native_storage.Model.insert_exact
    before.symbol_ids spelling (alloc.vec.Vec.len before.symbols) indexRoom
  simp only [Std.bind_ok,
    native_storage.IndexSharedNameUsize.Insts.Rwlog_graphInterningSymbolIndexSharedName.record_symbol,
    native_storage.IndexSharedNameUsize.insert, inserted]
  change WP.spec (Std.bind (.ok updated) (fun value => .ok (alloc.vec.Vec.len before.symbols,
    { before with symbols := names, symbol_ids := value }))) _
  rw [Std.bind_ok, WP.spec_ok]
  exact ⟨rfl, appended, rfl, rfl, rfl, exactLookup⟩

/-- An issued node ID leaves the append-only arena untouched. -/
theorem intern_existing (before : arena.Arena) (node : rwlog_native_graph.rwlog_term.view.Node)
    (id : Usize) (found : native_storage.Model.lookup node before.ids.entries.val = some id)
    (prior : id ≠ alloc.vec.Vec.len before.nodes) :
    arena.Arena.intern before node = .ok (id, before) := by
  simp [arena.Arena.intern, interning.intern_scoped, interning.intern_node,
    native_storage.IndexNodeUsize.Insts.Rwlog_graphInterningNodeIndex.find_node,
    native_storage.IndexNodeUsize.get, native_storage.Model.get, found, prior]


@[simp] theorem root_instruction_spec (state : plan.Plan) :
    plan.Plan.root_instruction state = .ok state.root := rfl

@[simp] theorem instruction_count_spec (state : plan.Plan) :
    plan.Plan.instruction_count state = .ok (alloc.vec.Vec.len state.nodes) := rfl

@[simp] theorem arena_spec (state : plan.Plan) :
    plan.Plan.impl.arena state = .ok state.arena := rfl

@[simp] theorem arena_mut_spec (state : plan.Plan) :
    plan.Plan.arena_mut state = .ok (state.arena, fun arena => { state with arena }) := rfl

@[simp] theorem sort_declarations_spec (state : plan.Plan) :
    plan.Plan.sort_declarations state = .ok (alloc.vec.Vec.deref state.sorts) := rfl

end RwLogVerified.NativeGraph
