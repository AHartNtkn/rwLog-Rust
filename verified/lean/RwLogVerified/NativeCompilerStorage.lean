import RwlogNativeGraph.Laws
import RwLogVerified.NativeValidationEntry

/-! Exact admitted writes of the concrete canonical compiler's storage dictionary. -/

open Aeneas Aeneas.Std Result alloc.vec rwlog_native_graph

namespace RwLogVerified.NativeCompilerStorage

abbrev compilerStorage := plan.Compiler.Insts.Rwlog_graphAdapterStorage

abbrev find {K V : Type} [DecidableEq K] (index : native_storage.Index K V) (key : K) : Option V :=
  native_storage.Model.lookup key index.entries.val

@[simp] theorem local_size (compiler : plan.Compiler) :
    compilerStorage.local_size compiler = .ok compiler.locals.entries.len := rfl

@[simp] theorem named_root (compiler : plan.Compiler) (declaration : String) :
    compilerStorage.named_root compiler declaration = .ok (find compiler.definitions declaration) := rfl

theorem new_locals (compiler : plan.Compiler) :
    compilerStorage.new_locals compiler = .ok ({ compiler with locals := ⟨Vec.new _⟩ }) := by
  simp only [plan.Compiler.Insts.Rwlog_graphAdapterStorage.new_locals, native_storage.Index.new,
    native_storage.Model.new, bind_ok]

/-- A local entry reuses its first slot, issuing the supplied slot only for a
    fresh key. No other compiler field is mutated. -/
theorem local_entry (compiler : plan.Compiler) (key fallback : Usize)
    (room : compiler.locals.entries.val.length < Usize.max) :
    ∃ slots, compilerStorage.local_entry compiler key fallback =
      .ok ((find compiler.locals key).getD fallback, { compiler with locals := slots }) ∧
      slots.entries.val.length = compiler.locals.entries.val.length +
        (if (find compiler.locals key).isSome then 0 else 1) ∧
      (∀ query, find slots query = if key = query then some ((find compiler.locals key).getD fallback)
        else find compiler.locals query) := by
  obtain ⟨value, slots, called, selected, grew, finds⟩ :=
    native_storage.Model.getOrInsert_exact compiler.locals key fallback room
  refine ⟨slots, ?_, grew, ?_⟩
  · simp only [plan.Compiler.Insts.Rwlog_graphAdapterStorage.local_entry, native_storage.IndexUsizeUsize.get_or_insert,
      called, bind_ok, selected]
    rfl
  · simpa only [selected] using finds

/-- Repeated definition names keep their original root in the actual index. -/
theorem record_first (compiler : plan.Compiler) (declaration : String) (root : Usize)
    (room : compiler.definitions.entries.val.length < Usize.max) :
    ∃ roots, compilerStorage.record_first compiler declaration root =
      .ok ({ compiler with definitions := roots }) ∧
      roots.entries.val.length = compiler.definitions.entries.val.length +
        (if (find compiler.definitions declaration).isSome then 0 else 1) ∧
      (∀ query, find roots query = if declaration = query
        then (find compiler.definitions declaration).or (some root) else find compiler.definitions query) := by
  obtain ⟨value, roots, called, selected, grew, finds⟩ :=
    native_storage.Model.getOrInsert_exact compiler.definitions declaration root room
  refine ⟨roots, ?_, grew, ?_⟩
  · simp only [plan.Compiler.Insts.Rwlog_graphAdapterStorage.record_first, native_storage.IndexStringUsize.record_first,
      called, bind_ok]
    change Aeneas.Std.bind (ok roots) _ = _
    rw [bind_ok]
  · intro query
    change native_storage.Model.lookup query roots.entries.val = _
    rw [finds, selected]
    change (if declaration = query then some ((find compiler.definitions declaration).getD root)
      else find compiler.definitions query) = _
    cases find compiler.definitions declaration <;> rfl

/-- The span metadata update is local to the physical address map. -/
theorem note_ports (compiler : plan.Compiler) (pc left right : Usize)
    (room : compiler.span_ports.entries.val.length < Usize.max) :
    ∃ ports, compilerStorage.note_ports compiler pc left right =
      .ok ({ compiler with span_ports := ports }) ∧
      ports.entries.val.length ≤ compiler.span_ports.entries.val.length + 1 ∧
      (∀ query, find ports query = if pc = query then some (left, right) else find compiler.span_ports query) := by
  obtain ⟨ports, called, finds⟩ := native_storage.Model.insert_exact compiler.span_ports pc (left, right) room
  refine ⟨ports, ?_, ?_, finds⟩
  · simp only [plan.Compiler.Insts.Rwlog_graphAdapterStorage.note_ports, native_storage.IndexUsizePairUsizeUsize.insert,
      called, bind_ok]
    change Aeneas.Std.bind (ok ports) _ = _
    rw [bind_ok]
  · unfold native_storage.Model.insert at called
    dsimp only at called
    split at called
    · have same := congrArg Prod.snd (Result.ok_injective called)
      dsimp only at same
      subst ports
      rw [Vec.from_val]
      exact native_storage.Model.set_length_le ..
    · simp at called

/-- The join metadata update is local to the physical address map. -/
theorem note_boundary (compiler : plan.Compiler) (pc slot : Usize)
    (room : compiler.join_slots.entries.val.length < Usize.max) :
    ∃ joins, compilerStorage.note_boundary compiler pc slot =
      .ok ({ compiler with join_slots := joins }) ∧
      joins.entries.val.length ≤ compiler.join_slots.entries.val.length + 1 ∧
      (∀ query, find joins query = if pc = query then some slot else find compiler.join_slots query) := by
  obtain ⟨joins, called, finds⟩ := native_storage.Model.insert_exact compiler.join_slots pc slot room
  refine ⟨joins, ?_, ?_, finds⟩
  · simp only [plan.Compiler.Insts.Rwlog_graphAdapterStorage.note_boundary, native_storage.IndexUsizeUsize.insert,
      called, bind_ok]
    change Aeneas.Std.bind (ok joins) _ = _
    rw [bind_ok]
  · unfold native_storage.Model.insert at called
    dsimp only at called
    split at called
    · have same := congrArg Prod.snd (Result.ok_injective called)
      dsimp only at same
      subst joins
      rw [Vec.from_val]
      exact native_storage.Model.set_length_le ..
    · simp at called

/-- The borrowed name adapter reads the original source UTF-8 bytes. -/
theorem text_view (spelling : String)
    (room : (NativeValidationEntry.nameBytes spelling).length ≤ Usize.max) :
    native_storage.text_view spelling ⦃ bytes => bytes.val = NativeValidationEntry.nameBytes spelling ⦄ := by
  unfold native_storage.text_view native_storage.Model.textView
  have fits : spelling.toByteArray.toList.length ≤ Usize.max := by
    simpa [NativeValidationEntry.nameBytes] using room
  simp only [NativeValidationEntry.nameBytes, List.length_map, dite_eq_left fits]
  exact (WP.spec_ok _).mpr (Slice.from_val ..)

theorem insert_index_size {K V : Type} [DecidableEq K] (index after : native_storage.Index K V)
    (key : K) (value : V) (ran : native_storage.Model.insert index key value = .ok ((), after)) :
    after.entries.val.length ≤ index.entries.val.length + 1 := by
  unfold native_storage.Model.insert at ran
  dsimp only at ran
  split at ran
  · have same := congrArg Prod.snd (Result.ok_injective ran)
    dsimp only at same
    subst after
    rw [Vec.from_val]
    exact native_storage.Model.set_length_le ..
  · simp at ran

/-- Issuing a fresh spelling adds at most one entry to the physical symbol index. -/
theorem fresh_symbol_index_size (state : arena.Arena) (spelling : Str)
    (fresh : find state.symbol_ids spelling = none)
    (nameRoom : state.symbols.val.length < Usize.max)
    (indexRoom : state.symbol_ids.entries.val.length < Usize.max) :
    arena.Arena.intern_symbol state spelling ⦃ out =>
      out.2.symbol_ids.entries.val.length ≤ state.symbol_ids.entries.val.length + 1 ⦄ := by
  unfold arena.Arena.intern_symbol interning.intern_name
  simp only [native_storage.IndexSharedNameUsize.Insts.Rwlog_graphInterningSymbolIndexSharedName.find_symbol,
    native_storage.IndexSharedNameUsize.get_spelling, native_storage.Model.get, fresh,
    native_storage.IndexSharedNameUsize.Insts.Rwlog_graphInterningSymbolIndexSharedName.allocate_symbol,
    native_storage.SharedName.new,
    native_storage.IndexSharedNameUsize.Insts.Rwlog_graphInterningSymbolIndexSharedName.share_symbol,
    native_storage.SharedName.share, Std.bind_ok]
  unfold lowering.emit
  step with Vec.push_spec state.symbols spelling nameRoom as ⟨names, appended⟩
  obtain ⟨updated, inserted, _⟩ := native_storage.Model.insert_exact
    state.symbol_ids spelling (alloc.vec.Vec.len state.symbols) indexRoom
  simp only [Std.bind_ok,
    native_storage.IndexSharedNameUsize.Insts.Rwlog_graphInterningSymbolIndexSharedName.record_symbol,
    native_storage.IndexSharedNameUsize.insert, inserted]
  change WP.spec (Std.bind (.ok updated) _) _
  rw [Std.bind_ok, WP.spec_ok]
  exact insert_index_size _ _ _ _ inserted

/-- Name interning invokes the actual arena on the original UTF-8 spelling and
    leaves every other compiler field in place. -/
theorem intern_name (compiler : plan.Compiler) (spelling : String)
    (byteRoom : (NativeValidationEntry.nameBytes spelling).length ≤ Usize.max)
    (symbolRoom : compiler.arena.symbols.val.length < Usize.max)
    (indexRoom : compiler.arena.symbol_ids.entries.val.length < Usize.max)
    (readback : ∀ bytes id, find compiler.arena.symbol_ids bytes = some id →
      compiler.arena.symbols.val[id.val]? = some bytes) :
    compilerStorage.intern_name compiler spelling ⦃ out =>
      out.2 = { compiler with arena := out.2.arena } ∧
      compiler.arena.nodes = out.2.arena.nodes ∧ compiler.arena.widths = out.2.arena.widths ∧
      compiler.arena.ids = out.2.arena.ids ∧ compiler.arena.symbols.val <+: out.2.arena.symbols.val ∧
      (∃ bytes : Str, bytes.val = NativeValidationEntry.nameBytes spelling ∧
        out.2.arena.symbols.val[out.1.val]? = some bytes ∧
        find out.2.arena.symbol_ids bytes = some out.1) ⦄ := by
  change plan.Compiler.Insts.Rwlog_graphAdapterStorage.intern_name compiler spelling ⦃ _ ⦄
  unfold plan.Compiler.Insts.Rwlog_graphAdapterStorage.intern_name
  step with text_view spelling byteRoom as ⟨bytes, encoded⟩
  cases known : find compiler.arena.symbol_ids bytes with
  | some id =>
    have reused := NativeGraph.intern_symbol_existing compiler.arena bytes id known
    rw [reused, bind_ok]
    exact (WP.spec_ok _).mpr ⟨rfl, rfl, rfl, rfl, ⟨[], by simp⟩, bytes, encoded, readback bytes id known, known⟩
  | none =>
    step with NativeGraph.intern_symbol_new compiler.arena bytes known symbolRoom indexRoom
      as ⟨id, arena, atEnd, appended, keptNodes, keptWidths, keptIds, updated⟩
    have stored : arena.symbols.val[id.val]? = some bytes := by
      rw [atEnd, appended, List.getElem?_concat_length]
    exact ⟨keptNodes.symm, keptWidths.symm, keptIds.symm, ⟨[bytes], appended.symm⟩,
      bytes, encoded, stored, (updated bytes).trans (by simp)⟩

private abbrev Node := rwlog_native_graph.rwlog_term.view.Node

/-- A newly interned application points strictly into the issued prefix. -/
def ChildrenAdmitted (nodes : Vec Node) : Node → Prop
  | .App left right => left.val < nodes.val.length ∧ right.val < nodes.val.length
  | _ => True

/-- New node writes append at the next stable handle and keep every previous
    lookup. The consumed scope width is the result of the actual width reader. -/
theorem intern_fresh_node (before : arena.Arena) (node : Node) (width : Option Usize)
    (fresh : find before.ids node = none)
    (nodeRoom : before.nodes.val.length < Usize.max)
    (indexRoom : before.ids.entries.val.length < Usize.max)
    (widthRoom : before.widths.val.length < Usize.max)
    (children : ChildrenAdmitted before.nodes node)
    (widthRead : interning.scope_width before.widths.deref node = .ok width) :
    arena.Arena.intern before node ⦃ out =>
      out.1.val = before.nodes.val.length ∧ out.2.nodes.val = before.nodes.val ++ [node] ∧
      out.2.widths.val = before.widths.val ++ [width] ∧ out.2.symbols = before.symbols ∧
      out.2.symbol_ids = before.symbol_ids ∧
      out.2.ids.entries.val.length ≤ before.ids.entries.val.length + 1 ∧
      ∀ query, find out.2.ids query = if node = query then some out.1 else find before.ids query ⦄ := by
  unfold arena.Arena.intern interning.intern_scoped interning.intern_node
  simp only [native_storage.IndexNodeUsize.Insts.Rwlog_graphInterningNodeIndex.find_node,
    native_storage.IndexNodeUsize.get, native_storage.Model.get, fresh, bind_ok, Aeneas.Std.bind_assoc]
  have checks : (match node with
      | .Var _ | .Sym _ => ok node
      | .App left right => do
          massert (left < before.nodes.len)
          massert (right < before.nodes.len)
          ok node) ⦃ out => out = node ⦄ := by
    cases node with
    | Var _ | Sym _ => exact (WP.spec_ok _).mpr rfl
    | App left right =>
      obtain ⟨l, r⟩ := children
      dsimp only
      step with massert_spec (left < before.nodes.len) (by scalar_tac)
      step with massert_spec (right < before.nodes.len) (by scalar_tac)
  apply WP.spec_bind checks
  intro checked correct
  subst checked
  unfold lowering.emit
  step with Vec.push_spec before.nodes node nodeRoom as ⟨nodes, appended⟩
  obtain ⟨ids, wrote, readAt⟩ := native_storage.Model.insert_exact before.ids node before.nodes.len indexRoom
  simp only [native_storage.IndexNodeUsize.Insts.Rwlog_graphInterningNodeIndex.record_node,
    native_storage.IndexNodeUsize.insert, wrote, bind_ok]
  change WP.spec (Aeneas.Std.bind (ok ids) _) _
  simp only [bind_ok, ite_true, widthRead]
  step with Vec.push_spec before.widths width widthRoom as ⟨widths, wider⟩
  exact ⟨Vec.len_val _, appended, wider, insert_index_size _ _ _ _ wrote, readAt⟩

theorem scope_width_return (slots : Slice (Option Usize)) (node : Node) :
    ∃ width, interning.scope_width slots node = .ok width := by
  cases node with
  | Var _ | Sym _ => exact ⟨_, rfl⟩
  | App left right =>
    have view (term : Usize) :
        core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Option Usize)) slots term =
          ok slots.val[term.val]? := rfl
    simp only [interning.scope_width, view, bind_ok]
    cases lhs : slots.val[left.val]? with
    | none => exact ⟨_, rfl⟩
    | some value =>
      cases rhs : slots.val[right.val]? with
      | none => exact ⟨_, rfl⟩
      | some other =>
        cases value with
        | none => exact ⟨_, rfl⟩
        | some leftWidth =>
          cases other with
          | none => exact ⟨_, rfl⟩
          | some rightWidth =>
            by_cases less : leftWidth < rightWidth
            · exact ⟨some rightWidth, by simp [less]⟩
            · exact ⟨some leftWidth, by simp [less]⟩

/-- The actual compiler's node interning returns a stable requested handle.
    Its only writes occur in the arena node, width, and index vectors. -/
theorem intern_node (compiler : plan.Compiler) (node : Node)
    (nodeRoom : compiler.arena.nodes.val.length < Usize.max)
    (indexRoom : compiler.arena.ids.entries.val.length < Usize.max)
    (widthRoom : compiler.arena.widths.val.length < Usize.max)
    (children : ChildrenAdmitted compiler.arena.nodes node)
    (readback : ∀ prior handle, find compiler.arena.ids prior = some handle →
      compiler.arena.nodes.val[handle.val]? = some prior) :
    compilerStorage.intern_node compiler node ⦃ out =>
      out.2 = { compiler with arena := out.2.arena } ∧
      compiler.arena.nodes.val <+: out.2.arena.nodes.val ∧
      compiler.arena.widths.val <+: out.2.arena.widths.val ∧
      out.2.arena.symbols = compiler.arena.symbols ∧ out.2.arena.symbol_ids = compiler.arena.symbol_ids ∧
      out.2.arena.nodes.val[out.1.val]? = some node ∧ find out.2.arena.ids node = some out.1 ⦄ := by
  change plan.Compiler.Insts.Rwlog_graphAdapterStorage.intern_node compiler node ⦃ _ ⦄
  unfold plan.Compiler.Insts.Rwlog_graphAdapterStorage.intern_node
  cases cached : find compiler.arena.ids node with
  | some handle =>
    have present := readback node handle cached
    have older := (List.getElem?_eq_some_iff.mp present).1
    have distinct : handle ≠ compiler.arena.nodes.len := by
      intro same
      rw [same, Vec.len_val] at older
      exact Nat.lt_irrefl _ older
    rw [NativeGraph.intern_existing compiler.arena node handle cached distinct, bind_ok]
    exact (WP.spec_ok _).mpr ⟨rfl, ⟨[], by simp⟩, ⟨[], by simp⟩, rfl, rfl, present, cached⟩
  | none =>
    obtain ⟨width, readWidth⟩ := scope_width_return compiler.arena.widths.deref node
    step with intern_fresh_node compiler.arena node width cached nodeRoom indexRoom widthRoom children readWidth
      as ⟨id, after, fresh, nodes, widths, sameSymbols, sameSymbolIndex, _, stored⟩
    have present : after.nodes.val[id.val]? = some node := by rw [fresh, nodes, List.getElem?_concat_length]
    exact ⟨⟨[node], nodes.symm⟩, ⟨[width], widths.symm⟩, sameSymbols, sameSymbolIndex,
      present, (stored node).trans (by simp)⟩

end RwLogVerified.NativeCompilerStorage
