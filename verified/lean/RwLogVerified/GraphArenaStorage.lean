import RwLogVerified.GraphAdapterState

/-! Projecting the native compiler fields discharges the two Arena write contracts using the
actual append-and-index kernels. The projection laws state which Rust fields are updated. -/

open Aeneas Aeneas.Std Result alloc.vec rwlog_graph RwLog

namespace RwLogVerified.GraphArenaStorage

open GraphAdapterState ArenaInterning

theorem node_from_intern {S I : Type} (m : StorageModel S) (ops : adapter.Storage S)
    (nodeOps : interning.NodeIndex I) (find : I → Node → Option Usize) (exactIndex : ExactNodeIndex nodeOps find)
    (state : S) (nodes : Vec Node) (index : I) (requested : Node)
    (replace : Vec Node → I → S)
    (nodesIn : m.nodes state = nodes.val) (indexIn : m.nodeIndex state = find index)
    (rewriteNodes : ∀ nodes index, m.nodes (replace nodes index) = nodes.val ∧
      m.nodeIndex (replace nodes index) = find index ∧
      m.spellings (replace nodes index) = m.spellings state ∧ m.symbolIndex (replace nodes index) = m.symbolIndex state ∧
      m.SameLocals state (replace nodes index) ∧ m.directory (replace nodes index) = m.directory state)
    (call : ops.intern_node state requested = do
      let (code, extended, updated) ← interning.intern_node nodeOps nodes index requested
      ok (code, replace extended updated))
    (valid : m.ArenaAt state) (children : ChildrenBefore requested (m.nodes state).length)
    (room : (m.nodes state).length < Usize.max) :
    ops.intern_node state requested ⦃ out => NodeWritten m state requested out ⦄ := by
  rw [call]
  obtain ⟨interned, names, ranked⟩ := valid
  rw [nodesIn, indexIn] at interned
  rw [nodesIn] at ranked children room
  step with intern_node_spec nodeOps find exactIndex index nodes requested interned ranked children (fun _ => room)
    as ⟨code, extended, updated, indexed, afterRanked, atCode, appended, lengthEq⟩
  obtain ⟨rows, ix, spellings, symbols, locals, directory⟩ := rewriteNodes extended updated
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, spellings, locals, directory⟩
  · rw [rows, ix]; exact indexed
  · rw [spellings, symbols]; exact names
  · rw [rows]; exact afterRanked
  · rw [rows]; exact atCode
  · rw [nodesIn, rows]; exact appended
  · rw [nodesIn, rows, lengthEq]
    split <;> omega

private theorem IndexAt.project {K T : Type} (decode : T → K) (items : List T) (lookup : K → Option Usize) :
    IndexAt id (items.map decode) lookup ↔ IndexAt decode items lookup := by
  unfold IndexAt
  simp only [List.getElem?_map, Option.map_id, id_eq]

theorem symbol_from_intern {S I K : Type} (m : StorageModel S) (ops : adapter.Storage S)
    (symbolOps : interning.SymbolIndex I K) (decode : K → Sym) (find : I → Sym → Option Usize)
    (exactIndex : ExactSymbolIndex symbolOps decode find) (state : S) (names : Vec K) (index : I)
    (bytes : Str) (spelling : Sym) (input : StrAt bytes spelling) (replace : Vec K → I → S)
    (namesIn : m.spellings state = names.val.map decode) (indexIn : m.symbolIndex state = find index)
    (rewriteNames : ∀ names index, m.spellings (replace names index) = names.val.map decode ∧
      m.symbolIndex (replace names index) = find index ∧ m.nodes (replace names index) = m.nodes state ∧
      m.nodeIndex (replace names index) = m.nodeIndex state ∧ m.SameLocals state (replace names index) ∧
      m.directory (replace names index) = m.directory state)
    (call : ops.intern_name state spelling = do
      let (code, extended, updated) ← interning.intern_name symbolOps names index bytes
      ok (code, replace extended updated))
    (valid : m.ArenaAt state) (room : (m.spellings state).length < Usize.max) :
    ops.intern_name state spelling ⦃ out => NameWritten m state spelling out ⦄ := by
  rw [call]
  obtain ⟨nodes, nameMap, ranked⟩ := valid
  rw [namesIn, indexIn] at nameMap
  have known := (IndexAt.project decode names.val (find index)).mp nameMap
  rw [namesIn, List.length_map] at room
  step with intern_name_spec symbolOps decode find exactIndex index names bytes spelling input known (fun _ => room)
    as ⟨code, extended, updated, indexed, atCode, appended, lengthEq⟩
  obtain ⟨spellings, ix, rows, nodeIndex, locals, directory⟩ := rewriteNames extended updated
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, rows, locals, directory⟩
  · rw [rows, nodeIndex]; exact nodes
  · rw [spellings, ix]; exact (IndexAt.project decode extended.val (find updated)).mpr indexed
  · rw [rows]; exact ranked
  · rw [spellings, List.getElem?_map]; exact atCode
  · rw [namesIn, spellings]
    obtain ⟨more, writes⟩ := appended
    exact ⟨more.map decode, by rw [← List.map_append, writes]⟩
  · rw [namesIn, spellings, List.length_map, List.length_map, lengthEq]
    split <;> omega

end RwLogVerified.GraphArenaStorage
