import RwlogGraph.Funs
import RwLog.Trusted.Syntax

/-! The live Rust interner shares each issued identifier with an exact map entry. The
external operations are the standard index and shared-string functions. -/

open Aeneas Aeneas.Std Result alloc.vec rwlog_graph RwLog

namespace RwLogVerified.ArenaInterning

abbrev Node := rwlog_graph.rwlog_term.view.Node

def MapWrite {Key : Type} (before after : Key → Option Usize) (key : Key) (index : Usize) : Prop :=
  after key = some index ∧ ∀ other, other ≠ key → after other = before other

/-- The map and the append-only vector represent each other in both directions. -/
def IndexAt {Key Item : Type} (label : Item → Key) (items : List Item)
    (lookup : Key → Option Usize) : Prop :=
  ∀ key index, lookup key = some index ↔ items[index.val]?.map label = some key

private theorem optional_append {Item : Type} (items : List Item) (appended : Item) (index : Nat) :
    (items ++ [appended])[index]? = if index = items.length then some appended else items[index]? := by
  by_cases last : index = items.length
  · subst index
    rw [ite_eq_left rfl, List.getElem?_concat_length]
  · rw [ite_eq_right last]
    by_cases inPrefix : index < items.length
    · exact List.getElem?_append_left inPrefix
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem IndexAt.first {Key Item : Type} {label : Item → Key}
    {items : List Item} {lookup : Key → Option Usize} (known : IndexAt label items lookup)
    {inserted : Item} {idx : Usize} (fresh : lookup (label inserted) = none) (endAt : idx.val = items.length)
    {after : Key → Option Usize} (update : MapWrite lookup after (label inserted) idx) :
    IndexAt label (items ++ [inserted]) after := by
  intro key i
  rw [optional_append]
  by_cases sameKey : key = label inserted
  · subst key
    rw [update.1]
    by_cases sameId : i = idx
    · subst i
      simp [endAt]
    · have notEnd : i.val ≠ items.length :=
        fun h => sameId (UScalar.eq_of_val_eq (h.trans endAt.symm))
      rw [ite_eq_right notEnd, ← known (label inserted) i, fresh]
      exact ⟨fun h => (sameId (Option.some.inj h).symm).elim, by simp⟩
  · rw [update.2 key sameKey]
    by_cases sameId : i = idx
    · subst i
      rw [ite_eq_left endAt, Option.map_some, known key idx]
      rw [List.getElem?_eq_none endAt.ge]
      exact ⟨by simp, fun h => (sameKey (Option.some.inj h).symm).elim⟩
    · have notEnd : i.val ≠ items.length :=
        fun h => sameId (UScalar.eq_of_val_eq (h.trans endAt.symm))
      rw [ite_eq_right notEnd]
      exact known key i

theorem IndexAt.empty {Key Item : Type} (label : Item → Key) :
    IndexAt label [] (fun _ => none) := by
  intro key index
  simp

/-- Byte equality between the Rust string slice and its Lean source spelling. -/
def StrAt (bytes : Str) (spelling : Sym) : Prop :=
  (show Slice U8 from bytes).val.map (fun b => b.val) = spelling.toUTF8.data.toList.map UInt8.toNat

structure ExactSymbolIndex {S K : Type} (ops : interning.SymbolIndex S K)
    (decode : K → Sym) (lookup : S → Sym → Option Usize) : Prop where
  read : ∀ state bytes spelling, StrAt bytes spelling → ops.find_symbol state bytes ⦃ out =>
    out = lookup state spelling ⦄
  allocate : ∀ bytes spelling, StrAt bytes spelling → ops.allocate_symbol bytes ⦃ out => decode out = spelling ⦄
  share : ∀ value, ops.share_symbol value ⦃ out => decode out = decode value ⦄
  write : ∀ state value index, ops.record_symbol state value index ⦃ out =>
    MapWrite (lookup state) (lookup out) (decode value) index ⦄

structure ExactNodeIndex {S : Type} (ops : interning.NodeIndex S)
    (lookup : S → Node → Option Usize) : Prop where
  read : ∀ state node, ops.find_node state node ⦃ out => out = lookup state node ⦄
  write : ∀ state node index, ops.record_node state node index ⦃ out =>
    MapWrite (lookup state) (lookup out) node index ⦄

private theorem emit_spec {T : Type} (nodes : Vec T) (item : T) (room : nodes.val.length < Usize.max) :
    lowering.emit nodes item ⦃ out => out.1.val = nodes.val.length ∧ out.2.val = nodes.val ++ [item] ⦄ := by
  unfold lowering.emit
  step with Vec.push_spec nodes item room as ⟨next, pushed⟩
  exact ⟨by simp [Vec.len], pushed⟩

/-- With exact std map and shared-string operations, native interning publishes the requested
spelling at the returned address and preserves the existing symbols. -/
theorem intern_name_spec {S K : Type} (ops : interning.SymbolIndex S K)
    (decode : K → Sym) (lookup : S → Sym → Option Usize) (exactOps : ExactSymbolIndex ops decode lookup)
    (state : S) (names : Vec K) (bytes : Str) (spelling : Sym) (input : StrAt bytes spelling)
    (known : IndexAt decode names.val (lookup state))
    (room : lookup state spelling = none → names.val.length < Usize.max) :
    interning.intern_name ops names state bytes ⦃ out =>
      IndexAt decode out.2.1.val (lookup out.2.2) ∧
        out.2.1.val[out.1.val]?.map decode = some spelling ∧ names.val <+: out.2.1.val ∧
        out.2.1.val.length = names.val.length + (if (lookup state spelling).isSome then 0 else 1) ⦄ := by
  unfold interning.intern_name
  step with exactOps.read state bytes spelling input as ⟨found, same⟩
  cases seen : found with
  | some id =>
    have stored := (known spelling id).mp (same.symm.trans seen)
    rw [← same, seen]
    exact (WP.spec_ok _).mpr ⟨known, stored, ⟨[], by simp⟩, by simp⟩
  | none =>
    have missing := same.symm.trans seen
    step with exactOps.allocate bytes spelling input as ⟨owner, owns⟩
    step with exactOps.share owner as ⟨value, sameSpelling⟩
    step with emit_spec names value (room missing) as ⟨id, namesNext, idAt, appended⟩
    step with exactOps.write state owner id as ⟨indexNext, written⟩
    have label : decode value = spelling := sameSpelling.trans owns
    have writeSame : MapWrite (lookup state) (lookup indexNext) (decode value) id := by
      simpa only [sameSpelling] using written
    have namesAt : IndexAt decode namesNext.val (lookup indexNext) := by
      rw [appended]
      exact known.first (by rw [label]; exact missing) idAt writeSame
    have stored := (namesAt spelling id).mp (by rw [← label]; exact writeSame.1)
    exact ⟨namesAt, stored, ⟨_, appended.symm⟩, by simp [appended, missing]⟩

/-- Application operands precede their parents in a canonical term arena. -/
def ChildrenBefore (node : Node) (parent : Nat) : Prop :=
  match node with
  | .App left right => left.val < parent ∧ right.val < parent
  | .Var _ | .Sym _ => True

def Ranked (nodes : List Node) : Prop :=
  ∀ (i : Nat) node, nodes[i]? = some node → ChildrenBefore node i

theorem Ranked.append {nodes : List Node} (known : Ranked nodes) (node : Node)
    (childBounds : ChildrenBefore node nodes.length) : Ranked (nodes ++ [node]) := by
  intro i found read
  rw [optional_append] at read
  split at read
  · rename_i atEnd
    rw [← Option.some.inj read, atEnd]
    exact childBounds
  · exact known i found read

private theorem checks_children_spec (nodes : Vec Node) (node : Node)
    (children : ChildrenBefore node nodes.val.length) :
    (match node with
      | .Var _ | .Sym _ => ok node
      | .App left right => do
        massert (left < nodes.len)
        massert (right < nodes.len)
        ok node) ⦃ out => out = node ⦄ := by
  cases node with
  | Var index => exact (WP.spec_ok _).mpr rfl
  | Sym index => exact (WP.spec_ok _).mpr rfl
  | App left right =>
    obtain ⟨l, r⟩ := children
    dsimp only
    step with massert_spec (left < nodes.len) (by scalar_tac)
    step with massert_spec (right < nodes.len) (by scalar_tac)

/-- The actual node interner preserves canonical lookup, old handles, and the older-child DAG. -/
theorem intern_node_spec {S : Type} (ops : interning.NodeIndex S)
    (lookup : S → Node → Option Usize) (exactOps : ExactNodeIndex ops lookup)
    (state : S) (nodes : Vec Node) (node : Node) (known : IndexAt id nodes.val (lookup state))
    (ranked : Ranked nodes.val) (children : ChildrenBefore node nodes.val.length)
    (room : lookup state node = none → nodes.val.length < Usize.max) :
    interning.intern_node ops nodes state node ⦃ out =>
      IndexAt id out.2.1.val (lookup out.2.2) ∧ Ranked out.2.1.val ∧
        out.2.1.val[out.1.val]? = some node ∧ nodes.val <+: out.2.1.val ∧
        out.2.1.val.length = nodes.val.length + (if (lookup state node).isSome then 0 else 1) ∧
        out.2.1.val = if out.1.val = nodes.val.length then nodes.val ++ [node] else nodes.val ⦄ := by
  unfold interning.intern_node
  step with exactOps.read state node as ⟨found, same⟩
  cases seen : found with
  | some id =>
    have read := (known node id).mp (same.symm.trans seen)
    have stored : nodes.val[id.val]? = some node := by simpa using read
    rw [← same, seen]
    have before := (List.getElem?_eq_some_iff.mp stored).1
    exact (WP.spec_ok _).mpr ⟨known, ranked, stored, ⟨[], by simp⟩, by simp, by simp [Nat.ne_of_lt before]⟩
  | none =>
    have missing := same.symm.trans seen
    apply WP.spec_bind (checks_children_spec nodes node children)
    intro checked valid
    subst checked
    step with emit_spec nodes node (room missing) as ⟨handle, nextNodes, idAt, appended⟩
    step with exactOps.write state node handle as ⟨nextIndex, written⟩
    have indexed : IndexAt id nextNodes.val (lookup nextIndex) := by
      rw [appended]
      exact known.first missing idAt written
    have stored : nextNodes.val[handle.val]? = some node := by
      have hit := (indexed node handle).mp written.1
      simpa using hit
    refine ⟨indexed, ?_, stored, ⟨_, appended.symm⟩, by simp [appended, missing], by simp [idAt, appended]⟩
    rw [appended]
    exact ranked.append node children

def widthOf (widths : List (Option Usize)) : Node → Option Nat
  | .Var slot => if slot.val < Usize.max then some (slot.val + 1) else none
  | .Sym _ => some 0
  | .App left right => do
    let lhs ← widths[left.val]?.join
    let rhs ← widths[right.val]?.join
    some (max lhs.val rhs.val)

private theorem slice_read (widths : Slice (Option Usize)) (id : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Option Usize)) widths id =
      ok (widths.val[id.val]?) := rfl

theorem scope_width_spec (widths : Slice (Option Usize)) (node : Node) :
    interning.scope_width widths node ⦃ out => out.map UScalar.val = widthOf widths.val node ⦄ := by
  cases node with
  | Var slot =>
    unfold interning.scope_width
    rw [WP.spec_ok]
    have add := Usize.checked_add_bv_spec slot 1#usize
    cases result : slot.checked_add 1#usize with
    | none =>
      rw [result] at add
      have overflow : ¬slot.val < Usize.max := by scalar_tac
      simp [widthOf, overflow]
    | some bound =>
      rw [result] at add
      have fits : slot.val < Usize.max := by scalar_tac
      have oneMore : bound.val = slot.val + 1 := by scalar_tac
      simp [widthOf, fits, oneMore]
  | Sym _ => exact (WP.spec_ok _).mpr rfl
  | App left right =>
    simp only [interning.scope_width, slice_read, Std.bind_ok]
    cases lhs : widths.val[left.val]? with
    | none => simp [widthOf, lhs, WP.spec_ok]
    | some lhsValue =>
      cases rhs : widths.val[right.val]? with
      | none => cases lhsValue <;> simp [widthOf, lhs, rhs, WP.spec_ok]
      | some rhsValue =>
        cases lhsValue <;> cases rhsValue <;> try simp [widthOf, lhs, rhs, WP.spec_ok]
        rename_i x y
        by_cases smaller : x.val < y.val
        · have lt : x.val ≤ y.val := by scalar_tac
          simp [smaller, max_eq_right lt, WP.spec_ok]
        · have ge : y.val ≤ x.val := by scalar_tac
          simp [smaller, max_eq_left ge, WP.spec_ok]

structure WidthIndex (nodes : List Node) (widths : List (Option Usize)) : Prop where
  aligned : widths.length = nodes.length
  exact : ∀ (id : Nat) node, nodes[id]? = some node →
    widths[id]?.join.map UScalar.val = widthOf widths node

private theorem width_of_append {widths : List (Option Usize)} {node : Node}
    (children : ChildrenBefore node widths.length) (bound : Option Usize) :
    widthOf (widths ++ [bound]) node = widthOf widths node := by
  cases node with
  | Var _ | Sym _ => rfl
  | App left right =>
    obtain ⟨first, last⟩ := children
    simp only [widthOf, List.getElem?_append_left first, List.getElem?_append_left last]

theorem WidthIndex.append {nodes : List Node} {widths : List (Option Usize)}
    (known : WidthIndex nodes widths) (ranked : Ranked nodes) (node : Node)
    (children : ChildrenBefore node nodes.length) (bound : Option Usize)
    (exactWidth : bound.map UScalar.val = widthOf widths node) :
    WidthIndex (nodes ++ [node]) (widths ++ [bound]) := by
  refine ⟨by simp [known.aligned], ?_⟩
  intro position read found
  rw [optional_append nodes node] at found
  rw [optional_append widths bound, known.aligned]
  by_cases endpoint : position = nodes.length
  · simp only [endpoint, ite_true] at found ⊢
    obtain rfl := Option.some.inj found
    rw [width_of_append (known.aligned.symm ▸ children)]
    exact exactWidth
  · simp only [endpoint, ite_false] at found ⊢
    have older := ranked position read found
    have inBounds := (List.getElem?_eq_some_iff.mp found).1
    have ready : ChildrenBefore read widths.length := by
      rw [known.aligned]
      cases read with
      | Var _ | Sym _ => trivial
      | App _ _ =>
        exact ⟨Nat.lt_trans older.1 inBounds, Nat.lt_trans older.2 inBounds⟩
    rw [width_of_append ready, known.exact position read found]

/-- Interning publishes the scope width under the same handle as the term.
A cache hit keeps the entire scope-width index. -/
theorem intern_scoped_spec {S : Type} (ops : interning.NodeIndex S)
    (lookup : S → Node → Option Usize) (exactOps : ExactNodeIndex ops lookup)
    (state : S) (nodes : Vec Node) (widths : Vec (Option Usize)) (node : Node)
    (known : IndexAt id nodes.val (lookup state)) (widthAt : WidthIndex nodes.val widths.val)
    (ranked : Ranked nodes.val) (children : ChildrenBefore node nodes.val.length)
    (room : lookup state node = none → nodes.val.length < Usize.max) :
    interning.intern_scoped ops nodes state widths node ⦃ (code, stored, index, updated) =>
      IndexAt id stored.val (lookup index) ∧ Ranked stored.val ∧
        stored.val[code.val]? = some node ∧ nodes.val <+: stored.val ∧
        stored.val.length = nodes.val.length + (if (lookup state node).isSome then 0 else 1) ∧
        WidthIndex stored.val updated.val ⦄ := by
  unfold interning.intern_scoped
  step with intern_node_spec ops lookup exactOps state nodes node known ranked children room
    as ⟨code, stored, index, indexed, ordered, atCode, oldPrefix, lengthEq, contents⟩
  split
  · rename_i issued
    have atEnd : code.val = nodes.val.length := by simpa [Vec.len_val] using congrArg UScalar.val issued
    rw [ite_eq_left atEnd] at contents
    have capacity := stored.property
    have space : widths.val.length < Usize.max := by
      rw [widthAt.aligned]
      rw [contents, List.length_append, List.length_singleton] at capacity
      omega
    step with scope_width_spec widths.deref node as ⟨bound, exactWidth⟩
    step with Vec.push_spec widths bound space as ⟨updated, written⟩
    refine ⟨indexed, ordered, atCode, oldPrefix, lengthEq, ?_⟩
    rw [contents, written]
    exact widthAt.append ranked node children bound (by simpa [Vec.deref] using exactWidth)
  · rename_i existing
    have notEnd : code.val ≠ nodes.val.length := fun same =>
      existing (UScalar.val_eq_imp _ _ (by simpa [Vec.len_val] using same))
    rw [ite_eq_right notEnd] at contents
    exact (WP.spec_ok _).mpr ⟨indexed, ordered, atCode, oldPrefix, lengthEq, by rw [contents]; exact widthAt⟩

/-- Decode an issued symbol using the final symbol table, which may include later appends. -/
theorem symbol_of_prefix {K : Type} (decode : K → Sym) {before after : List K} (ext : before <+: after)
    (nm : Option Nat → Sym) (known : ∀ (c : Usize) key, after[c.val]? = some key → nm (some c.val) = decode key)
    (code : Usize) (spelling : Sym) (atCode : before[code.val]?.map decode = some spelling) :
    nm (some code.val) = spelling := by
  cases found : before[code.val]? with
  | none => simp [found] at atCode
  | some key =>
    have same : decode key = spelling := by simpa [found] using atCode
    have read : after[code.val]? = some key := by
      obtain ⟨suffix, rfl⟩ := ext
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).choose, found]
    exact (known code key read).trans same

end RwLogVerified.ArenaInterning
