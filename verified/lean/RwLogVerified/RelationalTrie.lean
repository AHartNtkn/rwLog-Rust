import RwLogVerified.RelationalIndex

namespace RwLogVerified.RelationalTrie

open Aeneas Aeneas.Std Result rwlog_relational
open alloc.vec (Vec)

/-- A branch enumerates each key in its radix index once and only once. -/
structure BranchAt (size : Nat) (branch : trie.Branch) (edges : Nat → Option Usize) : Prop where
  indexed : RelationalIndex.At branch.edges edges
  labels_nodup : branch.labels.val.Nodup
  labels_exact : ∀ label : Usize, label ∈ branch.labels.val ↔ ∃ child, edges label.val = some child
  label_count : branch.labels.val.length = branch.edges.keys.val
  targets_live : ∀ ⦃label child⦄, edges label = some child → child.val < size

/-- The native trie represents one edge map per parent. Out-of-range prefixes are empty. -/
structure At (arena : trie.Trie) (edges : Nat → Nat → Option Usize) : Prop where
  branches : ∀ parent branch, arena.nodes.val[parent]? = some branch →
    BranchAt arena.nodes.val.length branch (edges parent)
  outside : ∀ parent, arena.nodes.val.length ≤ parent → edges parent = fun _ => none

def addEdge (edges : Nat → Nat → Option Usize) (parent label : Nat) (child : Usize) :
    Nat → Nat → Option Usize :=
  fun other => if other = parent then RelationalIndex.updated (edges parent) label child else edges other

@[simp] theorem addEdge_self (edges : Nat → Nat → Option Usize) (parent label : Nat) (child : Usize) :
    addEdge edges parent label child parent label = some child := by
  simp [addEdge, RelationalIndex.updated]

theorem addEdge_other {edges : Nat → Nat → Option Usize} {parent label other otherLabel : Nat}
    {child : Usize} (different : other ≠ parent ∨ otherLabel ≠ label) :
    addEdge edges parent label child other otherLabel = edges other otherLabel := by
  by_cases same : other = parent
  · subst other
    simp [addEdge, RelationalIndex.updated, different.resolve_left (fun h => h rfl)]
  · simp [addEdge, same]

private theorem success {α : Type} {m : Result α} {p : α → Prop} (checked : WP.spec m p) :
    ∃ value, m = .ok value ∧ p value := by
  induction m using Result.cases with
  | ret value => exact ⟨value, rfl, (WP.spec_ok value).mp checked⟩
  | vis effect resume => simp at checked
  | div => simp at checked

private theorem read_vec {α : Type} {cells : Vec α} {position : Usize} {cell : α}
    (read : cells.val[position.val]? = some cell) :
    Vec.index (core.slice.index.SliceIndexUsizeSlice α) cells position = .ok cell := by
  rw [Vec.index_slice_index]
  simp [Vec.index_usize, read]

private theorem read_mut {α : Type} {cells : Vec α} {position : Usize} {cell : α}
    (read : cells.val[position.val]? = some cell) :
    Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) cells position = .ok (cell, Vec.set cells position) := by
  simp only [Vec.index_mut_slice_index, Vec.index_mut_usize, ← Vec.index_slice_index, read_vec read,
    bind_tc_eq, bind_ok]

private theorem BranchAt.weaken {size more : Nat} {branch : trie.Branch} {edges : Nat → Option Usize}
    (known : BranchAt size branch edges) (ordered : size ≤ more) : BranchAt more branch edges :=
  ⟨known.indexed, known.labels_nodup, known.labels_exact, known.label_count,
    fun {_ _} edge => Nat.lt_of_lt_of_le (known.targets_live edge) ordered⟩

theorem new_at : ∃ arena, trie.Trie.new = .ok arena ∧ At arena (fun _ _ => none) := by
  refine ⟨⟨Vec.new _⟩, rfl, ⟨?_, fun _ _ => rfl⟩⟩
  intro parent branch stored
  simp [Vec.new] at stored

theorem root_exact {arena : trie.Trie} {edges : Nat → Nat → Option Usize}
    (known : At arena edges) (room : arena.nodes.val.length < Usize.max) :
    ∃ child after branch, arena.root = .ok (child, after) ∧ child.val = arena.nodes.val.length ∧
      after.nodes.val = arena.nodes.val ++ [branch] ∧
      BranchAt after.nodes.val.length branch (fun _ => none) ∧ At after edges := by
  obtain ⟨index, made, indexed, emptyKeys⟩ := RelationalIndex.new_at
  let branch : trie.Branch := ⟨index, Vec.new _⟩
  obtain ⟨nodes, pushed, stored⟩ := success (Vec.push_spec arena.nodes branch room)
  have empty : BranchAt nodes.val.length branch (fun _ => none) := by
    refine ⟨indexed, by simp [branch, Vec.new], ?_, ?_, ?_⟩
    · intro label
      simp [branch, Vec.new]
    · simp [branch, Vec.new, emptyKeys]
    · intro label child impossible
      simp at impossible
  have grew : nodes.val.length = arena.nodes.val.length + 1 := by simp [stored]
  refine ⟨Vec.len arena.nodes, ⟨nodes⟩, branch, ?_, Vec.len_val _, stored, empty, ⟨?_, ?_⟩⟩
  · simp only [trie.Trie.root, made, bind_ok]
    rw [pushed, bind_ok]
  · intro parent existing read
    change nodes.val[parent]? = some existing at read
    by_cases inside : parent < arena.nodes.val.length
    · have before := read
      rw [stored, List.getElem?_append_left inside] at before
      exact (known.branches _ _ before).weaken (by change arena.nodes.val.length ≤ nodes.val.length; omega)
    · have bound := (List.getElem?_eq_some_iff.mp read).choose
      have last : parent = arena.nodes.val.length := by omega
      rw [stored, List.getElem?_append_right (by omega), last, Nat.sub_self] at read
      have equal : branch = existing := Option.some.inj read
      have emptyMap := known.outside parent (by omega)
      rw [emptyMap, ← equal]
      exact empty
  · intro parent outside
    apply known.outside parent
    change nodes.val.length ≤ parent at outside
    omega

theorem labels_exact {arena : trie.Trie} {edges : Nat → Nat → Option Usize}
    {parent : Nat} {branch : trie.Branch} (known : At arena edges)
    (stored : arena.nodes.val[parent]? = some branch) :
    branch.labels.val.Nodup ∧ branch.labels.val.length = branch.edges.keys.val ∧
      ∀ label : Usize, label ∈ branch.labels.val ↔ ∃ child, edges parent label.val = some child :=
  let atBranch := known.branches _ _ stored
  ⟨atBranch.labels_nodup, atBranch.label_count, atBranch.labels_exact⟩

theorem lookup_exact {arena : trie.Trie} {edges : Nat → Nat → Option Usize}
    {parent label : Usize} (known : At arena edges) (inside : parent.val < arena.nodes.val.length) :
    arena.lookup parent label = .ok (edges parent.val label.val) := by
  have stored := List.getElem?_eq_getElem inside
  simp only [trie.Trie.lookup, read_vec stored, bind_ok, index.Radix.Insts.Rwlog_relationalIndexIndex.get]
  exact RelationalIndex.get_exact (known.branches _ _ stored).indexed label

theorem extend_existing {arena : trie.Trie} {edges : Nat → Nat → Option Usize}
    {parent label child : Usize} (known : At arena edges) (inside : parent.val < arena.nodes.val.length)
    (found : edges parent.val label.val = some child) : arena.extend parent label = .ok (child, arena) := by
  simp only [trie.Trie.extend, lookup_exact (label := label) known inside, found, bind_ok]

private theorem insert_branch {size more : Nat} {branch : trie.Branch} {edges : Nat → Option Usize}
    {label child : Usize} {radix : index.Radix} {labels : Vec Usize}
    (known : BranchAt size branch edges) (absent : edges label.val = none) (ordered : size ≤ more)
    (live : child.val < more) (indexed : RelationalIndex.At radix (RelationalIndex.updated edges label.val child))
    (count : radix.keys.val = branch.edges.keys.val + 1) (listed : labels.val = branch.labels.val ++ [label]) :
    BranchAt more ⟨radix, labels⟩ (RelationalIndex.updated edges label.val child) := by
  have unlisted : label ∉ branch.labels.val := by
    intro member
    obtain ⟨old, found⟩ := (known.labels_exact label).mp member
    rw [absent] at found
    contradiction
  refine ⟨indexed, ?_, ?_, ?_, ?_⟩
  · rw [listed]
    refine List.nodup_append.mpr ⟨known.labels_nodup, by simp, ?_⟩
    intro first member second last equal
    have same : second = label := by simpa using last
    exact unlisted (equal.trans same ▸ member)
  · intro queried
    change queried ∈ labels.val ↔ _
    rw [listed, List.mem_append, List.mem_singleton]
    by_cases same : queried = label
    · subst queried
      simp [RelationalIndex.updated]
    · have different : queried.val ≠ label.val := fun vals => same (UScalar.eq_of_val_eq vals)
      simpa [same, RelationalIndex.updated, different] using known.labels_exact queried
  · change labels.val.length = _
    simp [listed, count, known.label_count]
  · intro index value found
    by_cases same : index = label.val
    · have equal : child = value := by simpa [RelationalIndex.updated, same] using found
      exact equal ▸ live
    · have old : edges index = some value := by simpa [RelationalIndex.updated, same] using found
      exact Nat.lt_of_lt_of_le (known.targets_live old) ordered

/-- Effects of inserting the first edge labelled `label` at `parent`. -/
structure FreshAt (arena after : trie.Trie) (edges : Nat → Nat → Option Usize)
    (parent label child : Usize) (branch : trie.Branch) : Prop where
  child_index : child.val = arena.nodes.val.length
  node_count : after.nodes.val.length = arena.nodes.val.length + 1
  represented : At after (addEdge edges parent.val label.val child)
  parent_labels : ∃ updated, after.nodes.val[parent.val]? = some updated ∧
    updated.labels.val = branch.labels.val ++ [label]
  empty_child : ∃ added, after.nodes.val[child.val]? = some added ∧ added.labels.val = []
  other_branches : ∀ other, other < arena.nodes.val.length → other ≠ parent.val →
    after.nodes.val[other]? = arena.nodes.val[other]?

theorem extend_fresh {arena : trie.Trie} {edges : Nat → Nat → Option Usize} {parent label : Usize}
    {branch : trie.Branch} (known : At arena edges) (stored : arena.nodes.val[parent.val]? = some branch)
    (absent : edges parent.val label.val = none) (arenaRoom : arena.nodes.val.length < Usize.max)
    (radixRoom : branch.edges.nodes.val.length + RelationalIndex.keyWidth label.val ≤ Usize.max)
    (labelRoom : branch.labels.val.length < Usize.max) :
    ∃ child after, arena.extend parent label = .ok (child, after) ∧ FreshAt arena after edges parent label child branch := by
  have inside := (List.getElem?_eq_some_iff.mp stored).choose
  have branchAt := known.branches _ _ stored
  have keyRoom : branch.edges.keys.val + (if (edges parent.val label.val).isNone then 1 else 0) ≤ Usize.max := by
    simp only [absent, Option.isNone_none, ite_true, ← branchAt.label_count]
    omega
  obtain ⟨child, rooted, leaf, rootRun, childAt, rootedNodes, leafAt, rootedAt⟩ := root_exact known arenaRoom
  have larger : rooted.nodes.val.length = arena.nodes.val.length + 1 := by simp [rootedNodes]
  have stillStored : rooted.nodes.val[parent.val]? = some branch := by
    rw [rootedNodes, List.getElem?_append_left inside]
    exact stored
  have stillInside : parent.val < rooted.nodes.val.length := by omega
  obtain ⟨radix, inserted, radixAt, keys, _⟩ := RelationalIndex.insert_exact branchAt.indexed label child radixRoom keyRoom
  simp only [absent, Option.isNone_none, ite_true] at inserted keys
  obtain ⟨labels, pushed, listed⟩ := success (Vec.push_spec branch.labels label labelRoom)
  let indexed : trie.Branch := { branch with edges := radix }
  let intermediate := rooted.nodes.set parent indexed
  have recorded : intermediate.val[parent.val]? = some indexed := by
    simp only [intermediate, Vec.set_val_eq, List.getElem?_set_self stillInside]
  let updated : trie.Branch := { indexed with labels := labels }
  let after : trie.Trie := ⟨intermediate.set parent updated⟩
  have afterNodes : after.nodes.val = rooted.nodes.val.set parent.val updated := by
    simp [after, intermediate, List.set_set]
  have sizeAt : after.nodes.val.length = rooted.nodes.val.length := by simp [afterNodes]
  have updatedAt : BranchAt after.nodes.val.length updated (RelationalIndex.updated (edges parent.val) label.val child) :=
    insert_branch branchAt absent (by omega) (by omega) radixAt keys listed
  have run : arena.extend parent label = .ok (child, after) := by
    simp only [trie.Trie.extend, lookup_exact (label := label) known inside, absent, rootRun, bind_ok]
    change (do
      let (b, write) ← Vec.index_mut (core.slice.index.SliceIndexUsizeSlice trie.Branch) rooted.nodes parent
      let (_, edges) ← index.Radix.Insts.Rwlog_relationalIndexIndex.insert b.edges label child
      let (updated, replace) ← Vec.index_mut (core.slice.index.SliceIndexUsizeSlice trie.Branch)
        (write { b with edges := edges }) parent
      let labels ← updated.labels.push label
      ok (child, trie.Trie.mk (replace { updated with labels := labels }))) = _
    simp only [read_mut stillStored, bind_tc_eq, bind_ok]
    change (do
      let (_, edges) ← branch.edges.insert_value label child
      let (updated, replace) ← Vec.index_mut (core.slice.index.SliceIndexUsizeSlice trie.Branch)
        (rooted.nodes.set parent { branch with edges := edges }) parent
      let labels ← updated.labels.push label
      ok (child, trie.Trie.mk (replace { updated with labels := labels }))) = _
    simp only [inserted, bind_tc_eq, bind_ok]
    change (do
      let (updated, replace) ← Vec.index_mut (core.slice.index.SliceIndexUsizeSlice trie.Branch) intermediate parent
      let labels ← updated.labels.push label
      ok (child, trie.Trie.mk (replace { updated with labels := labels }))) = _
    simp only [read_mut recorded, bind_tc_eq, bind_ok]
    change (do
      let labels ← branch.labels.push label
      ok (child, trie.Trie.mk (intermediate.set parent { indexed with labels := labels }))) = _
    simp only [pushed, bind_tc_eq, bind_ok]
    rfl
  refine ⟨child, after, run, childAt, by omega, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro other atBranch found
    rw [afterNodes] at found
    by_cases same : other = parent.val
    · subst other
      rw [List.getElem?_set_self stillInside] at found
      have equal : updated = atBranch := Option.some.inj found
      simpa only [addEdge, ite_true, ← equal] using updatedAt
    · rw [List.getElem?_set_ne (Ne.symm same)] at found
      simpa only [sizeAt, addEdge, ite_eq_right same] using rootedAt.branches _ _ found
  · intro other outside
    have different : other ≠ parent.val := by omega
    simpa only [addEdge, ite_eq_right different] using rootedAt.outside other (by omega)
  · exact ⟨updated, by rw [afterNodes, List.getElem?_set_self stillInside], listed⟩
  · have different : parent.val ≠ child.val := by omega
    refine ⟨leaf, ?_, ?_⟩
    · rw [afterNodes, List.getElem?_set_ne different, rootedNodes, childAt,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    · have emptyKeys := leafAt.labels_exact
      cases read : leaf.labels.val with
      | nil => rfl
      | cons head tail =>
        have member : head ∈ leaf.labels.val := by rw [read]; exact List.mem_cons_self
        obtain ⟨value, impossible⟩ := (emptyKeys head).mp member
        contradiction
  · intro other older different
    rw [afterNodes, List.getElem?_set_ne (Ne.symm different), rootedNodes, List.getElem?_append_left older]

theorem lookup_after_extend_other {arena after : trie.Trie} {edges : Nat → Nat → Option Usize}
    {parent label child other otherLabel : Usize} {branch : trie.Branch}
    (settled : FreshAt arena after edges parent label child branch)
    (inside : other.val < after.nodes.val.length) (different : other ≠ parent ∨ otherLabel ≠ label) :
    after.lookup other otherLabel = .ok (edges other.val otherLabel.val) := by
  rw [lookup_exact settled.represented inside, addEdge_other]
  rcases different with different | different
  · exact .inl (fun same => different (UScalar.eq_of_val_eq same))
  · exact .inr (fun same => different (UScalar.eq_of_val_eq same))

/-- A successful extension either reuses the selected child or appends a new child. -/
structure ExtendEffect (arena after : trie.Trie) (edges : Nat → Nat → Option Usize)
    (parent label child : Usize) : Prop where
  child_live : child.val < after.nodes.val.length
  size_mono : arena.nodes.val.length ≤ after.nodes.val.length
  represented : At after (addEdge edges parent.val label.val child)
  selected : addEdge edges parent.val label.val child parent.val label.val = some child
  old_preserved : ∀ ⦃p l c⦄, edges p l = some c → addEdge edges parent.val label.val child p l = some c
  fresh_index : edges parent.val label.val = none → child.val = arena.nodes.val.length

theorem extend_effect {arena after : trie.Trie} {edges : Nat → Nat → Option Usize}
    {parent label child : Usize} (known : At arena edges) (inside : parent.val < arena.nodes.val.length)
    (room : edges parent.val label.val = none → ∀ branch, arena.nodes.val[parent.val]? = some branch →
      arena.nodes.val.length < Usize.max ∧
        branch.edges.nodes.val.length + RelationalIndex.keyWidth label.val ≤ Usize.max ∧
        branch.labels.val.length < Usize.max)
    (ran : arena.extend parent label = .ok (child, after)) : ExtendEffect arena after edges parent label child := by
  have read := List.getElem?_eq_getElem inside
  cases existing : edges parent.val label.val with
  | none =>
    obtain ⟨arenaRoom, radixRoom, labelRoom⟩ := room existing _ read
    obtain ⟨fresh, grown, worked, effect⟩ := extend_fresh known read existing arenaRoom radixRoom labelRoom
    obtain ⟨sameChild, sameArena⟩ := Prod.mk.inj (Result.ok_injective (ran.symm.trans worked))
    subst fresh
    subst grown
    refine ⟨by rw [effect.child_index, effect.node_count]; omega, by rw [effect.node_count]; omega,
      effect.represented, addEdge_self .., ?_, fun _ => effect.child_index⟩
    intro p l c edge
    by_cases sameParent : p = parent.val
    · subst p
      by_cases sameLabel : l = label.val
      · subst l
        rw [existing] at edge
        contradiction
      · rw [addEdge_other (.inr sameLabel), edge]
    · rw [addEdge_other (.inl sameParent), edge]
  | some old =>
    have worked := extend_existing known inside existing
    obtain ⟨sameChild, sameArena⟩ := Prod.mk.inj (Result.ok_injective (ran.symm.trans worked))
    subst old
    subst after
    have unchanged : addEdge edges parent.val label.val child = edges := by
      funext p l
      by_cases sameParent : p = parent.val
      · subst p
        by_cases sameLabel : l = label.val
        · subst l
          rw [addEdge_self, existing]
        · exact addEdge_other (.inr sameLabel)
      · exact addEdge_other (.inl sameParent)
    refine ⟨(known.branches _ _ read).targets_live existing, Nat.le_refl _, unchanged.symm ▸ known,
      addEdge_self .., ?_, ?_⟩
    · intro p l c edge
      rw [unchanged, edge]
    · intro impossible
      rw [existing] at impossible
      contradiction

end RwLogVerified.RelationalTrie
