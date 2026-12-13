import RwlogRelational.Funs

/-! Correctness and step bounds for the planner's extracted radix index. -/
namespace RwLogVerified.RelationalIndex

open Aeneas Aeneas.Std Result ControlFlow rwlog_relational
open alloc.vec (Vec)

private def digits (slot : Nat) : List Bool :=
  if slot = 0 then [] else decide (slot % 2 = 1) :: digits (slot / 2)
termination_by slot
decreasing_by omega

private theorem digits_zero : digits 0 = [] := by rw [digits]; rfl

private theorem digits_positive {slot : Nat} (positive : slot ≠ 0) :
    digits slot = decide (slot % 2 = 1) :: digits (slot / 2) := by
  rw [digits, ite_eq_right positive]

private theorem digits_injective : Function.Injective digits := by
  intro first
  induction first using Nat.strong_induction_on with
  | h first ih =>
    intro second same
    by_cases zeroFirst : first = 0
    · subst first
      by_cases zeroSecond : second = 0
      · exact zeroSecond.symm
      · rw [digits_zero, digits_positive zeroSecond] at same
        cases same
    · by_cases zeroSecond : second = 0
      · subst second
        rw [digits_positive zeroFirst, digits_zero] at same
        cases same
      · rw [digits_positive zeroFirst, digits_positive zeroSecond] at same
        obtain ⟨digit, rest⟩ := List.cons.inj same
        have quotient : first / 2 = second / 2 := ih _ (by omega) rest
        have remainder : first % 2 = second % 2 := by
          by_cases firstOdd : first % 2 = 1 <;> by_cases secondOdd : second % 2 = 1 <;>
            simp [firstOdd, secondOdd] at digit <;> omega
        omega

/-- Number of digits inspected by the native machine-word trie. -/
def keyWidth (key : Nat) : Nat := (digits key).length

theorem keyWidth_logarithmic (key : Nat) : keyWidth key ≤ key.log2 + 1 := by
  induction key using Nat.strong_induction_on with
  | h key ih =>
    by_cases zero : key = 0
    · simp [zero, keyWidth, digits_zero]
    · rw [keyWidth, digits_positive zero, List.length_cons, Nat.log2_def]
      by_cases wide : 2 ≤ key
      · rw [ite_eq_left wide]
        have shorter := ih (key / 2) (by omega)
        change (digits (key / 2)).length ≤ (key / 2).log2 + 1 at shorter
        omega
      · rw [ite_eq_right wide]
        have half : key / 2 = 0 := by omega
        simp [half, digits_zero]

private def vacant : index.Node := ⟨none, none, none⟩

private def child (node : index.Node) (odd : Bool) : Option Usize :=
  if odd then node.one else node.zero

private def link (node : index.Node) (odd : Bool) (next : Usize) : index.Node :=
  if odd then {node with one := some next} else {node with zero := some next}

private theorem child_link (node : index.Node) (odd branch : Bool) (next : Usize) :
    child (link node odd next) branch = if branch = odd then some next else child node branch := by
  cases odd <;> cases branch <;> rfl

private theorem link_value (node : index.Node) (odd : Bool) (next : Usize) :
    (link node odd next).value = node.value := by cases odd <;> rfl

private theorem value_child (node : index.Node) (value : Option Usize) (odd : Bool) :
    child {node with value} odd = child node odd := by cases odd <;> rfl

private def putPath (values : List Bool → Option Usize) (path : List Bool) (value : Usize) :
    List Bool → Option Usize := fun other => if other = path then some value else values other

/-- Abstract effect of inserting or replacing an integer key. -/
def updated (values : Nat → Option Usize) (key : Nat) (value : Usize) : Nat → Option Usize :=
  fun other => if other = key then some value else values other

private theorem put_key (values : List Bool → Option Usize) (key : Nat) (value : Usize) :
    (fun other => putPath values (digits key) value (digits other)) =
      updated (fun other => values (digits other)) key value := by
  funext other
  have same : digits other = digits key ↔ other = key :=
    ⟨fun equal => digits_injective equal, congrArg digits⟩
  simp only [putPath, updated, same]

/-- Each arena index represents one distinct path from the root. -/
private structure Picture (cells : List index.Node) (paths : List (List Bool))
    (values : List Bool → Option Usize) : Prop where
  length : paths.length = cells.length
  root : paths[0]? = some []
  unique : paths.Nodup
  closed : ∀ path bit, path ++ [bit] ∈ paths → path ∈ paths
  links : ∀ (i : Nat) (cell : index.Node) (path : List Bool), cells[i]? = some cell → paths[i]? = some path → ∀ bit,
    match child cell bit with
    | none => path ++ [bit] ∉ paths
    | some next => paths[next.val]? = some (path ++ [bit])
  stored : ∀ (i : Nat) (cell : index.Node) (path : List Bool), cells[i]? = some cell →
    paths[i]? = some path → values path = cell.value
  missing : ∀ path, path ∉ paths → values path = none

/-- The extracted arena represents this mathematical integer map. -/
def At (radix : index.Radix) (map : Nat → Option Usize) : Prop :=
  ∃ paths values, Picture radix.nodes.val paths values ∧ map = (fun key => values (digits key))

private theorem Picture.cell {cells : List index.Node} {paths : List (List Bool)}
    {view : List Bool → Option Usize} (known : Picture cells paths view)
    {i : Nat} {path : List Bool} (identified : paths[i]? = some path) :
    ∃ cell, cells[i]? = some cell := by
  have inside : i < paths.length := (List.getElem?_eq_some_iff.mp identified).choose
  rw [known.length] at inside
  exact ⟨_, List.getElem?_eq_getElem inside⟩

private theorem Picture.same_index {cells : List index.Node} {paths : List (List Bool)}
    {view : List Bool → Option Usize} (known : Picture cells paths view)
    {i j : Nat} {path : List Bool}
    (first : paths[i]? = some path) (second : paths[j]? = some path) : i = j := by
  obtain ⟨iBound, iAt⟩ := List.getElem?_eq_some_iff.mp first
  obtain ⟨jBound, jAt⟩ := List.getElem?_eq_some_iff.mp second
  exact known.unique.getElem_inj.mp (iAt.trans jAt.symm)

private theorem Picture.ancestor {cells : List index.Node} {paths : List (List Bool)}
    {view : List Bool → Option Usize} (known : Picture cells paths view)
    (suffix path : List Bool) (member : path ++ suffix ∈ paths) : path ∈ paths := by
  induction suffix generalizing path with
  | nil => simpa using member
  | cons bit rest ih =>
    exact known.closed path bit (ih (path ++ [bit]) (by simpa [List.append_assoc] using member))

private theorem path_child_inj {first second : List Bool} {a b : Bool}
    (same : first ++ [a] = second ++ [b]) : first = second ∧ a = b := by
  have length := congrArg List.length same
  simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at length
  obtain ⟨paths, bits⟩ := List.append_inj same length
  exact ⟨paths, List.singleton_inj.mp bits⟩

private theorem set_read {α : Type} {cells : List α} {index : Nat} {old replacement : α}
    (stored : cells[index]? = some old) {j : Nat} {picked : α}
    (read : (cells.set index replacement)[j]? = some picked) :
    ∃ previous, cells[j]? = some previous ∧
      picked = (if j = index then replacement else previous) := by
  by_cases same : j = index
  · subst j
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp stored).choose] at read
    exact ⟨old, stored, by simpa only [ite_true] using (Option.some.inj read).symm⟩
  · rw [List.getElem?_set_ne (Ne.symm same)] at read
    exact ⟨picked, read, by simp [same]⟩

private theorem Picture.write {cells : List index.Node} {paths : List (List Bool)}
    {view : List Bool → Option Usize} (known : Picture cells paths view)
    {position : Nat} {cell : index.Node} {path : List Bool}
    (stored : cells[position]? = some cell) (identified : paths[position]? = some path)
    (value : Usize) :
    Picture (cells.set position { cell with value := some value }) paths (putPath view path value) := by
  refine ⟨by simpa only [List.length_set] using known.length, known.root, known.unique, known.closed,
    ?_, ?_, ?_⟩
  · intro j picked tag read tagged bit
    obtain ⟨previous, was, changed⟩ := set_read stored read
    have same : child picked bit = child previous bit := by
      rw [changed]
      by_cases hit : j = position
      · subst j
        rw [show previous = cell from (Option.some.inj (stored.symm.trans was)).symm]
        simp only [ite_true, value_child]
      · simp only [hit, ite_false]
    simpa only [same] using known.links j previous tag was tagged bit
  · intro j picked tag read tagged
    obtain ⟨previous, was, changed⟩ := set_read stored read
    by_cases hit : j = position
    · subst j
      have sameTag := Option.some.inj (tagged.symm.trans identified)
      simp only [changed, ite_true, sameTag, putPath]
    · have past : tag ≠ path := by
        intro same
        subst tag
        exact hit (known.same_index tagged identified)
      rw [putPath, ite_eq_right past, known.stored j previous tag was tagged, changed, ite_eq_right hit]
  · intro missing absent
    have different : missing ≠ path := by
      intro same
      subst missing
      exact absent (List.mem_of_getElem? identified)
    rw [putPath, ite_eq_right different, known.missing _ absent]

private theorem append_read {α : Type} {values : List α} {extra : α} {i : Nat} {read : α}
    (atIndex : (values ++ [extra])[i]? = some read) :
    (i = values.length ∧ read = extra) ∨ values[i]? = some read := by
  by_cases inside : i < values.length
  · exact .inr (by rwa [List.getElem?_append_left inside] at atIndex)
  · have bound := (List.getElem?_eq_some_iff.mp atIndex).choose
    simp only [List.length_append, List.length_singleton] at bound
    have last : i = values.length := by omega
    rw [List.getElem?_append_right (by omega), last, Nat.sub_self] at atIndex
    exact .inl ⟨last, (Option.some.inj atIndex).symm⟩

private theorem append_preserves {α : Type} {values : List α} {extra : α}
    {i : Nat} {current : α} (found : values[i]? = some current) :
    (values ++ [extra])[i]? = some current := by
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).choose]

private theorem append_last {α : Type} (values : List α) (extra : α) :
    (values ++ [extra])[values.length]? = some extra := by
  rw [List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl


private theorem Picture.grow {cells : List index.Node} {paths : List (List Bool)}
    {values : List Bool → Option Usize} (known : Picture cells paths values)
    {position : Nat} {cell : index.Node} {path : List Bool}
    (stored : cells[position]? = some cell) (tagged : paths[position]? = some path)
    (odd : Bool) (absent : child cell odd = none) {next : Usize} (nextAt : next.val = cells.length) :
    Picture (cells.set position (link cell odd next) ++ [vacant]) (paths ++ [path ++ [odd]]) values := by
  let added := path ++ [odd]
  let changed := cells.set position (link cell odd next)
  have fresh : added ∉ paths := by simpa only [absent] using known.links _ _ _ stored tagged odd
  have changedSize : changed.length = paths.length := by simp [changed, known.length]
  have observed {j : Nat} {picked : index.Node} {tag : List Bool}
      (read : (changed ++ [vacant])[j]? = some picked)
      (identified : (paths ++ [added])[j]? = some tag) :
      (picked = vacant ∧ tag = added) ∨
        ∃ previous, cells[j]? = some previous ∧ paths[j]? = some tag ∧
          picked = (if j = position then link cell odd next else previous) := by
    rcases append_read identified with ⟨last, rfl⟩ | prior
    · have appended : (changed ++ [vacant])[j]? = some vacant := by
        rw [last, ← changedSize]
        exact append_last _ _
      exact .inl ⟨Option.some.inj (read.symm.trans appended), rfl⟩
    · have inside := (List.getElem?_eq_some_iff.mp prior).choose
      rw [← changedSize] at inside
      rw [List.getElem?_append_left inside] at read
      obtain ⟨previous, was, update⟩ := set_read stored read
      exact .inr ⟨previous, was, prior, update⟩
  change Picture (changed ++ [vacant]) (paths ++ [added]) values
  refine ⟨by simp only [List.length_append, List.length_singleton, changedSize],
    append_preserves known.root, ?_, ?_, ?_, ?_, ?_⟩
  · refine List.nodup_append.mpr ⟨known.unique, by simp, ?_⟩
    intro prior member newAt newMember
    obtain rfl := List.mem_singleton.mp newMember
    exact fun equal => fresh (equal ▸ member)
  · intro examined bit found
    rcases List.mem_append.mp found with prior | last
    · exact List.mem_append_left _ (known.closed examined bit prior)
    · have same := (List.mem_singleton.mp last : examined ++ [bit] = added)
      have atParent : examined = path := (path_child_inj same).1
      exact List.mem_append_left _ (atParent.symm ▸ List.mem_of_getElem? tagged)
  · intro j picked tag read identified bit
    rcases observed read identified with ⟨rfl, rfl⟩ | ⟨prior, was, priorTag, newCell⟩
    · have absentOld : added ++ [bit] ∉ paths := fun member =>
        fresh (known.closed added bit member)
      have different : added ++ [bit] ≠ added := by
        intro equal
        have lengthAt := congrArg List.length equal
        simp at lengthAt
      cases bit <;> simp [child, vacant, absentOld, different]
    · have moved : child picked bit =
          if j = position ∧ bit = odd then some next else child prior bit := by
        rw [newCell]
        by_cases here : j = position
        · subst j
          have same := (Option.some.inj (stored.symm.trans was)).symm
          simp only [ite_true, true_and, child_link, same]
        · simp only [here, false_and, ite_false]
      rw [moved]
      by_cases matched : j = position ∧ bit = odd
      · rw [ite_eq_left matched]
        obtain ⟨rfl, rfl⟩ := matched
        have same := Option.some.inj (priorTag.symm.trans tagged)
        simp only [same, nextAt, ← known.length]
        exact append_last _ _
      · rw [ite_eq_right matched]
        have different : tag ++ [bit] ≠ added := by
          intro same
          obtain ⟨pathEqual, bitEqual⟩ := path_child_inj same
          exact matched ⟨known.same_index (pathEqual ▸ priorTag) tagged, bitEqual⟩
        have linkAt := known.links _ _ _ was priorTag bit
        cases branch : child prior bit with
        | none =>
          rw [branch] at linkAt
          intro member
          rcases List.mem_append.mp member with before | last
          · exact linkAt before
          · exact different (List.mem_singleton.mp last)
        | some childIndex =>
          rw [branch] at linkAt
          exact append_preserves linkAt
  · intro j picked tag read identified
    rcases observed read identified with ⟨rfl, rfl⟩ | ⟨prior, was, priorTag, newCell⟩
    · exact known.missing added fresh
    · rw [known.stored _ _ _ was priorTag, newCell]
      by_cases here : j = position
      · have atPosition : cells[position]? = some prior := here ▸ was
        have same := Option.some.inj (atPosition.symm.trans stored)
        simp only [here, ite_true, link_value, same]
      · simp only [here, ite_false]
  · intro missing absent
    exact known.missing missing (fun member => absent (List.mem_append_left _ member))

private theorem success {α : Type} {m : Result α} {p : α → Prop} (checked : WP.spec m p) :
    ∃ value, m = .ok value ∧ p value := by
  induction m using Result.cases with
  | ret value => exact ⟨value, rfl, (WP.spec_ok value).mp checked⟩
  | vis effect resume => simp at checked
  | div => simp at checked

private theorem read_vec {α : Type} {cells : Vec α} {atIndex : Usize} {cell : α}
    (read : cells.val[atIndex.val]? = some cell) :
    Vec.index (core.slice.index.SliceIndexUsizeSlice α) cells atIndex = .ok cell := by
  rw [Vec.index_slice_index]
  simp [Vec.index_usize, read]

private theorem read_mut {α : Type} {cells : Vec α} {atIndex : Usize} {cell : α}
    (read : cells.val[atIndex.val]? = some cell) :
    Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) cells atIndex = .ok (cell, Vec.set cells atIndex) := by
  simp only [Vec.index_mut_slice_index, Vec.index_mut_usize, ← Vec.index_slice_index, read_vec read, bind_tc_eq, bind_ok]

private theorem remainder_zero {key digit : Usize} (read : digit.val = key.val % 2) :
    digit = 0#usize ↔ key.val % 2 ≠ 1 := by
  have bound := Nat.mod_lt key.val (by decide : 0 < 2)
  constructor
  · intro zero
    subst digit
    change 0 = key.val % 2 at read
    omega
  · intro even
    apply UScalar.eq_of_val_eq
    change digit.val = 0
    omega

private theorem branch_eval (cell : index.Node) {key digit : Usize} (read : digit.val = key.val % 2) :
    cell.branch digit = .ok (child cell (decide (key.val % 2 = 1))) := by
  by_cases odd : key.val % 2 = 1
  · have positive : digit ≠ 0#usize := fun zero => (remainder_zero read).mp zero odd
    simp [index.Node.branch, child, odd, positive]
  · have zero := (remainder_zero read).mpr odd
    simp [index.Node.branch, child, odd, zero]

private theorem set_branch_eval (cell : index.Node) {key digit : Usize} (read : digit.val = key.val % 2)
    (next : Usize) : cell.set_branch digit next = .ok (link cell (decide (key.val % 2 = 1)) next) := by
  by_cases odd : key.val % 2 = 1
  · have positive : digit ≠ 0#usize := fun zero => (remainder_zero read).mp zero odd
    simp [index.Node.set_branch, link, odd, positive]
  · have zero := (remainder_zero read).mpr odd
    simp [index.Node.set_branch, link, odd, zero]

/-- The number of native loop-body calls on a successful run. -/
inductive LoopRun {State Output : Type} (body : State → Result (ControlFlow State Output)) :
    State → Nat → Output → Prop where
  | done {state answer} (step : body state = .ok (.done answer)) : LoopRun body state 1 answer
  | more {state next steps answer} (step : body state = .ok (.cont next))
      (rest : LoopRun body next steps answer) : LoopRun body state (steps + 1) answer

theorem LoopRun.result {State Output : Type} {body : State → Result (ControlFlow State Output)}
    {state : State} {steps : Nat} {answer : Output} (run : LoopRun body state steps answer) :
    loop body state = .ok answer := by
  induction run with
  | done step => rw [loop.eq_1, step, bind_ok]
  | more step _ ih => rw [loop.eq_1, step, bind_ok]; exact ih

theorem new_at : ∃ radix, index.Radix.new = .ok radix ∧ At radix (fun _ => none) ∧ radix.keys.val = 0 := by
  have room : (Vec.new index.Node).val.length < Usize.max := by
    change 0 < Usize.max
    scalar_tac
  obtain ⟨cells, pushed, one⟩ := success (Vec.push_spec (Vec.new index.Node) vacant room)
  have empty : index.Node.vacant = .ok vacant := rfl
  refine ⟨⟨cells, 0#usize⟩, ?_, ⟨[[]], fun _ => none, ?_, rfl⟩, rfl⟩
  · simp only [index.Radix.new, empty, bind_ok, pushed]
  · rw [one]
    refine ⟨rfl, rfl, by simp, ?_, ?_, ?_, fun _ _ => rfl⟩
    · intro path bit member
      simp at member
    · intro position cell path read _ bit
      have bound := (List.getElem?_eq_some_iff.mp read).choose
      have root : position = 0 := by simp at bound; omega
      subst position
      obtain rfl := Option.some.inj read
      cases path <;> cases bit <;> simp_all [child, vacant]
    · intro position cell _ read _
      have bound := (List.getElem?_eq_some_iff.mp read).choose
      have root : position = 0 := by simp at bound; omega
      subst position
      obtain rfl := Option.some.inj read
      rfl

private theorem get_path {radix : index.Radix} {paths : List (List Bool)}
    {values : List Bool → Option Usize} (known : Picture radix.nodes.val paths values)
    {key position : Usize} {path : List Bool} (tagged : paths[position.val]? = some path) :
    ∃ steps, steps ≤ keyWidth key.val + 1 ∧
      LoopRun (fun (k, atIndex) => index.Radix.get_value_loop.body radix k atIndex) (key, position) steps
        (values (path ++ digits key.val)) := by
  generalize rank : key.val = size
  induction size using Nat.strong_induction_on generalizing key position path with
  | h size ih =>
    rw [← rank]
    obtain ⟨cell, read⟩ := known.cell tagged
    have fetched := read_vec (cells := radix.nodes) read
    by_cases zero : key = 0#usize
    · subst key
      rw [show (0#usize : Usize).val = 0 from rfl, digits_zero, List.append_nil,
        known.stored _ _ _ read tagged]
      exact ⟨1, by omega, .done (by simp [index.Radix.get_value_loop.body, Vec.index_usize, read])⟩
    · have positive : key.val ≠ 0 := fun eq => zero (UScalar.eq_of_val_eq eq)
      obtain ⟨digit, modulo, digitAt⟩ := success (Usize.rem_spec key (y := 2#usize) (by decide))
      change digit.val = key.val % 2 at digitAt
      let odd := decide (key.val % 2 = 1)
      have branch : cell.branch digit = .ok (child cell odd) := branch_eval cell digitAt
      have linked := known.links _ _ _ read tagged odd
      rw [digits_positive positive]
      cases nextAt : child cell odd with
      | none =>
        rw [nextAt] at linked
        have extended : path ++ odd :: digits (key.val / 2) ∉ paths := by
          intro present
          apply linked
          exact known.ancestor _ _ (by simpa only [List.append_assoc, List.singleton_append] using present)
        rw [known.missing _ extended]
        exact ⟨1, by omega, .done (by simp [index.Radix.get_value_loop.body, zero, Vec.index_usize,
          read, modulo, branch, nextAt])⟩
      | some next =>
        rw [nextAt] at linked
        obtain ⟨smaller, halved, sizeAt⟩ := success (Usize.div_spec key (y := 2#usize) (by decide))
        change smaller.val = key.val / 2 at sizeAt
        have smallerSize : smaller.val < size := by omega
        obtain ⟨steps, bounded, rest⟩ := ih smaller.val smallerSize linked rfl
        have depth : keyWidth key.val = keyWidth smaller.val + 1 := by
          simp only [keyWidth, digits_positive positive, List.length_cons, sizeAt]
        refine ⟨steps + 1, by omega, .more (next := (smaller, next)) ?_ ?_⟩
        · simp [index.Radix.get_value_loop.body, zero, Vec.index_usize, read, modulo, branch, nextAt, halved]
        · simpa only [List.append_assoc, List.singleton_append, sizeAt] using rest

theorem get_steps {radix : index.Radix} {map : Nat → Option Usize} (known : At radix map)
    (key : Usize) : ∃ steps, steps ≤ keyWidth key.val + 1 ∧
      LoopRun (fun (k, atIndex) => index.Radix.get_value_loop.body radix k atIndex) (key, 0#usize) steps (map key.val) := by
  obtain ⟨paths, values, picture, rfl⟩ := known
  simpa using get_path picture (key := key) (position := 0#usize) picture.root

theorem get_exact {radix : index.Radix} {map : Nat → Option Usize} (known : At radix map)
    (key : Usize) : radix.get_value key = .ok (map key.val) := by
  obtain ⟨_, _, run⟩ := get_steps known key
  exact run.result

private theorem insert_path {radix : index.Radix} {paths : List (List Bool)}
    {values : List Bool → Option Usize} (known : Picture radix.nodes.val paths values)
    {key position : Usize} {path : List Bool} (tagged : paths[position.val]? = some path)
    (capacity : radix.nodes.val.length + keyWidth key.val ≤ Usize.max) :
    ∃ (final : index.Radix) (target : Usize) (finalPaths : List (List Bool)),
      LoopRun (fun (store, k, atIndex) => index.Radix.insert_value_loop.body store k atIndex)
        (radix, key, position) (keyWidth key.val + 1) (final, target) ∧
      Picture final.nodes.val finalPaths values ∧
      finalPaths[target.val]? = some (path ++ digits key.val) ∧
      final.keys = radix.keys ∧ final.nodes.val.length ≤ radix.nodes.val.length + keyWidth key.val := by
  generalize rank : key.val = size
  induction size using Nat.strong_induction_on generalizing radix paths key position path with
  | h size ih =>
    rw [← rank]
    by_cases zero : key = 0#usize
    · subst key
      have width : keyWidth (0#usize : Usize).val = 0 := by simp [keyWidth, digits_zero]
      refine ⟨radix, position, paths, ?_, known, ?_, rfl, by omega⟩
      · rw [width]
        exact .done (by simp [index.Radix.insert_value_loop.body])
      · simpa only [show (0#usize : Usize).val = 0 from rfl, digits_zero, List.append_nil] using tagged
    · have positive : key.val ≠ 0 := fun eq => zero (UScalar.eq_of_val_eq eq)
      obtain ⟨cell, read⟩ := known.cell tagged
      have fetched := read_vec (cells := radix.nodes) read
      obtain ⟨digit, modulo, digitAt⟩ := success (Usize.rem_spec key (y := 2#usize) (by decide))
      obtain ⟨smaller, halved, sizeAt⟩ := success (Usize.div_spec key (y := 2#usize) (by decide))
      change digit.val = key.val % 2 at digitAt
      change smaller.val = key.val / 2 at sizeAt
      have smallerSize : smaller.val < size := by omega
      have depth : keyWidth key.val = keyWidth smaller.val + 1 := by
        simp only [keyWidth, digits_positive positive, List.length_cons, sizeAt]
      let odd := decide (key.val % 2 = 1)
      have branch : cell.branch digit = .ok (child cell odd) := branch_eval cell digitAt
      obtain ⟨newCells, next, newPaths, stepped, picture, nextTag, growth⟩ :
          ∃ (newCells : Vec index.Node) (next : Usize) (newPaths : List (List Bool)),
            index.Radix.insert_value_loop.body radix key position =
              .ok (.cont ({radix with nodes := newCells}, smaller, next)) ∧
            Picture newCells.val newPaths values ∧ newPaths[next.val]? = some (path ++ [odd]) ∧
            newCells.val.length ≤ radix.nodes.val.length + 1 := by
        have linked := known.links _ _ _ read tagged odd
        cases decision : child cell odd with
        | some next =>
          rw [decision] at linked
          exact ⟨radix.nodes, next, paths, by
            simp [index.Radix.insert_value_loop.body, zero, modulo, fetched, branch, decision, halved],
            known, linked, by omega⟩
        | none =>
          have room : radix.nodes.val.length < Usize.max := by omega
          obtain ⟨extended, pushed, appended⟩ := success (Vec.push_spec radix.nodes vacant room)
          have oldRead : extended.val[position.val]? = some cell := by
            rw [appended]
            exact append_preserves read
          have inBounds := (List.getElem?_eq_some_iff.mp read).choose
          let next := radix.nodes.len
          have nextAt : next.val = radix.nodes.val.length := Vec.len_val _
          let newCells := extended.set position (link cell odd next)
          have contents : newCells.val = radix.nodes.val.set position.val (link cell odd next) ++ [vacant] := by
            simp only [newCells, Vec.set_val_eq, appended, List.set_append_left _ _ inBounds]
          let newPaths := paths ++ [path ++ [odd]]
          have atNext : newPaths[next.val]? = some (path ++ [odd]) := by
            rw [nextAt, ← known.length]
            exact append_last _ _
          have initialized : index.Node.vacant = .ok vacant := rfl
          have accessed := read_mut oldRead
          rw [Vec.index_mut_slice_index] at accessed
          have setAt := set_branch_eval cell digitAt next
          simp only [next, Vec.len] at setAt
          refine ⟨newCells, next, newPaths, ?_, contents.symm ▸ known.grow read tagged odd decision nextAt,
            atNext, by simp [contents]⟩
          simp [index.Radix.insert_value_loop.body, zero, modulo, fetched, branch, decision, initialized, pushed,
            accessed, setAt, halved, newCells, next]
          rfl
      have room : newCells.val.length + keyWidth smaller.val ≤ Usize.max := by omega
      obtain ⟨final, target, finalPaths, rest, finalPicture, finalTag, keys, sizeBound⟩ :=
        ih smaller.val smallerSize (radix := {radix with nodes := newCells}) picture nextTag room rfl
      refine ⟨final, target, finalPaths, ?_, finalPicture, ?_, keys, ?_⟩
      · rw [depth]
        exact .more stepped rest
      · simpa only [digits_positive positive, List.append_assoc, List.singleton_append, sizeAt] using finalTag
      · change final.nodes.val.length ≤ newCells.val.length + keyWidth smaller.val at sizeBound
        omega

theorem insert_steps {radix : index.Radix} {map : Nat → Option Usize} (known : At radix map)
    (key : Usize) (capacity : radix.nodes.val.length + keyWidth key.val ≤ Usize.max) :
    ∃ final position, LoopRun (fun (store, k, atIndex) => index.Radix.insert_value_loop.body store k atIndex)
      (radix, key, 0#usize) (keyWidth key.val + 1) (final, position) := by
  obtain ⟨_, _, picture, _⟩ := known
  obtain ⟨final, position, _, run, _, _, _, _⟩ :=
    insert_path picture (position := 0#usize) picture.root capacity
  exact ⟨final, position, run⟩

theorem insert_exact {radix : index.Radix} {map : Nat → Option Usize} (known : At radix map)
    (key value : Usize) (capacity : radix.nodes.val.length + keyWidth key.val ≤ Usize.max)
    (room : radix.keys.val + (if (map key.val).isNone then 1 else 0) ≤ Usize.max) :
    ∃ after, radix.insert_value key value = .ok (map key.val, after) ∧
      At after (updated map key.val value) ∧
      after.keys.val = radix.keys.val + (if (map key.val).isNone then 1 else 0) ∧
      after.nodes.val.length ≤ radix.nodes.val.length + keyWidth key.val := by
  obtain ⟨paths, values, picture, rfl⟩ := known
  obtain ⟨final, position, finalPaths, run, finalPicture, finalTag, keys, growth⟩ :=
    insert_path picture (position := 0#usize) picture.root capacity
  simp only [List.nil_append] at finalTag
  obtain ⟨cell, read⟩ := finalPicture.cell finalTag
  have previous := finalPicture.stored _ _ _ read finalTag
  let cells := final.nodes.set position {cell with value := some value}
  have written : Picture cells.val finalPaths (putPath values (digits key.val) value) := by
    simpa only [cells, Vec.set_val_eq] using finalPicture.write read finalTag value
  have lengthAt : cells.val.length = final.nodes.val.length := by simp [cells]
  have loopAt : radix.insert_value_loop key 0#usize = .ok (final, position) := run.result
  have published (count : Usize) : At ⟨cells, count⟩ (updated (fun key => values (digits key)) key.val value) :=
    ⟨finalPaths, _, written, (put_key values key.val value).symm⟩
  have accessed := read_mut read
  rw [Vec.index_mut_slice_index] at accessed
  change radix.keys.val + (if (values (digits key.val)).isNone then 1 else 0) ≤ Usize.max at room
  cases before : cell.value with
  | none =>
    rw [previous, before] at room
    have countFits : final.keys.val + (1#usize : Usize).val ≤ Usize.max := by
      rw [keys]
      exact room
    obtain ⟨count, incremented, countAt⟩ := success (Usize.add_spec (x := final.keys) (y := 1#usize) countFits)
    change count.val = final.keys.val + 1 at countAt
    refine ⟨⟨cells, count⟩, ?_, published count, ?_, lengthAt.symm ▸ growth⟩
    · simp [index.Radix.insert_value, loopAt, Vec.index_usize, read, accessed, cells, previous, before, incremented]
    · simpa only [previous, before, Option.isNone_none, ite_true, keys] using countAt
  | some old =>
    refine ⟨⟨cells, final.keys⟩, ?_, published final.keys, ?_, lengthAt.symm ▸ growth⟩
    · simp [index.Radix.insert_value, loopAt, Vec.index_usize, read, accessed, cells, previous, before]
    · simp [previous, before, keys]

end RwLogVerified.RelationalIndex
