import RwLogVerified.SourceCertificate

/-! Exact raw slot bindings for the extracted span matcher's binary trie. -/
namespace RwLogVerified.SpanBindings

open Aeneas Aeneas.Std Result ControlFlow rwlog_certificate
open SourceCertificate (returnedBind)
open family_membership (Port)
open span_match (Binding)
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

private def emptyCell : Binding := ⟨0#usize, 0#usize, none⟩

private def child (cell : Binding) (odd : Bool) : Usize :=
  if odd then cell.odd else cell.even

private def link (cell : Binding) (odd : Bool) (next : Usize) : Binding :=
  if odd then { cell with odd := next } else { cell with even := next }

private theorem child_link (cell : Binding) (odd branch : Bool) (next : Usize) :
    child (link cell odd next) branch = if branch = odd then next else child cell branch := by
  cases odd <;> cases branch <;> rfl

private theorem link_value (cell : Binding) (odd : Bool) (next : Usize) :
    (link cell odd next).value = cell.value := by cases odd <;> rfl

private theorem value_child (cell : Binding) (value : Option Port) (odd : Bool) :
    child { cell with value } odd = child cell odd := by cases odd <;> rfl

private def putPath (view : List Bool → Option Port) (path : List Bool) (value : Option Port) :
    List Bool → Option Port :=
  fun key => if key = path then (view key).or value else view key

def insert (env : Nat → Option Port) (slot : Nat) (value : Option Port) : Nat → Option Port :=
  fun key => if key = slot then (env key).or value else env key

@[simp] theorem insert_none (env : Nat → Option Port) (slot : Nat) : insert env slot none = env := by
  funext key
  by_cases same : key = slot <;> simp [insert, same]

private theorem insert_path (view : List Bool → Option Port) (slot : Nat) (value : Option Port) :
    (fun key => putPath view (digits slot) value (digits key)) =
      insert (fun key => view (digits key)) slot value := by
  funext key
  have same : digits key = digits slot ↔ key = slot :=
    ⟨fun equal => digits_injective equal, congrArg digits⟩
  simp only [putPath, insert, same]

/-- Each occupied native index has a unique path. Missing child links mark
absent paths, and every non-root path has its immediate predecessor. -/
private structure Picture (cells : List Binding) (paths : List (List Bool))
    (view : List Bool → Option Port) : Prop where
  length : paths.length = cells.length
  root : paths[0]? = some []
  unique : paths.Nodup
  closed : ∀ path bit, path ++ [bit] ∈ paths → path ∈ paths
  links : ∀ (i : Nat) (cell : Binding) (path : List Bool), cells[i]? = some cell → paths[i]? = some path → ∀ bit,
    (child cell bit = 0#usize → path ++ [bit] ∉ paths) ∧
      (child cell bit ≠ 0#usize → paths[(child cell bit).val]? = some (path ++ [bit]))
  stored : ∀ (i : Nat) (cell : Binding) (path : List Bool), cells[i]? = some cell → paths[i]? = some path → view path = cell.value
  missing : ∀ path, path ∉ paths → view path = none

/-- A retained native trie represents exactly the mathematical lookup of
its raw slots, independently of the terms used to realize each port. -/
def At (bindings : Vec Binding) (env : Nat → Option Port) : Prop :=
  ∃ paths view, Picture bindings.val paths view ∧ ∀ slot, env slot = view (digits slot)

private theorem Picture.cell {cells : List Binding} {paths : List (List Bool)}
    {view : List Bool → Option Port} (known : Picture cells paths view)
    {i : Nat} {path : List Bool} (identified : paths[i]? = some path) :
    ∃ cell, cells[i]? = some cell := by
  have inside : i < paths.length := (List.getElem?_eq_some_iff.mp identified).choose
  rw [known.length] at inside
  exact ⟨_, List.getElem?_eq_getElem inside⟩

private theorem Picture.same_index {cells : List Binding} {paths : List (List Bool)}
    {view : List Bool → Option Port} (known : Picture cells paths view)
    {i j : Nat} {path : List Bool}
    (first : paths[i]? = some path) (second : paths[j]? = some path) : i = j := by
  obtain ⟨iBound, iAt⟩ := List.getElem?_eq_some_iff.mp first
  obtain ⟨jBound, jAt⟩ := List.getElem?_eq_some_iff.mp second
  exact known.unique.getElem_inj.mp (iAt.trans jAt.symm)

private theorem Picture.ancestor {cells : List Binding} {paths : List (List Bool)}
    {view : List Bool → Option Port} (known : Picture cells paths view)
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

private theorem push_at {α : Type} {before after : Vec α} {value : α}
    (ran : before.push value = .ok after) : after.val = before.val ++ [value] := by
  unfold Vec.push at ran
  dsimp only at ran
  split at ran
  · obtain rfl := (Result.ok_injective ran).symm
    rw [Vec.from_val, List.concat_eq_append]
  · simp at ran

theorem initial {node : Binding} {bindings : Vec Binding}
    (empty : Binding.empty = .ok node)
    (pushed : (Vec.new Binding).push node = .ok bindings) : At bindings (fun _ => none) := by
  have equal : node = emptyCell := (Result.ok_injective empty).symm
  have single : bindings.val = [emptyCell] := by
    rw [push_at pushed, equal]
    rfl
  refine ⟨[[]], fun _ => none, ?_, fun _ => rfl⟩
  rw [single]
  refine ⟨rfl, rfl, by simp, ?_, ?_, ?_, fun _ _ => rfl⟩
  · intro path bit member
    simp at member
  · intro i cell path sampled tagged bit
    have rootIndex : i = 0 := by
      have inside := (List.getElem?_eq_some_iff.mp sampled).choose
      simpa using inside
    subst i
    obtain rfl := Option.some.inj sampled
    obtain rfl := Option.some.inj tagged
    cases bit <;> simp [child, emptyCell]
  · intro i cell _ sampled _
    have rootIndex : i = 0 := by
      have inside := (List.getElem?_eq_some_iff.mp sampled).choose
      simpa using inside
    subst i
    obtain rfl := Option.some.inj sampled
    rfl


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

private theorem Picture.write {cells : List Binding} {paths : List (List Bool)}
    {view : List Bool → Option Port} (known : Picture cells paths view)
    {index : Nat} {cell : Binding} {path : List Bool}
    (stored : cells[index]? = some cell) (identified : paths[index]? = some path)
    (available : cell.value = none) (value : Option Port) :
    Picture (cells.set index { cell with value }) paths (putPath view path value) := by
  refine ⟨by simpa only [List.length_set] using known.length, known.root, known.unique, known.closed,
    ?_, ?_, ?_⟩
  · intro j picked tag read tagged bit
    obtain ⟨previous, was, changed⟩ := set_read stored read
    have same : child picked bit = child previous bit := by
      rw [changed]
      by_cases hit : j = index
      · subst j
        rw [show previous = cell from (Option.some.inj (stored.symm.trans was)).symm]
        simp only [ite_true, value_child]
      · simp only [hit, ite_false]
    simpa only [same] using known.links j previous tag was tagged bit
  · intro j picked tag read tagged
    obtain ⟨previous, was, changed⟩ := set_read stored read
    by_cases hit : j = index
    · subst j
      have sameTag := Option.some.inj (tagged.symm.trans identified)
      have storedValue := (known.stored index cell path stored identified).trans available
      simp only [changed, ite_true, sameTag, putPath, storedValue, Option.none_or]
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


private theorem Picture.grow {cells : List Binding} {paths : List (List Bool)}
    {view : List Bool → Option Port} (known : Picture cells paths view)
    {index : Nat} {cell : Binding} {path : List Bool}
    (stored : cells[index]? = some cell) (identified : paths[index]? = some path)
    (odd : Bool) (zero : child cell odd = 0#usize) {next : Usize}
    (nextAt : next.val = cells.length) :
    Picture (cells.set index (link cell odd next) ++ [emptyCell]) (paths ++ [path ++ [odd]]) view := by
  let added := path ++ [odd]
  let changed := cells.set index (link cell odd next)
  have fresh : added ∉ paths := (known.links index cell path stored identified odd).1 zero
  have changedSize : changed.length = paths.length := by simp [changed, known.length]
  have nonzero : next ≠ 0#usize := by
    intro same
    subst next
    have bound := (List.getElem?_eq_some_iff.mp stored).choose
    change 0 = cells.length at nextAt
    omega
  have observed {j : Nat} {picked : Binding} {tag : List Bool}
      (read : (changed ++ [emptyCell])[j]? = some picked)
      (tagged : (paths ++ [added])[j]? = some tag) :
      (picked = emptyCell ∧ tag = added) ∨
        ∃ previous, cells[j]? = some previous ∧ paths[j]? = some tag ∧
          picked = (if j = index then link cell odd next else previous) := by
    rcases append_read tagged with ⟨last, rfl⟩ | prior
    · have lastRead : (changed ++ [emptyCell])[j]? = some emptyCell := by
        rw [last, ← changedSize]
        exact append_last _ _
      exact .inl ⟨Option.some.inj (read.symm.trans lastRead), rfl⟩
    · have inside := (List.getElem?_eq_some_iff.mp prior).choose
      rw [← changedSize] at inside
      rw [List.getElem?_append_left inside] at read
      obtain ⟨previous, was, update⟩ := set_read stored read
      exact .inr ⟨previous, was, prior, update⟩
  change Picture (changed ++ [emptyCell]) (paths ++ [added]) view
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
      have key : examined = path := (path_child_inj same).1
      exact List.mem_append_left _ (key.symm ▸ List.mem_of_getElem? identified)
  · intro j picked tag read tagged bit
    rcases observed read tagged with ⟨rfl, rfl⟩ | ⟨prior, was, priorTag, newCell⟩
    · have absentOld : added ++ [bit] ∉ paths := fun member =>
        fresh (known.closed added bit member)
      have different : added ++ [bit] ≠ added := by
        intro equal
        have lengthAt := congrArg List.length equal
        simp at lengthAt
      simp [child, emptyCell, absentOld, different]
    · have moved : child picked bit =
          if j = index ∧ bit = odd then next else child prior bit := by
        rw [newCell]
        by_cases here : j = index
        · subst j
          have same := (Option.some.inj (stored.symm.trans was)).symm
          simp only [ite_true, true_and, child_link, same]
        · simp only [here, false_and, ite_false]
      rw [moved]
      by_cases matched : j = index ∧ bit = odd
      · rw [ite_eq_left matched]
        obtain ⟨rfl, rfl⟩ := matched
        have same := Option.some.inj (priorTag.symm.trans identified)
        refine ⟨fun atZero => (nonzero atZero).elim, fun _ => ?_⟩
        rw [same, nextAt, ← known.length]
        exact append_last _ _
      · rw [ite_eq_right matched]
        have different : tag ++ [bit] ≠ added := by
          intro same
          obtain ⟨pathEqual, bitEqual⟩ := path_child_inj same
          apply matched
          exact ⟨known.same_index (pathEqual ▸ priorTag) identified, bitEqual⟩
        obtain ⟨missing, found⟩ := known.links j prior tag was priorTag bit
        refine ⟨?_, fun positive => append_preserves (found positive)⟩
        intro null member
        rcases List.mem_append.mp member with oldMember | last
        · exact missing null oldMember
        · exact different (List.mem_singleton.mp last)
  · intro j picked tag read tagged
    rcases observed read tagged with ⟨rfl, rfl⟩ | ⟨prior, was, priorTag, newCell⟩
    · exact known.missing added fresh
    · rw [known.stored j prior tag was priorTag, newCell]
      by_cases here : j = index
      · subst j
        obtain rfl := Option.some.inj (stored.symm.trans was)
        simp only [ite_true, link_value]
      · simp only [here, ite_false]
  · intro missing absent
    exact known.missing missing (fun member => absent (List.mem_append_left _ member))


/-- The native fuel check charges exactly one slot on a successful tick. -/
theorem spend_exact {fuel left : Usize} {allowed : Bool}
    (ran : span_match.spend fuel = .ok (allowed, left)) :
    fuel.val = left.val + (if allowed then 1 else 0) := by
  unfold span_match.spend at ran
  split at ran
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ran)
    simp
  · obtain ⟨_, stepped, finished⟩ := returnedBind ran
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finished)
    have decremented := UScalar.sub_equiv fuel 1#usize
    rw [stepped] at decremented
    exact decremented.2.1

private theorem physical_read {bindings : Vec Binding} {index : Usize} {cell : Binding}
    (stored : bindings.val[index.val]? = some cell) :
    Vec.index (core.slice.index.SliceIndexUsizeSlice Binding) bindings index = .ok cell := by
  rw [Vec.index_slice_index]
  change bindings[index.val]? = some cell at stored
  simp only [Vec.index_usize, stored]

private theorem physical_mut {bindings : Vec Binding} {index : Usize} {cell : Binding}
    (stored : bindings.val[index.val]? = some cell) :
    Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Binding) bindings index =
      .ok (cell, Vec.set bindings index) := by
  rw [Vec.index_mut_slice_index]
  simp only [Vec.index_mut_usize, ← Vec.index_slice_index, physical_read stored, bind_tc_eq, bind_ok]

private theorem right_bit {slot remainder : Usize}
    (ran : (slot % 2#usize : Result Usize) = .ok remainder) :
    (remainder = 1#usize) ↔ slot.val % 2 = 1 := by
  have exactRem := Usize.rem_spec slot (y := 2#usize) (by decide)
  rw [ran, WP.spec_ok] at exactRem
  constructor
  · intro equal
    rw [equal] at exactRem
    exact exactRem.symm
  · intro equal
    exact UScalar.eq_of_val_eq (exactRem.trans equal)

private theorem right_half {slot reduced : Usize}
    (ran : (slot / 2#usize : Result Usize) = .ok reduced) : reduced.val = slot.val / 2 := by
  have exactDiv := Usize.div_spec slot (y := 2#usize) (by decide)
  rwa [ran, WP.spec_ok] at exactDiv

private theorem putPath_none (view : List Bool → Option Port) (path : List Bool) :
    putPath view path none = view := by
  funext key
  by_cases same : key = path <;> simp [putPath, same]

private theorem putPath_present {view : List Bool → Option Port} {path : List Bool}
    {port : Port} (present : view path = some port) (value : Option Port) :
    putPath view path value = view := by
  funext key
  by_cases same : key = path
  · subst key
    simp [putPath, present]
  · simp [putPath, same]

private def ResultAt (bindings : Vec Binding) (view : List Bool → Option Port) (target : List Bool)
    (value : Option Port) : Option (Option Port) → Prop
  | none => ∃ paths, Picture bindings.val paths view
  | some previous => previous = view target ∧
      ∃ paths, Picture bindings.val paths (putPath view target value)

private theorem loop_exact {bindings final : Vec Binding} {slot fuel index left : Usize}
    {value : Option Port} {out : Option (Option Port)}
    {paths : List (List Bool)} {view : List Bool → Option Port} {path target : List Bool}
    (known : Picture bindings.val paths view)
    (tagged : paths[index.val]? = some path) (goal : path ++ digits slot.val = target)
    (ran : span_match.lookup_binding_loop bindings slot value fuel index = .ok (out, final, left)) :
    left.val ≤ fuel.val ∧ ResultAt final view target value out := by
  generalize fuelAt : fuel.val = budget
  induction budget using Nat.strong_induction_on generalizing bindings slot fuel index paths path with
  | h budget ih =>
    unfold span_match.lookup_binding_loop at ran
    rw [loop.eq_1] at ran
    obtain ⟨event, called, tail⟩ := returnedBind ran
    unfold span_match.lookup_binding_loop.body at called
    dsimp only at called
    obtain ⟨⟨allowed, remaining⟩, paid, proceeded⟩ := returnedBind called
    have charge := spend_exact paid
    cases allowed with
    | false =>
      obtain rfl := (Result.ok_injective proceeded).symm
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective tail)
      exact ⟨by simp at charge; omega, paths, known⟩
    | true =>
      have lower : remaining.val < budget := by simp at charge; omega
      obtain ⟨cell, stored⟩ := known.cell tagged
      by_cases finished : slot = 0#usize
      · subst slot
        change path ++ digits 0 = target at goal
        have same : path = target := by simpa only [digits_zero, List.append_nil] using goal
        clear goal
        subst target
        have present := known.stored index.val cell path stored tagged
        simp only [ite_true, physical_read stored, bind_ok] at proceeded
        cases previous : cell.value with
        | none =>
          simp only [previous, core.option.Option.is_none, physical_mut stored, bind_ok]
            at proceeded
          obtain rfl := (Result.ok_injective proceeded).symm
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective tail)
          refine ⟨lower.le, (present.trans previous).symm, paths, ?_⟩
          rw [Vec.set_val_eq]
          exact known.write stored tagged previous value
        | some prior =>
          simp only [previous, core.option.Option.is_none] at proceeded
          obtain rfl := (Result.ok_injective proceeded).symm
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective tail)
          refine ⟨lower.le, (present.trans previous).symm, paths, ?_⟩
          rw [putPath_present (present.trans previous)]
          exact known
      · simp only [finished, ite_false] at proceeded
        obtain ⟨remainder, computed, select⟩ := returnedBind proceeded
        obtain ⟨next, selected, route⟩ := returnedBind select
        let bit := decide (slot.val % 2 = 1)
        have indexed : next = child cell bit := by
          by_cases right : remainder = 1#usize
          · have odd : slot.val % 2 = 1 := (right_bit computed).mp right
            simp only [right, ite_true, physical_read stored, bind_ok] at selected
            simpa only [bit, odd, decide_true, child, ite_true] using
              (Result.ok_injective selected).symm
          · have even : ¬ slot.val % 2 = 1 := fun yes => right ((right_bit computed).mpr yes)
            simp only [right, ite_false, physical_read stored, bind_ok] at selected
            simpa only [bit, even, decide_false, child, Bool.false_eq_true, ite_false] using
              (Result.ok_injective selected).symm
        have pathNext : (path ++ [bit]) ++ digits (slot.val / 2) = target := by
          rw [List.append_assoc]
          rw [digits_positive (fun zero => finished (UScalar.eq_of_val_eq zero))] at goal
          exact goal
        have raised {reduced : Usize} (divided : (slot / 2#usize : Result Usize) = .ok reduced) :
            (path ++ [bit]) ++ digits reduced.val = target := by
          rw [right_half divided]
          exact pathNext
        by_cases missing : next = 0#usize
        · simp only [missing, ite_true] at route
          cases value with
          | none =>
            simp only [core.option.Option.is_none] at route
            have absentChild := (known.links index.val cell path stored tagged bit).1
              (indexed.symm.trans missing)
            have absentTarget : target ∉ paths := by
              intro found
              apply absentChild
              apply known.ancestor (digits (slot.val / 2))
              rwa [pathNext]
            obtain rfl := (Result.ok_injective route).symm
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective tail)
            refine ⟨lower.le, (known.missing target absentTarget).symm, paths, ?_⟩
            rw [putPath_none]
            exact known
          | some candidate =>
            simp only [core.option.Option.is_none] at route
            obtain ⟨attached, changed, allocated⟩ := returnedBind route
            have same : attached = Vec.set bindings index (link cell bit bindings.len) := by
              by_cases right : remainder = 1#usize
              · have odd : slot.val % 2 = 1 := (right_bit computed).mp right
                simp only [right, ite_true, physical_mut stored, bind_ok] at changed
                simpa only [bit, odd, decide_true, link, ite_true] using
                  (Result.ok_injective changed).symm
              · have even : ¬ slot.val % 2 = 1 := fun yes => right ((right_bit computed).mpr yes)
                simp only [right, ite_false, physical_mut stored, bind_ok] at changed
                simpa only [bit, even, decide_false, link, Bool.false_eq_true, ite_false] using
                  (Result.ok_injective changed).symm
            simp only [span_match.Binding.empty, bind_ok] at allocated
            obtain ⟨grown, pushed, afterPush⟩ := returnedBind allocated
            obtain ⟨reduced, divided, advanced⟩ := returnedBind afterPush
            obtain rfl := (Result.ok_injective advanced).symm
            change attached.push emptyCell = .ok grown at pushed
            have updated : Picture grown.val (paths ++ [path ++ [bit]]) view := by
              rw [push_at pushed, same, Vec.set_val_eq]
              exact known.grow stored tagged bit (indexed.symm.trans missing) (Vec.len_val bindings)
            have childAt : (paths ++ [path ++ [bit]])[bindings.len.val]? = some (path ++ [bit]) := by
              rw [Vec.len_val]
              change (paths ++ [path ++ [bit]])[bindings.val.length]? = some (path ++ [bit])
              rw [← known.length]
              exact append_last _ _
            have continued := ih remaining.val lower updated childAt (raised divided) tail rfl
            exact ⟨continued.1.trans lower.le, continued.2⟩
        · simp only [missing, ite_false] at route
          obtain ⟨reduced, divided, advanced⟩ := returnedBind route
          obtain rfl := (Result.ok_injective advanced).symm
          have childAt : paths[next.val]? = some (path ++ [bit]) := by
            rw [indexed]
            exact (known.links index.val cell path stored tagged bit).2 (indexed ▸ missing)
          have continued := ih remaining.val lower known childAt (raised divided) tail rfl
          exact ⟨continued.1.trans lower.le, continued.2⟩

/-- A completed native lookup reports the old value and inserts only at an
unbound slot. An exhausted lookup retains the same abstract environment. -/
theorem lookup_exact {bindings after : Vec Binding} {slot fuel left : Usize}
    {value : Option Port} {out : Option (Option Port)} {env : Nat → Option Port}
    (known : At bindings env)
    (ran : span_match.lookup_binding bindings slot value fuel = .ok (out, after, left)) :
    left.val ≤ fuel.val ∧ match out with
      | none => At after env
      | some previous => previous = env slot.val ∧ At after (insert env slot.val value) := by
  obtain ⟨paths, view, physical, reads⟩ := known
  have environment : env = fun key => view (digits key) := funext reads
  subst env
  obtain ⟨bounded, knownAfter⟩ := loop_exact physical
    (by simpa using physical.root) (List.nil_append _) ran
  refine ⟨bounded, ?_⟩
  cases out with
  | none =>
    obtain ⟨tags, retained⟩ := knownAfter
    exact ⟨tags, view, retained, fun _ => rfl⟩
  | some previous =>
    obtain ⟨same, tags, retained⟩ := knownAfter
    exact ⟨same, tags, putPath view (digits slot.val) value, retained,
      fun key => congrFun (insert_path view slot.val value).symm key⟩

theorem lookup_read {bindings after : Vec Binding} {slot fuel left : Usize}
    {out : Option (Option Port)} {env : Nat → Option Port} (known : At bindings env)
    (ran : span_match.lookup_binding bindings slot none fuel = .ok (out, after, left)) :
    left.val ≤ fuel.val ∧ At after env ∧
      (∀ previous, out = some previous → previous = env slot.val) := by
  obtain ⟨bounded, knownAfter⟩ := lookup_exact known ran
  cases out with
  | none => exact ⟨bounded, knownAfter, by simp⟩
  | some recorded =>
    obtain ⟨same, retained⟩ := knownAfter
    rw [insert_none] at retained
    exact ⟨bounded, retained, fun _ equal => (Option.some.inj equal).symm.trans same⟩

/-- The paired traversal starts with an empty memo. -/
theorem memo_initial {bindings : Vec Binding}
    (ran : span_match.new_memo = .ok bindings) : At bindings (fun _ => none) := by
  unfold span_match.new_memo at ran
  obtain ⟨node, empty, pushed⟩ := returnedBind ran
  exact initial empty pushed

/-- A successful probe reports whether the pair was already visited. Only a
miss changes the abstract memo, inserting a marker at its checked index. -/
theorem memo_pair_exact {bindings after : Vec Binding} {left right width : Usize}
    {hit : Bool} {env : Nat → Option Port} (known : At bindings env)
    (ran : span_match.memo_pair bindings left right width = .ok (some hit, after)) :
    match hit with
    | true => env (left.val * width.val + right.val) ≠ none ∧ At after env
    | false => env (left.val * width.val + right.val) = none ∧
        At after (insert env (left.val * width.val + right.val) (some (.Term right))) := by
  simp only [span_match.memo_pair, lift, bind_ok] at ran
  cases productAt : Usize.checked_mul left width with
  | none => simp [productAt] at ran
  | some product =>
    cases sumAt : Usize.checked_add product right with
    | none => simp [productAt, sumAt] at ran
    | some index =>
      simp only [productAt, sumAt] at ran
      have productValue := Usize.checked_mul_bv_spec left width
      have sumValue := Usize.checked_add_bv_spec product right
      rw [productAt] at productValue
      rw [sumAt] at sumValue
      have key : index.val = left.val * width.val + right.val :=
        sumValue.2.1.trans (congrArg (· + right.val) productValue.2.1)
      obtain ⟨_, _, queried⟩ := returnedBind ran
      obtain ⟨⟨previous, _, _⟩, lookedUp, returned⟩ := returnedBind queried
      obtain ⟨_, found⟩ := lookup_exact known lookedUp
      cases previous with
      | none => simp at returned
      | some previous =>
        obtain ⟨recorded, holds⟩ := found
        rw [key] at recorded holds
        cases previous with
        | none =>
          obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
          obtain rfl : false = hit := Option.some.inj same
          exact ⟨recorded.symm, holds⟩
        | some port =>
          obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
          obtain rfl : true = hit := Option.some.inj same
          refine ⟨by rw [← recorded]; simp, ?_⟩
          convert holds using 1
          funext slot
          by_cases same : slot = left.val * width.val + right.val
          · simp [insert, same, ← recorded]
          · simp [insert, same]

end RwLogVerified.SpanBindings
