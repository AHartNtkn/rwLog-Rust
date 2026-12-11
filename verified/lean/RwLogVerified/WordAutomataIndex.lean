import RwLogVerified.TrieModel
import RwlogCore.Funs

/-!
# Sparse membership for Rust product states

The binary visited index maps to the repository's trie model by padding each
binary child row with absent edges. Fixed-width digit paths distinguish
pairs without fitting the Cartesian product in a machine word.
-/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_core alloc.vec

namespace RwLogVerified.WordAutomataIndex

abbrev Pair := Usize × Usize
abbrev Index := word_automata.VisitIndex
abbrev Node := word_automata.VisitNode
abbrev Err := word_automata.CapacityError

def digits (value : Nat) : Nat → List Nat
  | 0 => []
  | width + 1 => value % 2 :: digits (value / 2) width

@[simp] theorem digits_length (value width : Nat) : (digits value width).length = width := by
  induction width generalizing value with
  | zero => rfl
  | succ width ih => simp [digits, ih]

theorem digits_inj {width a b : Nat} (ha : a < 2 ^ width) (hb : b < 2 ^ width)
    (h : digits a width = digits b width) : a = b := by
  induction width generalizing a b with
  | zero => simp at ha hb; omega
  | succ width ih =>
    simp only [digits, List.cons.injEq] at h
    rw [Nat.pow_succ] at ha hb
    have hdiv : a / 2 = b / 2 := ih (by omega) (by omega) h.2
    omega

theorem bit_width_spec (value : Usize) : word_automata.bit_width value ⦃ width =>
    value.val < 2 ^ width.val ⦄ := by
  unfold word_automata.bit_width word_automata.bit_width_loop
  apply loop.spec_decr_nat (fun c : Usize × Usize => c.1.val)
    (fun c => value.val / 2 ^ c.2.val = c.1.val ∧ c.1.val + c.2.val ≤ Usize.max)
  · rintro ⟨quotient, width⟩ ⟨hquotient, hroom⟩
    unfold word_automata.bit_width_loop.body
    dsimp only at hquotient hroom ⊢
    split
    · rename_i hnonzero
      have hnz : quotient.val ≠ 0 := by simpa using hnonzero
      step with Usize.div_spec quotient (y := 2#usize) (by decide) as ⟨halved, hhalved⟩
      step with Usize.add_spec (x := width) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
      have hv : halved.val = quotient.val / 2 := by scalar_tac
      have hw : next.val = width.val + 1 := by scalar_tac
      refine ⟨?_, by omega, by omega⟩
      rw [hw, Nat.pow_succ, ← Nat.div_div_eq_div_mul, hquotient, hv]
    · rename_i hzero
      have hz : quotient.val = 0 := by simpa using hzero
      rw [WP.spec_ok]
      exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp (hquotient.trans hz)
  · simp
    scalar_tac

def nodeM (node : Node) : TN :=
  ⟨node.children.val.map (·.val) ++ List.replicate 15 0, node.reached.toNat⟩

def trieM (nodes : List Node) : TrieM := nodes.map nodeM

@[simp] theorem trieM_length (nodes : List Node) : (trieM nodes).length = nodes.length := by
  simp [trieM]

private theorem kidAt_trieM (nodes : List Node) (p d : Nat) (hp : p < nodes.length)
    (hd : d < 2) : TrieM.kidAt (trieM nodes) p d =
      (nodes[p].children.val[d]'(by simpa using hd)).val := by
  unfold TrieM.kidAt
  simp only [trieM, List.getElem?_map, List.getElem?_eq_getElem hp, Option.map_some,
    nodeM, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simpa using hd)]
  simp [List.getElem?_eq_getElem (by simpa using hd : d < nodes[p].children.val.length)]

theorem valAt_trieM (nodes : List Node) (p : Nat) (hp : p < nodes.length) :
    TrieM.valAt (trieM nodes) p = nodes[p].reached.toNat := by
  simp [TrieM.valAt, trieM, nodeM, List.getElem?_eq_getElem hp]

def fresh : Node := ⟨Array.repeat 2#usize 0#usize, false⟩

private theorem fresh_model : nodeM fresh = TrieM.blank := by
  simp [fresh, nodeM, TrieM.blank]

private theorem blank_wf : TrieM.WF [TrieM.blank] := by
  have hkid (p d : Nat) : TrieM.kidAt [TrieM.blank] p d = 0 := by
    cases p with
    | zero => exact TrieM.blank_getD d
    | succ p => rfl
  refine ⟨by simp, ?_, by simp [hkid], ?_⟩
  · intro n hn
    rcases List.mem_singleton.mp hn with rfl
    simp [TrieM.blank]
  · intro a b p ha hb
    cases a <;> cases b <;> simp_all [TrieM.walk]

theorem fresh_wf : (trieM [fresh]).WF := by
  simpa only [trieM, List.map_cons, List.map_nil, fresh_model] using blank_wf

theorem new_node_spec : word_automata.new_node ⦃ out => out = fresh ⦄ := by
  simp [word_automata.new_node, fresh]

def maxQueue : Nat := core.num.Isize.MAX.val.toNat / (4 * (System.Platform.numBits / 8))
def maxIndex : Nat := core.num.Isize.MAX.val.toNat / (8 * (System.Platform.numBits / 8))

theorem maxQueue_lt : maxQueue < Usize.max := by
  rcases System.Platform.numBits_eq with h | h <;>
    norm_num [maxQueue, core.num.Isize.MAX, Isize.max, Isize.numBits,
      IScalarTy.Isize_numBits_eq, Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq, h]

theorem maxIndex_lt : maxIndex < Usize.max := by
  rcases System.Platform.numBits_eq with h | h <;>
    norm_num [maxIndex, core.num.Isize.MAX, Isize.max, Isize.numBits,
      IScalarTy.Isize_numBits_eq, Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq, h]

theorem maxIndex_pos : 0 < maxIndex := by
  rcases System.Platform.numBits_eq with h | h <;>
    norm_num [maxIndex, core.num.Isize.MAX, Isize.max, Isize.numBits, IScalarTy.Isize_numBits_eq, h]

private theorem word_bytes_spec : word_automata.WORD_BYTES ⦃ bytes =>
    bytes.val = System.Platform.numBits / 8 ⦄ := by
  unfold word_automata.WORD_BYTES
  have hbits : core.num.Usize.BITS.val = System.Platform.numBits := by
    simp [core.num.Usize.BITS]
  have hb : core.num.Usize.BITS.val ≤ UScalar.max .Usize := by
    rw [hbits]
    rcases System.Platform.numBits_eq with h | h <;>
      norm_num [UScalar.max_USize_eq, Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq, h]
  step with UScalar.cast_inBounds_spec .Usize core.num.Usize.BITS hb as ⟨bits, hcast⟩
  step with Usize.div_spec bits (y := 8#usize) (by decide) as ⟨bytes, hbytes⟩
  simpa only [hcast, UScalarTy.Usize_numBits_eq] using hbytes

private theorem signedMax_in_bounds : 0 ≤ core.num.Isize.MAX.val ∧
    core.num.Isize.MAX.val ≤ UScalar.max .Usize := by
  rcases System.Platform.numBits_eq with h | h <;>
    norm_num [core.num.Isize.MAX, UScalar.max_USize_eq, Isize.max, Isize.numBits,
      IScalarTy.Isize_numBits_eq, Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq, h]

theorem queue_limit_spec : word_automata.MAX_QUEUE_LEN ⦃ limit => limit.val = maxQueue ⦄ := by
  unfold word_automata.MAX_QUEUE_LEN
  step with IScalar.hcast_inBounds_spec .Usize core.num.Isize.MAX signedMax_in_bounds
    as ⟨signedMax, hmax⟩
  step with word_bytes_spec as ⟨bytes, hbytes⟩
  have hm : (4#usize : Usize).val * bytes.val ≤ Usize.max := by
    rw [hbytes]
    rcases System.Platform.numBits_eq with h | h <;>
      norm_num [Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq, h]
  step with Usize.mul_spec (x := 4#usize) (y := bytes) hm as ⟨size, hsize⟩
  have hv : size.val = 4 * (System.Platform.numBits / 8) := by scalar_tac
  have hnz : size.val ≠ 0 := by rw [hv]; rcases System.Platform.numBits_eq with h | h <;> simp [h]
  step with Usize.div_spec signedMax (y := size) hnz as ⟨limit, hlimit⟩
  have hs : signedMax.val = core.num.Isize.MAX.val.toNat := by
    simpa [core.num.Isize.MAX] using congrArg Int.toNat hmax
  rw [hlimit, hs, hv, maxQueue]

theorem index_limit_spec : word_automata.MAX_INDEX_LEN ⦃ limit => limit.val = maxIndex ⦄ := by
  unfold word_automata.MAX_INDEX_LEN
  step with IScalar.hcast_inBounds_spec .Usize core.num.Isize.MAX signedMax_in_bounds
    as ⟨signedMax, hmax⟩
  step with word_bytes_spec as ⟨bytes, hbytes⟩
  have hm : (8#usize : Usize).val * bytes.val ≤ Usize.max := by
    rw [hbytes]
    rcases System.Platform.numBits_eq with h | h <;>
      norm_num [Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq, h]
  step with Usize.mul_spec (x := 8#usize) (y := bytes) hm as ⟨size, hsize⟩
  have hv : size.val = 8 * (System.Platform.numBits / 8) := by scalar_tac
  have hnz : size.val ≠ 0 := by rw [hv]; rcases System.Platform.numBits_eq with h | h <;> simp [h]
  step with Usize.div_spec signedMax (y := size) hnz as ⟨limit, hlimit⟩
  have hs : signedMax.val = core.num.Isize.MAX.val.toNat := by
    simpa [core.num.Isize.MAX] using congrArg Int.toNat hmax
  rw [hlimit, hs, hv, maxIndex]

def WellSized (left right : Nat) (index : Index) : Prop :=
  left ≤ 2 ^ index.left_width.val ∧ right ≤ 2 ^ index.right_width.val

def key (index : Index) (pair : Pair) : List Nat :=
  digits pair.1.val index.left_width.val ++ digits pair.2.val index.right_width.val

theorem key_inj {index : Index} {a b : Pair}
    (ha : a.1.val < 2 ^ index.left_width.val ∧ a.2.val < 2 ^ index.right_width.val)
    (hb : b.1.val < 2 ^ index.left_width.val ∧ b.2.val < 2 ^ index.right_width.val)
    (h : key index a = key index b) : a = b := by
  have hleft := congrArg (List.take index.left_width.val) h
  have hright := congrArg (List.drop index.left_width.val) h
  have h₁ := digits_inj ha.1 hb.1 (by simpa [key] using hleft)
  have h₂ := digits_inj ha.2 hb.2 (by simpa [key] using hright)
  exact Prod.ext (by scalar_tac) (by scalar_tac)

/-- The trie contains a reached product pair when its path ends at a mark. -/
def Marks (trie : TrieM) (path : List Nat) : Prop :=
  ∃ endPosition, TrieM.walk trie 0 path = some endPosition ∧ TrieM.valAt trie endPosition = 1

def marked (index : Index) (pair : Pair) : Prop := Marks (trieM index.nodes.val) (key index pair)

private theorem marks_ext {old new : TrieM} (h : old.Ext new) (hpos : 0 < old.length)
    (path : List Nat) : Marks new path ↔ Marks old path := by
  constructor
  · rintro ⟨p, hp, hv⟩
    rw [h.val] at hv
    have hlt : p < old.length := by
      by_contra! hbad
      simp [TrieM.valAt, List.getElem?_eq_none hbad] at hv
    exact ⟨p, h.old _ _ hlt hp, hv⟩
  · rintro ⟨p, hp, hv⟩
    exact ⟨p, h.keep 0 hpos _ _ hp, (h.val _).trans hv⟩

private theorem marks_setVal {trie : TrieM} (hwf : trie.WF) {atPosition : Nat}
    {path : List Nat} (hw : trie.walk 0 path = some atPosition) (observed : List Nat) :
    Marks (trie.setVal atPosition 1) observed ↔ Marks trie observed ∨ observed = path := by
  have hp := TrieM.walk_lt hwf hwf.pos _ hw
  constructor
  · rintro ⟨p, hpw, hpv⟩
    rw [TrieM.walk_setVal] at hpw
    rw [TrieM.valAt_setVal trie hp] at hpv
    by_cases he : p = atPosition
    · subst p
      exact Or.inr (hwf.inj _ _ _ hpw hw)
    · exact Or.inl ⟨p, hpw, by simpa [he] using hpv⟩
  · rintro (⟨p, hpw, hpv⟩ | rfl)
    · exact ⟨p, by simpa only [TrieM.walk_setVal] using hpw,
        by simp [TrieM.valAt_setVal trie hp, hpv]⟩
    · exact ⟨atPosition, by simpa only [TrieM.walk_setVal] using hw,
        by simp [TrieM.valAt_setVal trie hp]⟩

private theorem digits_step {number remaining : Nat} (h : remaining ≠ 0) :
    digits number remaining = number % 2 :: digits (number / 2) (remaining - 1) := by
  cases remaining <;> simp_all [digits]

private theorem read_digits_spec (nodes : Slice Node) (position value width : Usize)
    (hwf : (trieM nodes.val).WF) (hp : position.val < nodes.val.length) :
    word_automata.read_digits nodes position value width ⦃ out =>
      out.map (·.val) = TrieM.walk (trieM nodes.val) position.val (digits value.val width.val) ⦄ := by
  unfold word_automata.read_digits word_automata.read_digits_loop
  let target := TrieM.walk (trieM nodes.val) position.val (digits value.val width.val)
  apply loop.spec_decr_nat (fun c : Usize × Usize × Usize => c.2.2.val)
    (fun c => c.1.val < nodes.val.length ∧
      TrieM.walk (trieM nodes.val) c.1.val (digits c.2.1.val c.2.2.val) = target)
  · rintro ⟨pos, number, remaining⟩ ⟨hb, ht⟩
    unfold word_automata.read_digits_loop.body
    dsimp only at hb ht ⊢
    split
    · rename_i hnz
      have hp : remaining.val ≠ 0 := by simpa using hnz
      step with Usize.rem_spec number (y := 2#usize) (by decide) as ⟨digit, hdigit⟩
      have hd : digit.val = number.val % 2 := by scalar_tac
      have hdlt : digit.val < 2 := by omega
      step with Slice.index_usize_spec nodes pos hb as ⟨node, hnode⟩
      step with Array.index_usize_spec node.children digit (by scalar_tac) as ⟨child, hchild⟩
      have hk : TrieM.kidAt (trieM nodes.val) pos.val digit.val = child.val := by
        rw [kidAt_trieM nodes.val _ _ hb hdlt, ← hnode, ← hchild]
      rw [digits_step hp, ← hd, TrieM.walk, hk] at ht
      split
      · rename_i hz
        rw [WP.spec_ok]
        have hzero : child.val = 0 := by scalar_tac
        simpa [hzero] using ht
      · rename_i hne
        have hc : child.val ≠ 0 := by scalar_tac
        have hc' := hwf.kid_lt pos.val digit.val
        rw [hk, trieM_length] at hc'
        step with Usize.div_spec number (y := 2#usize) (by decide) as ⟨quotient, hq⟩
        step with Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac)
          as ⟨rest, hrest⟩
        have hq' : quotient.val = number.val / 2 := by scalar_tac
        have hr : rest.val = remaining.val - 1 := by scalar_tac
        refine ⟨hc', ?_, by omega⟩
        rw [hq', hr]
        simpa [hc] using ht
    · rename_i hz
      rw [WP.spec_ok]
      have hzero : remaining.val = 0 := by simpa using hz
      simpa [hzero, digits, TrieM.walk] using ht
  · exact ⟨hp, rfl⟩

theorem visited_spec (index : Index) (pair : Pair) (hwf : (trieM index.nodes.val).WF) :
    word_automata.visited index pair ⦃ out => out = true ↔ marked index pair ⦄ := by
  obtain ⟨a, b⟩ := pair
  unfold word_automata.visited
  have hroot : (0#usize : Usize).val < index.nodes.val.length := by
    simpa using hwf.pos
  have hwf' : (trieM index.nodes.deref.val).WF := by simpa [Vec.deref] using hwf
  step with read_digits_spec index.nodes.deref 0#usize a index.left_width hwf'
    (by simpa [Vec.deref] using hroot)
    as ⟨left, hleft⟩
  have hderef : index.nodes.deref.val = index.nodes.val := by simp [Vec.deref]
  rw [hderef] at hleft
  have hsplit : (key index (a, b)) =
    digits a.val index.left_width.val ++ digits b.val index.right_width.val := rfl
  rw [marked, Marks, hsplit, TrieM.walk_append, ← hleft]
  cases left with
  | none => simp
  | some first =>
    have hw : TrieM.walk (trieM index.nodes.val) 0 (digits a.val index.left_width.val) =
        some first.val := hleft.symm
    have hf : first.val < index.nodes.val.length := by
      simpa using TrieM.walk_lt hwf (by simpa using hroot) _ hw
    step with read_digits_spec index.nodes.deref first b index.right_width hwf'
      (by simpa [Vec.deref] using hf)
      as ⟨right, hright⟩
    rw [hderef] at hright
    have he : (Option.map (fun x : Usize => x.val) (some first)).bind
        (fun q => TrieM.walk (trieM index.nodes.val) q (digits b.val index.right_width.val)) =
        right.map (·.val) := hright.symm
    rw [he]
    cases right with
    | none => simp
    | some last =>
      have hw : TrieM.walk (trieM index.nodes.val) first.val
          (digits b.val index.right_width.val) = some last.val := hright.symm
      have hl : last.val < index.nodes.val.length := by
        simpa using TrieM.walk_lt hwf (by simpa using hf) _ hw
      step with Vec.index_usize_spec index.nodes last hl as ⟨node, hnode⟩
      simp only [Option.map_some, Option.some.injEq, exists_eq_left']
      rw [valAt_trieM index.nodes.val last.val hl, ← hnode]
      cases node.reached <;> decide

private theorem trieM_addKid (nodes : List Node) (p : Nat) (hp : p < nodes.length)
    (digit added : Usize) (hd : digit.val < 2) (ha : added.val = nodes.length) :
    trieM ((nodes ++ [fresh]).set p { nodes[p] with children := nodes[p].children.set digit added }) =
      TrieM.addKid (trieM nodes) p digit.val := by
  rw [List.set_append_left _ _ hp]
  simp only [trieM, List.map_append, List.map_set, TrieM.addKid, List.map_cons, List.map_nil,
    List.length_map, fresh_model]
  congr 1
  rw [List.modify_eq_set_getElem?]
  have hlen : digit.val < (nodes[p].children.val.map (·.val)).length := by simpa using hd
  simp [nodeM, List.getElem?_eq_getElem hp, ha, Array.set_val_eq, List.map_set,
    List.set_append_left _ _ hlen]

private theorem trieM_mark (nodes : List Node) (p : Nat) (hp : p < nodes.length) :
    trieM (nodes.set p { nodes[p] with reached := true }) = TrieM.setVal (trieM nodes) p 1 := by
  simp only [trieM, List.map_set, TrieM.setVal]
  rw [List.modify_eq_set_getElem?]
  simp [nodeM, List.getElem?_eq_getElem hp]

private abbrev Cursor := Vec Node × Usize × Usize × Usize

private structure Writing (original : List Node) (start : Nat) (path : List Nat)
    (cursor : Cursor) : Prop where
  wf : (trieM cursor.1.val).WF
  ext : (trieM original).Ext (trieM cursor.1.val)
  room : cursor.1.val.length ≤ maxIndex
  position : cursor.2.1.val < cursor.1.val.length
  progress : ∃ pathSoFar, path = pathSoFar ++ digits cursor.2.2.1.val cursor.2.2.2.val ∧
    TrieM.walk (trieM cursor.1.val) start pathSoFar = some cursor.2.1.val

private structure Written (original : List Node) (start : Nat) (path : List Nat)
    (result : core.result.Result Usize Err) (nodes : Vec Node) : Prop where
  wf : (trieM nodes.val).WF
  ext : (trieM original).Ext (trieM nodes.val)
  room : nodes.val.length ≤ maxIndex
  outcome : match result with
    | .Ok position => position.val < nodes.val.length ∧
      TrieM.walk (trieM nodes.val) start path = some position.val
    | .Err .IndexLimit => nodes.val.length = maxIndex
    | .Err .PairLimit => False

private theorem advance_writing {original : List Node} {start : Nat} {path : List Nat}
    {nodes more : Vec Node} {pos number width digit child quotient rest : Usize}
    (hstart : start < original.length) (hw : Writing original start path (nodes, pos, number, width))
    (hext : (trieM nodes.val).Ext (trieM more.val)) (hwf : (trieM more.val).WF)
    (hroom : more.val.length ≤ maxIndex) (hnz : width.val ≠ 0)
    (hd : digit.val = number.val % 2) (hq : quotient.val = number.val / 2)
    (hr : rest.val = width.val - 1)
    (hk : TrieM.kidAt (trieM more.val) pos.val digit.val = child.val)
    (hc : child.val ≠ 0) : Writing original start path (more, child, quotient, rest) := by
  have hb := hwf.kid_lt pos.val digit.val
  rw [hk, trieM_length] at hb
  refine ⟨hwf, hw.ext.trans hext, hroom, hb, ?_⟩
  obtain ⟨pre, hpath, hwalk⟩ := hw.progress
  have hstart' : start < (trieM nodes.val).length := by
    have hlen := hw.ext.len
    simp only [trieM_length] at hlen ⊢
    omega
  refine ⟨pre ++ [digit.val], ?_, ?_⟩
  · rw [hpath, digits_step hnz, ← hd, hq, hr, List.append_assoc]
    rfl
  · rw [TrieM.walk_append, hext.keep _ hstart' _ _ hwalk]
    simp [TrieM.walk, hk, hc]

private theorem write_digits_spec (nodes : Vec Node) (start value width : Usize)
    (hwf : (trieM nodes.val).WF) (hroom : nodes.val.length ≤ maxIndex)
    (hstart : start.val < nodes.val.length) :
    word_automata.write_digits nodes start value width ⦃ res out =>
      Written nodes.val start.val (digits value.val width.val) res out ⦄ := by
  unfold word_automata.write_digits word_automata.write_digits_loop
  apply loop.spec_decr_nat (fun c : Cursor => c.2.2.2.val)
    (Writing nodes.val start.val (digits value.val width.val))
  · rintro ⟨current, pos, number, remaining⟩ hw
    unfold word_automata.write_digits_loop.body
    dsimp only
    split
    · rename_i hnz
      have hr : remaining.val ≠ 0 := by simpa using hnz
      step with Usize.rem_spec number (y := 2#usize) (by decide) as ⟨digit, hdigit⟩
      have hd : digit.val = number.val % 2 := by scalar_tac
      have hdlt : digit.val < 2 := by omega
      have hp : pos.val < current.val.length := hw.position
      step with Vec.index_usize_spec current pos hp as ⟨node, hnode⟩
      step with Array.index_usize_spec node.children digit (by scalar_tac) as ⟨child, hchild⟩
      have hk : TrieM.kidAt (trieM current.val) pos.val digit.val = child.val := by
        rw [kidAt_trieM current.val _ _ hp hdlt, ← hnode, ← hchild]
      split
      · rename_i hzero
        have hz : child.val = 0 := by scalar_tac
        step with index_limit_spec as ⟨limit, hlimit⟩
        split
        · rename_i hfull
          rw [WP.spec_ok]
          exact ⟨hw.wf, hw.ext, hw.room, by scalar_tac⟩
        · rename_i hfull
          have hbound : current.val.length < maxIndex := by
            have := hw.room
            scalar_tac
          step with new_node_spec as ⟨blank, hblank⟩
          have hspace : current.val.length < Usize.max := hbound.trans maxIndex_lt
          step with Vec.push_spec current blank hspace as ⟨more, hmore⟩
          have hs : more.val = current.val ++ [fresh] := by rw [hmore, hblank]
          have hp' : pos.val < more.val.length := by simp [hs]; omega
          step with Vec.index_mut_usize_spec more pos hp' as ⟨old, put, hold, hput⟩
          have heq : old = current.val[pos.val] := by
            rw [hold]
            apply Option.some.inj
            rw [← List.getElem?_eq_getElem hp', ← List.getElem?_eq_getElem hp, hs,
              List.getElem?_append_left hp]
          step with Array.update_spec old.children digit current.len (by scalar_tac)
            as ⟨children, hchildren⟩
          let changed := put { old with children := children }
          have hchange : trieM changed.val = TrieM.addKid (trieM current.val) pos.val digit.val := by
            dsimp only [changed]
            rw [hput]
            simp only [Vec.set_val_eq, hs, heq, hchildren]
            exact trieM_addKid _ _ hp _ _ hdlt (by simp)
          have hExt : (trieM current.val).Ext (trieM changed.val) := by
            rw [hchange]
            exact TrieM.Ext.addKid hw.wf (by simpa using hp) (by omega) (hk.trans hz)
          have hWF : (trieM changed.val).WF := by
            rw [hchange]
            exact hw.wf.addKid (by simpa using hp) (by omega) (hk.trans hz)
          have hroom' : changed.val.length ≤ maxIndex := by
            have he := congrArg List.length hchange
            simp only [trieM_length, TrieM.length_addKid] at he
            omega
          have hnew : TrieM.kidAt (trieM changed.val) pos.val digit.val = current.len.val := by
            rw [hchange, TrieM.kidAt_addKid hw.wf (p := pos.val) (d := digit.val)
              (by simpa using hp) (by omega)]
            simp
          have hpositive : current.len.val ≠ 0 := by
            have hp := hw.wf.pos
            simpa using Nat.ne_of_gt (by simpa using hp : 0 < current.val.length)
          step with Usize.div_spec number (y := 2#usize) (by decide) as ⟨quotient, hq⟩
          step with Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac)
            as ⟨rest, hrest⟩
          exact ⟨advance_writing hstart hw hExt hWF hroom' hr hd hq hrest hnew hpositive, by scalar_tac⟩
      · rename_i hnonzero
        have hc : child.val ≠ 0 := by scalar_tac
        step with Usize.div_spec number (y := 2#usize) (by decide) as ⟨quotient, hq⟩
        step with Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac)
          as ⟨rest, hrest⟩
        exact ⟨advance_writing hstart hw (TrieM.Ext.refl _) hw.wf hw.room hr hd hq hrest hk hc, by scalar_tac⟩
    · rename_i hzero
      have hz : remaining.val = 0 := by simpa using hzero
      rw [WP.spec_ok]
      refine ⟨hw.wf, hw.ext, hw.room, hw.position, ?_⟩
      obtain ⟨pre, hpre, hwk⟩ := hw.progress
      simpa [hz, digits, hpre] using hwk
  · exact ⟨hwf, TrieM.Ext.refl _, hroom, hstart, [], rfl, rfl⟩

def Bounded (left right : Nat) (pair : Pair) : Prop :=
  pair.1.val < left ∧ pair.2.val < right

structure Worklist (left right budget : Nat) (index : Index) (queue : Vec Pair) : Prop where
  widths : WellSized left right index
  wf : (trieM index.nodes.val).WF
  index_limit : index.nodes.val.length ≤ maxIndex
  pair_limit : queue.val.length ≤ budget
  queue_limit : queue.val.length ≤ maxQueue
  unique : queue.val.Nodup
  bounded : ∀ pair ∈ queue.val, Bounded left right pair
  lookup : ∀ pair, Bounded left right pair → (marked index pair ↔ pair ∈ queue.val)

theorem init_worklist (left right budget : Nat) (index : Index)
    (hsize : WellSized left right index) (hroot : index.nodes.val = [fresh]) :
    Worklist left right budget index (Vec.new Pair) := by
  refine ⟨hsize, hroot ▸ fresh_wf, ?_, by simp, by simp, by simp, by simp, ?_⟩
  · rw [hroot]
    simpa using Nat.succ_le_of_lt maxIndex_pos
  · intro pair _
    suffices ∀ q, TrieM.valAt (trieM [fresh]) q = 0 by
      simp [marked, Marks, hroot, this]
    intro q
    cases q <;> simp [TrieM.valAt, trieM, fresh_model, TrieM.blank]

structure Added (before : List Pair) (pushed : Pair → Prop) (after : List Pair) : Prop where
  order : before <+: after
  facts : ∀ pair, pair ∈ after ↔ pair ∈ before ∨ pushed pair

def Enqueued (left right budget : Nat) (old : Vec Pair) (state : Pair)
    (result : core.result.Result Unit Err) (next : Index) (queue : Vec Pair) : Prop :=
  match result with
  | .Ok () => Worklist left right budget next queue ∧ Added old.val (· = state) queue.val
  | .Err .PairLimit => state ∉ old.val ∧ (old.val.length = budget ∨ old.val.length = maxQueue)
  | .Err .IndexLimit => next.nodes.val.length = maxIndex

private theorem worklist_push {left right budget : Nat} {index : Index} {old : Vec Pair}
    (h : Worklist left right budget index old) {state : Pair}
    (hs : Bounded left right state) (hnew : state ∉ old.val)
    (hbudget : old.val.length < budget) (hlimit : old.val.length < maxQueue)
    {before markedNodes : Vec Node} {position : Usize} {next : Vec Pair}
    (hbefore : (trieM before.val).WF) (henlarge : (trieM index.nodes.val).Ext (trieM before.val))
    (hspace : before.val.length ≤ maxIndex)
    (hwalk : TrieM.walk (trieM before.val) 0 (key index state) = some position.val)
    (hmark : trieM markedNodes.val = TrieM.setVal (trieM before.val) position.val 1)
    (hnext : next.val = old.val ++ [state]) :
    Enqueued left right budget old state (.Ok ()) { index with nodes := markedNodes } next := by
  have hlen : markedNodes.val.length = before.val.length := by
    simpa using congrArg List.length hmark
  have hadded : Added old.val (· = state) next.val := by
    refine ⟨⟨[state], hnext.symm⟩, fun p => ?_⟩
    simp only [hnext, List.mem_append, List.mem_singleton]
  change Worklist left right budget { index with nodes := markedNodes } next ∧ _
  refine ⟨⟨h.widths, ?_, by change markedNodes.val.length ≤ maxIndex; omega, ?_, ?_, ?_, ?_, ?_⟩, hadded⟩
  · rw [hmark]
    exact hbefore.setVal _ _
  · simp [hnext]; omega
  · simp [hnext]; omega
  · simpa [hnext, ← List.concat_eq_append, List.nodup_concat] using And.intro hnew h.unique
  · intro pair hp
    rcases (hadded.facts _).mp hp with hp | rfl
    · exact h.bounded _ hp
    · exact hs
  · intro pair hp
    change Marks (trieM markedNodes.val) (key index pair) ↔ pair ∈ next.val
    rw [hmark, marks_setVal hbefore hwalk, marks_ext henlarge h.wf.pos, hadded.facts]
    rw [← h.lookup pair hp]
    have hkey : key index pair = key index state ↔ pair = state := by
      have hwidth := h.widths
      exact ⟨key_inj ⟨hp.1.trans_le hwidth.1, hp.2.trans_le hwidth.2⟩
        ⟨hs.1.trans_le hwidth.1, hs.2.trans_le hwidth.2⟩, fun eq => congrArg (key index) eq⟩
    rw [hkey]
    rfl

theorem residual_same (T : Type) (e : Err) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      T (core.convert.FromSame Err) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem enqueue_spec (left right : Nat) (index : Index) (queue : Vec Pair) (state : Pair)
    (budget : Usize) (h : Worklist left right budget.val index queue)
    (hs : Bounded left right state) :
    word_automata.enqueue index queue state budget ⦃ res index' queue' =>
      Enqueued left right budget.val queue state res index' queue' ⦄ := by
  unfold word_automata.enqueue
  step with visited_spec index state h.wf as ⟨present, hpresent⟩
  split
  · rename_i hp
    rw [WP.spec_ok]
    have hm := (h.lookup state hs).mp (hpresent.mp hp)
    exact ⟨h, ⟨List.prefix_rfl, fun p => ⟨Or.inl, fun he => he.elim id (fun he => he ▸ hm)⟩⟩⟩
  · rename_i hp
    have hnew : state ∉ queue.val := fun hm => hp (hpresent.mpr ((h.lookup state hs).mpr hm))
    split
    · rename_i hlimit
      rw [WP.spec_ok]
      exact ⟨hnew, Or.inl (by scalar_tac)⟩
    · rename_i hbudget
      step with queue_limit_spec as ⟨limit, hlimit⟩
      split
      · rename_i hfull
        rw [WP.spec_ok]
        exact ⟨hnew, Or.inr (by scalar_tac)⟩
      · rename_i hfull
        have hbud : queue.val.length < budget.val := by
          have := h.pair_limit
          scalar_tac
        have hroom : queue.val.length < maxQueue := by
          have := h.queue_limit
          scalar_tac
        obtain ⟨a, b⟩ := state
        have hroot : (0#usize : Usize).val < index.nodes.val.length := by simpa using h.wf.pos
        step with write_digits_spec index.nodes 0#usize a index.left_width h.wf h.index_limit hroot
          as ⟨firstResult, firstNodes, hfirst⟩
        cases firstResult with
        | Err error =>
          cases error with
          | PairLimit => exact hfirst.outcome.elim
          | IndexLimit =>
            simpa [core.result.Result.Insts.CoreOpsTry.branch, residual_same, Enqueued] using hfirst.outcome
        | Ok first =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch]
          have ⟨hposition, hleft⟩ := hfirst.outcome
          step with write_digits_spec firstNodes first b index.right_width hfirst.wf hfirst.room hposition
            as ⟨secondResult, secondNodes, hsecond⟩
          cases secondResult with
          | Err error =>
            cases error with
            | PairLimit => exact hsecond.outcome.elim
            | IndexLimit =>
              simpa [core.result.Result.Insts.CoreOpsTry.branch, residual_same, Enqueued] using hsecond.outcome
          | Ok last =>
            obtain ⟨hlast, hright⟩ := hsecond.outcome
            step with Vec.index_mut_usize_spec secondNodes last hlast as ⟨node, put, hnode, hput⟩
            step with Vec.push_spec queue (a, b) (hroom.trans maxQueue_lt) as ⟨out, hout⟩
            have hroot' : 0 < (trieM firstNodes.val).length := hfirst.wf.pos
            have hw : TrieM.walk (trieM secondNodes.val) 0 (key index (a, b)) = some last.val := by
              unfold key
              rw [TrieM.walk_append, hsecond.ext.keep 0 hroot' _ _ hleft]
              exact hright
            have hmark : trieM (put { node with reached := true }).val =
                TrieM.setVal (trieM secondNodes.val) last.val 1 := by
              rw [hput]
              simpa only [Vec.set_val_eq, hnode] using trieM_mark secondNodes.val last.val hlast
            exact worklist_push h hs hnew hbud hroom hsecond.wf (hfirst.ext.trans hsecond.ext)
              hsecond.room hw hmark hout

end RwLogVerified.WordAutomataIndex
