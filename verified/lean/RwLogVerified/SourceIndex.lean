import RwLogVerified.DirectTerm.Views
import RwLogVerified.SourceCertificate
import RwLog.Kernel.Subterms

/-! The checked descriptor order and ground flags of the source term DAG. -/
namespace RwLogVerified.SourceIndex

open Aeneas Aeneas.Std Result ControlFlow RwLog rwlog_certificate
open SourceCertificate (TermRecord returnedBind)
open Runtime.Term (slice_get_list)

/-- The strict order on source records used by the startup index. -/
def Before (a b : TermRecord) : Prop :=
  a.1.val < b.1.val ∨ (a.1.val = b.1.val ∧
    (a.2.1.val < b.2.1.val ∨ (a.2.1.val = b.2.1.val ∧ a.2.2.val < b.2.2.val)))

instance (a b : TermRecord) : Decidable (Before a b) := by unfold Before; infer_instance

theorem before_trans {a b c : TermRecord} (first : Before a b) (second : Before b c) :
    Before a c := by
  unfold Before at *
  omega

theorem before_irrefl (a : TermRecord) : ¬ Before a a := by simp [Before]

theorem less_eval (a b : TermRecord) : source_index.less a b = .ok (decide (Before a b)) := by
  obtain ⟨tagA, al, ar⟩ := a
  obtain ⟨bt, bl, br⟩ := b
  by_cases tags : tagA = bt
  · subst bt
    by_cases first : al = bl
    · subst bl
      simp [source_index.less, Before]
    · have different : al.val ≠ bl.val := fun same => first (UScalar.eq_of_val_eq same)
      simp [source_index.less, Before, different]
  · have different : tagA.val ≠ bt.val := fun same => tags (UScalar.eq_of_val_eq same)
    simp [source_index.less, Before, different]

private theorem index_read {T : Type} {values : Slice T} {index : Usize} {value : T}
    (read : Slice.index_usize values index = .ok value) : values.val[index.val]? = some value := by
  unfold Slice.index_usize at read
  split at read <;> simp_all

private theorem index_eval {T : Type} {values : Slice T} {index : Usize} {value : T}
    (read : values.val[index.val]? = some value) : Slice.index_usize values index = .ok value := by
  simp [Slice.index_usize, read]

private theorem incremented {index next : Usize} (ran : (index + 1#usize : Result Usize) = .ok next) :
    next.val = index.val + 1 := by
  have exactNext := UScalar.add_equiv index 1#usize
  rw [ran] at exactNext
  exact exactNext.2.1

private def Above (previous : Option TermRecord) (row : TermRecord) : Prop :=
  ∀ {prior}, previous = some prior → Before prior row

private structure OrderSuffix (terms : List TermRecord) (order : List Usize)
    (previous : Option TermRecord) : Prop where
  read : ∀ id ∈ order, ∃ row, terms[id.val]? = some row
  sorted : (order.filterMap fun id => terms[id.val]?).Pairwise Before
  above : ∀ row ∈ (order.filterMap fun id => terms[id.val]?), Above previous row

private theorem order_cons {terms : List TermRecord} {order : List Usize} {previous : Option TermRecord}
    {id : Usize} {row : TermRecord} (read : terms[id.val]? = some row) (above : Above previous row)
    (tail : OrderSuffix terms order (some row)) : OrderSuffix terms (id :: order) previous := by
  refine ⟨?_, ?_, ?_⟩
  · intro value member
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨row, read⟩
    · exact tail.read value later
  · rw [List.filterMap_cons_some (f := fun key : Usize => terms[key.val]?) read, List.pairwise_cons]
    exact ⟨fun value member => tail.above value member rfl, tail.sorted⟩
  · intro value member prior fixed
    rw [List.filterMap_cons_some (f := fun key : Usize => terms[key.val]?) read] at member
    rcases List.mem_cons.mp member with rfl | later
    · exact above fixed
    · exact before_trans (above fixed) (tail.above value later rfl)

private theorem order_suffix {terms : Slice TermRecord} {order : Slice Usize} {previous : Option TermRecord}
    {index : Usize} (accepted : source_index.check_order_loop terms order previous index = .ok true) :
    OrderSuffix terms.val (order.val.drop index.val) previous := by
  generalize measure : order.val.length - index.val = remaining
  induction remaining using Nat.strong_induction_on generalizing previous index with
  | h remaining ih =>
    unfold source_index.check_order_loop at accepted
    rw [loop.eq_1] at accepted
    obtain ⟨event, ran, tail⟩ := returnedBind accepted
    unfold source_index.check_order_loop.body at ran
    dsimp only at ran
    by_cases active : index < order.len
    · simp only [active, ite_true] at ran
      have inside : index.val < order.val.length := by scalar_tac
      obtain ⟨id, readId, step⟩ := returnedBind ran
      have atId := (List.getElem?_eq_some_iff.mp (index_read readId)).choose_spec
      rw [slice_get_list, bind_ok] at step
      cases read : terms.val[id.val]? with
      | none =>
        have stop : event = .done false := (Result.ok_injective (by simpa [read] using step)).symm
        simp [stop] at tail
      | some row =>
        have advance (above : Above previous row)
            (continued : (do let next ← index + 1#usize; ok (cont (some row, next))) = .ok event) :
            OrderSuffix terms.val (order.val.drop index.val) previous := by
          obtain ⟨next, added, result⟩ := returnedBind continued
          obtain rfl := (Result.ok_injective result).symm
          have one := incremented added
          have suffix := ih (order.val.length - next.val) (by omega) tail rfl
          rw [List.drop_eq_getElem_cons inside, atId, ← one]
          exact order_cons read above suffix
        simp only [read] at step
        cases previous with
        | none => exact advance (by simp [Above]) step
        | some prior =>
          simp only at step
          rw [less_eval, bind_ok] at step
          by_cases ordered : Before prior row
          · simp only [ordered, decide_true, ite_true] at step
            exact advance (by intro value fixed; cases Option.some.inj fixed; exact ordered) step
          · have stop : event = .done false := (Result.ok_injective (by simpa [ordered] using step)).symm
            simp [stop] at tail
    · have ended : order.val.length ≤ index.val := by scalar_tac
      rw [List.drop_eq_nil_of_le ended]
      exact ⟨by simp, by simp, by simp⟩

private theorem range_read (terms : List TermRecord) :
    (List.range terms.length).filterMap (fun index => terms[index]?) = terms := by
  induction terms with
  | nil => rfl
  | cons head tail ih =>
    simp [List.length_cons, List.range_succ_eq_map, List.filterMap_map, ih]

private theorem order_complete {terms : List TermRecord} {order : List Usize}
    (length : order.length = terms.length) (checked : OrderSuffix terms order none) :
    (order.map UScalar.val).Perm (List.range terms.length) ∧ terms.Nodup ∧
      (order.filterMap fun id => terms[id.val]?).Pairwise Before := by
  have distinct : (order.map UScalar.val).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply (List.pairwise_filterMap.mp checked.sorted).imp_of_mem
    intro a b first _ strictly equal
    obtain ⟨row, read⟩ := checked.read a first
    exact before_irrefl row (strictly row read row (equal ▸ read))
  have fits : ∀ id ∈ order.map UScalar.val, id < terms.length := by
    intro id member
    obtain ⟨key, inOrder, rfl⟩ := List.mem_map.mp member
    obtain ⟨row, read⟩ := checked.read key inOrder
    exact (List.getElem?_eq_some_iff.mp read).choose
  have perm : (order.map UScalar.val).Perm (List.range terms.length) := by
    apply (List.perm_ext_iff_of_nodup distinct List.nodup_range).mpr
    intro id
    refine ⟨fun member => List.mem_range.mpr (fits id member), ?_⟩
    intro inside
    by_contra absent
    have extended : (id :: order.map UScalar.val).Nodup := .cons absent distinct
    have subset : (id :: order.map UScalar.val) ⊆ List.range terms.length := by
      intro value member
      rcases List.mem_cons.mp member with rfl | known
      · exact inside
      · exact List.mem_range.mpr (fits value known)
    have impossible := extended.length_le_of_subset subset
    rw [List.length_cons, List.length_map, List.length_range, length] at impossible
    omega
  have reordered := perm.filterMap (fun index => terms[index]?)
  rw [List.filterMap_map, range_read] at reordered
  have unique : (order.filterMap fun id => terms[id.val]?).Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    apply checked.sorted.imp
    intro a b strictly same
    exact before_irrefl a (by simpa [same] using strictly)
  exact ⟨perm, reordered.nodup_iff.mp unique, checked.sorted⟩

theorem check_order_exact {terms : Slice TermRecord} {order : Slice Usize}
    (accepted : source_index.check_order terms order = .ok true) :
    (order.val.map UScalar.val).Perm (List.range terms.val.length) ∧ terms.val.Nodup ∧
      (order.val.filterMap fun id => terms.val[id.val]?).Pairwise Before := by
  by_cases length : terms.len = order.len
  · have ran : source_index.check_order_loop terms order none 0#usize = .ok true := by
      simpa [source_index.check_order, length] using accepted
    have same : order.val.length = terms.val.length := congrArg UScalar.val length.symm
    have first : (0#usize : Usize).val = 0 := rfl
    exact order_complete same (by simpa only [first, List.drop_zero] using order_suffix ran)
  · simp [source_index.check_order, length] at accepted

/-- The flag records the original node kind and whether all children are ground. -/
inductive RecordAt (flags : List Bool) (symbolCount index : Nat) : TermRecord → Prop where
  | var (slot : Usize) (flag : flags[index]? = some false) : RecordAt flags symbolCount index (0#u8, slot, 0#usize)
  | sym (code : Usize) (issued : code.val < symbolCount) (flag : flags[index]? = some true) :
      RecordAt flags symbolCount index (1#u8, code, 0#usize)
  | app (left right : Usize) (earlierLeft : left.val < index) (earlierRight : right.val < index)
      {l r : Bool} (leftFlag : flags[left.val]? = some l) (rightFlag : flags[right.val]? = some r)
      (flag : flags[index]? = some (l && r)) : RecordAt flags symbolCount index (2#u8, left, right)

structure GroundLayout (records : List TermRecord) (flags : List Bool) (symbolCount : Nat) : Prop where
  length : flags.length = records.length
  records : ∀ i row, records[i]? = some row → RecordAt flags symbolCount i row

private theorem ground_suffix {terms : Slice TermRecord} {flags : Slice Bool} {count index : Usize}
    (length : flags.val.length = terms.val.length)
    (accepted : source_index.check_ground_loop terms flags count index = .ok true) :
    ∀ i row, index.val ≤ i → terms.val[i]? = some row → RecordAt flags.val count.val i row := by
  generalize measure : terms.val.length - index.val = remaining
  induction remaining using Nat.strong_induction_on generalizing index with
  | h remaining ih =>
    unfold source_index.check_ground_loop at accepted
    rw [loop.eq_1] at accepted
    obtain ⟨event, ran, tail⟩ := returnedBind accepted
    unfold source_index.check_ground_loop.body at ran
    dsimp only at ran
    by_cases active : index < terms.len
    · simp only [active, ite_true] at ran
      have inside : index.val < terms.val.length := by scalar_tac
      obtain ⟨⟨tag, left, right⟩, read, step⟩ := returnedBind ran
      have atRecord := index_read read
      have reject (stop : (ok (done false) : Result (ControlFlow Usize Bool)) = .ok event) : False := by
        have closed : event = .done false := (Result.ok_injective stop).symm
        simp [closed] at tail
      have advance (expected : Bool)
          (continued : (do
            let found ← Slice.index_usize flags index
            if expected != found then ok (done false)
            else let next ← index + 1#usize; ok (cont next)) = .ok event)
          (valid : flags.val[index.val]? = some expected → RecordAt flags.val count.val index.val (tag, left, right)) :
          ∀ i row, index.val ≤ i → terms.val[i]? = some row → RecordAt flags.val count.val i row := by
        obtain ⟨found, readFlag, decision⟩ := returnedBind continued
        by_cases exactFlag : expected = found
        · have known := valid (exactFlag.symm ▸ index_read readFlag)
          simp [exactFlag] at decision
          obtain ⟨next, added, result⟩ := returnedBind decision
          obtain rfl := (Result.ok_injective result).symm
          have one := incremented added
          intro i row lower stored
          by_cases here : i = index.val
          · subst i
            have same := Option.some.inj (stored.symm.trans atRecord)
            subst row
            exact known
          · exact ih (terms.val.length - next.val) (by omega) tail rfl i row (by omega) stored
        · exact (reject (by simpa [exactFlag] using decision)).elim
      change ((match tag with
      | 0#uscalar =>
        match right.val with
        | 0 => do
          let b ← Slice.index_usize flags index
          if false != b then ok (done false)
          else let next ← index + 1#usize; ok (cont next)
        | _ => ok (done false)
      | 1#uscalar =>
        match right.val with
        | 0 =>
          if left < count then do
            let b ← Slice.index_usize flags index
            if true != b then ok (done false)
            else let next ← index + 1#usize; ok (cont next)
          else ok (done false)
        | _ => ok (done false)
      | 2#uscalar =>
        if left < index then
          if right < index then do
            let b ← Slice.index_usize flags left
            let expected ← if b then Slice.index_usize flags right else ok false
            let found ← Slice.index_usize flags index
            if expected != found then ok (done false)
            else let next ← index + 1#usize; ok (cont next)
          else ok (done false)
        else ok (done false)
      | _ => ok (done false)) : Result (ControlFlow Usize Bool)) = .ok event at step
      split at step
      · split at step
        · rename_i padding
          have zero : right = 0#usize := UScalar.eq_of_val_eq padding
          subst right
          exact advance false step (.var left)
        · exact (reject step).elim
      · split at step
        · rename_i padding
          have zero : right = 0#usize := UScalar.eq_of_val_eq padding
          subst right
          split at step
          · rename_i issued
            exact advance true step (.sym left (by scalar_tac))
          · exact (reject step).elim
        · exact (reject step).elim
      · split at step
        · rename_i leftFits
          split at step
          · rename_i rightFits
            have leftBefore : left.val < index.val := by scalar_tac
            have rightBefore : right.val < index.val := by scalar_tac
            obtain ⟨leftFlag, leftRead, continued⟩ := returnedBind step
            cases leftFlag with
            | false =>
              have rightBound : right.val < flags.val.length := by omega
              have rightRead := List.getElem?_eq_getElem rightBound
              simp only [Bool.false_eq_true, ite_false, bind_ok] at continued
              exact advance false continued
                (.app left right leftBefore rightBefore (index_read leftRead) rightRead)
            | true =>
              simp only [ite_true] at continued
              obtain ⟨rightFlag, rightRead, finish⟩ := returnedBind continued
              exact advance rightFlag finish
                (.app left right leftBefore rightBefore (index_read leftRead) (index_read rightRead))
          · exact (reject step).elim
        · exact (reject step).elim
      · exact (reject step).elim
    · have ended : terms.val.length ≤ index.val := by scalar_tac
      intro i row lower stored
      have inside := (List.getElem?_eq_some_iff.mp stored).choose
      omega

theorem check_ground_exact {terms : Slice TermRecord} {flags : Slice Bool} {count : Usize}
    (accepted : source_index.check_ground terms flags count = .ok true) :
    GroundLayout terms.val flags.val count.val := by
  by_cases length : terms.len = flags.len
  · have ran : source_index.check_ground_loop terms flags count 0#usize = .ok true := by
      simpa [source_index.check_ground, length] using accepted
    have same : flags.val.length = terms.val.length := congrArg UScalar.val length.symm
    exact ⟨same, fun i row read => ground_suffix same ran i row (Nat.zero_le _) read⟩
  · simp [source_index.check_ground, length] at accepted

/-- Ground terms decoded by following the original backward application links. -/
inductive GroundAt (records : List TermRecord) (spell : Nat → Sym) : Nat → GTerm → Prop where
  | sym {index : Nat} {code : Usize} (read : records[index]? = some (1#u8, code, 0#usize)) :
      GroundAt records spell index (.sym (spell code.val))
  | app {index : Nat} {left right : Usize} {a b : GTerm}
      (read : records[index]? = some (2#u8, left, right))
      (earlierLeft : left.val < index) (earlierRight : right.val < index)
      (function : GroundAt records spell left.val a) (argument : GroundAt records spell right.val b) :
      GroundAt records spell index (.app a b)

namespace GroundAt

theorem typed {symbols : Slice String} {records : Slice TermRecord} {flags : List Bool}
    {spell : Nat → Sym} {i : Nat} {term : GTerm}
    (layout : GroundLayout records.val flags symbols.val.length)
    (ground : GroundAt records.val spell i term) :
    ∀ (id : Usize), id.val = i → ∃ raw, SourceCertificate.TermAt symbols records id raw := by
  induction ground with
  | @sym i code record =>
    intro id position
    have exactRecord : records.val[id.val]? = some (1#u8, code, 0#usize) := position.symm ▸ record
    cases layout.records i _ record with
    | sym _ issued _ =>
      exact ⟨_, .sym exactRecord (List.getElem?_eq_getElem issued)⟩
  | @app i left right a b record earlierL earlierR _ _ lhs rhs =>
    intro id position
    obtain ⟨first, firstAt⟩ := lhs left rfl
    obtain ⟨second, secondAt⟩ := rhs right rfl
    exact ⟨.App first second, .app (position.symm ▸ record)
      (by scalar_tac) (by scalar_tac) firstAt secondAt⟩

theorem inside {records : List TermRecord} {spell : Nat → Sym} {i : Nat} {term : GTerm}
    (decoded : GroundAt records spell i term) : i < records.length := by
  cases decoded with
  | sym read | app read _ _ _ _ => exact (List.getElem?_eq_some_iff.mp read).choose

theorem height_le {records : List TermRecord} {spell : Nat → Sym} {i : Nat} {term : GTerm}
    (decoded : GroundAt records spell i term) : term.height ≤ i := by
  induction decoded with
  | sym _ => exact Nat.zero_le _
  | app _ earlierLeft earlierRight _ _ left right =>
    simp only [Term.height]
    omega

theorem functional {records : List TermRecord} {spell : Nat → Sym} {i : Nat} {a b : GTerm}
    (left : GroundAt records spell i a) (right : GroundAt records spell i b) : a = b := by
  induction left generalizing b with
  | sym read =>
    cases right with
    | sym other => cases Option.some.inj (read.symm.trans other); rfl
    | app other _ _ _ _ => cases Option.some.inj (read.symm.trans other)
  | app read _ _ _ _ first second =>
    cases right with
    | sym other => cases Option.some.inj (read.symm.trans other)
    | app other _ _ lhs rhs =>
      cases Option.some.inj (read.symm.trans other)
      rw [first lhs, second rhs]

end GroundAt

/-- A true flag has an exact ground decoding, and every ground decoding carries a true flag. -/
theorem ground_iff {records : List TermRecord} {flags : List Bool} {symbolCount : Nat}
    (checked : GroundLayout records flags symbolCount) (spell : Nat → Sym) (i : Nat) :
    flags[i]? = some true ↔ ∃ term, GroundAt records spell i term := by
  constructor
  · induction i using Nat.strong_induction_on with
    | h index ih =>
      intro marked
      have inFlags := (List.getElem?_eq_some_iff.mp marked).choose
      have inside : index < records.length := checked.length ▸ inFlags
      obtain ⟨row, read⟩ : ∃ row, records[index]? = some row :=
        ⟨_, List.getElem?_eq_getElem inside⟩
      cases checked.records index row read with
      | var _ flag => simp [flag] at marked
      | sym _ _ _ => exact ⟨_, .sym read⟩
      | app left right leftBefore rightBefore leftFlag rightFlag flag =>
        obtain ⟨leftTrue, rightTrue⟩ := Bool.and_eq_true_iff.mp (Option.some.inj (flag.symm.trans marked))
        obtain ⟨a, first⟩ := ih left.val leftBefore (leftTrue ▸ leftFlag)
        obtain ⟨b, second⟩ := ih right.val rightBefore (rightTrue ▸ rightFlag)
        exact ⟨.app a b, .app read leftBefore rightBefore first second⟩
  · rintro ⟨term, decoded⟩
    induction decoded with
    | sym read =>
      cases checked.records _ _ read with
      | sym _ _ flag => exact flag
    | app read _ _ _ _ first second =>
      cases checked.records _ _ read with
      | app _ _ _ _ leftFlag rightFlag flag =>
        have leftTrue := Option.some.inj (leftFlag.symm.trans first)
        have rightTrue := Option.some.inj (rightFlag.symm.trans second)
        simpa [leftTrue, rightTrue] using flag

private theorem ground_handles_eq {records : List TermRecord} {spell : Nat → Sym}
    (unique : records.Nodup) (spellInj : Function.Injective spell) {i j : Nat} {a b : GTerm}
    (left : GroundAt records spell i a) (right : GroundAt records spell j b) (equal : a = b) : i = j := by
  induction left generalizing j b with
  | sym read =>
    cases right with
    | sym other =>
      have key := UScalar.eq_of_val_eq (spellInj (Term.sym.inj equal))
      cases key
      exact unique.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp read).choose (read.trans other.symm)
    | app _ _ _ _ _ => cases equal
  | app read _ _ _ _ first second =>
    cases right with
    | sym _ => cases equal
    | app other _ _ lhs rhs =>
      obtain ⟨leftEqual, rightEqual⟩ := Term.app.inj equal
      have leftKey := UScalar.eq_of_val_eq (first lhs leftEqual)
      have rightKey := UScalar.eq_of_val_eq (second rhs rightEqual)
      cases leftKey
      cases rightKey
      exact unique.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp read).choose (read.trans other.symm)

theorem ground_injective {records : List TermRecord} {spell : Nat → Sym}
    (unique : records.Nodup) (spellInj : Function.Injective spell) {i j : Nat} {term : GTerm}
    (left : GroundAt records spell i term) (right : GroundAt records spell j term) : i = j :=
  ground_handles_eq unique spellInj left right rfl

end RwLogVerified.SourceIndex
