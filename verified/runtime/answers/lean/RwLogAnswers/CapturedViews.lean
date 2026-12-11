import RwLogAnswers.OccursCredit

/-! A captured arena with finitely many local offsets bounds the distinct
keys that an actual matching phase can inspect. -/

namespace RwLogAnswers.OccursBudget

open Aeneas Aeneas.Std rwlog_term RwLog
open RwLogVerified.Runtime.Term

noncomputable section

local instance : DecidableEq View := Classical.decEq _

private def keyOf (view : View) : Nat × Nat := (view.term.val, view.offset.val)

private theorem key_injective : Function.Injective keyOf := by
  intro a b same
  exact view_eq (UScalar.eq_of_val_eq (congrArg Prod.fst same))
    (UScalar.eq_of_val_eq (congrArg Prod.snd same))

private theorem view_inside {nodes : Slice Node} {symbol : Nat → Sym}
    {width : Nat} {v : View} {term : Pat} (decoded : TermAt nodes symbol width v term) :
    v.term.val < nodes.val.length := by
  cases decoded with
  | var root =>
    obtain ⟨raw, read, _, _⟩ := root
    exact (List.getElem?_eq_some_iff.mp read).1
  | sym root => exact (List.getElem?_eq_some_iff.mp root).1
  | app root _ _ => exact (List.getElem?_eq_some_iff.mp root.1).1

/-- The fixed offset set also describes every occupied delayed-binding
slot. Source join scopes can use just offsets zero and the left width. -/
def BindingOffsets (env : Slice (Option View)) (offsets : Finset Nat) : Prop :=
  ∀ i view, slot env.val i = some view → view.offset.val ∈ offsets

theorem BindingOffsets.empty {env : Slice (Option View)} {offsets : Finset Nat}
    (unbound : ∀ x, slot env.val x = none) : BindingOffsets env offsets := by
  intro x view loaded
  rw [unbound x] at loaded
  contradiction

theorem BindingOffsets.insert {env next : Slice (Option View)} {offsets : Finset Nat}
    (prior : BindingOffsets env offsets) {target : Nat} {rhs : View} (inside : target < env.val.length)
    (admitted : rhs.offset.val ∈ offsets) (updated : next.val = env.val.set target (some rhs)) :
    BindingOffsets next offsets := by
  intro index view found
  rw [updated, binding_slot_set env.val target rhs index inside] at found
  by_cases same : index = target
  · simp only [same, ite_true] at found
    exact Option.some.inj found ▸ admitted
  · rw [ite_eq_right same] at found
    exact prior index view found

theorem capture_views (nodes : Slice Node) (env : Slice (Option View)) (symbol : Nat → Sym)
    (offsets : Finset Nat) (within : BindingOffsets env offsets)
    {θ : Nat → Pat} (expanded : RankedEnv nodes symbol env.val.length env.val θ) :
    ∃ (allowed : Finset View) (rank : View → Nat),
      CapturedViews nodes env symbol allowed rank ∧ allowed.card ≤ nodes.val.length * offsets.card ∧
      ∀ v, v ∈ allowed ↔ ValidView nodes symbol env.val.length v ∧ v.offset.val ∈ offsets := by
  classical
  let valid : Set View := {v | ValidView nodes symbol env.val.length v ∧ v.offset.val ∈ offsets}
  let keys := (Finset.range nodes.val.length).product offsets
  have contained : Set.MapsTo keyOf valid (↑keys : Set (Nat × Nat)) := by
    rintro v ⟨⟨term, decoded⟩, offset⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (view_inside decoded), offset⟩
  have finite : valid.Finite :=
    (keys.finite_toSet.preimage key_injective.injOn).subset contained
  let allowed := finite.toFinset
  have member (v : View) : v ∈ allowed ↔ ValidView nodes symbol env.val.length v ∧ v.offset.val ∈ offsets :=
    finite.mem_toFinset
  obtain ⟨rank, ranks⟩ := ranked_views expanded
  have count : allowed.card ≤ nodes.val.length * offsets.card := by
    calc
      allowed.card ≤ keys.card := Finset.card_le_card_of_injOn keyOf
        (fun v present => contained (finite.mem_toFinset.mp present)) key_injective.injOn
      _ = nodes.val.length * offsets.card := by simp [keys]
  have knownRank (v : View) (known : v ∈ allowed) := ranks v ((member v).mp known).1
  refine ⟨allowed, rank, ⟨knownRank, ?_, ?_⟩, count, member⟩
  · intro key next seen edge
    obtain ⟨_, _, term, _, decoded, _⟩ := (knownRank key seen).hop_lt edge
    obtain ⟨index, _, stored⟩ := edge
    have offset := within index.val next (by simp [slot, stored])
    exact (member next).mpr ⟨⟨term, decoded⟩, offset⟩
  · intro key l r seen head
    have offset := ((member key).mp seen).2
    obtain ⟨⟨_, _, termL, _, decodedL, _⟩, ⟨_, _, termR, _, decodedR, _⟩⟩ :=
      (knownRank key seen).app_lt head
    exact ⟨(member l).mpr ⟨⟨termL, decodedL⟩, head.2.1 ▸ offset⟩,
      (member r).mpr ⟨⟨termR, decodedR⟩, head.2.2.1 ▸ offset⟩⟩

private theorem Expansion.stable {prior next : Slice Node} {symbol : Nat → Sym}
    {width : Nat} {env : Slots} {term out : Pat} {rank : Nat} (extension : PrefixAt prior next)
    (priorRank : Expansion prior symbol width env term out rank) :
    Expansion next symbol width env term out rank := by
  induction priorRank with
  | free free => exact .free free
  | atom symbol => exact .atom symbol
  | bound stored decoded _ ih => exact .bound stored (TermAt.stable extension decoded) ih
  | app _ _ l r => exact .app l r

theorem CapturedViews.stable {prior next : Slice Node} {env : Slice (Option View)} {symbol : Nat → Sym}
    {allowed : Finset View} {rank : View → Nat} (extension : PrefixAt prior next)
    (captured : CapturedViews prior env symbol allowed rank) : CapturedViews next env symbol allowed rank := by
  refine ⟨?_, ?_, ?_⟩
  · intro v admitted
    obtain ⟨term, out, decoded, ranked⟩ := captured.ranked v admitted
    exact ⟨term, out, TermAt.stable extension decoded, Expansion.stable extension ranked⟩
  · intro key rhs admitted edge
    apply captured.hop key rhs admitted
    obtain ⟨index, root, entry⟩ := edge
    obtain ⟨term, _, decoded, _⟩ := captured.ranked key admitted
    obtain ⟨other, parent⟩ := valid_head ⟨term, decoded⟩
    have same := head_unique (HeadAt.stable extension parent) root
    exact ⟨index, same ▸ parent, entry⟩
  · intro key l r admitted root
    apply captured.child key l r admitted
    obtain ⟨term, _, decoded, _⟩ := captured.ranked key admitted
    obtain ⟨other, parent⟩ := valid_head ⟨term, decoded⟩
    exact head_unique (HeadAt.stable extension parent) root ▸ parent

theorem ScanReceipt.stable {prior next : Slice Node} {env : Slice (Option View)} {target : Usize} {rhs : View}
    {stack updated : List ScanFrame} {memo changed : Set View} {phase : Phase}
    (extension : PrefixAt prior next)
    (checked : ScanReceipt prior env target rhs stack memo phase updated changed) :
    ScanReceipt next env target rhs stack memo phase updated changed := by
  cases checked with
  | hit found => exact .hit found
  | leaf unseen => exact .leaf unseen
  | link unseen edge => exact .link unseen (Link_stable extension edge)
  | application unseen root => exact .application unseen (HeadAt.stable extension root)
  | finish => exact .finish
  | erase seen => exact .erase seen
  | commit => exact .commit
  | refute => exact .refute

theorem PendingScan.stable {prior next : Slice Node} {env : Slice (Option View)} {target : Usize} {rhs : View}
    {used : Nat} {stack : List ScanFrame} {memo : Set View} (extension : PrefixAt prior next)
    (served : PendingScan prior env target rhs used stack memo) :
    PendingScan next env target rhs used stack memo := by
  induction served with
  | start => exact .start
  | next _ recent ih => exact .next ih (recent.stable extension)

end

end RwLogAnswers.OccursBudget
