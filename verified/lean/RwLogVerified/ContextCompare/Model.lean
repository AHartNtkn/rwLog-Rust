import RwLogVerified.ContextPrefix

open Aeneas Aeneas.Std Result rwlog_core RwLog alloc.vec

namespace RwLogVerified.ContextCompare

open RwLogVerified.ContextGrammar (Symbols decodeLeaf)
open RwLog.Optimized.ContextGrammar (Leaf plug plug_size)
open ContextIndex (At Index View Segment WordAt wordAt_length denote)

abbrev State := context_compare.State

structure Leading (words : List (List Sym)) (path : Segment) (rest : List Sym) : Prop where
  word : WordAt words path = some (rest.take path.length.val)
  bound : path.length.val ≤ rest.length
  positive : 0 < rest.length → 0 < path.length.val

theorem Leading.full {words : List (List Sym)} {path : Segment} {rest : List Sym}
    (h : WordAt words path = some rest) : Leading words path rest := by
  have he := wordAt_length h
  refine ⟨?_, he.ge, fun hp => he ▸ hp⟩
  rwa [← he, List.take_length]

theorem Leading.trans {words : List (List Sym)} {inner outer : Segment}
    {front rest : List Sym} (h : Leading words outer rest)
    (he : WordAt words outer = some front) (hc : Leading words inner front) :
    Leading words inner rest := by
  have hw := Option.some.inj (he.symm.trans h.word)
  have hlen := wordAt_length he
  have hbound : inner.length.val ≤ outer.length.val := hc.bound.trans hlen.le
  refine ⟨?_, hbound.trans h.bound, ?_⟩
  · simpa only [hw, List.take_take, Nat.min_eq_left hbound] using hc.word
  · intro hn
    exact hc.positive (hlen.symm ▸ h.positive hn)

structure StateAt (names : Symbols) (words : List (List Sym)) (state : State)
    (left right : List Sym) : Prop where
  table : At names state.index words
  leftWord : WordAt words state.left.path = some left
  rightWord : WordAt words state.right.path = some right
  sameLength : left.length = right.length
  sameLeaf : decodeLeaf names state.left.leaf = decodeLeaf names state.right.leaf
  leftFront : Leading words state.left_front left
  rightFront : Leading words state.right_front right

def Cut (left right leftRest rightRest : List Sym) : Prop :=
  ∃ shared : List Sym, left = shared ++ leftRest ∧ right = shared ++ rightRest

theorem Cut.refl (left right : List Sym) : Cut left right left right :=
  ⟨[], rfl, rfl⟩

theorem Cut.trans {s t l r newLeft newRight : List Sym}
    (h : Cut s t l r) (next : Cut l r newLeft newRight) :
    Cut s t newLeft newRight := by
  obtain ⟨a, hl, hr⟩ := h
  obtain ⟨b, hn, hm⟩ := next
  exact ⟨a ++ b, by rw [hl, hn, List.append_assoc], by rw [hr, hm, List.append_assoc]⟩

theorem Cut.eq_iff {s t l r : List Sym} (h : Cut s t l r) : s = t ↔ l = r := by
  obtain ⟨shared, hl, hr⟩ := h
  rw [hl, hr, List.append_cancel_left_eq]

theorem Cut.drop {left right : List Sym} {n : Nat} (h : left.take n = right.take n) :
    Cut left right (left.drop n) (right.drop n) :=
  ⟨left.take n, (List.take_append_drop n left).symm,
    by rw [h, List.take_append_drop]⟩

private theorem leaf_size (leaf : Leaf) : leaf.denote.size = 1 := by
  cases leaf <;> rfl

private theorem leaf_denote_inj : Function.Injective Leaf.denote := by
  intro l r h
  cases l <;> cases r <;> simp_all [Leaf.denote]

theorem plug_leaf_iff (left right : List Sym) (a b : Leaf) :
    plug left a.denote = plug right b.denote ↔ left = right ∧ a = b := by
  constructor
  · intro he
    have hsize := congrArg RwLog.Term.size he
    simp only [plug_size, leaf_size] at hsize
    have hn : left.length = right.length := by omega
    obtain ⟨_, hw, hf⟩ := (ContextPrefix.plug_instance_iff left right b a.denote).mp he
    rw [hn, List.take_length] at hw
    rw [hn, List.drop_length] at hf
    exact ⟨hw.symm, leaf_denote_inj hf⟩
  · rintro ⟨rfl, rfl⟩
    rfl

def StepAt (names : Symbols) (words : List (List Sym)) (before : State)
    (left right : List Sym) : context_compare.Decision → Prop
  | .Pending after => after.index = before.index ∧ after.left.leaf = before.left.leaf ∧
      after.right.leaf = before.right.leaf ∧
      ∃ l r, StateAt names words after l r ∧ Cut left right l r
  | .Equal index => index = before.index ∧ left = right
  | .Different index => index = before.index ∧ left ≠ right
  | .InvalidState _ => False

structure Advanced (names : Symbols) (words : List (List Sym)) (before : State)
    (left right : List Sym) (allowance : Usize) (report : context_compare.Report) : Prop where
  steps : report.steps.val ≤ allowance.val
  exhausted : ∀ continuation, report.decision = .Pending continuation → report.steps = allowance
  outcome : StepAt names words before left right report.decision

end RwLogVerified.ContextCompare
