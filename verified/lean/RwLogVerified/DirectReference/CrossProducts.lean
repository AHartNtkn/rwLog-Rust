import RwLogVerified.DirectReference.Normalization

/-! Meaning of the packed operands and results of a Cartesian pair. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result rwlog_certificate RwLog
open RwLog.Optimized.EpochNormalize

/-- A Cartesian edge contributes at most one normalized product. -/
def pairProduct : machine.Binary → Chain → Chain → Option Chain
  | .Compose, left, right => joinSeq left right
  | .Meet, left, right => mkAnd left right
  | .Union, _, _ => none

def PairResultAt (row : Usize → Span → Prop) (actual : Option machine.Product)
    (expected : Option Chain) : Prop :=
  List.Forall₂ (ProductAt row) actual.toList expected.toList

/-- The exact successful readback packing used by the Rust driver. Open
operands retain their outer boundaries unless that operand is a singleton. -/
inductive FusedPack (id : Usize) : machine.Product → machine.Product → machine.Product → Prop where
  | closed {left right} : FusedPack id (.Closed left) (.Closed right) (.Closed id)
  | first {left a b} : FusedPack id (.Closed left) (.Open a b) (.Open (some id) b)
  | last {a b right} : FusedPack id (.Open a b) (.Closed right) (.Open a (some id))
  | middle {a b c d} : FusedPack id (.Open a b) (.Open c d) (.Open a d)

/-- The returned native boundary is exactly the first span, if the chain
begins with one. -/
theorem ProductAt.first_read {row : Usize → Span → Prop} {physical : machine.Product} {chain : Chain}
    (atProduct : ProductAt row physical chain) :
    ∃ first, physical.first = .ok first ∧ BoundaryAt row first (boundary chain.head?) := by
  cases atProduct with
  | closed reads => exact ⟨_, rfl, reads⟩
  | opened _ starts _ => exact ⟨_, rfl, starts⟩

/-- The returned native boundary is exactly the last span, if the chain
ends with one. -/
theorem ProductAt.last_read {row : Usize → Span → Prop} {physical : machine.Product} {chain : Chain}
    (atProduct : ProductAt row physical chain) :
    ∃ last, physical.last = .ok last ∧ BoundaryAt row last (boundary chain.getLast?) := by
  cases atProduct with
  | closed reads => exact ⟨_, rfl, reads⟩
  | opened _ _ ends => exact ⟨_, rfl, ends⟩

theorem ProductAt.first_exact {row : Usize → Span → Prop} {physical : machine.Product} {chain : Chain}
    {first : Option Usize} (atProduct : ProductAt row physical chain) (read : physical.first = .ok first) :
    BoundaryAt row first (boundary chain.head?) := by
  obtain ⟨actual, returned, known⟩ := atProduct.first_read
  simpa only [Result.ok_injective (returned.symm.trans read)] using known

theorem ProductAt.last_exact {row : Usize → Span → Prop} {physical : machine.Product} {chain : Chain}
    {last : Option Usize} (atProduct : ProductAt row physical chain) (read : physical.last = .ok last) :
    BoundaryAt row last (boundary chain.getLast?) := by
  obtain ⟨actual, returned, known⟩ := atProduct.last_read
  simpa only [Result.ok_injective (returned.symm.trans read)] using known

private theorem BoundaryAt.absent {row : Usize → Span → Prop} {meaning : Option Span}
    (known : BoundaryAt row none meaning) : meaning = none := by
  cases meaning with
  | none => rfl
  | some _ => exact known.elim

theorem BoundaryAt.present {row : Usize → Span → Prop} {whereAt : Option Rel} {id : Usize}
    (known : BoundaryAt row (some id) (boundary whereAt)) :
    ∃ s, whereAt = some (.span s) ∧ row id s := by
  cases whereAt with
  | none => exact known.elim
  | some rel =>
    cases rel <;> first | exact known.elim | exact ⟨_, rfl, known⟩

private theorem ProductAt.nonempty {row : Usize → Span → Prop} {physical : machine.Product} {chain : Chain}
    (known : ProductAt row physical chain) : chain ≠ [] := by
  cases known with
  | closed => exact List.cons_ne_nil _ _
  | opened calls _ _ => intro empty; exact calls (empty ▸ rfl)

private theorem ProductAt.closed_chain {row : Usize → Span → Prop} {chain : Chain} {id : Usize}
    (known : ProductAt row (.Closed id) chain) : ∃ span, chain = [.span span] ∧ row id span := by
  cases known with
  | closed read => exact ⟨_, rfl, read⟩

private theorem ProductAt.opened_chain {row : Usize → Span → Prop} {chain : Chain} {first last : Option Usize}
    (known : ProductAt row (.Open first last) chain) :
    (toRel chain).calls ≠ [] ∧ BoundaryAt row first (boundary chain.head?) ∧
      BoundaryAt row last (boundary chain.getLast?) := by
  cases known with
  | opened calls starts ends => exact ⟨calls, starts, ends⟩

private theorem last_missing_calls {row : Usize → Span → Prop} {physical : machine.Product} {chain : Chain}
    (known : ProductAt row physical chain) (absent : physical.last = .ok none) : (toRel chain).calls ≠ [] := by
  cases known with
  | closed =>
    change Result.ok (some _ : Option Usize) = .ok none at absent
    have impossible : (some _ : Option Usize) = none := Result.ok_injective absent
    cases impossible
  | opened calls _ _ => exact calls

private theorem first_missing_calls {row : Usize → Span → Prop} {physical : machine.Product} {chain : Chain}
    (known : ProductAt row physical chain) (absent : physical.first = .ok none) : (toRel chain).calls ≠ [] := by
  cases known with
  | closed =>
    change Result.ok (some _ : Option Usize) = .ok none at absent
    have impossible : (some _ : Option Usize) = none := Result.ok_injective absent
    cases impossible
  | opened calls _ _ => exact calls

private theorem unfused_sequence {p q : Chain}
    (absent : boundary p.getLast? = none ∨ boundary q.head? = none) :
    joinSeq p q = some (p ++ q) := by
  unfold joinSeq
  split
  · rename_i a b tail read
    rcases absent with absent | absent
    · simp [read, boundary] at absent
    · simp [boundary] at absent
  · rfl

/-- No adjacent span pair means concatenate the two packed operands. -/
theorem compose_without_fusion {row : Usize → Span → Prop} {left right : machine.Product}
    {p q : Chain} {first last : Option Usize} (l : ProductAt row left p) (r : ProductAt row right q)
    (readLeft : left.first = .ok first) (readRight : right.last = .ok last)
    (blocked : left.last = .ok none ∨ right.first = .ok none) :
    PairResultAt row (some (.Open first last)) (joinSeq p q) := by
  have calls : (toRel p).calls ≠ [] ∨ (toRel q).calls ≠ [] :=
    blocked.elim (fun read => .inl (last_missing_calls l read)) (fun read => .inr (first_missing_calls r read))
  rw [unfused_sequence (blocked.elim (fun read => .inl (l.last_exact read).absent)
    (fun read => .inr (r.first_exact read).absent))]
  refine .cons (.opened ?_ ?_ ?_) .nil
  · rw [chain_calls, List.flatMap_append, ← chain_calls p, ← chain_calls q]
    exact calls.elim (fun h => List.append_ne_nil_of_left_ne_nil h _)
      (fun h => List.append_ne_nil_of_right_ne_nil _ h)
  · rw [List.head?_append_of_ne_nil _ l.nonempty]
    exact l.first_exact readLeft
  · rw [List.getLast?_append_of_ne_nil _ r.nonempty]
    exact r.last_exact readRight

/-- Meeting anything except two singleton spans leaves a single opaque
conjunction factor. -/
theorem meet_without_fusion {row : Usize → Span → Prop} {left right : machine.Product} {p q : Chain}
    (l : ProductAt row left p) (r : ProductAt row right q)
    (blocked : (∃ a b, left = .Open a b) ∨ (∃ a b, right = .Open a b)) :
    PairResultAt row (some (.Open none none)) (mkAnd p q) := by
  have residual : (toRel p).calls ≠ [] ∨ (toRel q).calls ≠ [] := by
    rcases blocked with ⟨a,b,rfl⟩ | ⟨a,b,rfl⟩
    · exact .inl l.opened_chain.1
    · exact .inr r.opened_chain.1
  have transparent : mkAnd p q = some [.and (toRel p) (toRel q)] := by
    unfold mkAnd
    split
    · simp [toRel, RelOf.calls] at residual
    · rfl
  rw [transparent]
  refine .cons (.opened ?_ trivial trivial) .nil
  change (toRel p).calls ++ (toRel q).calls ≠ []
  exact residual.elim (fun h => List.append_ne_nil_of_left_ne_nil h _)
    (fun h => List.append_ne_nil_of_right_ne_nil _ h)

private theorem ProductAt.open_prefix {row : Usize → Span → Prop} {p : Chain} {s : Span}
    {a b : Option Usize} (known : ProductAt row (.Open a b) p) (shape : p = p.dropLast ++ [.span s]) :
    p.dropLast ≠ [] := by
  intro empty
  have flat : p = [.span s] := shape.trans (by rw [empty]; rfl)
  exact known.opened_chain.1 (flat ▸ rfl)

private theorem ProductAt.open_suffix {row : Usize → Span → Prop} {q tail : Chain} {s : Span}
    {a b : Option Usize} (known : ProductAt row (.Open a b) q) (shape : q = .span s :: tail) :
    tail ≠ [] := by
  intro empty
  have flat : q = [.span s] := shape.trans (by rw [empty])
  exact known.opened_chain.1 (flat ▸ rfl)

private theorem ProductAt.closed_prefix {row : Usize → Span → Prop} {p : Chain} {id : Usize}
    (known : ProductAt row (.Closed id) p) : p.dropLast = [] := by
  obtain ⟨_, shape, _⟩ := known.closed_chain
  rw [shape]
  rfl

private theorem ProductAt.closed_suffix {row : Usize → Span → Prop} {q tail : Chain} {s : Span} {id : Usize}
    (known : ProductAt row (.Closed id) q) (shape : q = .span s :: tail) : tail = [] := by
  obtain ⟨_, single, _⟩ := known.closed_chain
  rw [single] at shape
  exact (List.cons.inj shape).2.symm

/-- Checked fusion inputs are the two exact source spans selected by the
native endpoint or singleton dispatch. -/
inductive FusionOperands (row : Usize → Span → Prop) : machine.Binary →
    machine.Product → machine.Product → Chain → Chain → Usize → Usize → Span → Span → Prop where
  | compose {left right p q a b leftId rightId}
      (edgeLeft : p.getLast? = some (.span a)) (edgeRight : q.head? = some (.span b))
      (readsLeft : row leftId a) (readsRight : row rightId b) :
      FusionOperands row .Compose left right p q leftId rightId a b
  | meet {a b leftId rightId} (readsLeft : row leftId a) (readsRight : row rightId b) :
      FusionOperands row .Meet (.Closed leftId) (.Closed rightId) [.span a] [.span b] leftId rightId a b

/-- The native composition ports select the exact tail and head spans. -/
theorem compose_operands {row : Usize → Span → Prop} {left right : machine.Product}
    {p q : Chain} {leftId rightId : Usize}
    (l : ProductAt row left p) (r : ProductAt row right q)
    (physicalLeft : left.last = .ok (some leftId)) (physicalRight : right.first = .ok (some rightId)) :
    ∃ a b, FusionOperands row .Compose left right p q leftId rightId a b := by
  obtain ⟨a, pa, la⟩ := (l.last_exact physicalLeft).present
  obtain ⟨b, qb, rb⟩ := (r.first_exact physicalRight).present
  exact ⟨a, b, .compose pa qb la rb⟩

/-- Native meet selects two singleton rows and their two exact source spans. -/
theorem meet_operands {row : Usize → Span → Prop} {p q : Chain} {leftId rightId : Usize}
    (l : ProductAt row (.Closed leftId) p) (r : ProductAt row (.Closed rightId) q) :
    ∃ a b, FusionOperands row .Meet (.Closed leftId) (.Closed rightId) p q leftId rightId a b := by
  obtain ⟨a, rfl, la⟩ := l.closed_chain
  obtain ⟨b, rfl, rb⟩ := r.closed_chain
  exact ⟨a, b, .meet la rb⟩

def spanOperation : machine.Binary → Span → Span → Option Span
  | .Compose, a, b => a.compose b
  | .Meet, a, b => a.meet b
  | .Union, _, _ => none

private theorem packed_composition {row : Usize → Span → Prop} {left right product : machine.Product}
    {p q tail : Chain} {a b span : Span} {id : Usize} (leftAt : ProductAt row left p)
    (rightAt : ProductAt row right q) (leftLast : p.getLast? = some (.span a))
    (rightShape : q = .span b :: tail) (fused : a.compose b = some span)
    (packed : FusedPack id left right product) (reads : row id span) :
    PairResultAt row (some product) (joinSeq p q) := by
  have leftShape : p = p.dropLast ++ [.span a] := (List.dropLast_append_getLast? _ leftLast).symm
  have joined : joinSeq p q = some (p.dropLast ++ .span span :: tail) := by
    simp [joinSeq, leftLast, rightShape, fused]
  have callStore := joinSeq_preserves_calls joined
  rw [joined]
  refine .cons ?_ .nil
  cases packed with
  | closed =>
    rw [leftAt.closed_prefix, rightAt.closed_suffix rightShape, List.nil_append]
    exact .closed reads
  | first =>
    have tailNonempty := rightAt.open_suffix rightShape
    have call := List.append_ne_nil_of_right_ne_nil (toRel p).calls rightAt.opened_chain.1
    rw [leftAt.closed_prefix, List.nil_append]
    refine .opened ?_ reads ?_
    · have keepCalls : (toRel (p.dropLast ++ .span span :: tail)).calls ≠ [] := by rw [callStore]; exact call
      simpa [leftAt.closed_prefix] using keepCalls
    · have exactRight := rightAt.opened_chain.2.2
      rw [rightShape, List.getLast?_cons_of_ne_nil tailNonempty] at exactRight
      simpa only [List.getLast?_cons_of_ne_nil tailNonempty] using exactRight
  | last =>
    have prefixNonempty := leftAt.open_prefix leftShape
    have tailEmpty := rightAt.closed_suffix rightShape
    have call := List.append_ne_nil_of_left_ne_nil leftAt.opened_chain.1 (toRel q).calls
    rw [tailEmpty]
    refine .opened ?_ ?_ ?_
    · have keepCalls : (toRel (p.dropLast ++ .span span :: tail)).calls ≠ [] := by rw [callStore]; exact call
      simpa only [tailEmpty] using keepCalls
    · have exactLeft := leftAt.opened_chain.2.1
      conv at exactLeft => arg 3; arg 1; arg 1; rw [leftShape]
      simpa only [List.head?_append_of_ne_nil _ prefixNonempty] using exactLeft
    · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      exact reads
  | middle =>
    have prefixNonempty := leftAt.open_prefix leftShape
    have tailNonempty := rightAt.open_suffix rightShape
    refine .opened ?_ ?_ ?_
    · rw [callStore]
      exact List.append_ne_nil_of_left_ne_nil leftAt.opened_chain.1 _
    · have exactLeft := leftAt.opened_chain.2.1
      conv at exactLeft => arg 3; arg 1; arg 1; rw [leftShape]
      simpa only [List.head?_append_of_ne_nil _ prefixNonempty] using exactLeft
    · have exactRight := rightAt.opened_chain.2.2
      rw [rightShape, List.getLast?_cons_of_ne_nil tailNonempty] at exactRight
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons_of_ne_nil tailNonempty]
      exact exactRight

/-- The single semantic premise about success or refutation is the exact
scoped span result. A refutation removes the pair even if calls remain in
its operands; on success Rust's packed boundaries and calls are exact. -/
theorem fusion_result {row : Usize → Span → Prop} {operation : machine.Binary}
    {left right : machine.Product} {p q : Chain} {leftId rightId : Usize} {a b : Span}
    (l : ProductAt row left p) (r : ProductAt row right q)
    (operands : FusionOperands row operation left right p q leftId rightId a b)
    {fused : Option Usize} {actual : Option machine.Product}
    (pack : match fused with
      | none => actual = none
      | some id => ∃ product, actual = some product ∧ FusedPack id left right product)
    (exactFusion : BoundaryAt row fused (spanOperation operation a b)) :
    PairResultAt row actual (pairProduct operation p q) := by
  cases operands with
  | compose leftEdge rightEdge lRead rRead =>
    obtain ⟨tail, qShape⟩ := List.head?_eq_some_iff.mp rightEdge
    cases fused with
    | none =>
      have eliminated := BoundaryAt.absent exactFusion
      subst actual
      have absent : joinSeq p q = none := by simp [joinSeq, leftEdge, qShape, spanOperation] at eliminated ⊢; exact eliminated
      simp [pairProduct, absent, PairResultAt]
    | some id =>
      obtain ⟨product, rfl, shape⟩ := pack
      cases eq : a.compose b with
      | none => simp [spanOperation, eq, BoundaryAt] at exactFusion
      | some span =>
        have result : row id span := by simpa [spanOperation, eq, BoundaryAt] using exactFusion
        exact packed_composition l r leftEdge qShape eq shape result
  | meet lRead rRead =>
    cases fused with
    | none =>
      have eliminated := BoundaryAt.absent exactFusion
      subst actual
      simp [pairProduct, mkAnd, PairResultAt, spanOperation] at eliminated ⊢
      simp [eliminated]
    | some id =>
      obtain ⟨_, rfl, shapes⟩ := pack
      cases shapes
      cases eq : a.meet b with
      | none => simp [spanOperation, eq, BoundaryAt] at exactFusion
      | some span =>
        have result : row id span := by simpa [spanOperation, eq, BoundaryAt] using exactFusion
        simpa [pairProduct, mkAnd, eq, PairResultAt] using
          (List.Forall₂.cons (ProductAt.closed result) List.Forall₂.nil)

end RwLogVerified.DirectReference
