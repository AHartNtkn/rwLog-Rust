import RwlogNativeAnswers.FunsExternal

open Aeneas Aeneas.Std

namespace StdStorage

/-- A native reservation changes only the resource result in the logical model. -/
theorem reserve_payload (kind : Reservation) (entry : Type _) {Payload : Type _}
    (payload : Payload) (length : Nat) (additional : Usize) :
    ∃ status, reserve kind entry payload length additional = .ok (status, payload) := by
  unfold reserve
  exact ⟨_, rfl⟩

/-- Length overflow forces the explicit failure result for a reservation. -/
theorem reserve_overflow (kind : Reservation) (entry : Type _) {Payload : Type _}
    (payload : Payload) (length : Nat) (additional : Usize)
    (overflow : Usize.max < length + additional.val) :
    reserve kind entry payload length additional = .ok (.Err .unavailable, payload) := by
  simp [reserve, Nat.not_le.mpr overflow]

/-- Reserving zero additional items requires no allocator decision. -/
theorem reserve_zero (kind : Reservation) (entry : Type _) {Payload : Type _}
    (payload : Payload) (length : Nat) (bounded : length ≤ Usize.max) :
    reserve kind entry payload length 0#usize = .ok (.Ok (), payload) := by
  simp [reserve, bounded]

/-- A modeled Arc's shared value is exactly the operand the consumer receives. -/
theorem arc_deref {T : Type _} (value : T) :
    alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global value = .ok value := rfl

/-- Lookup exposes the value under the exact successful borrowed-key comparison. -/
theorem lookup_matching_head {K Q V : Type _} (borrow : core.borrow.Borrow K Q)
    (eq : core.cmp.Eq Q) (stored : K) (query borrowed : Q) (value : V)
    (tail : List (K × V)) (read : borrow.borrow stored = .ok borrowed)
    (matched : eq.partialEqInst.eq query borrowed = .ok true) :
    lookup borrow eq query ((stored, value) :: tail) = .ok (some value) := by
  simp [lookup, read, matched]

/-- Replacing a matching map entry retains the original key and every other
    entry, while reporting the previous value. -/
theorem insert_matching_head {K V : Type _} (eq : core.cmp.Eq K)
    (wanted stored : K) (value previous : V) (tail : List (K × V))
    (matched : eq.partialEqInst.eq wanted stored = .ok true) :
    insert eq wanted value ((stored, previous) :: tail) =
      .ok (some previous, (stored, value) :: tail) := by
  simp [insert, matched]

/-- A matching hash-set insertion keeps the existing key and leaves the set's
    logical contents intact. -/
theorem insert_unique_matching_head {T : Type _} (eq : core.cmp.Eq T)
    (value head : T) (tail : List T)
    (matched : eq.partialEqInst.eq value head = .ok true) :
    insertUnique eq value (head :: tail) = .ok (false, head :: tail) := by
  simp [insertUnique, matched]

/-- Standard vector pop returns precisely the last element and ordered prefix. -/
theorem vec_pop_value {T : Type _} (items : alloc.vec.Vec T) :
    (alloc.vec.Vec.pop alloc.alloc.Global items) =
      .ok (items.val.getLast?, (vectorPop items).2) := rfl

theorem vec_pop_prefix {T : Type _} (items : alloc.vec.Vec T) :
    (vectorPop items).2.val = items.val.dropLast := by
  simp [vectorPop]

/-- Popping reads the head of the descending logical heap representation. -/
theorem heap_pop_head {T A : Type _} (ord : core.cmp.Ord T) (head : T) (tail : List T) :
    alloc.collections.binary_heap.BinaryHeap.pop (A := A) ord (head :: tail) =
      .ok (some head, tail) := rfl


end StdStorage
