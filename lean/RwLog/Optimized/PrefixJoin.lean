import Mathlib.Data.List.Nodup
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Resumable indexed prefix joins

The index takes a prefix in reverse order, so extending a candidate
allocates one prefix cell and shares the preceding cells. Each service
unit performs one seek. Returned rows are kept in separately owned
chunks so resuming does not copy the previously accumulated output.
-/

namespace RwLog.Optimized.PrefixJoin

abbrev Prefix (Value : Type) := List Value

structure Index (Value : Type) where
  seek : Prefix Value → List Value
  unique : ∀ key, (seek key).Nodup

variable {Value : Type}

def grow (index : Index Value) (key : Prefix Value) : List (Prefix Value) :=
  (index.seek key).map fun value => value :: key

def expand (index : Index Value) (front : List (Prefix Value)) : List (Prefix Value) :=
  front.flatMap (grow index)

theorem grow_mem (index : Index Value) (key value : Prefix Value) :
    value ∈ grow index key ↔ ∃ next ∈ index.seek key, value = next :: key := by
  simp [grow, eq_comm]

theorem expand_nodup (index : Index Value) {front : List (Prefix Value)} (unique : front.Nodup) :
    (expand index front).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun key _ => (index.unique key).map (fun _ _ h => (List.cons.inj h).1), ?_⟩
  exact unique.imp fun {left right} different => by
    intro value hl hr
    obtain ⟨a, _, hleft⟩ := (grow_mem index left value).mp hl
    obtain ⟨b, _, hright⟩ := (grow_mem index right value).mp hr
    exact different (List.cons.inj (hleft.symm.trans hright)).2

inductive Reached (index : Index Value) : Nat → Prefix Value → Prop where
  | root : Reached index 0 []
  | row {depth : Nat} {key : Prefix Value} {value : Value} :
      Reached index depth key → value ∈ index.seek key → Reached index (depth + 1) (value :: key)

def level (index : Index Value) : Nat → List (Prefix Value)
  | 0 => [[]]
  | depth + 1 => expand index (level index depth)

theorem level_exact (index : Index Value) (depth : Nat) (value : Prefix Value) :
    value ∈ level index depth ↔ Reached index depth value := by
  induction depth generalizing value with
  | zero =>
    constructor
    · intro member
      have he : value = [] := by simpa [level] using member
      rw [he]
      exact .root
    · intro reached
      cases reached
      simp [level]
  | succ depth ih =>
    simp only [level, expand, List.mem_flatMap, grow_mem, ih]
    constructor
    · rintro ⟨key, prefixReached, next, hr, rfl⟩
      exact .row prefixReached hr
    · intro reached
      cases reached with
      | row prefixReached hr => exact ⟨_, prefixReached, _, hr, rfl⟩

theorem level_nodup (index : Index Value) (depth : Nat) : (level index depth).Nodup := by
  induction depth with
  | zero => simp [level]
  | succ depth ih => exact expand_nodup index ih

structure Frame (Value : Type) where
  remaining : List (Prefix Value)
  chunks : List (List (Prefix Value))
  seeks : Nat
  returned : Nat
  emptySeeks : Nat

def start (front : List (Prefix Value)) : Frame Value :=
  ⟨front, [], 0, 0, 0⟩

def replay (index : Index Value) : Nat → Frame Value → Frame Value
  | 0, state => state
  | fuel + 1, state => match state.remaining with
    | [] => state
    | key :: rest =>
      let rows := index.seek key
      let newChunk := rows.map fun value => value :: key
      replay index fuel
        ⟨rest, newChunk :: state.chunks, state.seeks + 1, state.returned + rows.length,
          state.emptySeeks + (if rows.isEmpty then 1 else 0)⟩

def Frame.results (state : Frame Value) : List (Prefix Value) :=
  state.chunks.reverse.flatten

private def emptyCount (index : Index Value) (front : List (Prefix Value)) : Nat :=
  (front.filter fun key => (index.seek key).isEmpty).length

theorem replay_exact (index : Index Value) (fuel : Nat) (state : Frame Value) :
    let visited := state.remaining.take fuel
    let after := replay index fuel state
    after.remaining = state.remaining.drop fuel ∧
      after.chunks = (visited.map (grow index)).reverse ++ state.chunks ∧
      after.seeks = state.seeks + visited.length ∧
      after.returned = state.returned + (expand index visited).length ∧
      after.emptySeeks = state.emptySeeks + emptyCount index visited := by
  induction fuel generalizing state with
  | zero => simp [replay, expand, emptyCount]
  | succ fuel ih =>
    obtain ⟨remaining, chunks, seeks, returned, empty⟩ := state
    cases remaining with
    | nil => simp [replay, expand, emptyCount]
    | cons key rest =>
      have h := ih ⟨rest, grow index key :: chunks, seeks + 1, returned + (index.seek key).length,
        empty + (if (index.seek key).isEmpty then 1 else 0)⟩
      simp only [List.take_succ_cons, List.drop_succ_cons, List.map_cons,
        List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
        replay, grow, expand, List.flatMap_cons, List.length_append, List.length_map] at *
      refine ⟨h.1, h.2.1, by omega, by omega, ?_⟩
      by_cases none : (index.seek key).isEmpty = true
      · have counted := h.2.2.2.2
        simp [emptyCount, none] at counted ⊢
        omega
      · simpa [emptyCount, none] using h.2.2.2.2

theorem replay_finished (index : Index Value) (front : List (Prefix Value)) :
    let after := replay index front.length (start front)
    after.remaining = [] ∧ after.results = expand index front ∧
      after.seeks = front.length ∧ after.returned = (expand index front).length ∧
      after.emptySeeks = emptyCount index front := by
  have h := replay_exact index front.length (start front)
  simp only [start, List.take_length, List.drop_length, List.append_nil, Nat.zero_add] at h
  refine ⟨h.1, ?_, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  simp only [Frame.results, start, h.2.1, List.reverse_reverse, expand, List.flatMap_def]

theorem returned_bound (index : Index Value) (front : List (Prefix Value)) (maxRows : Nat)
    (bounded : ∀ key ∈ front, (index.seek key).length ≤ maxRows) :
    (expand index front).length ≤ front.length * maxRows := by
  induction front with
  | nil => simp [expand]
  | cons key rest ih =>
    have hkey := bounded key (List.mem_cons_self ..)
    have hrest := ih (fun a ha => bounded a (List.mem_cons_of_mem _ ha))
    simp only [expand, List.flatMap_cons, List.length_append, grow, List.length_map,
      List.length_cons, Nat.succ_mul] at *
    omega

theorem level_bound (index : Index Value) (depth maxRows : Nat)
    (bounded : ∀ key, (index.seek key).length ≤ maxRows) :
    (level index depth).length ≤ maxRows ^ depth := by
  induction depth with
  | zero => simp [level]
  | succ depth ih =>
    change (expand index (level index depth)).length ≤ maxRows ^ (depth + 1)
    rw [pow_succ]
    exact (returned_bound index _ maxRows (fun key _ => bounded key)).trans
      (Nat.mul_le_mul_right maxRows ih)

def prefixCount (index : Index Value) : Nat → Nat
  | 0 => 1
  | depth + 1 => prefixCount index depth + (level index (depth + 1)).length

def powerSum (n : Nat) : Nat → Nat
  | 0 => 1
  | depth + 1 => powerSum n depth + n ^ (depth + 1)

theorem prefixCount_bound (index : Index Value) (depth maxRows : Nat)
    (bounded : ∀ key, (index.seek key).length ≤ maxRows) :
    prefixCount index depth ≤ powerSum maxRows depth := by
  induction depth with
  | zero => exact le_rfl
  | succ depth ih =>
    exact Nat.add_le_add ih (level_bound index (depth + 1) maxRows bounded)

def finish (state : Frame Value) (accept : Prefix Value → Bool) : List (Prefix Value) × Nat :=
  (state.results.filter accept, state.results.length)

theorem finish_exact (index : Index Value) (depth : Nat) (accept : Prefix Value → Bool)
    (value : Prefix Value) :
    let front := level index depth
    let after := replay index front.length (start front)
    (value ∈ (finish after accept).1 ↔ Reached index (depth + 1) value ∧ accept value = true) ∧
      (finish after accept).2 = (level index (depth + 1)).length := by
  have exactRows := (replay_finished index (level index depth)).2.1
  change (_ ↔ _) ∧ _
  rw [finish, exactRows]
  change (value ∈ (level index (depth + 1)).filter accept ↔ _) ∧
    (level index (depth + 1)).length = _
  simp [level_exact]

private def exampleIndex : Index Nat where
  seek := fun key => if key = [1] then [2, 3] else if key = [] then [0, 1] else []
  unique := by
    intro key
    by_cases hs : key = [1]
    · simp [hs]
    · by_cases hn : key = [] <;> simp [hs, hn]

#guard (level exampleIndex 2) == [[2, 1], [3, 1]]
#guard (replay exampleIndex 1 (start [[0], [1]])).remaining == [[1]]
#guard (replay exampleIndex 2 (start [[0], [1]])).emptySeeks == 1
#guard (finish (replay exampleIndex 2 (start [[0], [1]])) (fun _ => false)).2 == 2

end RwLog.Optimized.PrefixJoin
