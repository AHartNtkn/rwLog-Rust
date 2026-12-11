import RwLog.Trusted.Syntax
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Erase

/-!
# Canonical finite maps and sets over natural keys

The source constructors are `nil`, `cons`, and `pair`. Natural keys use
`zero` and unary `succ`, whose order agrees with structural comparison.
Decoding checks the source order and keeps the original ground values.
-/

namespace RwLog.Optimized.CanonicalMaps

abbrev Entry (Value : Type) := Nat × Value

def keyLT {Value : Type} (a b : Entry Value) : Prop := a.1 < b.1

abbrev Sorted {Value : Type} (rows : List (Entry Value)) : Prop := rows.Pairwise keyLT

private instance {Value : Type} : Trans (@keyLT Value) keyLT keyLT where
  trans := Nat.lt_trans

private def increasing {Value : Type} : List (Entry Value) → Bool
  | a :: b :: tail => decide (a.1 < b.1) && increasing (b :: tail)
  | _ => true

private theorem increasing_iff {Value : Type} (rows : List (Entry Value)) :
    increasing rows = true ↔ Sorted rows := by
  change increasing rows = true ↔ rows.Pairwise keyLT
  rw [← List.isChain_iff_pairwise]
  induction rows with
  | nil => simp [increasing]
  | cons a tail ih =>
    cases tail with
    | nil => simp [increasing]
    | cons b rest => simp [increasing, List.isChain_cons_cons, keyLT, ← ih]

structure Map (Value : Type) where
  rows : List (Entry Value)
  sorted : Sorted rows

namespace Map

variable {Value : Type}

def empty : Map Value := ⟨[], .nil⟩

def singleton (key : Nat) (value : Value) : Map Value := ⟨[(key, value)], by simp⟩

def lookup (map : Map Value) (key : Nat) : Option Value := map.rows.lookup key

private theorem lookup_cons_if (key head : Nat) (value : Value) (tail : List (Entry Value)) :
    ((head, value) :: tail).lookup key = if key = head then some value else tail.lookup key := by
  by_cases he : key = head
  · subst head
    simp
  · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr he, he]

attribute [local simp] lookup_cons_if

private theorem lookup_none_below (key : Nat) (rows : List (Entry Value))
    (h : ∀ row ∈ rows, key < row.1) : rows.lookup key = none := by
  induction rows with
  | nil => rfl
  | cons row tail ih =>
    obtain ⟨head, value⟩ := row
    have hne : key ≠ head := Nat.ne_of_lt (h (head, value) List.mem_cons_self)
    simp [hne, ih (fun row hr => h row (List.mem_cons_of_mem _ hr))]

private theorem lookup_filter (keep : Nat → Bool) (rows : List (Entry Value)) (key : Nat) :
    (rows.filter fun row => keep row.1).lookup key =
      if keep key then rows.lookup key else none := by
  induction rows with
  | nil => simp [List.lookup]
  | cons row tail ih =>
    obtain ⟨head, value⟩ := row
    by_cases he : key = head
    · subst head
      cases hk : keep key <;> simp [hk, ih]
    · cases hk : keep head <;> simp [hk, he, ih]

def delete (map : Map Value) (key : Nat) : Map Value :=
  ⟨map.rows.filter (fun row => row.1 != key), map.sorted.filter _⟩

theorem lookup_delete (map : Map Value) (key query : Nat) :
    (map.delete key).lookup query = if query = key then none else map.lookup query := by
  change (map.rows.filter fun row => row.1 != key).lookup query =
    if query = key then none else map.rows.lookup query
  rw [lookup_filter (fun k => k != key) map.rows query]
  by_cases h : query = key <;> simp [h, bne_iff_ne]

private inductive Mode where
  | union
  | intersection

private def emit {Value : Type} : Mode → Entry Value → List (Entry Value) → List (Entry Value)
  | .union, entry, rows => entry :: rows
  | .intersection, _, rows => rows

private def mergeRows (mode : Mode) : List (Entry Value) → List (Entry Value) → List (Entry Value)
  | [], right => match mode with | .union => right | .intersection => []
  | left, [] => match mode with | .union => left | .intersection => []
  | a :: left, b :: right =>
    match compare a.1 b.1 with
    | .lt => emit mode a (mergeRows mode left (b :: right))
    | .eq => b :: mergeRows mode left right
    | .gt => emit mode b (mergeRows mode (a :: left) right)
termination_by left right => left.length + right.length

private def choose {Value : Type} : Mode → Option Value → Option Value → Option Value
  | .union, _, some right => some right
  | .union, left, none => left
  | .intersection, some _, right => right
  | .intersection, none, _ => none

private theorem emit_sorted {mode : Mode} {row : Entry Value} {tail : List (Entry Value)}
    (h : Sorted tail) (hl : ∀ later ∈ tail, row.1 < later.1) : Sorted (emit mode row tail) := by
  cases mode
  · exact List.pairwise_cons.2 ⟨hl, h⟩
  · exact h

private theorem mem_emit {mode : Mode} {row value : Entry Value} {tail : List (Entry Value)}
    (h : value ∈ emit mode row tail) : value = row ∨ value ∈ tail := by
  cases mode
  · exact List.mem_cons.1 h
  · exact Or.inr h

private structure MergeSpec (mode : Mode) (left right : List (Entry Value)) : Prop where
  sorted : Sorted (mergeRows mode left right)
  origin : ∀ entry ∈ mergeRows mode left right, entry ∈ left ∨ entry ∈ right
  lookup : ∀ key, (mergeRows mode left right).lookup key = choose mode (left.lookup key) (right.lookup key)

private theorem merge_spec (mode : Mode) (left right : List (Entry Value))
    (hl : Sorted left) (hr : Sorted right) : MergeSpec mode left right := by
  cases left with
  | nil =>
    cases mode
    · refine ⟨by simpa only [mergeRows] using hr, ?_, fun key => ?_⟩
      · intro entry h
        exact Or.inr (by simpa only [mergeRows] using h)
      · rw [mergeRows]
        cases right.lookup key <;> rfl
    · exact ⟨by simp [mergeRows], by simp [mergeRows], by simp [mergeRows, choose]⟩
  | cons a left =>
    cases right with
    | nil =>
      cases mode
      · refine ⟨by simpa only [mergeRows] using hl, ?_, by simp [mergeRows, choose]⟩
        intro entry h
        exact Or.inl (by simpa only [mergeRows] using h)
      · refine ⟨by simp [mergeRows], by simp [mergeRows], fun key => ?_⟩
        cases (a :: left).lookup key <;> simp [mergeRows, choose]
    | cons b right =>
      obtain ⟨ak, av⟩ := a
      obtain ⟨bk, bv⟩ := b
      obtain ⟨ha, hleft⟩ := List.pairwise_cons.1 hl
      obtain ⟨hb, hright⟩ := List.pairwise_cons.1 hr
      cases hcmp : compare ak bk with
      | lt =>
        have hab := Nat.compare_eq_lt.1 hcmp
        have ih := merge_spec mode left ((bk, bv) :: right) hleft hr
        have hupper (row : Entry Value) (hm : row ∈ (bk, bv) :: right) : ak < row.1 := by
          rcases List.mem_cons.1 hm with rfl | hm
          · exact hab
          · exact Nat.lt_trans hab (hb _ hm)
        constructor
        · rw [mergeRows, hcmp]
          exact emit_sorted ih.sorted (fun row hm => (ih.origin row hm).elim (ha row) (hupper row))
        · intro row hm
          rw [mergeRows, hcmp] at hm
          rcases mem_emit hm with rfl | ht
          · exact Or.inl List.mem_cons_self
          · exact (ih.origin row ht).imp (List.mem_cons_of_mem _) id
        · intro key
          rw [mergeRows, hcmp]
          by_cases he : key = ak
          · subst key
            have hnoneL := lookup_none_below ak left ha
            have hnoneR := lookup_none_below ak ((bk, bv) :: right) hupper
            cases mode <;> simp [emit, choose, ih.lookup, hnoneL, hnoneR]
          · cases mode <;> simp [emit, choose, ih.lookup, he]
      | eq =>
        have he := Nat.compare_eq_eq.1 hcmp
        subst bk
        have ih := merge_spec mode left right hleft hright
        constructor
        · rw [mergeRows, hcmp]
          exact List.pairwise_cons.2 ⟨fun row hm => (ih.origin row hm).elim (ha row) (hb row), ih.sorted⟩
        · intro row hm
          rw [mergeRows, hcmp] at hm
          rcases List.mem_cons.1 hm with rfl | ht
          · exact Or.inr List.mem_cons_self
          · exact (ih.origin row ht).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
        · intro key
          rw [mergeRows, hcmp]
          by_cases hk : key = ak <;> cases mode <;> simp [choose, ih.lookup, hk]
      | gt =>
        have hba := Nat.compare_eq_gt.1 hcmp
        have ih := merge_spec mode ((ak, av) :: left) right hl hright
        have hupper (row : Entry Value) (hm : row ∈ (ak, av) :: left) : bk < row.1 := by
          rcases List.mem_cons.1 hm with rfl | hm
          · exact hba
          · exact Nat.lt_trans hba (ha _ hm)
        constructor
        · rw [mergeRows, hcmp]
          exact emit_sorted ih.sorted (fun row hm => (ih.origin row hm).elim (hupper row) (hb row))
        · intro row hm
          rw [mergeRows, hcmp] at hm
          rcases mem_emit hm with rfl | ht
          · exact Or.inr List.mem_cons_self
          · exact (ih.origin row ht).imp id (List.mem_cons_of_mem _)
        · intro key
          rw [mergeRows, hcmp]
          by_cases he : key = bk
          · subst key
            have hnoneL := lookup_none_below bk ((ak, av) :: left) hupper
            have hnoneR := lookup_none_below bk right hb
            cases mode <;> simp [emit, choose, ih.lookup, hnoneL, hnoneR]
          · cases mode <;> simp [emit, choose, ih.lookup, he]
termination_by left.length + right.length

/-- Retain every key. When both maps have a key, use the right value. -/
def union (left right : Map Value) : Map Value :=
  ⟨mergeRows .union left.rows right.rows, (merge_spec .union _ _ left.sorted right.sorted).sorted⟩

/-- Retain the shared keys and take their values from the right map. -/
def intersection (left right : Map Value) : Map Value :=
  ⟨mergeRows .intersection left.rows right.rows, (merge_spec .intersection _ _ left.sorted right.sorted).sorted⟩

theorem lookup_union (left right : Map Value) (key : Nat) :
    (left.union right).lookup key = (right.lookup key).orElse (fun _ => left.lookup key) := by
  change (mergeRows .union left.rows right.rows).lookup key = _
  rw [(merge_spec .union _ _ left.sorted right.sorted).lookup]
  unfold lookup
  cases right.rows.lookup key <;> rfl

theorem lookup_intersection (left right : Map Value) (key : Nat) :
    (left.intersection right).lookup key = (left.lookup key).bind (fun _ => right.lookup key) := by
  change (mergeRows .intersection left.rows right.rows).lookup key = _
  rw [(merge_spec .intersection _ _ left.sorted right.sorted).lookup]
  unfold lookup
  cases left.rows.lookup key <;> rfl

def update (map : Map Value) (key : Nat) (value : Value) : Map Value :=
  map.union (singleton key value)

theorem lookup_update (map : Map Value) (key query : Nat) (value : Value) :
    (map.update key value).lookup query = if query = key then some value else map.lookup query := by
  rw [update, lookup_union]
  by_cases he : query = key <;> simp [lookup, singleton, he]

end Map


private def binary (name : String) (left right : GTerm) : GTerm :=
  .app (.app (.sym name) left) right

def encodeNat : Nat → GTerm
  | 0 => .sym "zero"
  | n + 1 => .app (.sym "succ") (encodeNat n)

def decodeNat : GTerm → Option Nat
  | .sym name => if name = "zero" then some 0 else none
  | .app (.sym name) arg => if name = "succ" then (decodeNat arg).map Nat.succ else none
  | _ => none

@[simp] theorem decodeNat_encode (n : Nat) : decodeNat (encodeNat n) = some n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [encodeNat, decodeNat, ih]

theorem encodeNat_decode {term : GTerm} {n : Nat} (h : decodeNat term = some n) :
    encodeNat n = term := by
  induction term generalizing n with
  | var impossible => exact impossible.elim
  | sym name =>
    by_cases hn : name = "zero"
    · subst name
      simp [decodeNat] at h
      subst n
      rfl
    · simp [decodeNat, hn] at h
  | app head arg _ ih =>
    cases head with
    | var impossible => exact impossible.elim
    | app x y => simp [decodeNat] at h
    | sym name =>
      by_cases hn : name = "succ"
      · subst name
        simp only [decodeNat, ↓reduceIte, Option.map_eq_some_iff] at h
        obtain ⟨m, hm, rfl⟩ := h
        rw [encodeNat, ih hm]
      · simp [decodeNat, hn] at h

/-- Structural comparison follows the order of symbols and application trees. -/
def structuralLT : GTerm → GTerm → Bool
  | .var impossible, _ => impossible.elim
  | _, .var impossible => impossible.elim
  | .sym a, .sym b => decide (a < b)
  | .sym _, .app _ _ => true
  | .app _ _, .sym _ => false
  | .app a b, .app c d => structuralLT a c || (decide (a = c) && structuralLT b d)

theorem encodeNat_structuralLT (m n : Nat) :
    structuralLT (encodeNat m) (encodeNat n) = true ↔ m < n := by
  induction m generalizing n with
  | zero => cases n <;> simp [encodeNat, structuralLT]
  | succ m ih =>
    cases n with
    | zero => simp [encodeNat, structuralLT]
    | succ n => simpa [encodeNat, structuralLT] using ih n

theorem Map.structuralKeys_sorted {Value : Type} (map : Map Value) :
    (map.rows.map fun entry => encodeNat entry.1).Pairwise (fun a b => structuralLT a b = true) :=
  map.sorted.map _ (fun _ _ h => (encodeNat_structuralLT _ _).2 h)

structure Codec (Value : Type) where
  encode : Value → GTerm
  decode : GTerm → Option Value
  roundtrip : ∀ value, decode (encode value) = some value
  exact_term : ∀ {term value}, decode term = some value → encode value = term

namespace Codec

variable {Value : Type}

theorem decode_eq_some_iff (codec : Codec Value) {term : GTerm} {value : Value} :
    codec.decode term = some value ↔ codec.encode value = term :=
  ⟨codec.exact_term, fun h => h ▸ codec.roundtrip value⟩

theorem decode_eq_none_iff (codec : Codec Value) (term : GTerm) :
    codec.decode term = none ↔ ∀ value, codec.encode value ≠ term := by
  cases h : codec.decode term with
  | none =>
    refine ⟨fun _ value hv => ?_, fun _ => rfl⟩
    rw [← codec.decode_eq_some_iff, h] at hv
    contradiction
  | some value =>
    refine ⟨fun h => by contradiction, fun hbad => ?_⟩
    exact False.elim (hbad value (codec.exact_term h))

private def encodeList (encode : Value → GTerm) : List Value → GTerm
  | [] => .sym "nil"
  | entry :: tail => binary "cons" (encode entry) (encodeList encode tail)

private def decodeList (parse : GTerm → Option Value) : GTerm → Option (List Value)
  | .sym name => if name = "nil" then some [] else none
  | .app (.app (.sym name) entry) tail =>
    if name = "cons" then do
      let entry ← parse entry
      let tail ← decodeList parse tail
      pure (entry :: tail)
    else none
  | _ => none

private theorem decodeList_encode (codec : Codec Value) (items : List Value) :
    decodeList codec.decode (encodeList codec.encode items) = some items := by
  induction items with
  | nil => rfl
  | cons item tail ih => simp [encodeList, binary, decodeList, codec.roundtrip, ih]

private theorem encodeList_decode (codec : Codec Value) {term : GTerm} {items : List Value}
    (h : decodeList codec.decode term = some items) : encodeList codec.encode items = term := by
  induction term generalizing items with
  | var impossible => exact impossible.elim
  | sym name =>
    by_cases hn : name = "nil"
    · subst name
      simp [decodeList] at h
      subst items
      rfl
    · simp [decodeList, hn] at h
  | app head tail _ ih =>
    cases head with
    | var impossible => exact impossible.elim
    | sym name => simp [decodeList] at h
    | app first entry =>
      cases first with
      | var impossible => exact impossible.elim
      | app x y => simp [decodeList] at h
      | sym name =>
        by_cases hn : name = "cons"
        · subst name
          simp only [decodeList, ↓reduceIte] at h
          change ((codec.decode entry).bind fun item =>
            (decodeList codec.decode tail).bind fun rest => some (item :: rest)) = some items at h
          rw [Option.bind_eq_some_iff] at h
          obtain ⟨item, hitem, hbind⟩ := h
          obtain ⟨rest, htail, hsome⟩ := Option.bind_eq_some_iff.1 hbind
          have hitems : item :: rest = items := Option.some.inj hsome
          rw [← hitems]
          change binary "cons" (codec.encode item) (encodeList codec.encode rest) = _
          rw [codec.exact_term hitem, ih htail]
          rfl
        · simp [decodeList, hn] at h

private def list (codec : Codec Value) : Codec (List Value) :=
  ⟨encodeList codec.encode, decodeList codec.decode, decodeList_encode codec, encodeList_decode codec⟩

private def checkedMap (codec : Codec (Entry Value)) : Codec (Map Value) where
  encode map := codec.list.encode map.rows
  decode term := do
    let rows ← codec.list.decode term
    if h : increasing rows = true then some ⟨rows, (increasing_iff rows).1 h⟩ else none
  roundtrip map := by
    obtain ⟨rows, ordered⟩ := map
    have hi := (increasing_iff rows).2 ordered
    simp [codec.list.roundtrip, hi]
  exact_term := by
    intro term map h
    change ((codec.list.decode term).bind fun rows =>
      if hs : increasing rows = true then some (⟨rows, (increasing_iff rows).1 hs⟩ : Map Value)
      else none) = some map at h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨rows, hd, hm⟩ := h
    split at hm
    · cases hm
      exact codec.list.exact_term hd
    · contradiction

end Codec

def natCodec : Codec Nat := ⟨encodeNat, decodeNat, decodeNat_encode, encodeNat_decode⟩

private def encodePair (entry : Entry GTerm) : GTerm :=
  binary "pair" (encodeNat entry.1) entry.2

private def decodePair : GTerm → Option (Entry GTerm)
  | .app (.app (.sym name) key) value =>
    if name = "pair" then (decodeNat key).map (fun n => (n, value)) else none
  | _ => none

private theorem encodePair_decode {term : GTerm} {entry : Entry GTerm}
    (h : decodePair term = some entry) : encodePair entry = term := by
  cases term with
  | var impossible => exact impossible.elim
  | sym name => simp [decodePair] at h
  | app head value =>
    cases head with
    | var impossible => exact impossible.elim
    | sym name => simp [decodePair] at h
    | app first key =>
      cases first with
      | var impossible => exact impossible.elim
      | app x y => simp [decodePair] at h
      | sym name =>
        by_cases hn : name = "pair"
        · subst name
          simp only [decodePair, ↓reduceIte, Option.map_eq_some_iff] at h
          obtain ⟨n, hkey, rfl⟩ := h
          simp only [encodePair, encodeNat_decode hkey]
          rfl
        · simp [decodePair, hn] at h

private def pairCodec : Codec (Entry GTerm) where
  encode := encodePair
  decode := decodePair
  roundtrip := by rintro ⟨key, value⟩; simp [encodePair, decodePair, binary]
  exact_term := encodePair_decode

def mapCodec : Codec (Map GTerm) := pairCodec.checkedMap

abbrev KeySet := Map Unit

private def setEntryCodec : Codec (Entry Unit) where
  encode entry := encodeNat entry.1
  decode term := (decodeNat term).map (fun key => (key, ()))
  roundtrip := by rintro ⟨key, ⟨⟩⟩; simp
  exact_term := by
    intro term entry h
    obtain ⟨key, hd, rfl⟩ := Option.map_eq_some_iff.1 h
    exact encodeNat_decode hd

def setCodec : Codec KeySet := setEntryCodec.checkedMap


theorem Map.lookup_iff_mem {Value : Type} (map : Map Value) (key : Nat) (value : Value) :
    map.lookup key = some value ↔ (key, value) ∈ map.rows := by
  change map.rows.lookup key = some value ↔ (key, value) ∈ map.rows
  constructor
  · intro h
    obtain ⟨head, tail, he, _⟩ := List.lookup_eq_some_iff.1 h
    rw [he]
    exact List.mem_append_right _ List.mem_cons_self
  · have hs := map.sorted
    generalize map.rows = rows at hs ⊢
    induction rows with
    | nil => simp
    | cons row rest ih =>
      obtain ⟨rkey, rvalue⟩ := row
      intro hm
      rcases List.mem_cons.1 hm with hhead | htail
      · cases hhead
        simp
      · have hb := (List.pairwise_cons.1 hs).1 (key, value) htail
        have hn : key ≠ rkey := Nat.ne_of_gt hb
        rw [Map.lookup_cons_if, ite_eq_right hn]
        exact ih hs.tail htail

namespace KeySet

def elements (set : KeySet) : Finset Nat := (set.rows.map Prod.fst).toFinset

def contains (set : KeySet) (key : Nat) : Bool := (set.lookup key).isSome

def insert (set : KeySet) (key : Nat) : KeySet := set.update key ()

def disjoint (left right : KeySet) : Bool := (left.intersection right).rows.isEmpty

theorem lookup_exact (set : KeySet) (key : Nat) : set.lookup key = some () ↔ key ∈ set.elements := by
  rw [Map.lookup_iff_mem, elements, List.mem_toFinset, List.mem_map]
  constructor
  · intro h
    exact ⟨(key, ()), h, rfl⟩
  · rintro ⟨⟨_, ⟨⟩⟩, h, rfl⟩
    exact h

theorem contains_exact (set : KeySet) (key : Nat) : set.contains key = true ↔ key ∈ set.elements := by
  rw [← lookup_exact]
  unfold contains
  cases set.lookup key with
  | none => simp
  | some value => cases value; simp

theorem insert_exact (set : KeySet) (key : Nat) : (set.insert key).elements = Insert.insert key set.elements := by
  ext query
  simp only [Finset.mem_insert, ← lookup_exact, insert, Map.lookup_update]
  by_cases he : query = key <;> simp [he]

theorem delete_exact (set : KeySet) (key : Nat) :
    elements (set.delete key) = set.elements.erase key := by
  ext query
  simp only [Finset.mem_erase, ← lookup_exact, Map.lookup_delete]
  by_cases he : query = key <;> simp [he]

theorem union_exact (left right : KeySet) :
    elements (left.union right) = left.elements ∪ right.elements := by
  ext key
  simp only [Finset.mem_union, ← lookup_exact, Map.lookup_union]
  cases left.lookup key <;> cases right.lookup key <;> simp_all

theorem intersection_exact (left right : KeySet) :
    elements (left.intersection right) = left.elements ∩ right.elements := by
  ext key
  simp only [Finset.mem_inter, ← lookup_exact, Map.lookup_intersection]
  cases left.lookup key <;> cases right.lookup key <;> simp_all

theorem disjoint_exact (left right : KeySet) :
    left.disjoint right = true ↔ Disjoint left.elements right.elements := by
  rw [Finset.disjoint_iff_inter_eq_empty, ← intersection_exact]
  simp [disjoint, elements]

end KeySet


private def applyKey {Container Result : Type} (codec : Codec Container)
    (operation : Container → Nat → Result) (term key : GTerm) : Option Result :=
  (codec.decode term).bind fun items => (decodeNat key).map (operation items)

private theorem applyKey_exact {Container Result : Type} (codec : Codec Container)
    (operation : Container → Nat → Result) {term key : GTerm} {result : Result} :
    applyKey codec operation term key = some result ↔
      ∃ items index, codec.encode items = term ∧ encodeNat index = key ∧ operation items index = result := by
  simp only [applyKey, Option.bind_eq_some_iff, Option.map_eq_some_iff, codec.decode_eq_some_iff]
  constructor
  · rintro ⟨items, hterm, index, hkey, hresult⟩
    exact ⟨items, index, hterm, natCodec.exact_term hkey, hresult⟩
  · rintro ⟨items, index, hterm, hkey, hresult⟩
    exact ⟨items, hterm, index, hkey ▸ decodeNat_encode index, hresult⟩

private def applyBoth {Container Result : Type} (codec : Codec Container)
    (operation : Container → Container → Result) (left right : GTerm) : Option Result :=
  (codec.decode left).bind fun lhs => (codec.decode right).map (operation lhs)

private theorem applyBoth_exact {Container Result : Type} (codec : Codec Container)
    (operation : Container → Container → Result) {left right : GTerm} {result : Result} :
    applyBoth codec operation left right = some result ↔
      ∃ lhs rhs, codec.encode lhs = left ∧ codec.encode rhs = right ∧ operation lhs rhs = result := by
  simp only [applyBoth, Option.bind_eq_some_iff, Option.map_eq_some_iff, codec.decode_eq_some_iff]
  constructor
  · rintro ⟨lhs, hleft, rhs, hright, hresult⟩
    exact ⟨lhs, rhs, hleft, hright, hresult⟩
  · rintro ⟨lhs, rhs, hleft, hright, hresult⟩
    exact ⟨lhs, hleft, rhs, hright, hresult⟩

namespace SourceMap

/-- A valid map and key with no binding return `some none`. -/
def lookup (term key : GTerm) : Option (Option GTerm) := applyKey mapCodec Map.lookup term key

def update (term key value : GTerm) : Option GTerm :=
  applyKey mapCodec (fun map index => mapCodec.encode (map.update index value)) term key

def delete (term key : GTerm) : Option GTerm :=
  applyKey mapCodec (fun map index => mapCodec.encode (map.delete index)) term key

def union (left right : GTerm) : Option GTerm :=
  applyBoth mapCodec (fun lhs rhs => mapCodec.encode (lhs.union rhs)) left right

def intersection (left right : GTerm) : Option GTerm :=
  applyBoth mapCodec (fun lhs rhs => mapCodec.encode (lhs.intersection rhs)) left right

theorem lookup_exact {term key : GTerm} {result : Option GTerm} :
    lookup term key = some result ↔
      ∃ map index, mapCodec.encode map = term ∧ encodeNat index = key ∧ map.lookup index = result :=
  applyKey_exact mapCodec Map.lookup

theorem update_exact {term key value out : GTerm} :
    update term key value = some out ↔
      ∃ map index, mapCodec.encode map = term ∧ encodeNat index = key ∧
        mapCodec.encode (map.update index value) = out :=
  applyKey_exact mapCodec _

theorem delete_exact {term key out : GTerm} :
    delete term key = some out ↔
      ∃ map index, mapCodec.encode map = term ∧ encodeNat index = key ∧
        mapCodec.encode (map.delete index) = out :=
  applyKey_exact mapCodec _

theorem union_exact {left right out : GTerm} :
    union left right = some out ↔
      ∃ lhs rhs, mapCodec.encode lhs = left ∧ mapCodec.encode rhs = right ∧
        mapCodec.encode (lhs.union rhs) = out :=
  applyBoth_exact mapCodec _

theorem intersection_exact {left right out : GTerm} :
    intersection left right = some out ↔
      ∃ lhs rhs, mapCodec.encode lhs = left ∧ mapCodec.encode rhs = right ∧
        mapCodec.encode (lhs.intersection rhs) = out :=
  applyBoth_exact mapCodec _

end SourceMap

namespace SourceSet

def contains (term key : GTerm) : Option Bool := applyKey setCodec KeySet.contains term key

def insert (term key : GTerm) : Option GTerm :=
  applyKey setCodec (fun set index => setCodec.encode (set.insert index)) term key

def delete (term key : GTerm) : Option GTerm :=
  applyKey setCodec (fun set index => setCodec.encode (set.delete index)) term key

def union (left right : GTerm) : Option GTerm :=
  applyBoth setCodec (fun lhs rhs => setCodec.encode (lhs.union rhs)) left right

def intersection (left right : GTerm) : Option GTerm :=
  applyBoth setCodec (fun lhs rhs => setCodec.encode (lhs.intersection rhs)) left right

def disjoint (left right : GTerm) : Option Bool :=
  applyBoth setCodec KeySet.disjoint left right

theorem contains_exact {term key : GTerm} {result : Bool} :
    contains term key = some result ↔
      ∃ set index, setCodec.encode set = term ∧ encodeNat index = key ∧ set.contains index = result :=
  applyKey_exact setCodec KeySet.contains

theorem insert_exact {term key out : GTerm} :
    insert term key = some out ↔
      ∃ set index, setCodec.encode set = term ∧ encodeNat index = key ∧ setCodec.encode (set.insert index) = out :=
  applyKey_exact setCodec _

theorem delete_exact {term key out : GTerm} :
    delete term key = some out ↔
      ∃ set index, setCodec.encode set = term ∧ encodeNat index = key ∧ setCodec.encode (set.delete index) = out :=
  applyKey_exact setCodec _

theorem union_exact {left right out : GTerm} :
    union left right = some out ↔
      ∃ lhs rhs, setCodec.encode lhs = left ∧ setCodec.encode rhs = right ∧
        setCodec.encode (lhs.union rhs) = out :=
  applyBoth_exact setCodec _

theorem intersection_exact {left right out : GTerm} :
    intersection left right = some out ↔
      ∃ lhs rhs, setCodec.encode lhs = left ∧ setCodec.encode rhs = right ∧
        setCodec.encode (lhs.intersection rhs) = out :=
  applyBoth_exact setCodec _

theorem disjoint_exact {left right : GTerm} {result : Bool} :
    disjoint left right = some result ↔
      ∃ lhs rhs, setCodec.encode lhs = left ∧ setCodec.encode rhs = right ∧ lhs.disjoint rhs = result :=
  applyBoth_exact setCodec KeySet.disjoint

end SourceSet

private def nestedValue : GTerm := binary "pair" (.sym "raw") (binary "cons" (.sym "head") (.sym "tail"))
private def mapTerm := Codec.encodeList encodePair
private def leftMap := mapTerm [(0, .sym "zero value"), (4, .sym "left"), (7, .sym "other")]
private def rightMap := mapTerm [(2, .sym "new"), (4, nestedValue)]

#guard decide (SourceMap.lookup leftMap (encodeNat 4) = some (some (.sym "left")))
#guard decide (SourceMap.lookup leftMap (encodeNat 2) = some none)
#guard decide (SourceMap.union leftMap rightMap =
  some (mapTerm [(0, .sym "zero value"), (2, .sym "new"), (4, nestedValue), (7, .sym "other")]))
#guard decide (SourceMap.intersection leftMap rightMap = some (mapTerm [(4, nestedValue)]))
#guard decide (SourceMap.update rightMap (encodeNat 2) nestedValue =
  some (mapTerm [(2, nestedValue), (4, nestedValue)]))
#guard decide (SourceMap.delete rightMap (encodeNat 4) = some (mapTerm [(2, .sym "new")]))
#guard decide (SourceMap.lookup (mapTerm [(4, nestedValue), (0, .sym "late")]) (encodeNat 4) = none)
#guard decide (SourceMap.lookup (mapTerm [(4, nestedValue), (4, nestedValue)]) (encodeNat 4) = none)
#guard decide (SourceMap.lookup rightMap (.sym "4") = none)

private def setTerm := Codec.encodeList encodeNat
private def firstSet := setTerm [0, 2, 4]
private def secondSet := setTerm [1, 2, 5]

#guard decide (SourceSet.contains firstSet (encodeNat 2) = some true)
#guard decide (SourceSet.contains firstSet (encodeNat 3) = some false)
#guard decide (SourceSet.insert firstSet (encodeNat 1) = some (setTerm [0, 1, 2, 4]))
#guard decide (SourceSet.delete firstSet (encodeNat 0) = some (setTerm [2, 4]))
#guard decide (SourceSet.union firstSet secondSet = some (setTerm [0, 1, 2, 4, 5]))
#guard decide (SourceSet.intersection firstSet secondSet = some (setTerm [2]))
#guard decide (SourceSet.disjoint firstSet secondSet = some false)
#guard decide (SourceSet.disjoint firstSet (setTerm [1, 5]) = some true)
#guard decide (SourceSet.contains (setTerm [2, 0]) (encodeNat 2) = none)
#guard decide (SourceSet.contains (setTerm [2, 2]) (encodeNat 2) = none)

end RwLog.Optimized.CanonicalMaps
