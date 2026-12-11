import RwLog.Optimized.OrderedMaps

/-!
# Canonical finite maps and sets over natural keys

The shared ordered collection implementation operates on rows whose keys
use unary `zero` and `succ`. The public natural-key map retains its numeric
ordering proof.
-/

namespace RwLog.Optimized.CanonicalMaps

private instance : GroundCanonicalMaps.KeyOrder Nat where
  compare := compare
  equal := Nat.compare_eq_eq
  greater := Nat.compare_eq_gt.trans Nat.compare_eq_lt.symm
  trans ha hb := Nat.compare_eq_lt.2 (Nat.lt_trans (Nat.compare_eq_lt.1 ha) (Nat.compare_eq_lt.1 hb))

abbrev Entry (Value : Type) := Nat × Value

def keyLT {Value : Type} (a b : Entry Value) : Prop := a.1 < b.1

abbrev Sorted {Value : Type} (rows : List (Entry Value)) : Prop := rows.Pairwise keyLT

structure Map (Value : Type) where
  rows : List (Entry Value)
  sorted : Sorted rows

namespace Map

variable {Value : Type}

private def toOrdered (map : Map Value) : GroundCanonicalMaps.Map Nat Value :=
  ⟨map.rows, map.sorted.imp (fun h => Nat.compare_eq_lt.2 h)⟩

private def ofOrdered (map : GroundCanonicalMaps.Map Nat Value) : Map Value :=
  ⟨map.rows, map.sorted.imp (fun h => Nat.compare_eq_lt.1 h)⟩

@[simp] private theorem of_to (map : Map Value) : ofOrdered (toOrdered map) = map := rfl

@[simp] private theorem to_of (map : GroundCanonicalMaps.Map Nat Value) : toOrdered (ofOrdered map) = map := rfl

def empty : Map Value := ⟨[], .nil⟩

def singleton (key : Nat) (value : Value) : Map Value := ⟨[(key, value)], by simp⟩

def lookup (map : Map Value) (key : Nat) : Option Value := map.toOrdered.lookup key

theorem lookup_iff_mem (map : Map Value) (key : Nat) (value : Value) :
    map.lookup key = some value ↔ (key, value) ∈ map.rows :=
  GroundCanonicalMaps.Map.lookup_iff_mem map.toOrdered key value

def delete (map : Map Value) (key : Nat) : Map Value :=
  ofOrdered (map.toOrdered.delete key)

theorem lookup_delete (map : Map Value) (key query : Nat) :
    (map.delete key).lookup query = if query = key then none else map.lookup query :=
  GroundCanonicalMaps.Map.lookup_delete map.toOrdered key query

/-- Retain every key and take the right value at shared keys. -/
def union (left right : Map Value) : Map Value :=
  ofOrdered (left.toOrdered.union right.toOrdered)

/-- Retain shared keys and take their right values. -/
def intersection (left right : Map Value) : Map Value :=
  ofOrdered (left.toOrdered.intersection right.toOrdered)

theorem lookup_union (left right : Map Value) (key : Nat) :
    (left.union right).lookup key = (right.lookup key).orElse (fun _ => left.lookup key) :=
  GroundCanonicalMaps.Map.lookup_union left.toOrdered right.toOrdered key

theorem lookup_intersection (left right : Map Value) (key : Nat) :
    (left.intersection right).lookup key = (left.lookup key).bind (fun _ => right.lookup key) :=
  GroundCanonicalMaps.Map.lookup_intersection left.toOrdered right.toOrdered key

def update (map : Map Value) (key : Nat) (value : Value) : Map Value :=
  ofOrdered (map.toOrdered.update key value)

theorem lookup_update (map : Map Value) (key query : Nat) (value : Value) :
    (map.update key value).lookup query = if query = key then some value else map.lookup query :=
  GroundCanonicalMaps.Map.lookup_update map.toOrdered key query value

end Map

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

def natCodec : Codec Nat := ⟨encodeNat, decodeNat, decodeNat_encode, encodeNat_decode⟩

private def checkedMap {Value : Type} (entries : Codec (Entry Value)) : Codec (Map Value) :=
  let codec := GroundCanonicalMaps.Map.codec entries
  { encode := fun map => codec.encode map.toOrdered
    decode := fun term => (codec.decode term).map Map.ofOrdered
    roundtrip := fun map => by simp [codec.roundtrip]
    exact_term := by
      intro term map h
      obtain ⟨ordered, hdecode, hmap⟩ := Option.map_eq_some_iff.1 h
      rw [← hmap, Map.to_of]
      exact codec.exact_term hdecode }

def mapCodec : Codec (Map GTerm) := checkedMap (natCodec.pair)

abbrev KeySet := Map Unit

def setCodec : Codec KeySet := checkedMap (natCodec.member)

namespace KeySet

def elements (set : KeySet) : Finset Nat := set.toOrdered.elements

def contains (set : KeySet) (key : Nat) : Bool := set.toOrdered.contains key

def insert (set : KeySet) (key : Nat) : KeySet := Map.ofOrdered (set.toOrdered.insert key)

def disjoint (left right : KeySet) : Bool := left.toOrdered.disjoint right.toOrdered

theorem lookup_exact (set : KeySet) (key : Nat) : set.lookup key = some () ↔ key ∈ set.elements :=
  GroundCanonicalMaps.Map.lookup_exact set.toOrdered key

theorem contains_exact (set : KeySet) (key : Nat) : set.contains key = true ↔ key ∈ set.elements :=
  GroundCanonicalMaps.Map.contains_exact set.toOrdered key

theorem insert_exact (set : KeySet) (key : Nat) :
    (set.insert key).elements = Insert.insert key set.elements :=
  GroundCanonicalMaps.Map.insert_exact set.toOrdered key

theorem delete_exact (set : KeySet) (key : Nat) :
    elements (set.delete key) = set.elements.erase key :=
  GroundCanonicalMaps.Map.delete_exact set.toOrdered key

theorem union_exact (left right : KeySet) :
    elements (left.union right) = left.elements ∪ right.elements :=
  GroundCanonicalMaps.Map.union_exact left.toOrdered right.toOrdered

theorem intersection_exact (left right : KeySet) :
    elements (left.intersection right) = left.elements ∩ right.elements :=
  GroundCanonicalMaps.Map.intersection_exact left.toOrdered right.toOrdered

theorem disjoint_exact (left right : KeySet) :
    left.disjoint right = true ↔ Disjoint left.elements right.elements :=
  GroundCanonicalMaps.Map.disjoint_exact left.toOrdered right.toOrdered

end KeySet

namespace SourceMap

/-- A valid map and key with no binding return `some none`. -/
def lookup (term key : GTerm) : Option (Option GTerm) := Codec.onKey mapCodec natCodec Map.lookup term key

def update (term key value : GTerm) : Option GTerm :=
  Codec.onKey mapCodec natCodec (fun map index => mapCodec.encode (map.update index value)) term key

def delete (term key : GTerm) : Option GTerm :=
  Codec.onKey mapCodec natCodec (fun map index => mapCodec.encode (map.delete index)) term key

def union (left right : GTerm) : Option GTerm :=
  Codec.onPair mapCodec (fun lhs rhs => mapCodec.encode (lhs.union rhs)) left right

def intersection (left right : GTerm) : Option GTerm :=
  Codec.onPair mapCodec (fun lhs rhs => mapCodec.encode (lhs.intersection rhs)) left right

theorem lookup_exact {term key : GTerm} {result : Option GTerm} :
    lookup term key = some result ↔
      ∃ map index, mapCodec.encode map = term ∧ encodeNat index = key ∧ map.lookup index = result :=
  Codec.onKey_exact mapCodec natCodec Map.lookup

theorem update_exact {term key value out : GTerm} :
    update term key value = some out ↔
      ∃ map index, mapCodec.encode map = term ∧ encodeNat index = key ∧
        mapCodec.encode (map.update index value) = out :=
  Codec.onKey_exact mapCodec natCodec _

theorem delete_exact {term key out : GTerm} :
    delete term key = some out ↔
      ∃ map index, mapCodec.encode map = term ∧ encodeNat index = key ∧
        mapCodec.encode (map.delete index) = out :=
  Codec.onKey_exact mapCodec natCodec _

theorem union_exact {left right out : GTerm} :
    union left right = some out ↔
      ∃ lhs rhs, mapCodec.encode lhs = left ∧ mapCodec.encode rhs = right ∧
        mapCodec.encode (lhs.union rhs) = out :=
  Codec.onPair_exact mapCodec _

theorem intersection_exact {left right out : GTerm} :
    intersection left right = some out ↔
      ∃ lhs rhs, mapCodec.encode lhs = left ∧ mapCodec.encode rhs = right ∧
        mapCodec.encode (lhs.intersection rhs) = out :=
  Codec.onPair_exact mapCodec _

end SourceMap

namespace SourceSet

def contains (term key : GTerm) : Option Bool := Codec.onKey setCodec natCodec KeySet.contains term key

def insert (term key : GTerm) : Option GTerm :=
  Codec.onKey setCodec natCodec (fun set index => setCodec.encode (set.insert index)) term key

def delete (term key : GTerm) : Option GTerm :=
  Codec.onKey setCodec natCodec (fun set index => setCodec.encode (set.delete index)) term key

def union (left right : GTerm) : Option GTerm :=
  Codec.onPair setCodec (fun lhs rhs => setCodec.encode (lhs.union rhs)) left right

def intersection (left right : GTerm) : Option GTerm :=
  Codec.onPair setCodec (fun lhs rhs => setCodec.encode (lhs.intersection rhs)) left right

def disjoint (left right : GTerm) : Option Bool :=
  Codec.onPair setCodec KeySet.disjoint left right

theorem contains_exact {term key : GTerm} {result : Bool} :
    contains term key = some result ↔
      ∃ set index, setCodec.encode set = term ∧ encodeNat index = key ∧ set.contains index = result :=
  Codec.onKey_exact setCodec natCodec KeySet.contains

theorem insert_exact {term key out : GTerm} :
    insert term key = some out ↔
      ∃ set index, setCodec.encode set = term ∧ encodeNat index = key ∧ setCodec.encode (set.insert index) = out :=
  Codec.onKey_exact setCodec natCodec _

theorem delete_exact {term key out : GTerm} :
    delete term key = some out ↔
      ∃ set index, setCodec.encode set = term ∧ encodeNat index = key ∧ setCodec.encode (set.delete index) = out :=
  Codec.onKey_exact setCodec natCodec _

theorem union_exact {left right out : GTerm} :
    union left right = some out ↔
      ∃ lhs rhs, setCodec.encode lhs = left ∧ setCodec.encode rhs = right ∧
        setCodec.encode (lhs.union rhs) = out :=
  Codec.onPair_exact setCodec _

theorem intersection_exact {left right out : GTerm} :
    intersection left right = some out ↔
      ∃ lhs rhs, setCodec.encode lhs = left ∧ setCodec.encode rhs = right ∧
        setCodec.encode (lhs.intersection rhs) = out :=
  Codec.onPair_exact setCodec _

theorem disjoint_exact {left right : GTerm} {result : Bool} :
    disjoint left right = some result ↔
      ∃ lhs rhs, setCodec.encode lhs = left ∧ setCodec.encode rhs = right ∧ lhs.disjoint rhs = result :=
  Codec.onPair_exact setCodec KeySet.disjoint

end SourceSet

private def nestedValue : GTerm := binary "pair" (.sym "raw") (binary "cons" (.sym "head") (.sym "tail"))
private def mapTerm := natCodec.pair.list.encode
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

private def setTerm := natCodec.list.encode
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
