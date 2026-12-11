import RwLog.Trusted.Syntax
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Erase

/-!
# Ordered finite map operations and source codecs

Natural keys and structural ground keys share one sorted-list
implementation. The map representation carries the ordering invariant and
the source codec checks that invariant during decoding. Public declaration
names stay in their original namespaces.
-/

namespace RwLog.Optimized.CanonicalMaps

def binary (name : String) (left right : GTerm) : GTerm :=
  .app (.app (.sym name) left) right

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

/-- Encode lists with the ordinary `nil` and `cons` constructors. -/
def list (codec : Codec Value) : Codec (List Value) :=
  ⟨encodeList codec.encode, decodeList codec.decode, decodeList_encode codec, encodeList_decode codec⟩

/-- Arbitrary ground terms pass through the value codec unchanged. -/
def ground : Codec GTerm where
  encode := id
  decode := some
  roundtrip _ := rfl
  exact_term h := (Option.some.inj h).symm

variable {Key : Type}

private def encodePair (keys : Codec Key) (entry : Key × GTerm) : GTerm :=
  binary "pair" (keys.encode entry.1) entry.2

private def decodePair (keys : Codec Key) : GTerm → Option (Key × GTerm)
  | .app (.app (.sym name) key) value =>
    if name = "pair" then (keys.decode key).map (fun n => (n, value)) else none
  | _ => none

private theorem encodePair_decode (keys : Codec Key) {term : GTerm} {entry : Key × GTerm}
    (h : decodePair keys term = some entry) : encodePair keys entry = term := by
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
          simp only [encodePair, keys.exact_term hkey]
          rfl
        · simp [decodePair, hn] at h

/-- Maps use ordinary `pair` nodes. The value remains the original ground term. -/
def pair (keys : Codec Key) : Codec (Key × GTerm) where
  encode := encodePair keys
  decode := decodePair keys
  roundtrip := by rintro ⟨key, value⟩; simp [encodePair, decodePair, binary, keys.roundtrip]
  exact_term := encodePair_decode keys

/-- Encode a set entry using only its key. -/
def member (keys : Codec Key) : Codec (Key × Unit) where
  encode entry := keys.encode entry.1
  decode term := (keys.decode term).map (fun key => (key, ()))
  roundtrip := by rintro ⟨key, ⟨⟩⟩; simp [keys.roundtrip]
  exact_term := by
    intro term entry h
    obtain ⟨key, hd, rfl⟩ := Option.map_eq_some_iff.1 h
    exact keys.exact_term hd

/-- Decode a collection and a key before invoking a direct operation. -/
def onKey {Container Result : Type} (container : Codec Container) (keys : Codec Key)
    (operation : Container → Key → Result) (term key : GTerm) : Option Result :=
  (container.decode term).bind fun items => (keys.decode key).map (operation items)

theorem onKey_exact {Container Result : Type} (container : Codec Container) (keys : Codec Key)
    (operation : Container → Key → Result) {term key : GTerm} {result : Result} :
    onKey container keys operation term key = some result ↔
      ∃ items index, container.encode items = term ∧ keys.encode index = key ∧
        operation items index = result := by
  simp only [onKey, Option.bind_eq_some_iff, Option.map_eq_some_iff, container.decode_eq_some_iff,
    keys.decode_eq_some_iff]
  constructor
  · rintro ⟨items, hterm, index, hkey, hresult⟩
    exact ⟨items, index, hterm, hkey, hresult⟩
  · rintro ⟨items, index, hterm, hkey, hresult⟩
    exact ⟨items, hterm, index, hkey, hresult⟩

/-- Decode both collections before a binary operation. -/
def onPair {Container Result : Type} (codec : Codec Container)
    (operation : Container → Container → Result) (left right : GTerm) : Option Result :=
  (codec.decode left).bind fun lhs => (codec.decode right).map (operation lhs)

theorem onPair_exact {Container Result : Type} (codec : Codec Container)
    (operation : Container → Container → Result) {left right : GTerm} {result : Result} :
    onPair codec operation left right = some result ↔
      ∃ lhs rhs, codec.encode lhs = left ∧ codec.encode rhs = right ∧ operation lhs rhs = result := by
  simp only [onPair, Option.bind_eq_some_iff, Option.map_eq_some_iff, codec.decode_eq_some_iff]
  constructor
  · rintro ⟨lhs, hleft, rhs, hright, hresult⟩
    exact ⟨lhs, rhs, hleft, hright, hresult⟩
  · rintro ⟨lhs, rhs, hleft, hright, hresult⟩
    exact ⟨lhs, hleft, rhs, hright, hresult⟩

end Codec

end RwLog.Optimized.CanonicalMaps


namespace RwLog.Optimized.GroundCanonicalMaps

open CanonicalMaps (Codec)

/-- Comparison laws for merging sorted lists. -/
class KeyOrder (Key : Type) where
  compare : Key → Key → Ordering
  equal {a b : Key} : compare a b = .eq ↔ a = b
  greater {a b : Key} : compare a b = .gt ↔ compare b a = .lt
  trans {a b c : Key} : compare a b = .lt → compare b c = .lt → compare a c = .lt

private theorem KeyOrder.ne_of_lt {Key : Type} [KeyOrder Key] {a b : Key}
    (h : KeyOrder.compare a b = .lt) : a ≠ b := by
  intro he
  rw [KeyOrder.equal.2 he] at h
  contradiction

variable {Key : Type} [KeyOrder Key]

abbrev Entry (Key Value : Type) := Key × Value

abbrev keyLT {Value : Type} (a b : Entry Key Value) : Prop := KeyOrder.compare a.1 b.1 = .lt

abbrev Sorted {Value : Type} (rows : List (Entry Key Value)) : Prop := rows.Pairwise keyLT

private instance {Value : Type} : Trans (@keyLT Key _ Value) keyLT keyLT where
  trans := KeyOrder.trans

private def increasing {Value : Type} : List (Entry Key Value) → Bool
  | a :: b :: tail => decide (keyLT a b) && increasing (b :: tail)
  | _ => true

private theorem increasing_iff {Value : Type} (rows : List (Entry Key Value)) :
    increasing rows = true ↔ Sorted rows := by
  change increasing rows = true ↔ rows.Pairwise keyLT
  rw [← List.isChain_iff_pairwise]
  induction rows with
  | nil => simp [increasing]
  | cons a tail ih =>
    cases tail with
    | nil => simp [increasing]
    | cons b rest => simp [increasing, List.isChain_cons_cons, ← ih]

structure Map (Key Value : Type) [KeyOrder Key] where
  rows : List (Entry Key Value)
  sorted : Sorted rows

namespace Map

variable {Value : Type} [DecidableEq Key]

def empty : Map Key Value := ⟨[], .nil⟩

def singleton (key : Key) (value : Value) : Map Key Value := ⟨[(key, value)], by simp⟩

def lookup (map : Map Key Value) (key : Key) : Option Value := map.rows.lookup key

omit [KeyOrder Key] in
private theorem lookup_cons_if (key head : Key) (value : Value) (tail : List (Entry Key Value)) :
    ((head, value) :: tail).lookup key = if key = head then some value else tail.lookup key := by
  by_cases he : key = head
  · subst head
    simp
  · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr he, he]

attribute [local simp] lookup_cons_if

private theorem lookup_none_below (key : Key) (rows : List (Entry Key Value))
    (h : ∀ row ∈ rows, KeyOrder.compare key row.1 = .lt) : rows.lookup key = none := by
  induction rows with
  | nil => rfl
  | cons row tail ih =>
    obtain ⟨head, value⟩ := row
    have hne : key ≠ head := KeyOrder.ne_of_lt (h (head, value) List.mem_cons_self)
    simp [hne, ih (fun row hr => h row (List.mem_cons_of_mem _ hr))]

omit [KeyOrder Key] in
private theorem lookup_filter (keep : Key → Bool) (rows : List (Entry Key Value)) (key : Key) :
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

def delete (map : Map Key Value) (key : Key) : Map Key Value :=
  ⟨map.rows.filter (fun row => row.1 != key), map.sorted.filter _⟩

theorem lookup_delete (map : Map Key Value) (key query : Key) :
    (map.delete key).lookup query = if query = key then none else map.lookup query := by
  change (map.rows.filter fun row => row.1 != key).lookup query =
    if query = key then none else map.rows.lookup query
  rw [lookup_filter (fun k => k != key) map.rows query]
  by_cases h : query = key <;> simp [h, bne_iff_ne]

private inductive Mode where
  | union
  | intersection

private def emit {Value : Type} : Mode → Entry Key Value → List (Entry Key Value) → List (Entry Key Value)
  | .union, entry, rows => entry :: rows
  | .intersection, _, rows => rows

private def mergeRows (mode : Mode) : List (Entry Key Value) → List (Entry Key Value) → List (Entry Key Value)
  | [], right => match mode with | .union => right | .intersection => []
  | left, [] => match mode with | .union => left | .intersection => []
  | a :: left, b :: right =>
    match KeyOrder.compare a.1 b.1 with
    | .lt => emit mode a (mergeRows mode left (b :: right))
    | .eq => b :: mergeRows mode left right
    | .gt => emit mode b (mergeRows mode (a :: left) right)
termination_by left right => left.length + right.length

private def choose {Value : Type} : Mode → Option Value → Option Value → Option Value
  | .union, _, some right => some right
  | .union, left, none => left
  | .intersection, some _, right => right
  | .intersection, none, _ => none

omit [DecidableEq Key] in
private theorem emit_sorted {mode : Mode} {row : Entry Key Value} {tail : List (Entry Key Value)}
    (h : Sorted tail) (hl : ∀ later ∈ tail, keyLT row later) : Sorted (emit mode row tail) := by
  cases mode
  · exact List.pairwise_cons.2 ⟨hl, h⟩
  · exact h

omit [KeyOrder Key] [DecidableEq Key] in
private theorem mem_emit {mode : Mode} {row value : Entry Key Value} {tail : List (Entry Key Value)}
    (h : value ∈ emit mode row tail) : value = row ∨ value ∈ tail := by
  cases mode
  · exact List.mem_cons.1 h
  · exact Or.inr h

private structure MergeSpec (mode : Mode) (left right : List (Entry Key Value)) : Prop where
  sorted : Sorted (mergeRows mode left right)
  origin : ∀ entry ∈ mergeRows mode left right, entry ∈ left ∨ entry ∈ right
  lookup : ∀ key, (mergeRows mode left right).lookup key = choose mode (left.lookup key) (right.lookup key)

private theorem merge_spec (mode : Mode) (left right : List (Entry Key Value))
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
      cases hcmp : KeyOrder.compare ak bk with
      | lt =>
        have hab := hcmp
        have ih := merge_spec mode left ((bk, bv) :: right) hleft hr
        have hupper (row : Entry Key Value) (hm : row ∈ (bk, bv) :: right) : KeyOrder.compare ak row.1 = .lt := by
          rcases List.mem_cons.1 hm with rfl | hm
          · exact hab
          · exact KeyOrder.trans hab (hb _ hm)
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
        have he := KeyOrder.equal.1 hcmp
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
        have hba := KeyOrder.greater.1 hcmp
        have ih := merge_spec mode ((ak, av) :: left) right hl hright
        have hupper (row : Entry Key Value) (hm : row ∈ (ak, av) :: left) : KeyOrder.compare bk row.1 = .lt := by
          rcases List.mem_cons.1 hm with rfl | hm
          · exact hba
          · exact KeyOrder.trans hba (ha _ hm)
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

/-- Ordered row merge underlying the right-biased map union. -/
def unionRows (left right : List (Entry Key Value)) : List (Entry Key Value) :=
  mergeRows .union left right

omit [DecidableEq Key] in
@[simp] theorem unionRows_nil_left (right : List (Entry Key Value)) :
    unionRows [] right = right := by simp [unionRows, mergeRows]

omit [DecidableEq Key] in
@[simp] theorem unionRows_nil_right (left : List (Entry Key Value)) :
    unionRows left [] = left := by cases left <;> simp [unionRows, mergeRows]

omit [DecidableEq Key] in
theorem unionRows_cons (a b : Entry Key Value) (left right : List (Entry Key Value)) :
    unionRows (a :: left) (b :: right) =
      match KeyOrder.compare a.1 b.1 with
      | .lt => a :: unionRows left (b :: right)
      | .eq => b :: unionRows left right
      | .gt => b :: unionRows (a :: left) right := by
  rw [unionRows, mergeRows]
  cases KeyOrder.compare a.1 b.1 <;> rfl

/-- Retain every key. When both maps have a key, use the right value. -/
def union (left right : Map Key Value) : Map Key Value :=
  ⟨unionRows left.rows right.rows, (merge_spec .union _ _ left.sorted right.sorted).sorted⟩

theorem rows_union (left right : Map Key Value) :
    (left.union right).rows = unionRows left.rows right.rows := rfl

omit [DecidableEq Key] in
/-- Ordered intersection rows for the native merge refinement. -/
def intersectionRows (left right : List (Entry Key Value)) : List (Entry Key Value) :=
  mergeRows .intersection left right

omit [DecidableEq Key] in
@[simp] theorem intersectionRows_nil_left (right : List (Entry Key Value)) :
    intersectionRows [] right = [] := by simp [intersectionRows, mergeRows]

omit [DecidableEq Key] in
@[simp] theorem intersectionRows_nil_right (left : List (Entry Key Value)) :
    intersectionRows left [] = [] := by cases left <;> simp [intersectionRows, mergeRows]

omit [DecidableEq Key] in
theorem intersectionRows_cons (a b : Entry Key Value) (left right : List (Entry Key Value)) :
    intersectionRows (a :: left) (b :: right) =
      match KeyOrder.compare a.1 b.1 with
      | .lt => intersectionRows left (b :: right)
      | .eq => b :: intersectionRows left right
      | .gt => intersectionRows (a :: left) right := by
  rw [intersectionRows, mergeRows]
  cases KeyOrder.compare a.1 b.1 <;> rfl

omit [DecidableEq Key] in
private theorem mergeRows_map {Output : Type} (mode : Mode) (payload : Key → Value → Output)
    (left right : List (Entry Key Value)) :
    (mergeRows mode left right).map (fun row => (row.1, payload row.1 row.2)) =
      mergeRows mode (left.map fun row => (row.1, payload row.1 row.2))
        (right.map fun row => (row.1, payload row.1 row.2)) := by
  cases left with
  | nil => cases mode <;> simp [mergeRows]
  | cons a left =>
    cases right with
    | nil => cases mode <;> simp [mergeRows]
    | cons b right =>
      simp only [List.map_cons]
      conv_lhs => rw [mergeRows]
      conv_rhs => rw [mergeRows]
      cases KeyOrder.compare a.1 b.1 with
      | lt =>
        have ih := mergeRows_map mode payload left (b :: right)
        cases mode <;> simp [emit, ih]
      | eq => simp [mergeRows_map mode payload left right]
      | gt =>
        have ih := mergeRows_map mode payload (a :: left) right
        cases mode <;> simp [emit, ih]
termination_by left.length + right.length

omit [DecidableEq Key] in
/-- Changing payloads without changing keys commutes with the ordered union. -/
theorem map_unionRows {Output : Type} (payload : Key → Value → Output)
    (left right : List (Entry Key Value)) :
    (unionRows left right).map (fun row => (row.1, payload row.1 row.2)) =
      unionRows (left.map fun row => (row.1, payload row.1 row.2))
        (right.map fun row => (row.1, payload row.1 row.2)) :=
  mergeRows_map .union payload left right

omit [DecidableEq Key] in
/-- Changing payloads without changing keys commutes with the ordered intersection. -/
theorem map_intersectionRows {Output : Type} (payload : Key → Value → Output)
    (left right : List (Entry Key Value)) :
    (intersectionRows left right).map (fun row => (row.1, payload row.1 row.2)) =
      intersectionRows (left.map fun row => (row.1, payload row.1 row.2))
        (right.map fun row => (row.1, payload row.1 row.2)) :=
  mergeRows_map .intersection payload left right

/-- Retain the shared keys and take their values from the right map. -/
def intersection (left right : Map Key Value) : Map Key Value :=
  ⟨intersectionRows left.rows right.rows, (merge_spec .intersection _ _ left.sorted right.sorted).sorted⟩

theorem rows_intersection (left right : Map Key Value) :
    (left.intersection right).rows = intersectionRows left.rows right.rows := rfl

theorem lookup_union (left right : Map Key Value) (key : Key) :
    (left.union right).lookup key = (right.lookup key).orElse (fun _ => left.lookup key) := by
  change (mergeRows .union left.rows right.rows).lookup key = _
  rw [(merge_spec .union _ _ left.sorted right.sorted).lookup]
  unfold lookup
  cases right.rows.lookup key <;> rfl

theorem lookup_intersection (left right : Map Key Value) (key : Key) :
    (left.intersection right).lookup key = (left.lookup key).bind (fun _ => right.lookup key) := by
  change (mergeRows .intersection left.rows right.rows).lookup key = _
  rw [(merge_spec .intersection _ _ left.sorted right.sorted).lookup]
  unfold lookup
  cases left.rows.lookup key <;> rfl

def update (map : Map Key Value) (key : Key) (value : Value) : Map Key Value :=
  map.union (singleton key value)

theorem lookup_update (map : Map Key Value) (key query : Key) (value : Value) :
    (map.update key value).lookup query = if query = key then some value else map.lookup query := by
  rw [update, lookup_union]
  by_cases he : query = key <;> simp [lookup, singleton, he]

end Map

/-- Check the order of the encoded rows before using the sorted map. -/
def Map.codec {Value : Type} (codec : Codec (Entry Key Value)) : Codec (Map Key Value) where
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
      if hs : increasing rows = true then some (⟨rows, (increasing_iff rows).1 hs⟩ : Map Key Value)
      else none) = some map at h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨rows, hd, hm⟩ := h
    split at hm
    · cases hm
      exact codec.list.exact_term hd
    · contradiction

theorem Map.lookup_iff_mem {Value : Type} [DecidableEq Key] (map : Map Key Value) (key : Key) (value : Value) :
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
        have hn : key ≠ rkey := (KeyOrder.ne_of_lt hb).symm
        rw [Map.lookup_cons_if, ite_eq_right hn]
        exact ih hs.tail htail

namespace Map

variable [DecidableEq Key]

def elements (set : Map Key Unit) : Finset Key := (set.rows.map Prod.fst).toFinset

def contains (set : Map Key Unit) (key : Key) : Bool := (set.lookup key).isSome

def insert (set : Map Key Unit) (key : Key) : Map Key Unit := set.update key ()

def disjoint (left right : Map Key Unit) : Bool := (left.intersection right).rows.isEmpty

theorem lookup_exact (set : Map Key Unit) (key : Key) : set.lookup key = some () ↔ key ∈ set.elements := by
  rw [Map.lookup_iff_mem, elements, List.mem_toFinset, List.mem_map]
  constructor
  · intro h
    exact ⟨(key, ()), h, rfl⟩
  · rintro ⟨⟨_, ⟨⟩⟩, h, rfl⟩
    exact h

theorem contains_exact (set : Map Key Unit) (key : Key) : set.contains key = true ↔ key ∈ set.elements := by
  rw [← lookup_exact]
  unfold contains
  cases set.lookup key with
  | none => simp
  | some value => cases value; simp

theorem insert_exact (set : Map Key Unit) (key : Key) : (set.insert key).elements = Insert.insert key set.elements := by
  ext query
  simp only [Finset.mem_insert, ← lookup_exact, insert, Map.lookup_update]
  by_cases he : query = key <;> simp [he]

theorem delete_exact (set : Map Key Unit) (key : Key) :
    elements (set.delete key) = set.elements.erase key := by
  ext query
  simp only [Finset.mem_erase, ← lookup_exact, Map.lookup_delete]
  by_cases he : query = key <;> simp [he]

theorem union_exact (left right : Map Key Unit) :
    elements (left.union right) = left.elements ∪ right.elements := by
  ext key
  simp only [Finset.mem_union, ← lookup_exact, Map.lookup_union]
  cases left.lookup key <;> cases right.lookup key <;> simp_all

theorem intersection_exact (left right : Map Key Unit) :
    elements (left.intersection right) = left.elements ∩ right.elements := by
  ext key
  simp only [Finset.mem_inter, ← lookup_exact, Map.lookup_intersection]
  cases left.lookup key <;> cases right.lookup key <;> simp_all

theorem disjoint_exact (left right : Map Key Unit) :
    left.disjoint right = true ↔ Disjoint left.elements right.elements := by
  rw [Finset.disjoint_iff_inter_eq_empty, ← intersection_exact]
  simp [disjoint, elements]

end Map

end RwLog.Optimized.GroundCanonicalMaps
