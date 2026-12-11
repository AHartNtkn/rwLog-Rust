import RwLog.Optimized.CanonicalMaps
import Init.Data.Ord.String

/-!
# Structural order on ground keys

The finite encodings use the open ground-term signature. The comparator
distinguishes symbols from applications and compares application children
in order. The relation agrees with the structural order used for natural
keys in `CanonicalMaps`.
-/

namespace RwLog.Optimized.GroundCanonicalMaps

open CanonicalMaps (Codec structuralLT)

def compareGround : GTerm → GTerm → Ordering
  | .var impossible, _ => impossible.elim
  | _, .var impossible => impossible.elim
  | .sym a, .sym b => compare a b
  | .sym _, .app _ _ => .lt
  | .app _ _, .sym _ => .gt
  | .app a b, .app c d =>
    match compareGround a c with
    | .eq => compareGround b d
    | order => order

private theorem compareSymbol_lt (a b : String) : compare a b = .lt ↔ a < b :=
  compareOfLessAndEq_eq_lt

private theorem compareSymbol_swap (a b : String) : (compare a b).swap = compare b a :=
  (show compare b a = (compare a b).swap from Std.OrientedOrd.eq_swap).symm

theorem compareGround_eq (a b : GTerm) : compareGround a b = .eq ↔ a = b := by
  induction a generalizing b with
  | var impossible => exact impossible.elim
  | sym s =>
    cases b with
    | var impossible => exact impossible.elim
    | sym t => simp [compareGround]
    | app x y => simp [compareGround]
  | app f x ihf ihx =>
    cases b with
    | var impossible => exact impossible.elim
    | sym t => simp [compareGround]
    | app g y =>
      have hcmp := ihf g
      cases h : compareGround f g <;>
        simp [compareGround, h, ihx, ← hcmp]

theorem compareGround_lt (a b : GTerm) :
    compareGround a b = .lt ↔ structuralLT a b = true := by
  induction a generalizing b with
  | var impossible => exact impossible.elim
  | sym s =>
    cases b with
    | var impossible => exact impossible.elim
    | sym t => simp [compareGround, compareSymbol_lt, structuralLT]
    | app x y => simp [compareGround, structuralLT]
  | app f x ihf ihx =>
    cases b with
    | var impossible => exact impossible.elim
    | sym t => simp [compareGround, structuralLT]
    | app g y =>
      have he := compareGround_eq f g
      cases h : compareGround f g <;>
        simp [compareGround, structuralLT, h, ← ihf g, ihx y, ← he]

theorem compareGround_swap (a b : GTerm) : (compareGround a b).swap = compareGround b a := by
  induction a generalizing b with
  | var impossible => exact impossible.elim
  | sym s =>
    cases b with
    | var impossible => exact impossible.elim
    | sym t => exact compareSymbol_swap s t
    | app x y => rfl
  | app f x ihf ihx =>
    cases b with
    | var impossible => exact impossible.elim
    | sym t => rfl
    | app g y =>
      have hh := ihf g
      cases h : compareGround f g <;> simp [compareGround, h, ← hh, ihx]

theorem compareGround_gt (a b : GTerm) :
    compareGround a b = .gt ↔ structuralLT b a = true := by
  rw [← compareGround_lt, ← compareGround_swap a b]
  cases compareGround a b <;> decide

theorem structuralLT_trans {a b c : GTerm} (hab : structuralLT a b = true)
    (hbc : structuralLT b c = true) : structuralLT a c = true := by
  induction a generalizing b c with
  | var impossible => exact impossible.elim
  | sym s =>
    cases b with
    | var impossible => exact impossible.elim
    | sym t =>
      cases c with
      | var impossible => exact impossible.elim
      | sym u =>
        simp only [structuralLT, decide_eq_true_eq] at hab hbc ⊢
        exact String.lt_trans hab hbc
      | app _ _ => rfl
    | app _ _ =>
      cases c with
      | var impossible => exact impossible.elim
      | sym _ => contradiction
      | app _ _ => rfl
  | app f x ihf ihx =>
    cases b with
    | var impossible => exact impossible.elim
    | sym _ => contradiction
    | app g y =>
      cases c with
      | var impossible => exact impossible.elim
      | sym _ => contradiction
      | app h z =>
        simp only [structuralLT, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hab hbc ⊢
        rcases hab with hf | ⟨rfl, hx⟩
        · rcases hbc with hg | ⟨rfl, _⟩
          · exact Or.inl (ihf hf hg)
          · exact Or.inl hf
        · rcases hbc with hg | ⟨rfl, hy⟩
          · exact Or.inl hg
          · exact Or.inr ⟨rfl, ihx hx hy⟩

/-- Comparison laws for merging sorted lists. -/
class KeyOrder (Key : Type) where
  compare : Key → Key → Ordering
  equal {a b : Key} : compare a b = .eq ↔ a = b
  greater {a b : Key} : compare a b = .gt ↔ compare b a = .lt
  trans {a b c : Key} : compare a b = .lt → compare b c = .lt → compare a c = .lt

instance : KeyOrder GTerm where
  compare := compareGround
  equal := compareGround_eq _ _
  greater := (compareGround_gt _ _).trans (compareGround_lt _ _).symm
  trans ha hb := (compareGround_lt _ _).2 (structuralLT_trans ((compareGround_lt _ _).1 ha)
    ((compareGround_lt _ _).1 hb))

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

/-- Retain every key. When both maps have a key, use the right value. -/
def union (left right : Map Key Value) : Map Key Value :=
  ⟨mergeRows .union left.rows right.rows, (merge_spec .union _ _ left.sorted right.sorted).sorted⟩

/-- Retain the shared keys and take their values from the right map. -/
def intersection (left right : Map Key Value) : Map Key Value :=
  ⟨mergeRows .intersection left.rows right.rows, (merge_spec .intersection _ _ left.sorted right.sorted).sorted⟩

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

private def binary (name : String) (left right : GTerm) : GTerm :=
  .app (.app (.sym name) left) right

section Codecs

variable {Value : Type}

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

private def listCodec (codec : Codec Value) : Codec (List Value) :=
  ⟨encodeList codec.encode, decodeList codec.decode, decodeList_encode codec, encodeList_decode codec⟩

private def checkedMap (codec : Codec (Entry Key Value)) : Codec (Map Key Value) where
  encode map := (listCodec codec).encode map.rows
  decode term := do
    let rows ← (listCodec codec).decode term
    if h : increasing rows = true then some ⟨rows, (increasing_iff rows).1 h⟩ else none
  roundtrip map := by
    obtain ⟨rows, ordered⟩ := map
    have hi := (increasing_iff rows).2 ordered
    simp [(listCodec codec).roundtrip, hi]
  exact_term := by
    intro term map h
    change (((listCodec codec).decode term).bind fun rows =>
      if hs : increasing rows = true then some (⟨rows, (increasing_iff rows).1 hs⟩ : Map Key Value)
      else none) = some map at h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨rows, hd, hm⟩ := h
    split at hm
    · cases hm
      exact (listCodec codec).exact_term hd
    · contradiction

end Codecs


private def encodePair (entry : Entry GTerm GTerm) : GTerm :=
  binary "pair" entry.1 entry.2

private def decodePair : GTerm → Option (Entry GTerm GTerm)
  | .app (.app (.sym name) key) value => if name = "pair" then some (key, value) else none
  | _ => none

private theorem encodePair_decode {term : GTerm} {entry : Entry GTerm GTerm}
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
          simp only [decodePair, ↓reduceIte, Option.some.injEq] at h
          rw [← h]
          rfl
        · simp [decodePair, hn] at h

private def pairCodec : Codec (Entry GTerm GTerm) where
  encode := encodePair
  decode := decodePair
  roundtrip := by rintro ⟨key, value⟩; rfl
  exact_term := encodePair_decode

def mapCodec : Codec (Map GTerm GTerm) := checkedMap pairCodec

abbrev KeySet := Map GTerm Unit

private def setEntryCodec : Codec (Entry GTerm Unit) where
  encode entry := entry.1
  decode term := some (term, ())
  roundtrip := by rintro ⟨key, ⟨⟩⟩; rfl
  exact_term := by
    intro term entry h
    exact (congrArg Prod.fst (Option.some.inj h)).symm

def setCodec : Codec KeySet := checkedMap setEntryCodec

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

namespace KeySet

def elements (set : KeySet) : Finset GTerm := (set.rows.map Prod.fst).toFinset

def contains (set : KeySet) (key : GTerm) : Bool := (set.lookup key).isSome

def insert (set : KeySet) (key : GTerm) : KeySet := set.update key ()

def disjoint (left right : KeySet) : Bool := (left.intersection right).rows.isEmpty

theorem lookup_exact (set : KeySet) (key : GTerm) : set.lookup key = some () ↔ key ∈ set.elements := by
  rw [Map.lookup_iff_mem, elements, List.mem_toFinset, List.mem_map]
  constructor
  · intro h
    exact ⟨(key, ()), h, rfl⟩
  · rintro ⟨⟨_, ⟨⟩⟩, h, rfl⟩
    exact h

theorem contains_exact (set : KeySet) (key : GTerm) : set.contains key = true ↔ key ∈ set.elements := by
  rw [← lookup_exact]
  unfold contains
  cases set.lookup key with
  | none => simp
  | some value => cases value; simp

theorem insert_exact (set : KeySet) (key : GTerm) : (set.insert key).elements = Insert.insert key set.elements := by
  ext query
  simp only [Finset.mem_insert, ← lookup_exact, insert, Map.lookup_update]
  by_cases he : query = key <;> simp [he]

theorem delete_exact (set : KeySet) (key : GTerm) :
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


theorem Map.structuralKeys_sorted {Value : Type} (map : Map GTerm Value) :
    (map.rows.map Prod.fst).Pairwise (fun a b => structuralLT a b = true) :=
  map.sorted.map _ (fun _ _ h => (compareGround_lt _ _).1 h)

private def applyKey {Container Result : Type} (codec : Codec Container)
    (operation : Container → GTerm → Result) (term key : GTerm) : Option Result :=
  (codec.decode term).map (fun items => operation items key)

private theorem applyKey_exact {Container Result : Type} (codec : Codec Container)
    (operation : Container → GTerm → Result) {term key : GTerm} {result : Result} :
    applyKey codec operation term key = some result ↔
      ∃ items, codec.encode items = term ∧ operation items key = result := by
  simp only [applyKey, Option.map_eq_some_iff, codec.decode_eq_some_iff]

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
      ∃ map, mapCodec.encode map = term ∧ map.lookup key = result :=
  applyKey_exact mapCodec Map.lookup

theorem update_exact {term key value out : GTerm} :
    update term key value = some out ↔
      ∃ map, mapCodec.encode map = term ∧
        mapCodec.encode (map.update key value) = out :=
  applyKey_exact mapCodec _

theorem delete_exact {term key out : GTerm} :
    delete term key = some out ↔
      ∃ map, mapCodec.encode map = term ∧
        mapCodec.encode (map.delete key) = out :=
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
      ∃ set, setCodec.encode set = term ∧ set.contains key = result :=
  applyKey_exact setCodec KeySet.contains

theorem insert_exact {term key out : GTerm} :
    insert term key = some out ↔
      ∃ set, setCodec.encode set = term ∧ setCodec.encode (set.insert key) = out :=
  applyKey_exact setCodec _

theorem delete_exact {term key out : GTerm} :
    delete term key = some out ↔
      ∃ set, setCodec.encode set = term ∧ setCodec.encode (set.delete key) = out :=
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


private def freshA : GTerm := .sym "fresh-key-amber"
private def freshB : GTerm := .sym "fresh-key-bronze"
private def appA : GTerm := .app (.sym "fresh-function") freshA
private def appB : GTerm := .app (.sym "fresh-function") freshB
private def nested : GTerm := .app appA (.sym "extra-argument")
private def arbitraryValue : GTerm := binary "pair" (.sym "payload") (binary "cons" freshB appA)

private def mapTerm := encodeList encodePair
private def leftMap := mapTerm [(freshA, .sym "alpha"), (appA, .sym "left"), (nested, .sym "nested")]
private def rightMap := mapTerm [(freshB, .sym "beta"), (appA, arbitraryValue), (appB, .sym "later")]

#guard decide (compareGround freshB appA = .lt)
#guard decide (compareGround appA appB = .lt)
#guard decide (compareGround appB nested = .lt)
#guard decide (SourceMap.lookup leftMap appA = some (some (.sym "left")))
#guard decide (SourceMap.lookup leftMap appB = some none)
#guard decide (SourceMap.union leftMap rightMap = some (mapTerm
  [(freshA, .sym "alpha"), (freshB, .sym "beta"), (appA, arbitraryValue),
    (appB, .sym "later"), (nested, .sym "nested")]))
#guard decide (SourceMap.intersection leftMap rightMap = some (mapTerm [(appA, arbitraryValue)]))
#guard decide (SourceMap.update rightMap appB arbitraryValue =
  some (mapTerm [(freshB, .sym "beta"), (appA, arbitraryValue), (appB, arbitraryValue)]))
#guard decide (SourceMap.delete leftMap appA =
  some (mapTerm [(freshA, .sym "alpha"), (nested, .sym "nested")]))
#guard decide (SourceMap.lookup (mapTerm [(appA, .sym "a"), (freshB, .sym "b")]) appA = none)
#guard decide (SourceMap.lookup (mapTerm [(appA, .sym "a"), (appA, .sym "b")]) appA = none)

private def setTerm := encodeList (fun key : GTerm => key)
private def leftSet := setTerm [freshA, appA, nested]
private def rightSet := setTerm [freshB, appA, appB]

#guard decide (SourceSet.contains leftSet nested = some true)
#guard decide (SourceSet.contains rightSet freshA = some false)
#guard decide (SourceSet.insert leftSet freshB = some (setTerm [freshA, freshB, appA, nested]))
#guard decide (SourceSet.delete leftSet appA = some (setTerm [freshA, nested]))
#guard decide (SourceSet.union leftSet rightSet = some (setTerm [freshA, freshB, appA, appB, nested]))
#guard decide (SourceSet.intersection leftSet rightSet = some (setTerm [appA]))
#guard decide (SourceSet.disjoint leftSet rightSet = some false)
#guard decide (SourceSet.disjoint leftSet (setTerm [freshB, appB]) = some true)
#guard decide (SourceSet.contains (setTerm [appA, freshA]) appA = none)
#guard decide (SourceSet.contains (setTerm [appA, appA]) appA = none)

end RwLog.Optimized.GroundCanonicalMaps
