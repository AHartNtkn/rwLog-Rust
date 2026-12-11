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

open CanonicalMaps (Codec binary structuralLT)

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

instance : KeyOrder GTerm where
  compare := compareGround
  equal := compareGround_eq _ _
  greater := (compareGround_gt _ _).trans (compareGround_lt _ _).symm
  trans ha hb := (compareGround_lt _ _).2 (structuralLT_trans ((compareGround_lt _ _).1 ha)
    ((compareGround_lt _ _).1 hb))

def mapCodec : Codec (Map GTerm GTerm) := Map.codec Codec.ground.pair

abbrev KeySet := Map GTerm Unit

def setCodec : Codec KeySet := Map.codec Codec.ground.member

namespace KeySet

abbrev elements (set : KeySet) : Finset GTerm := Map.elements set

abbrev contains (set : KeySet) (key : GTerm) : Bool := Map.contains set key

abbrev insert (set : KeySet) (key : GTerm) : KeySet := Map.insert set key

abbrev disjoint (left right : KeySet) : Bool := Map.disjoint left right

theorem lookup_exact (set : KeySet) (key : GTerm) : set.lookup key = some () ↔ key ∈ set.elements :=
  Map.lookup_exact set key

theorem contains_exact (set : KeySet) (key : GTerm) : set.contains key = true ↔ key ∈ set.elements :=
  Map.contains_exact set key

theorem insert_exact (set : KeySet) (key : GTerm) :
    (set.insert key).elements = Insert.insert key set.elements :=
  Map.insert_exact set key

theorem delete_exact (set : KeySet) (key : GTerm) :
    elements (set.delete key) = set.elements.erase key :=
  Map.delete_exact set key

theorem union_exact (left right : KeySet) :
    elements (left.union right) = left.elements ∪ right.elements :=
  Map.union_exact left right

theorem intersection_exact (left right : KeySet) :
    elements (left.intersection right) = left.elements ∩ right.elements :=
  Map.intersection_exact left right

theorem disjoint_exact (left right : KeySet) :
    left.disjoint right = true ↔ Disjoint left.elements right.elements :=
  Map.disjoint_exact left right

end KeySet

theorem Map.structuralKeys_sorted {Value : Type} (map : Map GTerm Value) :
    (map.rows.map Prod.fst).Pairwise (fun a b => structuralLT a b = true) :=
  map.sorted.map _ (fun _ _ h => (compareGround_lt _ _).1 h)

private def applyKey {Container Result : Type} (codec : Codec Container)
    (operation : Container → GTerm → Result) (term key : GTerm) : Option Result :=
  Codec.onKey codec Codec.ground operation term key

private theorem applyKey_exact {Container Result : Type} (codec : Codec Container)
    (operation : Container → GTerm → Result) {term key : GTerm} {result : Result} :
    applyKey codec operation term key = some result ↔
      ∃ items, codec.encode items = term ∧ operation items key = result := by
  simp [applyKey, Codec.onKey, Codec.ground, Option.bind_eq_some_iff, codec.decode_eq_some_iff]

namespace SourceMap

/-- A valid map and key with no binding return `some none`. -/
def lookup (term key : GTerm) : Option (Option GTerm) := applyKey mapCodec Map.lookup term key

def update (term key value : GTerm) : Option GTerm :=
  applyKey mapCodec (fun map index => mapCodec.encode (map.update index value)) term key

def delete (term key : GTerm) : Option GTerm :=
  applyKey mapCodec (fun map index => mapCodec.encode (map.delete index)) term key

def union (left right : GTerm) : Option GTerm :=
  Codec.onPair mapCodec (fun lhs rhs => mapCodec.encode (lhs.union rhs)) left right

def intersection (left right : GTerm) : Option GTerm :=
  Codec.onPair mapCodec (fun lhs rhs => mapCodec.encode (lhs.intersection rhs)) left right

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
  Codec.onPair_exact mapCodec _

theorem intersection_exact {left right out : GTerm} :
    intersection left right = some out ↔
      ∃ lhs rhs, mapCodec.encode lhs = left ∧ mapCodec.encode rhs = right ∧
        mapCodec.encode (lhs.intersection rhs) = out :=
  Codec.onPair_exact mapCodec _

end SourceMap

namespace SourceSet

def contains (term key : GTerm) : Option Bool := applyKey setCodec KeySet.contains term key

def insert (term key : GTerm) : Option GTerm :=
  applyKey setCodec (fun set index => setCodec.encode (set.insert index)) term key

def delete (term key : GTerm) : Option GTerm :=
  applyKey setCodec (fun set index => setCodec.encode (set.delete index)) term key

def union (left right : GTerm) : Option GTerm :=
  Codec.onPair setCodec (fun lhs rhs => setCodec.encode (lhs.union rhs)) left right

def intersection (left right : GTerm) : Option GTerm :=
  Codec.onPair setCodec (fun lhs rhs => setCodec.encode (lhs.intersection rhs)) left right

def disjoint (left right : GTerm) : Option Bool :=
  Codec.onPair setCodec KeySet.disjoint left right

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


private def freshA : GTerm := .sym "fresh-key-amber"
private def freshB : GTerm := .sym "fresh-key-bronze"
private def appA : GTerm := .app (.sym "fresh-function") freshA
private def appB : GTerm := .app (.sym "fresh-function") freshB
private def nested : GTerm := .app appA (.sym "extra-argument")
private def arbitraryValue : GTerm := binary "pair" (.sym "payload") (binary "cons" freshB appA)

private def mapTerm := Codec.ground.pair.list.encode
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

private def setTerm := Codec.ground.list.encode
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
