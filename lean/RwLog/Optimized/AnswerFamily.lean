import RwLog.Optimized.FiniteFactors
import RwLog.Optimized.WordAutomata
import RwLog.Kernel.Span
import RwLog.SpanLayer.Bridge
import RwLog.Trusted.Runtime

/-!
# Exact answers in different representations

Spans retain their variables and source constraints. Ground rows contain
arbitrary source terms. A Boolean product has distinct coordinates on both
sides, encoded as words over the ranked constructors `nil/0`, `0/1`, and
`1/1`. The word decoder checks this encoding against the open signature.
An answer may combine different representations through an exact union.
-/

namespace RwLog.Optimized

inductive AnswerFamily where
  | span : Span → AnswerFamily
  | rows : List (GTerm × GTerm) → AnswerFamily
  | product : FiniteFactors Bool → FiniteFactors Bool → AnswerFamily
  | union : AnswerFamily → AnswerFamily → AnswerFamily

namespace AnswerFamily

abbrev GroundPair := GTerm × GTerm

open WordAutomata (encode decode)
open FiniteFactors (Accepts)

/-- The factor coordinates have a canonical, checked source encoding. -/
def WordIn (factors : FiniteFactors Bool) (term : GTerm) : Prop :=
  ∃ word, decode term = some word ∧ Accepts factors word

@[simp] theorem wordIn_encode {factors : FiniteFactors Bool} {word : List Bool} :
    WordIn factors (encode word) ↔ Accepts factors word := by
  simp [WordIn]

/-- All formats implement one relation in the source semantics. -/
def den (M : Interp) : AnswerFamily → PRel
  | .span s => s.denAt M
  | .rows entries => {p | p ∈ entries}
  | .product l r => {p | WordIn l p.1 ∧ WordIn r p.2}
  | .union a b => den M a ∪ den M b

def swap : AnswerFamily → AnswerFamily
  | .span s => .span s.swap
  | .rows entries => .rows (entries.map Prod.swap)
  | .product l r => .product r l
  | .union a b => .union a.swap b.swap

theorem den_swap (M : Interp) (a : AnswerFamily) : den M a.swap = (den M a).inv := by
  induction a with
  | span sp => exact (Answer.den_swap (A := Span) M sp)
  | rows rows =>
    ext ⟨l, r⟩
    change (l, r) ∈ rows.map Prod.swap ↔ (r, l) ∈ rows
    simp
  | product left right =>
    ext ⟨l, r⟩
    exact and_comm
  | union a b ha hb =>
    change den M a.swap ∪ den M b.swap = _
    rw [ha, hb]
    rfl

instance : Answer AnswerFamily where
  den := den
  swap := swap
  den_swap := den_swap

@[simp] theorem den_span (M : Interp) (s : Span) :
    Answer.den M (.span s : AnswerFamily) = Answer.den M s := rfl

@[simp] theorem den_union (M : Interp) (a b : AnswerFamily) :
    Answer.den M (.union a b : AnswerFamily) = Answer.den M a ∪ Answer.den M b := rfl

@[simp] theorem den_rows (M : Interp) (rows : List GroundPair) :
    Answer.den M (.rows rows : AnswerFamily) = {p | p ∈ rows} := rfl

@[simp] theorem den_product (M : Interp) (l r : FiniteFactors Bool) :
    Answer.den M (.product l r : AnswerFamily) = {p | WordIn l p.1 ∧ WordIn r p.2} := rfl

private def acceptsTuple : FiniteFactors Bool → List Bool → Bool
  | [], [] => true
  | factor :: rest, bit :: tail => factor.contains bit && acceptsTuple rest tail
  | _, _ => false

@[simp] private theorem acceptsTuple_eq_true (factors : FiniteFactors Bool) (word : List Bool) :
    acceptsTuple factors word = true ↔ Accepts factors word := by
  induction factors generalizing word with
  | nil => cases word <;> simp [acceptsTuple]
  | cons factor rest ih => cases word <;> simp [acceptsTuple, ih]

/-- Decide membership of a public term by decoding it and reading its factors. -/
def containsWord (factors : FiniteFactors Bool) (term : GTerm) : Bool :=
  match decode term with
  | none => false
  | some word => acceptsTuple factors word

@[simp] theorem containsWord_eq_true (factors : FiniteFactors Bool) (term : GTerm) :
    containsWord factors term = true ↔ WordIn factors term := by
  cases h : decode term <;> simp [containsWord, WordIn, h]

private def containsProduct (l r : FiniteFactors Bool) (p : GroundPair) : Bool :=
  containsWord l p.1 && containsWord r p.2

@[simp] private theorem containsProduct_eq_true (M : Interp) (l r : FiniteFactors Bool) (p : GroundPair) :
    containsProduct l r p = true ↔ p ∈ den M (.product l r) := by
  simp [containsProduct, den]

/-- Ground membership is executable for rows, products, and unions of those
formats. A span requires a source interpretation and an additional check. -/
def contains : AnswerFamily → GroundPair → Option Bool
  | .span _, _ => none
  | .rows entries, p => some (decide (p ∈ entries))
  | .product l r, p => some (containsProduct l r p)
  | .union a b, p => do
    let x ← a.contains p
    let y ← b.contains p
    return x || y

theorem contains_exact (M : Interp) {a : AnswerFamily} {p : GroundPair} {b : Bool}
    (h : a.contains p = some b) : b = true ↔ p ∈ Answer.den M a := by
  induction a generalizing b with
  | span s => simp [contains] at h
  | rows rows =>
    simp only [contains, Option.some.injEq] at h
    subst b
    simp
  | product l r =>
    simp only [contains, Option.some.injEq] at h
    subst b
    exact containsProduct_eq_true M l r p
  | union a c ha hc =>
    simp only [contains] at h
    cases ea : a.contains p <;> cases ec : c.contains p <;> simp [ea, ec] at h
    rename_i x y
    subst b
    simp [ha ea, hc ec]

/-- Filter only the supplied explicit rows. The factored representation
serves as a membership index and the Cartesian product is never expanded. -/
def meetProductRows (l r : FiniteFactors Bool) (rows : List GroundPair) : AnswerFamily :=
  .rows (rows.filter (containsProduct l r))

theorem meetProductRows_exact (M : Interp) (l r : FiniteFactors Bool) (rows : List GroundPair) :
    Answer.den M (meetProductRows l r rows) =
      Answer.den M (.product l r : AnswerFamily) ∩ Answer.den M (.rows rows : AnswerFamily) := by
  ext p
  simp [meetProductRows, containsProduct, and_comm]

private theorem accepts_singletons (word values : List Bool) :
    Accepts (word.map List.singleton) values ↔ values = word := by
  induction word generalizing values with
  | nil => simp
  | cons bit rest ih => cases values <;> simp [ih, List.singleton]

/-- Fix one public side of a product. A successful restriction keeps the
other side's factor list and replaces the fixed side with singleton factors. -/
def restrictProductInput (l r : FiniteFactors Bool) (term : GTerm) : AnswerFamily :=
  match decode term with
  | none => .rows []
  | some word =>
    if acceptsTuple l word then .product (word.map List.singleton) r else .rows []

theorem restrictProductInput_exact (M : Interp) (l r : FiniteFactors Bool) (term : GTerm) :
    Answer.den M (restrictProductInput l r term) =
      Answer.den M (.product l r : AnswerFamily) ∩ {p | p.1 = term} := by
  ext p
  change p ∈ den M (restrictProductInput l r term) ↔
    (WordIn l p.1 ∧ WordIn r p.2) ∧ p.1 = term
  cases h : decode term with
  | none =>
    constructor
    · simp [restrictProductInput, h, den]
    · rintro ⟨⟨hl, _⟩, e⟩
      rw [e] at hl
      simp [WordIn, h] at hl
  | some word =>
    cases hw : acceptsTuple l word with
    | false =>
      constructor
      · simp [restrictProductInput, h, hw, den]
      · rintro ⟨⟨hl, _⟩, e⟩
        have hyes := (containsWord_eq_true l term).2 (e ▸ hl)
        simp [containsWord, h, hw] at hyes
    | true =>
      have hterm := WordAutomata.encode_of_decode h
      have hwitness : WordIn l term := ⟨word, h, (acceptsTuple_eq_true _ _).1 hw⟩
      have hleft : WordIn (word.map List.singleton) p.1 ↔ p.1 = term := by
        simp only [WordIn, accepts_singletons]
        constructor
        · rintro ⟨_, hd, rfl⟩
          exact (WordAutomata.encode_of_decode hd).symm.trans hterm
        · intro he
          exact ⟨word, he.symm ▸ h, rfl⟩
      simp only [restrictProductInput, h, hw, ↓reduceIte, den, Set.mem_ofPred_eq, hleft]
      constructor
      · rintro ⟨he, hp⟩
        exact ⟨⟨he.symm ▸ hwitness, hp⟩, he⟩
      · rintro ⟨⟨_, hp⟩, he⟩
        exact ⟨he, hp⟩

/-- Restriction to an accepted input preserves the other side and stores
one value per fixed coordinate. -/
theorem restrictProductInput_accepted {l r : FiniteFactors Bool} {term : GTerm}
    (h : containsWord l term = true) :
    ∃ word, decode term = some word ∧
      restrictProductInput l r term = .product (word.map List.singleton) r ∧
      FiniteFactors.records (word.map List.singleton) = 2 * word.length := by
  obtain ⟨word, hd, hw⟩ := (containsWord_eq_true _ _).1 h
  refine ⟨word, hd, ?_, ?_⟩
  · simp [restrictProductInput, hd, (acceptsTuple_eq_true _ _).2 hw]
  · have hrecords := FiniteFactors.booleanProduct_restrict_records word
    rwa [FiniteFactors.booleanProduct_restrict_all] at hrecords

private theorem product_nonempty (M : Interp) (l r : FiniteFactors Bool) :
    (den M (.product l r)).Nonempty ↔ (FiniteFactors.isSat l && FiniteFactors.isSat r) = true := by
  rw [Bool.and_eq_true_iff, FiniteFactors.isSat_iff_exists, FiniteFactors.isSat_iff_exists]
  constructor
  · rintro ⟨⟨_, _⟩, ⟨a, _, ha⟩, ⟨b, _, hb⟩⟩
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨(encode a, encode b), wordIn_encode.2 ha, wordIn_encode.2 hb⟩

/-- Emptiness of rows and products is decided from their own representation. -/
def isEmpty : AnswerFamily → Option Bool
  | .span _ => none
  | .rows entries => some entries.isEmpty
  | .product l r => some (!(FiniteFactors.isSat l && FiniteFactors.isSat r))
  | .union a b => do
    let x ← a.isEmpty
    let y ← b.isEmpty
    return x && y

theorem isEmpty_exact (M : Interp) {a : AnswerFamily} {b : Bool} (h : a.isEmpty = some b) :
    b = true ↔ Answer.den M a = ∅ := by
  induction a generalizing b with
  | span s => simp [isEmpty] at h
  | rows xs =>
    simp only [isEmpty, Option.some.injEq] at h
    subst b
    cases xs with
    | nil => simp
    | cons row more =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, false_iff]
      exact Set.Nonempty.ne_empty ⟨row, List.mem_cons_self⟩
  | product l r =>
    simp only [isEmpty, Option.some.injEq] at h
    subst b
    change (!(FiniteFactors.isSat l && FiniteFactors.isSat r)) = true ↔ den M (.product l r) = ∅
    rw [← Set.not_nonempty_iff_eq_empty, product_nonempty]
    cases FiniteFactors.isSat l && FiniteFactors.isSat r <;> simp
  | union a c ha hc =>
    simp only [isEmpty] at h
    cases ea : a.isEmpty <;> cases ec : c.isEmpty <;> simp [ea, ec] at h
    subst b
    simp [ha ea, hc ec]

/-- Intersect aligned domains directly. Distinct arities have empty intersection. -/
def intersectFactors : FiniteFactors Bool → FiniteFactors Bool → Option (FiniteFactors Bool)
  | [], [] => some []
  | a :: as, b :: bs => (intersectFactors as bs).map (List.cons (a.filter b.contains))
  | _, _ => none

theorem intersectFactors_exact (a b : FiniteFactors Bool) (word : List Bool) :
    (∃ out, intersectFactors a b = some out ∧ Accepts out word) ↔
      Accepts a word ∧ Accepts b word := by
  induction a generalizing b word with
  | nil => cases b <;> cases word <;> simp [intersectFactors]
  | cons a as ih =>
    cases b with
    | nil => cases word <;> simp [intersectFactors]
    | cons b bs =>
      cases word with
      | nil => cases h : intersectFactors as bs <;> simp [intersectFactors, h]
      | cons bit tail =>
        simp only [intersectFactors, Option.map_eq_some_iff]
        constructor
        · rintro ⟨out, ⟨more, hm, rfl⟩, ho⟩
          obtain ⟨hp, htail⟩ := FiniteFactors.cons_accepts_cons.mp ho
          obtain ⟨ha, hb⟩ := List.mem_filter.mp hp
          obtain ⟨hat, hbt⟩ := (ih _ _).1 ⟨more, hm, htail⟩
          exact ⟨.cons ha hat, .cons (List.contains_iff_mem.1 hb) hbt⟩
        · rintro ⟨ha, hb⟩
          obtain ⟨hat, ha'⟩ := FiniteFactors.cons_accepts_cons.mp ha
          obtain ⟨hbt, hb'⟩ := FiniteFactors.cons_accepts_cons.mp hb
          obtain ⟨more, hm, ho⟩ := (ih _ _).2 ⟨ha', hb'⟩
          exact ⟨_, ⟨more, hm, rfl⟩, .cons (List.mem_filter.mpr ⟨hat, List.contains_iff_mem.2 hbt⟩) ho⟩

private theorem wordIn_intersectFactors (a b : FiniteFactors Bool) (term : GTerm) :
    (∃ out, intersectFactors a b = some out ∧ WordIn out term) ↔ WordIn a term ∧ WordIn b term := by
  constructor
  · rintro ⟨out, ho, word, hw, ha⟩
    obtain ⟨hl, hr⟩ := (intersectFactors_exact a b word).1 ⟨out, ho, ha⟩
    exact ⟨⟨word, hw, hl⟩, ⟨word, hw, hr⟩⟩
  · rintro ⟨⟨w, hw, ha⟩, ⟨v, hv, hb⟩⟩
    have he := Option.some.inj (hw.symm.trans hv)
    subst v
    obtain ⟨out, ho, hm⟩ := (intersectFactors_exact a b w).2 ⟨ha, hb⟩
    exact ⟨out, ho, w, hw, hm⟩

private def meetProducts (l r l' r' : FiniteFactors Bool) : AnswerFamily :=
  match intersectFactors l l', intersectFactors r r' with
  | some left, some right => .product left right
  | _, _ => .rows []

private theorem meetProducts_exact (M : Interp) (l r l' r' : FiniteFactors Bool) :
    den M (meetProducts l r l' r') = den M (.product l r) ∩ den M (.product l' r') := by
  ext ⟨x, y⟩
  have hl := wordIn_intersectFactors l l' x
  have hr := wordIn_intersectFactors r r' y
  change _ ↔ (WordIn l x ∧ WordIn r y) ∧ (WordIn l' x ∧ WordIn r' y)
  rw [and_and_and_comm, ← hl, ← hr]
  cases el : intersectFactors l l' <;> cases er : intersectFactors r r' <;>
    simp [meetProducts, el, er, den]

private def spanResult : Option Span → AnswerFamily
  | none => .rows []
  | some sp => .span sp

private theorem den_spanResult (M : Interp) (sp : Option Span) :
    den M (spanResult sp) = (Span.denO sp).at M := by
  cases sp with
  | none => ext p; simp [spanResult, den, Span.denO, GRel.at]
  | some s => exact Span.denAt_eq M s

private theorem at_meet (M : Interp) (a b : GRel) :
    (a.meet b).at M = a.at M ∩ b.at M := by
  ext ⟨l, r⟩
  constructor
  · rintro ⟨_, ⟨s, t, ha, hb, rfl⟩, h⟩
    exact ⟨⟨s, ha, (union_subset_iff_coe.1 h).1⟩, ⟨t, hb, (union_subset_iff_coe.1 h).2⟩⟩
  · rintro ⟨⟨s, ha, hs⟩, ⟨t, hb, ht⟩⟩
    exact ⟨s ∪ t, ⟨s, t, ha, hb, rfl⟩, union_subset_iff_coe.2 ⟨hs, ht⟩⟩

/-- Direct conjunction for spans, rows, and aligned products. Other shape
pairs require an additional checked operation before they can return an answer. -/
def meetChecked : AnswerFamily → AnswerFamily → Option AnswerFamily
  | .span a, .span b => some (spanResult (a.meet b))
  | .rows a, .rows b => some (.rows (a.filter fun p => decide (p ∈ b)))
  | .product l r, .rows entries | .rows entries, .product l r => some (meetProductRows l r entries)
  | .product l r, .product l' r' => some (meetProducts l r l' r')
  | _, _ => none

theorem meetChecked_exact (M : Interp) {a b out : AnswerFamily} (h : a.meetChecked b = some out) :
    Answer.den M out = Answer.den M a ∩ Answer.den M b := by
  change den M out = den M a ∩ den M b
  cases a <;> cases b <;> simp only [meetChecked, Option.some.injEq, reduceCtorEq] at h
  · subst out
    rw [den_spanResult, meet_den, at_meet]
    simp only [den, Span.denAt_eq]
  · subst out
    ext p
    simp [den]
  · subst out
    rw [Set.inter_comm]
    exact meetProductRows_exact _ _ _ _
  · subst out
    exact meetProductRows_exact _ _ _ _
  · subst out
    exact meetProducts_exact _ _ _ _ _

/-- Project each side of a product onto the selected coordinates. Discarded
coordinates still require witnesses. The result keeps only the selected factors. -/
def projectProduct (maskL maskR : List Bool) (l r : FiniteFactors Bool) : AnswerFamily :=
  match FiniteFactors.project maskL l, FiniteFactors.project maskR r with
  | some left, some right => .product left right
  | _, _ => .rows []

private theorem project_wordIn (mask : List Bool) (factors : FiniteFactors Bool) (term : GTerm) :
    (∃ out, FiniteFactors.project mask factors = some out ∧ WordIn out term) ↔
      ∃ word, Accepts factors word ∧ encode (FiniteFactors.select mask word) = term := by
  constructor
  · rintro ⟨out, ho, word, hd, hw⟩
    obtain ⟨input, hi, he⟩ := (FiniteFactors.project_exact mask factors word).1 ⟨out, ho, hw⟩
    exact ⟨input, hi, he ▸ WordAutomata.encode_of_decode hd⟩
  · rintro ⟨word, hw, he⟩
    obtain ⟨out, hor, ho⟩ := (FiniteFactors.project_exact mask factors
      (FiniteFactors.select mask word)).2 ⟨word, hw, rfl⟩
    exact ⟨out, hor, _, WordAutomata.decode_eq_some_iff.2 he, ho⟩

theorem projectProduct_exact (M : Interp) (maskL maskR : List Bool) (l r : FiniteFactors Bool) :
    Answer.den M (projectProduct maskL maskR l r) =
      {p | ∃ a b, Accepts l a ∧ Accepts r b ∧
        p = (encode (FiniteFactors.select maskL a), encode (FiniteFactors.select maskR b))} := by
  change den M _ = _
  ext ⟨x, y⟩
  have he : (∃ a b, Accepts l a ∧ Accepts r b ∧
        (x, y) = (encode (FiniteFactors.select maskL a), encode (FiniteFactors.select maskR b))) ↔
      (∃ a, Accepts l a ∧ encode (FiniteFactors.select maskL a) = x) ∧
      (∃ b, Accepts r b ∧ encode (FiniteFactors.select maskR b) = y) := by
    constructor
    · rintro ⟨a, b, ha, hb, e⟩
      exact ⟨⟨a, ha, (Prod.mk.inj e).1.symm⟩, ⟨b, hb, (Prod.mk.inj e).2.symm⟩⟩
    · rintro ⟨⟨a, ha, ea⟩, ⟨b, hb, eb⟩⟩
      exact ⟨a, b, ha, hb, Prod.ext ea.symm eb.symm⟩
  rw [Set.mem_ofPred_eq, he, ← project_wordIn, ← project_wordIn]
  cases hL : FiniteFactors.project maskL l <;> cases hR : FiniteFactors.project maskR r <;>
    simp [projectProduct, hL, hR, den]

theorem projectProduct_records_le {maskL maskR : List Bool} {l r x y : FiniteFactors Bool}
    (h : projectProduct maskL maskR l r = .product x y) :
    FiniteFactors.records x + FiniteFactors.records y ≤ FiniteFactors.records l + FiniteFactors.records r := by
  unfold projectProduct at h
  cases el : FiniteFactors.project maskL l <;> cases er : FiniteFactors.project maskR r <;> simp [el, er] at h
  obtain ⟨rfl, rfl⟩ := h
  exact Nat.add_le_add (FiniteFactors.records_project_le el) (FiniteFactors.records_project_le er)

private theorem at_comp (M : Interp) (a b : GRel) :
    (a.comp b).at M = (a.at M).comp (b.at M) := by
  ext ⟨l, r⟩
  constructor
  · rintro ⟨_, ⟨m, s, t, ha, hb, rfl⟩, h⟩
    exact ⟨m, ⟨s, ha, (union_subset_iff_coe.1 h).1⟩, ⟨t, hb, (union_subset_iff_coe.1 h).2⟩⟩
  · rintro ⟨m, ⟨s, ha, hs⟩, ⟨t, hb, ht⟩⟩
    exact ⟨s ∪ t, ⟨m, s, t, ha, hb, rfl⟩, union_subset_iff_coe.2 ⟨hs, ht⟩⟩

private def composeRows (a b : List GroundPair) : List GroundPair :=
  a.flatMap fun p => b.filterMap fun q => if p.2 = q.1 then some (p.1, q.2) else none

private theorem composeRows_exact (M : Interp) (a b : List GroundPair) :
    den M (.rows (composeRows a b)) = (den M (.rows a)).comp (den M (.rows b)) := by
  ext ⟨l, r⟩
  change (l, r) ∈ composeRows a b ↔ ∃ m, (l, m) ∈ a ∧ (m, r) ∈ b
  simp only [composeRows, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨⟨x, y⟩, ha, ⟨u, v⟩, hb, he⟩
    split at he
    · rename_i hm
      simp only [Prod.mk.injEq, Option.some.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      change y = u at hm
      subst u
      exact ⟨y, ha, hb⟩
    · cases he
  · rintro ⟨m, ha, hb⟩
    exact ⟨(l, m), ha, (m, r), hb, by simp⟩

private theorem overlap_exact (a b : FiniteFactors Bool) :
    (intersectFactors a b).any FiniteFactors.isSat = true ↔ ∃ t, WordIn a t ∧ WordIn b t := by
  cases he : intersectFactors a b with
  | none =>
    constructor
    · simp
    · rintro ⟨t, ha, hb⟩
      obtain ⟨_, h, _⟩ := (wordIn_intersectFactors a b t).2 ⟨ha, hb⟩
      rw [he] at h
      cases h
  | some fs =>
    simp only [Option.any_some, FiniteFactors.isSat_iff_exists]
    constructor
    · rintro ⟨word, hw⟩
      exact ⟨encode word, (wordIn_intersectFactors a b _).1 ⟨fs, he, wordIn_encode.2 hw⟩⟩
    · rintro ⟨t, ha, hb⟩
      obtain ⟨other, ho, word, _, hw⟩ := (wordIn_intersectFactors a b t).2 ⟨ha, hb⟩
      rw [he, Option.some.injEq] at ho
      exact ⟨word, ho.symm ▸ hw⟩

private def composeProducts (l r l' r' : FiniteFactors Bool) : AnswerFamily :=
  if (intersectFactors r l').any FiniteFactors.isSat then .product l r' else .rows []

private theorem composeProducts_exact (M : Interp) (l r l' r' : FiniteFactors Bool) :
    den M (composeProducts l r l' r') = (den M (.product l r)).comp (den M (.product l' r')) := by
  ext ⟨x, y⟩
  change _ ↔ ∃ m, (WordIn l x ∧ WordIn r m) ∧ (WordIn l' m ∧ WordIn r' y)
  by_cases hs : (intersectFactors r l').any FiniteFactors.isSat = true
  · obtain ⟨m, hr, hl'⟩ := (overlap_exact r l').1 hs
    simp only [composeProducts, hs, ↓reduceIte, den, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hl, hr'⟩ => ⟨m, ⟨hl, hr⟩, ⟨hl', hr'⟩⟩,
      fun ⟨_, ⟨hl, _⟩, ⟨_, hr'⟩⟩ => ⟨hl, hr'⟩⟩
  · rw [composeProducts, ite_eq_right hs]
    simp only [den, Set.mem_ofPred_eq, List.not_mem_nil, false_iff]
    exact fun ⟨m, ⟨_, hr⟩, ⟨hl', _⟩⟩ => hs ((overlap_exact r l').2 ⟨m, hr, hl'⟩)

/-- Exact joins within each of the span, row, and product formats. A product
join checks the overlap of its two middle factor lists without enumerating them. -/
def composeChecked : AnswerFamily → AnswerFamily → Option AnswerFamily
  | .span a, .span b => some (spanResult (a.compose b))
  | .rows a, .rows b => some (.rows (composeRows a b))
  | .product l r, .product l' r' => some (composeProducts l r l' r')
  | _, _ => none

theorem composeChecked_exact (M : Interp) {a b out : AnswerFamily} (h : a.composeChecked b = some out) :
    Answer.den M out = (Answer.den M a).comp (Answer.den M b) := by
  change den M out = (den M a).comp (den M b)
  cases a <;> cases b <;> simp only [composeChecked, Option.some.injEq, reduceCtorEq] at h
  · subst out
    rw [den_spanResult, compose_den, at_comp]
    simp only [den, Span.denAt_eq]
  · subst out
    exact composeRows_exact _ _ _
  · subst out
    exact composeProducts_exact _ _ _ _ _

/-- A span report has the same observable union when lifted into exact families. -/
theorem spanReport_exact (M : Interp) (report : List Span) :
    (⋃ a ∈ report.map AnswerFamily.span, Answer.den M a) = ⋃ s ∈ report, Answer.den M s := by
  ext p
  simp only [Set.mem_iUnion, List.mem_map, exists_prop]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, hp⟩
    exact ⟨s, hs, hp⟩
  · rintro ⟨s, hs, hp⟩
    exact ⟨.span s, ⟨s, hs, rfl⟩, hp⟩

end AnswerFamily

end RwLog.Optimized
