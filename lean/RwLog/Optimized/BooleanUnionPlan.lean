import RwLog.Optimized.FiniteProductPlan
import RwLog.SpanLayer.Sorts

/-!
# Boolean products from source unions

A tuple coordinate is restricted by endpoint patterns with bit literals.
The union of its two literal branches allows both bits. Taking the meet of
these independent conditions yields the complete Cartesian product. Every
span has an empty constraint store.
-/

namespace RwLog.Optimized.BooleanUnionPlan

open FiniteProductPlan (Plan Slot)
open FiniteSource (bitTerm resultPattern pairOf)

def coordinatePattern (pin : Option (Nat × Bool)) (j : Nat) : Pat :=
  match pin with
  | none => .var j
  | some (i, bit) => if j = i then .sym (if bit then "bit1" else "bit0") else .var j

/-- A tuple-to-unit span with an optional literal at one coordinate. -/
def tupleSpan (width : Nat) (pin : Option (Nat × Bool)) : Span :=
  ⟨Term.mk "bool_tuple" ((List.range width).map (coordinatePattern pin)), resultPattern, []⟩

/-- Append the last coordinate of either endpoint pattern. -/
theorem tupleSpan_succ (width : Nat) (pin : Option (Nat × Bool)) :
    (tupleSpan (width + 1) pin).l = .app (tupleSpan width pin).l (coordinatePattern pin width) := by
  simp [tupleSpan, Term.mk, List.range_succ, List.foldl_append]

@[simp] theorem tupleSpan_wildcard (width : Nat) :
    (tupleSpan width none).l = FiniteSource.tuplePattern width := rfl

/-- The ground tuple family, using the same endpoint convention as the
finite Boolean decoder. -/
def tuplePair (terms : List GTerm) : GTerm × GTerm := (Term.mk "bool_tuple" terms, .sym "unit")

theorem tuplePair_injective : Function.Injective tuplePair := by
  intro xs ys h
  exact (Term.mk_inj (congrArg Prod.fst h)).2

private def coordinateValue (pin : Option (Nat × Bool)) (σ : Nat → GTerm) (j : Nat) : GTerm :=
  match pin with
  | none => σ j
  | some (i, bit) => if j = i then bitTerm bit else σ j

private theorem coordinate_bind (pin : Option (Nat × Bool)) (σ : Nat → GTerm) (j : Nat) :
    (coordinatePattern pin j).bind σ = coordinateValue pin σ j := by
  cases pin with
  | none => rfl
  | some pin =>
    rcases pin with ⟨i, bit⟩
    by_cases h : j = i
    · cases bit <;> simp [coordinatePattern, coordinateValue, h, bitTerm, Term.bind_sym]
    · simp [coordinatePattern, coordinateValue, h, Term.bind_var]

private theorem bind_fold_app (terms : List Pat) (start : Pat) (σ : Nat → GTerm) :
    (terms.foldl Term.app start).bind σ =
      (terms.map (Term.bind σ)).foldl Term.app (start.bind σ) := by
  induction terms generalizing start with
  | nil => rfl
  | cons t ts ih => simp [List.foldl_cons, ih]

private theorem tupleSpan_bind (n : Nat) (pin : Option (Nat × Bool)) (σ : Nat → GTerm) :
    (tupleSpan n pin).l.bind σ = (tuplePair ((List.range n).map (coordinateValue pin σ))).1 := by
  simp only [tupleSpan, tuplePair, Term.mk, bind_fold_app, List.map_map, Function.comp_def,
    coordinate_bind, Term.bind_sym]

/-- The optional endpoint literal constrains one coordinate of the ground tuple. -/
def Matches (pin : Option (Nat × Bool)) (terms : List GTerm) : Prop :=
  match pin with
  | none => True
  | some (i, bit) => terms[i]? = some (bitTerm bit)

private theorem mapped_matches (n : Nat) (pin : Option (Nat × Bool)) (σ : Nat → GTerm)
    (h : ∀ i bit, pin = some (i, bit) → i < n) :
    Matches pin ((List.range n).map (coordinateValue pin σ)) := by
  cases pin with
  | none => trivial
  | some pin =>
    obtain ⟨i, bit⟩ := pin
    have hi := h i bit rfl
    simp [Matches, coordinateValue, List.getElem?_range hi]

private theorem map_coordinate_of_matches {n : Nat} {pin : Option (Nat × Bool)} {terms : List GTerm}
    (hlen : terms.length = n) (hm : Matches pin terms) :
    (List.range n).map (coordinateValue pin (fun i => terms[i]?.getD (bitTerm false))) = terms := by
  apply List.ext_getElem (by simp [hlen])
  intro i hleft hright
  have hi : i < n := by omega
  simp only [List.getElem_map, List.getElem_range]
  cases pin with
  | none => simp [coordinateValue, List.getElem?_eq_getElem hright]
  | some pin =>
    obtain ⟨j, bit⟩ := pin
    by_cases he : i = j
    · subst j
      have hv : terms[i] = bitTerm bit := by
        simpa only [Matches, List.getElem?_eq_getElem hright, Option.some.injEq] using hm
      simp [coordinateValue, hv]
    · simp [coordinateValue, he, List.getElem?_eq_getElem hright]

/-- The span denotes exactly the tuples of its declared width with the
optional endpoint literal. Its meaning is independent of source sorts. -/
theorem tupleSpan_exact (P : Program) (n : Nat) (pin : Option (Nat × Bool))
    (h : ∀ i bit, pin = some (i, bit) → i < n) (p : GTerm × GTerm) :
    p ∈ P.pairs (.span (tupleSpan n pin)) ↔
      ∃ terms : List GTerm, terms.length = n ∧ Matches pin terms ∧ tuplePair terms = p := by
  constructor
  · rintro ⟨σ, hl, hr, _⟩
    refine ⟨(List.range n).map (coordinateValue pin σ), by simp, mapped_matches _ _ _ h, ?_⟩
    apply Prod.ext
    · rw [hl, tupleSpan_bind]
    · rw [hr]
      rfl
  · rintro ⟨terms, hlen, hm, rfl⟩
    let σ (i : Nat) := terms[i]?.getD (bitTerm false)
    refine ⟨σ, ?_, rfl, by simp [tupleSpan]⟩
    rw [tupleSpan_bind, map_coordinate_of_matches hlen hm]

/-- The source condition for one coordinate. Distinct pins in a meet give
an empty factor. Every condition uses only ordinary first-order spans. -/
def coordinate (width index : Nat) : Slot → Rel
  | .free => .or (.span (tupleSpan width (some (index, false)))) (.span (tupleSpan width (some (index, true))))
  | .fixed value => .span (tupleSpan width (some (index, value)))
  | .conflict => .and (.span (tupleSpan width (some (index, false)))) (.span (tupleSpan width (some (index, true))))

/-- An ordered list of factors, expressed as a meet of source conditions
ending at the wildcard tuple shape. -/
def fromSlotsAt (width index : Nat) : List Slot → Rel
  | [] => .span (tupleSpan width none)
  | slot :: slots => .and (coordinate width index slot) (fromSlotsAt width (index + 1) slots)

def fromSlots (slots : List Slot) : Rel := fromSlotsAt slots.length 0 slots

private def readSlot (width index : Nat) (q : Rel) : Option Slot :=
  if q = coordinate width index .free then some .free
  else if q = coordinate width index (.fixed false) then some (.fixed false)
  else if q = coordinate width index (.fixed true) then some (.fixed true)
  else if q = coordinate width index .conflict then some .conflict else none

private theorem readSlot_correct {n i : Nat} {q : Rel} {slot : Slot} (h : readSlot n i q = some slot) :
    q = coordinate n i slot := by
  unfold readSlot at h
  split at h
  · cases h
    assumption
  · split at h
    · cases h
      assumption
    · split at h
      · cases h
        assumption
      · split at h
        · cases h
          assumption
        · contradiction

private def readSlots (width index : Nat) : Nat → Rel → Option (List Slot)
  | 0, q => if q = .span (tupleSpan width none) then some [] else none
  | remaining + 1, .and first rest => do
    let slot ← readSlot width index first
    let slots ← readSlots width (index + 1) remaining rest
    some (slot :: slots)
  | _ + 1, _ => none

private theorem readSlots_correct {n i k : Nat} {q : Rel} {slots : List Slot}
    (h : readSlots n i k q = some slots) : q = fromSlotsAt n i slots ∧ slots.length = k := by
  induction k generalizing i q slots with
  | zero =>
    unfold readSlots at h
    split at h
    · cases h
      exact ⟨by assumption, rfl⟩
    · contradiction
  | succ k ih =>
    cases q with
    | span _ | zero | or _ _ | seq _ _ | conv _ | call _ => simp [readSlots] at h
    | and left right =>
      cases hf : readSlot n i left with
      | none => simp [readSlots, hf] at h
      | some slot =>
        cases ht : readSlots n (i + 1) k right with
        | none => simp [readSlots, hf, ht] at h
        | some rest =>
          have he : slot :: rest = slots := by simpa [readSlots, hf, ht] using h
          subst slots
          obtain ⟨hr, hl⟩ := ih ht
          exact ⟨by rw [readSlot_correct hf, hr]; rfl, by simp [hl]⟩

/-- Store the coordinate conditions in index order. -/
def planOf (slots : List Slot) : Plan slots.length := ⟨slots.toArray, by simp⟩

/-- The native factor descriptions are exactly the ordered source slots. -/
theorem factors_planOf (slots : List Slot) : FiniteProductPlan.factors (planOf slots) = slots.map Slot.factor := by
  apply List.ext_getElem (by simp)
  intro i hleft hright
  simp [FiniteProductPlan.factors, planOf, Vector.get]

/-- Recognize the independent source shape and retain one slot per coordinate. -/
def compile (width : Nat) (q : Rel) : Option (Plan width) := do
  let slots ← readSlots width 0 width q
  if h : slots.length = width then some ((planOf slots).cast h) else none

private def Allows (slot : Slot) (term : Option GTerm) : Prop :=
  ∃ bit ∈ slot.factor, term = some (bitTerm bit)

private theorem literal_at_tuple (P : Program) (width index : Nat) (bit : Bool)
    (hi : index < width) {terms : List GTerm} (ht : terms.length = width) :
    tuplePair terms ∈ P.pairs (.span (tupleSpan width (some (index, bit)))) ↔
      terms[index]? = some (bitTerm bit) := by
  rw [tupleSpan_exact P _ _ (by intro i b h; cases h; exact hi)]
  constructor
  · rintro ⟨xs, _, hp, he⟩
    simpa only [tuplePair_injective he, Matches] using hp
  · intro he
    exact ⟨terms, ht, he, rfl⟩

private theorem coordinate_at_tuple (P : Program) (n index : Nat) (slot : Slot)
    (hi : index < n) {terms : List GTerm} (ht : terms.length = n) :
    tuplePair terms ∈ P.pairs (coordinate n index slot) ↔ Allows slot terms[index]? := by
  have hf := literal_at_tuple P n index false hi ht
  have ht' := literal_at_tuple P n index true hi ht
  cases slot with
  | free =>
    change (tuplePair terms ∈ P.pairs (.span (tupleSpan n (some (index, false)))) ∨
      tuplePair terms ∈ P.pairs (.span (tupleSpan n (some (index, true))))) ↔ Allows .free terms[index]?
    rw [hf, ht']
    constructor
    · rintro (h | h)
      · exact ⟨false, by simp [Slot.factor], h⟩
      · exact ⟨true, by simp [Slot.factor], h⟩
    · rintro ⟨bit, _, h⟩
      cases bit
      · exact Or.inl h
      · exact Or.inr h
  | fixed bit =>
    change tuplePair terms ∈ P.pairs (.span (tupleSpan n (some (index, bit)))) ↔ _
    rw [literal_at_tuple P n index bit hi ht]
    simp [Allows, Slot.factor]
  | conflict =>
    change (tuplePair terms ∈ P.pairs (.span (tupleSpan n (some (index, false)))) ∧
      tuplePair terms ∈ P.pairs (.span (tupleSpan n (some (index, true))))) ↔ Allows .conflict terms[index]?
    rw [hf, ht']
    simp only [Allows, Slot.factor, List.not_mem_nil, false_and, exists_const, iff_false]
    rintro ⟨h1, h2⟩
    rw [h1] at h2
    contradiction

private def AllowsFrom (start : Nat) (slots : List Slot) (terms : List GTerm) : Prop :=
  ∀ offset slot, slots[offset]? = some slot → Allows slot terms[start + offset]?

private theorem allows_from_cons (start : Nat) (slot : Slot) (rest : List Slot) (terms : List GTerm) :
    AllowsFrom start (slot :: rest) terms ↔ Allows slot terms[start]? ∧ AllowsFrom (start + 1) rest terms := by
  constructor
  · intro h
    refine ⟨h 0 slot rfl, fun offset next hs => ?_⟩
    have hn := h (offset + 1) next hs
    simpa only [show start + (offset + 1) = (start + 1) + offset by omega] using hn
  · rintro ⟨h, hr⟩ offset next hs
    cases offset with
    | zero => cases hs; exact h
    | succ offset =>
      have hn := hr offset next hs
      simpa only [show (start + 1) + offset = start + (offset + 1) by omega] using hn

private theorem fromSlots_shape (P : Program) (n start : Nat) (slots : List Slot)
    {p : GTerm × GTerm} (h : p ∈ P.pairs (fromSlotsAt n start slots)) :
    ∃ terms : List GTerm, terms.length = n ∧ tuplePair terms = p := by
  induction slots generalizing start with
  | nil =>
    obtain ⟨terms, hlen, _, hpair⟩ := (tupleSpan_exact P n none (by simp) p).mp h
    exact ⟨terms, hlen, hpair⟩
  | cons slot slots ih =>
    exact ih (start + 1) h.2

private theorem fromSlots_at_tuple (P : Program) (n start : Nat) (slots : List Slot)
    {terms : List GTerm} (ht : terms.length = n) (hwidth : start + slots.length ≤ n) :
    tuplePair terms ∈ P.pairs (fromSlotsAt n start slots) ↔ AllowsFrom start slots terms := by
  induction slots generalizing start with
  | nil =>
    constructor
    · intro _ offset slot h
      simp at h
    · intro _
      exact (tupleSpan_exact P n none (by simp) _).mpr ⟨terms, ht, trivial, rfl⟩
  | cons slot rest ih =>
    change (tuplePair terms ∈ P.pairs (coordinate n start slot) ∧
      tuplePair terms ∈ P.pairs (fromSlotsAt n (start + 1) rest)) ↔ AllowsFrom start (slot :: rest) terms
    have hlt : start < n := by simp at hwidth; omega
    have hrs : start + 1 + rest.length ≤ n := by simp at hwidth; omega
    rw [coordinate_at_tuple P n start slot hlt ht, ih (start + 1) hrs, allows_from_cons]

private theorem vector_slot {slots : List Slot} {n : Nat} (h : slots.length = n) (i : Fin n) :
    slots[i.val]? = some (((planOf slots).cast h).get i) := by
  subst n
  simp [planOf, Vector.get]

private theorem vector_ground (P : Program) {n : Nat} (slots : List Slot) (hlen : slots.length = n) :
    P.pairs (fromSlotsAt n 0 slots) = FiniteProductPlan.pairs ((planOf slots).cast hlen) := by
  let plan : Plan n := (planOf slots).cast hlen
  have hindex (i : Fin n) : slots[i.val]? = some (plan.get i) := vector_slot hlen i
  have hlim : 0 + slots.length ≤ n := by omega
  ext p
  constructor
  · intro hp
    obtain ⟨terms, ht, rfl⟩ := fromSlots_shape P n 0 slots hp
    have h := (fromSlots_at_tuple P n 0 slots ht hlim).mp hp
    let values (i : Fin n) := decide (terms[i.val]? = some (bitTerm true))
    have hvalues (i : Fin n) : values i ∈ (plan.get i).factor ∧ terms[i.val]? = some (bitTerm (values i)) := by
      obtain ⟨b, hb, he⟩ := h i.val (plan.get i) (hindex i)
      have he' : terms[i.val]? = some (bitTerm b) := by simpa using he
      have hv : values i = b := by
        simp only [values, he']
        cases b <;> decide
      rw [hv]
      exact ⟨hb, he'⟩
    have same : List.ofFn (fun i => bitTerm (values i)) = terms := by
      apply List.ext_getElem (by simp [ht])
      intro i hi hj
      have hw : i < n := by simpa only [List.length_ofFn] using hi
      have he := (hvalues ⟨i, hw⟩).2
      rw [List.getElem?_eq_getElem hj, Option.some.injEq] at he
      simpa only [List.getElem_ofFn] using he.symm
    exact ⟨values, fun i => (hvalues i).1, congrArg tuplePair same⟩
  · rintro ⟨values, hv, rfl⟩
    let terms := List.ofFn (fun i => bitTerm (values i))
    change tuplePair terms ∈ P.pairs (fromSlotsAt n 0 slots)
    apply (fromSlots_at_tuple P n 0 slots (List.length_ofFn) hlim).mpr
    intro offset slot hs
    have hb := (List.getElem?_eq_some_iff.mp hs).1
    let i : Fin n := ⟨offset, hlen ▸ hb⟩
    have he : slot = plan.get i := Option.some.inj (hs.symm.trans (hindex i))
    subst slot
    refine ⟨values i, hv i, ?_⟩
    rw [Nat.zero_add]
    change (List.ofFn (fun j => bitTerm (values j)))[offset]? = some (bitTerm (values i))
    simp [i, show offset < n by omega]

/-- Every completed product is exact for the unbounded source semantics. -/
theorem compile_correct (P : Program) {n : Nat} {q : Rel} {plan : Plan n}
    (h : compile n q = some plan) : FiniteProductPlan.pairs plan = P.pairs q := by
  unfold compile at h
  cases hc : readSlots n 0 n q with
  | none => simp [hc] at h
  | some slots =>
    obtain ⟨hq, hw⟩ := readSlots_correct hc
    have he : (planOf slots).cast hw = plan := by simpa [hc, hw] using h
    rw [← he, hq, vector_ground P slots hw]

/-- The certified domain bounds every result of the original source query. -/
theorem compile_covered (P : Program) {n : Nat} {q : Rel} {plan : Plan n}
    (h : compile n q = some plan) : P.pairs q ⊆ FiniteSource.Domain n := by
  rw [← compile_correct P h]
  rintro p ⟨values, _, rfl⟩
  exact ⟨values, rfl⟩

/-- Witness or refutation transfer for the exact product. -/
theorem compile_witness (P : Program) {n : Nat} {q : Rel} {plan : Plan n}
    (h : compile n q = some plan) :
    (FiniteProductPlan.witness plan).2 ≤ n ∧
      match (FiniteProductPlan.witness plan).1 with
      | none => P.pairs q = ∅
      | some p => p ∈ P.pairs q ∧ (FiniteProductPlan.witness plan).2 = n := by
  rw [← compile_correct P h]
  exact FiniteProductPlan.witness_exact plan

private theorem opposite_spans_distinct {n i : Nat} (hi : i < n) :
    tupleSpan n (some (i, false)) ≠ tupleSpan n (some (i, true)) := by
  intro he
  have hm := (Term.mk_inj (congrArg Span.l he)).2
  have hcoord := congrArg (fun xs : List Pat => xs[i]?) hm
  simp [coordinatePattern, List.getElem?_range hi] at hcoord

private theorem readSlot_coordinate {n i : Nat} (hi : i < n) (slot : Slot) :
    readSlot n i (coordinate n i slot) = some slot := by
  cases slot with
  | free => simp [readSlot]
  | conflict => simp [readSlot, coordinate]
  | fixed bit =>
    cases bit
    · simp [readSlot, coordinate]
    · simp [readSlot, coordinate, (opposite_spans_distinct hi).symm]

private theorem readSlots_fromSlots (n start : Nat) (slots : List Slot) (h : start + slots.length ≤ n) :
    readSlots n start slots.length (fromSlotsAt n start slots) = some slots := by
  induction slots generalizing start with
  | nil => simp [readSlots, fromSlotsAt]
  | cons slot rest ih =>
    have hi : start < n := by simp at h; omega
    have ht : start + 1 + rest.length ≤ n := by simp at h; omega
    simp [readSlots, fromSlotsAt, readSlot_coordinate hi, ih _ ht]

/-- The source generator is recognized with exactly its original slot order. -/
theorem compile_fromSlots (slots : List Slot) :
    compile slots.length (fromSlots slots) = some (planOf slots) := by
  simp [compile, fromSlots, readSlots_fromSlots, Vector.cast]

private theorem append_atom (head next : Pat) (hh : head.isAtom = true)
    (hn : next.firstOrder = true) : (head.app next).isAtom = true := by
  cases head with
  | var _ => simp [Term.isAtom] at hh
  | sym _ => simp [Term.isAtom, Term.firstOrder, hn]
  | app a b =>
    change (a.app b).firstOrder = true at hh
    change ((a.app b).firstOrder && next.firstOrder) = true
    simp [hh, hn]

private theorem fold_atom (terms : List Pat) (head : Pat) (hh : head.isAtom = true)
    (ht : ∀ t ∈ terms, t.firstOrder = true) : (terms.foldl Term.app head).isAtom = true := by
  induction terms generalizing head with
  | nil => exact hh
  | cons t ts ih =>
    apply ih (head.app t) (append_atom head t hh (ht t (by simp)))
    intro x hx
    exact ht x (by simp [hx])

/-- Neither the tuple shape nor its optional bit literal needs a sort. -/
theorem tupleSpan_firstOrder (n : Nat) (pin : Option (Nat × Bool)) : (tupleSpan n pin).firstOrder = true := by
  have hf : (tupleSpan n pin).l.isAtom = true := by
    apply fold_atom _ _ rfl
    intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    cases pin with
    | none => rfl
    | some entry =>
      obtain ⟨j, bit⟩ := entry
      by_cases he : i = j <;> simp [coordinatePattern, he, Term.firstOrder]
  have hleft : (tupleSpan n pin).l.firstOrder = true := by
    generalize he : (tupleSpan n pin).l = left at hf ⊢
    cases left <;> simp_all [Term.isAtom, Term.firstOrder]
  change ((tupleSpan n pin).l.firstOrder && true && true) = true
  simp [hleft]

private theorem coordinate_clean (n i : Nat) (slot : Slot) :
    (coordinate n i slot).calls = [] ∧ ∀ s ∈ (coordinate n i slot).spans, s.firstOrder = true := by
  cases slot <;> simp [coordinate, RelOf.calls, RelOf.spans, tupleSpan_firstOrder]

private theorem fromSlots_clean (n i : Nat) (slots : List Slot) :
    (fromSlotsAt n i slots).calls = [] ∧ ∀ s ∈ (fromSlotsAt n i slots).spans, s.firstOrder = true := by
  induction slots generalizing i with
  | nil => simp [fromSlotsAt, RelOf.calls, RelOf.spans, tupleSpan_firstOrder]
  | cons slot slots ih =>
    have hf := coordinate_clean n i slot
    have hr := ih (i + 1)
    refine ⟨by simp [fromSlotsAt, RelOf.calls, hf.1, hr.1], ?_⟩
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact hf.2 s hs
    · exact hr.2 s hs

/-- The generated Boolean query is well formed in the empty program. -/
theorem fromSlots_wellFormed (slots : List Slot) : (⟨[], []⟩ : Program).WellFormed (fromSlots slots) := by
  obtain ⟨hc, hsp⟩ := fromSlots_clean slots.length 0 slots
  refine ⟨.nil, ?_, Sorts.wellFormed_nil, ?_⟩
  · simp [fromSlots, hc]
  · simpa [fromSlots] using hsp

/-- Accepted Boolean products have no dependency on definitions or sorts;
the represented query is legal in the empty source program. -/
theorem compile_wellFormed {n : Nat} {q : Rel} {plan : Plan n} (h : compile n q = some plan) :
    (⟨[], []⟩ : Program).WellFormed q := by
  unfold compile at h
  cases hs : readSlots n 0 n q with
  | none => simp [hs] at h
  | some slots =>
    obtain ⟨hq, hn⟩ := readSlots_correct hs
    rw [hq, ← hn]
    exact fromSlots_wellFormed slots

section Examples

private def emptyProgram : Program := ⟨[], []⟩

private def allFree : List Slot := List.replicate 48 .free
private def alternating : List Slot := (List.range 48).map fun i => .fixed (i % 2 == 0)

example : emptyProgram.WellFormed (fromSlots allFree) := fromSlots_wellFormed allFree

example : emptyProgram.WellFormed (fromSlots alternating) := fromSlots_wellFormed alternating

#guard ((compile 48 (fromSlots allFree)).map (fun plan =>
  FiniteFactors.records (FiniteProductPlan.factors plan))) == some 144

#guard ((compile 48 (fromSlots alternating)).map (fun plan =>
  let (witness, scans) := FiniteProductPlan.witness plan
  (FiniteFactors.records (FiniteProductPlan.factors plan), witness.isSome, scans))) == some (96, true, 48)

#guard ((compile 2 (fromSlots [.conflict, .free])).map (fun plan =>
  (FiniteProductPlan.witness plan).1.isNone)) == some true

end Examples

end RwLog.Optimized.BooleanUnionPlan
