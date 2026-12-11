import RwLogVerified.RuntimeDemand
import RwLog.Runtime.GroundSummary

/-! Interpretation of the extracted ground-demand restrictions in a fixed ground term arena. -/

open Aeneas Aeneas.Std Result rwlog_graph RwLog
open RwLog.Runtime DemandSemantics GroundSummary

namespace RwLogVerified.RuntimeDemand

def decodeBindings (identify : Usize → GTerm) (key : Key) : Bindings :=
  (cells key).map fun (slot, term) => (slot.val, identify term)

def decodeSummary (identify : Usize → GTerm) (key : Option Key) : Option Bindings :=
  key.map (decodeBindings identify)

def Identifies (identify : Usize → GTerm) (left right : Key) : Prop :=
  ∀ {a b slot₁ slot₂ : Usize}, (slot₁, a) ∈ cells left → (slot₂, b) ∈ cells right →
    identify a = identify b → a = b

private theorem decoded_cells_injective (identify : Usize → GTerm) (left right : List Cell)
    (canonical : ∀ a ∈ left, ∀ b ∈ right, identify a.2 = identify b.2 → a.2 = b.2)
    (same : left.map (fun (slot, term) => (slot.val, identify term)) =
      right.map (fun (slot, term) => (slot.val, identify term))) : left = right := by
  induction left generalizing right with
  | nil => simpa using same
  | cons a rest ih =>
    cases right with
    | nil => simp at same
    | cons b tail =>
      have pair := List.cons.inj same
      have head : a = b := Prod.ext (UScalar.eq_of_val_eq (congrArg Prod.fst pair.1))
        (canonical a (by simp) b (by simp) (congrArg Prod.snd pair.1))
      have remaining := ih tail (fun x hx y hy => canonical x (List.mem_cons_of_mem _ hx)
        y (List.mem_cons_of_mem _ hy)) pair.2
      rw [head, remaining]

/-- Normalized keys represent distinct bindings in a canonical ground arena. -/
theorem decodeBindings_injective {identify : Usize → GTerm} {left right : Key}
    (first : Normal left) (second : Normal right) (canonical : Identifies identify left right)
    (same : decodeBindings identify left = decodeBindings identify right) : left = right := by
  have raw := decoded_cells_injective identify (cells left) (cells right)
    (fun a ha b hb => canonical ha hb) same
  rcases left with ⟨a, b⟩
  rcases right with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [Normal, cells]

theorem mem_decodeBindings (identify : Usize → GTerm) (key : Key) (slot : Nat) (term : GTerm) :
    (slot, term) ∈ decodeBindings identify key ↔
      ∃ rawSlot value : Usize, (rawSlot, value) ∈ cells key ∧ rawSlot.val = slot ∧ identify value = term := by
  simp only [decodeBindings, List.mem_map]
  constructor
  · rintro ⟨⟨rawSlot, value⟩, present, equality⟩
    exact ⟨rawSlot, value, present, (Prod.mk.inj equality).1, (Prod.mk.inj equality).2⟩
  · rintro ⟨rawSlot, value, present, rfl, rfl⟩
    exact ⟨(rawSlot, value), present, rfl⟩

private theorem decoded_present (identify : Usize → GTerm) (key : Key) {slot term : Usize}
    (present : (slot, term) ∈ cells key) :
    (slot.val, identify term) ∈ decodeBindings identify key :=
  (mem_decodeBindings identify key _ _).mpr ⟨slot, term, present, rfl, rfl⟩

theorem decode_subset (identify : Usize → GTerm) {first second : Key}
    (kept : cells first ⊆ cells second) :
    decodeBindings identify first ⊆ decodeBindings identify second := by
  rintro ⟨slot, term⟩ present
  obtain ⟨rawSlot, value, mem, rfl, rfl⟩ := (mem_decodeBindings identify first slot term).mp present
  exact decoded_present identify second (kept mem)

theorem decode_narrow (identify : Usize → GTerm) {key facts : Key} {result : Option Key}
    (same : Identifies identify key facts) (numeric : NarrowAt key facts result) :
    match result with
    | none => Clash (decodeBindings identify key) (decodeBindings identify facts)
    | some out => Narrowed (decodeBindings identify key) (decodeBindings identify facts)
        (decodeBindings identify out) := by
  cases result with
  | none =>
    obtain ⟨slot, a, b, ha, hb, different⟩ := numeric
    exact ⟨slot.val, identify a, identify b, decoded_present identify key ha,
      decoded_present identify facts hb, fun eq => different (same ha hb eq)⟩
  | some out =>
    obtain ⟨_, kept, sources⟩ := numeric
    refine ⟨decode_subset identify kept, ?_⟩
    rintro ⟨slot, term⟩ present
    obtain ⟨rawSlot, value, stored, rfl, rfl⟩ := (mem_decodeBindings identify out slot term).mp present
    rcases List.mem_append.mp (sources stored) with left | right
    · exact List.mem_append.mpr (Or.inl (decoded_present identify key left))
    · exact List.mem_append.mpr (Or.inr (decoded_present identify facts right))

theorem narrow_decoded_spec (identify : Usize → GTerm) (key facts : Key)
    (keyNormal : Normal key) (factsNormal : Normal facts) (same : Identifies identify key facts) :
    demand.narrow key facts ⦃ out => BothAt (some (decodeBindings identify key))
      (some (decodeBindings identify facts)) (decodeSummary identify out) ⦄ := by
  step with narrow_spec key facts keyNormal factsNormal as ⟨out, result⟩
  have decoded := decode_narrow identify same result
  intro incoming optional first second
  cases first
  cases second
  cases out <;> exact decoded

theorem common_decoded_spec (identify : Usize → GTerm) (key other : Key)
    (keyNormal : Normal key) (otherNormal : Normal other) :
    demand.common key other ⦃ out =>
      ChoiceAt (some (decodeBindings identify key)) (some (decodeBindings identify other))
        (some (decodeBindings identify out)) ⦄ := by
  step with common_spec key other keyNormal otherNormal as ⟨out, _, common⟩
  constructor
  · intro assigned exactReq
    cases exactReq
    exact ⟨_, rfl, decode_subset identify fun _ present => ((common _).mp present).1⟩
  · intro assigned exactReq
    cases exactReq
    exact ⟨_, rfl, decode_subset identify fun _ present => ((common _).mp present).2⟩

theorem out_of_hidden_body_decoded_spec (identify : Usize → GTerm) (key : Key) (count : Usize)
    (normal : Normal key) :
    demand.out_of_hidden_body key count ⦃ out =>
      HideAt count.val (some (decodeBindings identify key)) (some (decodeBindings identify out)) ⦄ := by
  step with out_of_hidden_body_spec key count normal as ⟨out, _, projects⟩
  intro assigned equality
  cases equality
  refine ⟨_, rfl, ?_⟩
  intro slot term present
  obtain ⟨rawSlot, value, stored, rfl, rfl⟩ := (mem_decodeBindings identify out slot term).mp present
  obtain ⟨body, fromBody, eq⟩ := (projects rawSlot value).mp stored
  exact (mem_decodeBindings identify key _ _).mpr ⟨body, value, fromBody, eq, rfl⟩

theorem out_of_call_decoded_spec (identify : Usize → GTerm) (key : Key) (left right : Usize)
    (normal : Normal key) (same : Identifies identify key key) :
    demand.out_of_call key left right ⦃ out =>
      CallAt left.val right.val (some (decodeBindings identify key)) (decodeSummary identify out) ⦄ := by
  step with out_of_call_spec key left right normal as ⟨out, report⟩
  intro assigned equality
  cases equality
  cases out with
  | none =>
    obtain ⟨rfl, a, b, leftPin, rightPin, different⟩ := report
    exact ⟨rfl, identify a, identify b, decoded_present identify key leftPin,
      decoded_present identify key rightPin, fun eq => different (same leftPin rightPin eq)⟩
  | some out =>
    intro slot term present
    obtain ⟨rawSlot, value, stored, rfl, rfl⟩ := (mem_decodeBindings identify out slot term).mp present
    rcases (report.2 rawSlot value).mp stored with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact Or.inl ⟨rfl, decoded_present identify key h⟩
    · exact Or.inr ⟨rfl, decoded_present identify key h⟩

theorem into_call_decoded_spec (identify : Usize → GTerm) (key : Key) (left right : Usize)
    (normal : Normal key) :
    demand.into_call key left right ⦃ out =>
      Normal out ∧ ProjectsCall (decodeBindings identify key) (decodeBindings identify out)
        left.val right.val ⦄ := by
  step with into_call_spec key left right normal as ⟨out, outNormal, projects⟩
  refine ⟨outNormal, ?_⟩
  intro slot term
  constructor
  · intro present
    obtain ⟨rawSlot, raw, stored, rfl, rfl⟩ := (mem_decodeBindings identify out slot term).mp present
    rcases (projects rawSlot raw).mp stored with ⟨eq, h⟩ | ⟨eq, h⟩
    · exact Or.inl ⟨eq, decoded_present identify key h⟩
    · exact Or.inr ⟨eq, decoded_present identify key h⟩
  · rintro (⟨rfl, leftPin⟩ | ⟨rfl, rightPin⟩)
    · obtain ⟨rawSlot, raw, stored, eq, rfl⟩ := (mem_decodeBindings identify key left.val term).mp leftPin
      have : rawSlot = left := UScalar.val_eq_imp _ _ eq
      subst rawSlot
      exact decoded_present identify out ((projects 0#usize raw).mpr (Or.inl ⟨rfl, stored⟩))
    · obtain ⟨rawSlot, raw, stored, eq, rfl⟩ := (mem_decodeBindings identify key right.val term).mp rightPin
      have : rawSlot = right := UScalar.val_eq_imp _ _ eq
      subst rawSlot
      exact decoded_present identify out ((projects 1#usize raw).mpr (Or.inr ⟨rfl, stored⟩))

theorem into_hidden_body_decoded_spec (identify : Usize → GTerm) (key : Key) (count : Usize)
    (normal : Normal key) :
    demand.into_hidden_body key count ⦃ out =>
      match out with
      | none => ∃ slot term, (slot, term) ∈ decodeBindings identify key ∧ Usize.max < slot + count.val
      | some body => Normal body ∧ Shifted count.val (decodeBindings identify key)
          (decodeBindings identify body) ⦄ := by
  step with into_hidden_body_records_spec key count normal as ⟨out, record⟩
  cases out with
  | none =>
    obtain ⟨slot, term, pin, noRoom⟩ := record
    exact ⟨slot.val, identify term, decoded_present identify key pin, noRoom⟩
  | some body =>
    refine ⟨record.1, fun slot term => ⟨?_, ?_⟩⟩
    · intro bodyPin
      obtain ⟨bodySlot, raw, pin, rfl, rfl⟩ := (mem_decodeBindings identify body slot term).mp bodyPin
      obtain ⟨outerSlot, member, exactSlot⟩ := record.2.1 bodySlot raw pin
      exact ⟨outerSlot.val, decoded_present identify key member, exactSlot⟩
    · rintro ⟨outer, outerPin, rfl⟩
      obtain ⟨outSlot, raw, pin, rfl, rfl⟩ := (mem_decodeBindings identify key outer term).mp outerPin
      obtain ⟨bodySlot, member, exactSlot⟩ := record.2.2 outSlot raw pin
      exact (mem_decodeBindings identify body _ _).mpr ⟨bodySlot, raw, member, exactSlot, rfl⟩

end RwLogVerified.RuntimeDemand
