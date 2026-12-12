import RwLogVerified.RuntimeDemandDecoding

/-! Refinement of the actual two-pass metadata walker. -/

namespace RwLogVerified.RuntimeMetadata

open Aeneas Aeneas.Std Result rwlog_native_graph
open Aeneas.Std.alloc.vec (Vec)

abbrev Key := demand.GroundKey
abbrev Cells := Vec (Option Key)
abbrev Previous := Option (Slice (Option Key))
abbrev RuleAt := Nat → Option Key → Prop

def CertifiedPrefix (valid : RuleAt) (records : List (Option Key)) : Prop :=
  ∀ index result, records[index]? = some result → valid index result

/-- The instruction check may inspect only already emitted local summaries
and the separately certified prior pass. -/
def ChecksInstruction (valid : RuleAt) (terms : Slice rwlog_term.view.Node)
    (nodes : Slice plan.Instruction) (slots : Slice demand.Slots) (previous : Previous) : Prop :=
  ∀ (pc : Usize) (records : Cells) (code : plan.Instruction), records.val.length = pc.val →
    CertifiedPrefix valid records.val → nodes.val[pc.val]? = some code →
      plan.mandatory_instruction code terms slots (Vec.deref records) previous ⦃ row => valid pc.val row ⦄

def FullReadout (valid : RuleAt) (nodes : Slice plan.Instruction) (records : List (Option Key)) : Prop :=
  records.length = nodes.val.length ∧ CertifiedPrefix valid records

private theorem append_prefix {valid : RuleAt} {records : List (Option Key)} {out : Option Key}
    (earlier : CertifiedPrefix valid records) (atLast : valid records.length out) :
    CertifiedPrefix valid (records ++ [out]) := by
  intro index result read
  by_cases inOld : index < records.length
  · exact earlier index result ((List.getElem?_append_left inOld).symm ▸ read)
  · have within : index < (records ++ [out]).length := (List.getElem?_eq_some_iff.mp read).1
    have atNew : index = records.length := by simp at within; omega
    subst index
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at read
    simpa using (Option.some.inj read : out = result) ▸ atLast

theorem mandatory_pass_spec (valid : RuleAt) (terms : Slice rwlog_term.view.Node)
    (nodes : Slice plan.Instruction) (slots : Slice demand.Slots) (previous : Previous)
    (checks : ChecksInstruction valid terms nodes slots previous) :
    plan.mandatory_pass terms nodes slots previous ⦃ output => FullReadout valid nodes output.val ⦄ := by
  unfold plan.mandatory_pass plan.mandatory_pass_loop
  apply loop.spec_decr_nat (fun s : Cells × Usize => nodes.val.length - s.2.val)
    (fun s => s.2.val ≤ nodes.val.length ∧ s.1.val.length = s.2.val ∧ CertifiedPrefix valid s.1.val)
  · rintro ⟨facts, pc⟩ ⟨within, current, good⟩
    dsimp only at within current good ⊢
    unfold plan.mandatory_pass_loop.body
    dsimp only
    split
    · have present : pc.val < nodes.val.length := by scalar_tac
      step with Slice.index_usize_spec nodes pc present as ⟨code, decoded⟩
      have read : nodes.val[pc.val]? = some code :=
        List.getElem?_eq_some_iff.mpr ⟨present, decoded.symm⟩
      step with checks pc facts code current good read as ⟨nextRow, provable⟩
      step with Vec.push_spec facts nextRow (by scalar_tac) as ⟨extended, appended⟩
      step with Usize.add_spec (x := pc) (y := 1#usize) (by scalar_tac) as ⟨next, increment⟩
      refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
      · rw [appended, List.length_append, List.length_singleton, current]
        scalar_tac
      · rw [appended]
        exact append_prefix good (current.symm ▸ provable)
    · rw [WP.spec_ok]
      exact ⟨by scalar_tac, good⟩
  · exact ⟨by simp, rfl, by simp [CertifiedPrefix, Vec.with_capacity]⟩

def ChecksPrior (valid : RuleAt) (nodes : Slice plan.Instruction) : Previous → Prop
  | none => True
  | some first => FullReadout valid nodes first.val

/-- The anchored pass can read a complete first-pass array. Every output
of either pass is witnessed at its original instruction index. -/
theorem mandatory_metadata_spec (valid : RuleAt) (terms : Slice rwlog_term.view.Node)
    (nodes : Slice plan.Instruction) (slots : Slice demand.Slots)
    (checks : ∀ previous, ChecksPrior valid nodes previous → ChecksInstruction valid terms nodes slots previous) :
    plan.mandatory_metadata terms nodes slots ⦃ output => FullReadout valid nodes output.val ⦄ := by
  rw [plan.mandatory_metadata]
  step with mandatory_pass_spec valid terms nodes slots none (checks none trivial) as ⟨prior, good⟩
  exact mandatory_pass_spec valid terms nodes slots (some (Vec.deref prior)) (checks _ (by simpa [ChecksPrior, Vec.deref] using good))

end RwLogVerified.RuntimeMetadata

namespace RwLogVerified.RuntimeMetadata

open Aeneas Aeneas.Std Result rwlog_native_graph
open RwLog RwLog.Runtime RwLog.Runtime.GroundSummary RuntimeDemand

def Grounds (valid : Usize → Prop) (key : Key) : Prop :=
  ∀ slot term, (slot, term) ∈ cells key → valid term

def KeyCertified (plan : DecodedPlan) (identify : Usize → GTerm) (valid : Usize → Prop)
    (pc : Nat) (result : Option Key) : Prop :=
  (match result with | none => True | some key => Normal key ∧ Grounds valid key) ∧
    Certified plan pc (decodeSummary identify result)

theorem empty_key_certified (plan : DecodedPlan) (identify : Usize → GTerm) (valid : Usize → Prop) (pc : Nat) :
    KeyCertified plan identify valid pc (some demand.GroundKey.EMPTY) := by
  simp only [KeyCertified, demand.GroundKey.EMPTY, Normal, Grounds, decodeSummary, decodeBindings, cells, Option.toList_none,
    List.nil_append, List.map_nil, Option.map_some]
  exact ⟨⟨trivial, by simp⟩, .noFacts⟩

/-- The activated equation's producer may infer a variable pin, prove two
distinct closed operands incompatible, or leave the demand unchanged. -/
theorem equation_summary_spec (decoded : DecodedPlan) (identify : Usize → GTerm) (valid : Usize → Prop)
    (pc : Nat) (left right : Usize) (leftSlot rightSlot : Option Usize) (leftGround rightGround : Bool)
    (p q : Pat) (read : decoded.nodes[pc]? = some (.equation p q))
    (readLeft : ∀ slot, leftSlot = some slot → p = .var slot.val)
    (readRight : ∀ slot, rightSlot = some slot → q = .var slot.val)
    (groundLeft : leftGround = true → GroundAt p (identify left))
    (groundRight : rightGround = true → GroundAt q (identify right))
    (leftValid : leftGround = true → valid left) (rightValid : rightGround = true → valid right)
    (canonical : leftGround = true → rightGround = true → identify left = identify right → left = right) :
    plan.equation_summary left right leftSlot rightSlot leftGround rightGround ⦃ result =>
      KeyCertified decoded identify valid pc result ⦄ := by
  have pinLeft (slot : Usize) (matched : leftSlot = some slot) (closed : rightGround = true) :
      KeyCertified decoded identify valid pc (some ⟨some (slot, right), none⟩) := by
    simp only [KeyCertified, Normal, Grounds, decodeSummary, decodeBindings, cells, Option.toList_some, Option.toList_none,
      List.append_nil, List.map_cons, List.map_nil, Option.map_some]
    rw [readLeft slot matched] at read
    refine ⟨⟨trivial, ?_⟩, .equationLeft read (groundRight closed)⟩
    intro _ term member
    obtain rfl := (Prod.mk.inj (List.mem_singleton.mp member)).2
    exact rightValid closed
  have pinRight (slot : Usize) (matched : rightSlot = some slot) (closed : leftGround = true) :
      KeyCertified decoded identify valid pc (some ⟨some (slot, left), none⟩) := by
    simp only [KeyCertified, Normal, Grounds, decodeSummary, decodeBindings, cells, Option.toList_some, Option.toList_none,
      List.append_nil, List.map_cons, List.map_nil, Option.map_some]
    rw [readRight slot matched] at read
    refine ⟨⟨trivial, ?_⟩, .equationRight read (groundLeft closed)⟩
    intro _ term member
    obtain rfl := (Prod.mk.inj (List.mem_singleton.mp member)).2
    exact leftValid closed
  have impossible (closedL : leftGround = true) (closedR : rightGround = true) (different : left ≠ right) :
      KeyCertified decoded identify valid pc none :=
    ⟨trivial, .impossibleEquation read (groundLeft closedL) (groundRight closedR)
      (fun equal => different (canonical closedL closedR equal))⟩
  rcases leftSlot with _ | ls <;> rcases rightSlot with _ | rs <;>
    cases leftGround <;> cases rightGround <;>
    simp [plan.equation_summary, demand.GroundKey.one, bind_ok, WP.spec_ok]
  all_goals first
    | exact empty_key_certified decoded identify valid pc
    | exact pinLeft ls rfl rfl
    | exact pinRight rs rfl rfl
    | by_cases same : left.val = right.val
      · simpa only [same, ite_true, WP.spec_ok] using empty_key_certified decoded identify valid pc
      · simpa only [same, ite_false, WP.spec_ok] using impossible rfl rfl (fun equality => same (congrArg UScalar.val equality))

end RwLogVerified.RuntimeMetadata

/-! The extracted metadata instruction checks produce finite semantic evidence
at every unchanged instruction index. -/

namespace RwLogVerified.RuntimeMetadata

open Aeneas Aeneas.Std Result rwlog_native_graph RwLog
open RwLog.Runtime GroundSummary RuntimeDemand
open Aeneas.Std.alloc.vec (Vec)

def DecodeInstruction (pattern : Usize → Pat) : plan.Instruction → DecodedInstruction
  | .Empty => .empty
  | .Unit => .unit
  | .Equation left right => .equation (pattern left) (pattern right)
  | .Domain term => .domain (pattern term)
  | .Call target left right => .call target.val left.val right.val
  | .Choice left right => .choice left.val right.val
  | .Both left right => .both left.val right.val
  | .Hide count body => .hide count.val body.val

def IsGround : demand.Slots → Bool
  | .Known _ count => count.val == 0
  | .Unknown => false

private theorem is_ground_eq (slots : demand.Slots) :
    demand.Slots.is_ground slots = ok (IsGround slots) := by
  cases slots with
  | Unknown => rfl
  | Known values count =>
    unfold demand.Slots.is_ground IsGround
    cases hv : count.val <;> simp [hv]

def VariableSlot : rwlog_term.view.Node → Option Usize
  | .Var slot => some slot
  | _ => none

private theorem variable_slot_eq (term : rwlog_term.view.Node) :
    plan.variable_slot term = ok (VariableSlot term) := by cases term <;> rfl

structure Layout
    (decoded : DecodedPlan) (pattern : Usize → Pat) (identify : Usize → GTerm)
    (terms : Slice rwlog_term.view.Node) (nodes : Slice plan.Instruction)
    (slots : Slice demand.Slots) : Prop where
  decoded_at : ∀ (pc : Nat) (code : plan.Instruction), nodes.val[pc]? = some code →
    decoded.nodes[pc]? = some (DecodeInstruction pattern code)
  bounds : ∀ (pc : Nat) (code : plan.Instruction), nodes.val[pc]? = some code →
    match code with
    | .Equation left right => left.val < terms.val.length ∧ right.val < terms.val.length ∧
      left.val < slots.val.length ∧ right.val < slots.val.length
    | .Choice left right | .Both left right => left.val < pc ∧ right.val < pc
    | .Hide _ body => body.val < pc
    | .Call target _ _ => target.val < nodes.val.length
    | _ => True
  variable_at : ∀ (id : Usize) (term : rwlog_term.view.Node) (slot : Usize), terms.val[id.val]? = some term → VariableSlot term = some slot →
    pattern id = .var slot.val
  ground_at : ∀ (id : Usize) (info : demand.Slots), slots.val[id.val]? = some info → IsGround info = true →
    GroundAt (pattern id) (identify id)
  unique_ground : ∀ left right, GroundAt (pattern left) (identify left) →
    GroundAt (pattern right) (identify right) → identify left = identify right → left = right

private theorem read_at {α : Type} (entries : Slice α) (pc : Usize) (present : pc.val < entries.val.length) :
    Slice.index_usize entries pc ⦃ value => entries.val[pc.val]? = some value ⦄ :=
  WP.spec_mono (Slice.index_usize_spec entries pc present) (fun _ same =>
    List.getElem?_eq_some_iff.mpr ⟨present, same.symm⟩)

private theorem keep_ground {valid : Usize → Prop} {before after : Key}
    (kept : ∀ slot term, (slot, term) ∈ cells after → ∃ source, (source, term) ∈ cells before)
    (initial : Grounds valid before) : Grounds valid after := by
  intro slot term member
  obtain ⟨source, stored⟩ := kept slot term member
  exact initial source term stored

private theorem choice_empty_left (rhs : Option DemandSemantics.Bindings) :
    ChoiceAt none rhs rhs := ⟨by simp, fun chosen same => ⟨chosen, same, fun _ h => h⟩⟩

private theorem choice_empty_right (lhs : Option DemandSemantics.Bindings) :
    ChoiceAt lhs none lhs := ⟨fun chosen same => ⟨chosen, same, fun _ h => h⟩, by simp⟩

theorem mandatory_instruction_spec
    (decoded : DecodedPlan) (pattern : Usize → Pat) (identify : Usize → GTerm)
    (terms : Slice rwlog_term.view.Node) (nodes : Slice plan.Instruction)
    (slots : Slice demand.Slots) (previous : Previous)
    (layout : Layout decoded pattern identify terms nodes slots)
    (prior : ChecksPrior (KeyCertified decoded identify (fun id => GroundAt (pattern id) (identify id))) nodes previous) :
    ChecksInstruction (KeyCertified decoded identify (fun id => GroundAt (pattern id) (identify id)))
      terms nodes slots previous := by
  let valid := fun id => GroundAt (pattern id) (identify id)
  intro pc records code size known read
  have same := layout.decoded_at pc.val code read
  have bounded := layout.bounds pc.val code read
  have atChild (child : Usize) (older : child.val < pc.val) :
      Slice.index_usize (Vec.deref records) child ⦃ summary => KeyCertified decoded identify valid child.val summary ⦄ := by
    apply WP.spec_mono (read_at (Vec.deref records) child (by simpa [Vec.deref, size] using older))
    intro value stored
    exact known child.val value (by simpa [Vec.deref] using stored)
  cases code with
  | Empty =>
    simp only [plan.mandatory_instruction, WP.spec_ok]
    exact ⟨trivial, .empty same⟩
  | Unit =>
    simp only [plan.mandatory_instruction, WP.spec_ok]
    exact empty_key_certified decoded identify valid pc.val
  | Domain term =>
    simp only [plan.mandatory_instruction, WP.spec_ok]
    exact empty_key_certified decoded identify valid pc.val
  | Equation left right =>
    simp only [plan.mandatory_instruction]
    step with read_at terms left bounded.1 as ⟨a, ha⟩
    simp only [variable_slot_eq, bind_ok]
    step with read_at terms right bounded.2.1 as ⟨b, hb⟩
    step with read_at slots left bounded.2.2.1 as ⟨leftSlots, hl⟩
    simp only [is_ground_eq, bind_ok]
    step with read_at slots right bounded.2.2.2 as ⟨rightSlots, hr⟩
    exact equation_summary_spec decoded identify valid pc.val left right (VariableSlot a) (VariableSlot b)
      (IsGround leftSlots) (IsGround rightSlots) (pattern left) (pattern right) same
      (layout.variable_at left a · ha) (layout.variable_at right b · hb)
      (layout.ground_at left leftSlots hl) (layout.ground_at right rightSlots hr)
      (layout.ground_at left leftSlots hl) (layout.ground_at right rightSlots hr)
      (fun h₁ h₂ => layout.unique_ground left right
        (layout.ground_at left leftSlots hl h₁) (layout.ground_at right rightSlots hr h₂))
  | Choice left right =>
    simp only [plan.mandatory_instruction]
    step with atChild left bounded.1 as ⟨l, lg⟩
    step with atChild right bounded.2 as ⟨r, rg⟩
    cases l <;> cases r
    · rw [WP.spec_ok]
      exact ⟨trivial, .choice same lg.2 rg.2 (choice_empty_left _)⟩
    · rw [WP.spec_ok]
      exact ⟨rg.1, .choice same lg.2 rg.2 (choice_empty_left _)⟩
    · rw [WP.spec_ok]
      exact ⟨lg.1, .choice same lg.2 rg.2 (choice_empty_right _)⟩
    · rename_i l r
      dsimp only
      rw [show demand.common l r = rwlog_graph.demand.common l r from rfl]
      step with WP.spec_and
        (common_spec l r lg.1.1 rg.1.1)
        (common_decoded_spec identify l r lg.1.1 rg.1.1) as ⟨result, normal, members, exactChoice⟩
      exact ⟨⟨normal, fun slot term stored => lg.1.2 slot term ((members _).mp stored).1⟩,
        .choice same lg.2 rg.2 exactChoice⟩
  | Both left right =>
    simp only [plan.mandatory_instruction]
    step with atChild left bounded.1 as ⟨l, lg⟩
    step with atChild right bounded.2 as ⟨r, rg⟩
    cases l <;> cases r
    · rw [WP.spec_ok]
      exact ⟨trivial, .both same lg.2 rg.2 (by simp [BothAt, decodeSummary])⟩
    · rw [WP.spec_ok]
      exact ⟨trivial, .both same lg.2 rg.2 (by simp [BothAt, decodeSummary])⟩
    · rw [WP.spec_ok]
      exact ⟨trivial, .both same lg.2 rg.2 (by simp [BothAt, decodeSummary])⟩
    · rename_i l r
      have unique : Identifies identify l r :=
        fun ha hb => layout.unique_ground _ _ (lg.1.2 _ _ ha) (rg.1.2 _ _ hb)
      dsimp only
      rw [show demand.narrow l r = rwlog_graph.demand.narrow l r from rfl]
      step with WP.spec_and
        (narrow_spec l r lg.1.1 rg.1.1)
        (narrow_decoded_spec identify l r lg.1.1 rg.1.1 unique)
        as ⟨result, numeric, exactBoth⟩
      refine ⟨?_, .both same lg.2 rg.2 exactBoth⟩
      cases result with
      | none => trivial
      | some out =>
        refine ⟨numeric.1, ?_⟩
        intro slot term mem
        rcases List.mem_append.mp (numeric.2.2 mem) with stored | stored
        · exact lg.1.2 slot term stored
        · exact rg.1.2 slot term stored
  | Hide count body =>
    simp only [plan.mandatory_instruction, plan.read_summary]
    step with atChild body bounded as ⟨inner, certified⟩
    cases inner with
    | none =>
      rw [WP.spec_ok]
      exact ⟨trivial, .hide same certified.2 (by simp [HideAt, decodeSummary])⟩
    | some key =>
      dsimp only
      rw [show demand.out_of_hidden_body key count = rwlog_graph.demand.out_of_hidden_body key count from rfl]
      step with WP.spec_and
        (out_of_hidden_body_spec key count certified.1.1)
        (out_of_hidden_body_decoded_spec identify key count certified.1.1)
        as ⟨out, normal, exports, exactHide⟩
      exact ⟨⟨normal, keep_ground (fun slot term mem => by
          obtain ⟨old, member, _⟩ := (exports slot term).mp mem
          exact ⟨old, member⟩) certified.1.2⟩,
        .hide same certified.2 exactHide⟩
  | Call target left right =>
    cases previous with
    | none =>
      simp only [plan.mandatory_instruction, WP.spec_ok]
      exact empty_key_certified decoded identify valid pc.val
    | some earlier =>
      simp only [plan.mandatory_instruction, plan.read_summary]
      have checked := prior
      change FullReadout _ nodes earlier.val at checked
      have present : target.val < earlier.val.length := checked.1.symm ▸ bounded
      step with read_at earlier target present as ⟨inner, found⟩
      have certified := checked.2 target.val inner found
      cases inner with
      | none =>
        rw [WP.spec_ok]
        exact ⟨trivial, .call same certified.2 (by simp [CallAt, decodeSummary])⟩
      | some body =>
        have unique : Identifies identify body body :=
          fun ha hb => layout.unique_ground _ _ (certified.1.2 _ _ ha) (certified.1.2 _ _ hb)
        dsimp only
        rw [show demand.out_of_call body left right = rwlog_graph.demand.out_of_call body left right from rfl]
        step with WP.spec_and
          (out_of_call_spec body left right certified.1.1)
          (out_of_call_decoded_spec identify body left right certified.1.1 unique)
          as ⟨out, numeric, exactCall⟩
        refine ⟨?_, .call same certified.2 exactCall⟩
        cases out with
        | none => trivial
        | some key =>
          refine ⟨numeric.1, keep_ground (fun slot term mem => ?_) certified.1.2⟩
          rcases (numeric.2 slot term).mp mem with ⟨_, stored⟩ | ⟨_, stored⟩
          · exact ⟨0#usize, stored⟩
          · exact ⟨1#usize, stored⟩

/-- The actual Rust passes preserve instruction indices and emit only
certified facts and certified empty demand summaries. -/
theorem mandatory_metadata_certified
    (decoded : DecodedPlan) (pattern : Usize → Pat) (identify : Usize → GTerm)
    (terms : Slice rwlog_term.view.Node) (nodes : Slice plan.Instruction) (slots : Slice demand.Slots)
    (layout : Layout decoded pattern identify terms nodes slots) :
    plan.mandatory_metadata terms nodes slots ⦃ output =>
      FullReadout (KeyCertified decoded identify (fun id => GroundAt (pattern id) (identify id)))
        nodes output.val ⦄ :=
  mandatory_metadata_spec _ terms nodes slots fun previous prior =>
    mandatory_instruction_spec decoded pattern identify terms nodes slots previous layout prior

end RwLogVerified.RuntimeMetadata
