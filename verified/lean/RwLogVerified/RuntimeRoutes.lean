import RwLogVerified.RuntimeSourceMetadata
import RwLog.Runtime.SpecializedRoutes

/-! Refinement of the native scheduler's activation checks and
opposite-side key routing. -/

namespace RwLogVerified.RuntimeRoutes

open Aeneas Aeneas.Std Result rwlog_graph RwLog
open RwLog.Runtime GroundSummary DemandSemantics ScopedEngineCorrect SpecializedRoutes
open RuntimeDemand
open RuntimeMetadata (RuleAt FullReadout KeyCertified Grounds contains_slot_spec)

private theorem keep_fact_spec (slots : demand.Slots) (cell : Option (Usize × Usize)) :
    demand.keep_fact slots cell ⦃ result => result = none ∨ result = cell ⦄ := by
  cases cell with
  | none => simp [demand.keep_fact, WP.spec_ok]
  | some cell =>
    rcases cell with ⟨slot, term⟩
    cases slots with
    | Unknown => simp [demand.keep_fact, WP.spec_ok]
    | Known entries count =>
      simp only [demand.keep_fact]
      split
      · simp [WP.spec_ok]
      · rename_i size
        have checked : demand.contains_slot entries count slot ⦃ found => found = true → 0 < count.val ⦄ :=
          contains_slot_spec entries count slot (by scalar_tac)
        step with checked
        split <;> simp [WP.spec_ok]

private theorem filter_facts_spec (slots : demand.Slots) (key : Key) (normal : Normal key) :
    demand.Slots.filter_facts slots key ⦃ result => Normal result ∧ cells result ⊆ cells key ⦄ := by
  unfold demand.Slots.filter_facts
  step with keep_fact_spec slots key.first as ⟨first, keptFirst⟩
  step with keep_fact_spec slots key.second as ⟨second, keptSecond⟩
  rcases keptFirst with rfl | rfl <;> rcases keptSecond with rfl | rfl
  all_goals
    obtain ⟨rawFirst, rawSecond⟩ := key
    cases rawFirst <;> cases rawSecond <;>
      simp_all [demand.GroundKey.compact, Normal, cells, WP.spec_ok]

/-- This lookup runs in the real Plan accessor. A compiled plan with a
certified metadata array reads exactly the summary at the same address. -/
theorem read_mandatory_spec (valid : RuleAt) (nodes : Slice plan.Instruction)
    (count pc : Usize) (facts : Slice (Option Key)) (size : count.val = nodes.val.length)
    (inRange : pc.val < nodes.val.length) (readout : FullReadout valid nodes facts.val) :
    plan.read_mandatory count facts pc ⦃ result => facts.val[pc.val]? = some result ∧ valid pc.val result ⦄ := by
  have eq : count = Slice.len facts := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val]
    change count.val = facts.val.length
    rw [readout.1, size]
  have exactLength := readout.1
  have present : pc < Slice.len facts := by scalar_tac
  simp [plan.read_mandatory, eq, present]
  unfold plan.read_summary
  apply WP.spec_mono (Slice.index_usize_spec facts pc (by scalar_tac))
  intro value stored
  have indexRead : facts.val[pc.val]? = some value :=
    List.getElem?_eq_some_iff.mpr ⟨by scalar_tac, stored.symm⟩
  exact ⟨indexRead, readout.2 _ _ indexRead⟩

/-- Only an exact exclusion can suppress activation under the current key. -/
theorem permits_activation_spec (decoded : DecodedPlan) (M : Interp) (identify : Usize → GTerm)
    (pc : Nat) (key : Key) (summary : Option Key) (valid : Usize → Prop) (normal : Normal key)
    (known : KeyCertified decoded identify valid pc summary)
    (same : ∀ facts, summary = some facts → Identifies identify key facts) :
    plan.permits_activation summary key ⦃ allowed =>
      allowed = false → EmptyDemand decoded M ⟨pc, decodeBindings identify key⟩ ⦄ := by
  cases summary with
  | none =>
    simp only [plan.permits_activation, WP.spec_ok]
    intro _
    exact empty_of_mandatory_none known.2
  | some facts =>
    simp only [plan.permits_activation]
    step with narrow_spec key facts normal known.1.1 as ⟨merged, numeric⟩
    cases merged with
    | none =>
      intro _
      exact empty_of_mandatory_clash known.2 (decode_narrow identify (same facts rfl) numeric)
    | some result => simp

def RoutedInputAt (identify : Usize → GTerm) (incoming : Key) (opposite result : Option Key) : Prop :=
  match opposite with
  | none => result = none
  | some facts => ∃ kept : Key, cells kept ⊆ cells facts ∧
    match result with
    | none => Clash (decodeBindings identify incoming) (decodeBindings identify kept)
    | some key => Normal key ∧ Narrowed (decodeBindings identify incoming) (decodeBindings identify kept)
        (decodeBindings identify key) ∧ cells key ⊆ cells incoming ++ cells kept

/-- Relevance filtering may omit optional facts. All bindings added
to a child key therefore follow from the opposite compiled summary. -/
theorem narrow_input_spec (identify : Usize → GTerm) (incoming : Key)
    (opposite : Option Key) (slots : Option demand.Slots) (normal : Normal incoming)
    (factNormal : ∀ facts, opposite = some facts → Normal facts)
    (same : ∀ facts kept, opposite = some facts → cells kept ⊆ cells facts →
      Identifies identify incoming kept) :
    plan.narrow_input incoming opposite slots ⦃ result => RoutedInputAt identify incoming opposite result ⦄ := by
  cases opposite with
  | none => simp [plan.narrow_input, RoutedInputAt, WP.spec_ok]
  | some facts =>
    simp only [plan.narrow_input]
    have filtered :
        (match slots with
        | none => ok facts
        | some data => demand.Slots.filter_facts data facts) ⦃ kept => Normal kept ∧ cells kept ⊆ cells facts ⦄ := by
      cases slots with
      | none => exact (WP.spec_ok _).mpr ⟨factNormal facts rfl, fun _ present => present⟩
      | some data => exact filter_facts_spec data facts (factNormal facts rfl)
    step with filtered as ⟨kept, keptNormal, keptSubset⟩
    apply WP.spec_mono (narrow_spec incoming kept normal keptNormal)
    intro result numeric
    have route := decode_narrow identify (same facts kept rfl keptSubset) numeric
    refine ⟨kept, keptSubset, ?_⟩
    cases result with
    | none => exact route
    | some output => exact ⟨numeric.1, route, numeric.2.2⟩


private theorem impossible_input (identify : Usize → GTerm) (incoming : Key) (opposite : Option Key)
    (refused : RoutedInputAt identify incoming opposite none) {σ : Optimized.Assignment}
    (input : Holds (decodeBindings identify incoming) σ)
    (facts : HoldsAt (decodeSummary identify opposite) σ) : False := by
  cases opposite with
  | none => exact facts
  | some allFacts =>
    obtain ⟨kept, contained, clash⟩ := refused
    exact clash_impossible clash input (holds_subset (decode_subset identify contained) facts)

private theorem accepted_input (identify : Usize → GTerm) (incoming : Key)
    (opposite : Option Key) (result : Key)
    (accepted : RoutedInputAt identify incoming opposite (some result)) :
    Normal result ∧ ∃ facts kept : Key, opposite = some facts ∧ cells kept ⊆ cells facts ∧
      Narrowed (decodeBindings identify incoming) (decodeBindings identify kept)
        (decodeBindings identify result) ∧ cells result ⊆ cells incoming ++ cells kept := by
  cases opposite with
  | none => cases accepted
  | some facts =>
    obtain ⟨kept, subset, normal, narrowed, origins⟩ := accepted
    exact ⟨normal, facts, kept, rfl, subset, narrowed, origins⟩

private theorem required_children (decoded : DecodedPlan) (M : Interp)
    {pc left right depth : Nat} {σ : Optimized.Assignment}
    (read : decoded.nodes[pc]? = some (.both left right))
    (proved : decoded.DerivesWithin M depth pc σ) :
    decoded.DerivesWithin M depth left σ ∧ decoded.DerivesWithin M depth right σ := by
  cases proved with
  | both observed l r =>
    cases Option.some.inj (read.symm.trans observed)
    exact ⟨l, r⟩
  | _ => simp_all

def ChildRoutes (decoded : DecodedPlan) (M : Interp) (incoming : Bindings)
    (left right : Nat) (leftKey rightKey : Bindings) : Prop :=
  ∃ leftFacts rightFacts,
    Narrowed incoming rightFacts leftKey ∧ Narrowed incoming leftFacts rightKey ∧
    (∀ depth σ, decoded.DerivesWithin M depth left σ → Holds leftFacts σ) ∧
    (∀ depth σ, decoded.DerivesWithin M depth right σ → Holds rightFacts σ)

def PairAt (decoded : DecodedPlan) (M : Interp) (identify : Usize → GTerm)
    (valid : Usize → Prop) (pc left right : Nat) (incoming : Key) : Option (Key × Key) → Prop
  | none => EmptyDemand decoded M ⟨pc, decodeBindings identify incoming⟩
  | some (l, r) => Normal l ∧ Normal r ∧ Grounds valid l ∧ Grounds valid r ∧
      ChildRoutes decoded M (decodeBindings identify incoming) left right
        (decodeBindings identify l) (decodeBindings identify r) ∧ ∀ depth σ,
      Allowed decoded M ⟨pc, decodeBindings identify incoming⟩ depth σ ↔
      Allowed decoded M ⟨left, decodeBindings identify l⟩ depth σ ∧
      Allowed decoded M ⟨right, decodeBindings identify r⟩ depth σ

/-- The public engine's actual two-input routing either returns the two
keyed producers with exactly the conjunction's allowed valuations, or
proves the requested producer empty. -/
theorem narrow_pair_spec (decoded : DecodedPlan) (M : Interp) (identify : Usize → GTerm)
    (pc left right : Nat) (incoming : Key) (leftSummary rightSummary : Option Key)
    (leftSlots rightSlots : Option demand.Slots) (normal : Normal incoming) (valid : Usize → Prop)
    (read : decoded.nodes[pc]? = some (.both left right))
    (leftKnown : KeyCertified decoded identify valid left leftSummary)
    (rightKnown : KeyCertified decoded identify valid right rightSummary)
    (canonical : ∀ (a b : Usize), valid a → valid b → identify a = identify b → a = b)
    (incomingValid : Grounds valid incoming) :
    plan.narrow_pair incoming leftSummary rightSummary leftSlots rightSlots ⦃ result =>
      PairAt decoded M identify valid pc left right incoming result ⦄ := by
  have atSide (side : Nat) (summary : Option Key) (slotInfo : Option demand.Slots)
      (known : KeyCertified decoded identify valid side summary) :
      plan.narrow_input incoming summary slotInfo ⦃ result => RoutedInputAt identify incoming summary result ⦄ := by
    apply narrow_input_spec identify incoming summary slotInfo normal
    · intro facts eq
      have restored : KeyCertified decoded identify valid side (some facts) := eq ▸ known
      exact restored.1.1
    · intro facts kept eq subset a b aSlot bSlot first second equal
      have restored : KeyCertified decoded identify valid side (some facts) := eq ▸ known
      exact canonical a b (incomingValid aSlot a first) (restored.1.2 bSlot b (subset second)) equal
  unfold plan.narrow_pair
  step with atSide right rightSummary leftSlots rightKnown as ⟨leftRoute, leftResult⟩
  step with atSide left leftSummary rightSlots leftKnown as ⟨rightRoute, rightResult⟩
  cases leftRoute <;> cases rightRoute
  · rw [WP.spec_ok]
    rintro depth σ ⟨input, proven⟩
    exact impossible_input identify incoming rightSummary leftResult input
      (certified_sound decoded rightKnown.2 (required_children decoded M read proven).2)
  · rw [WP.spec_ok]
    rintro depth σ ⟨input, proven⟩
    exact impossible_input identify incoming rightSummary leftResult input
      (certified_sound decoded rightKnown.2 (required_children decoded M read proven).2)
  · rw [WP.spec_ok]
    rintro depth σ ⟨input, proven⟩
    exact impossible_input identify incoming leftSummary rightResult input
      (certified_sound decoded leftKnown.2 (required_children decoded M read proven).1)
  · rename_i leftKey rightKey
    rw [WP.spec_ok]
    obtain ⟨leftNormal, rightFacts, keptRight, someRight, subRight, fromRight, originsL⟩ :=
      accepted_input identify incoming rightSummary leftKey leftResult
    obtain ⟨rightNormal, leftFacts, keptLeft, someLeft, subLeft, fromLeft, originsR⟩ :=
      accepted_input identify incoming leftSummary rightKey rightResult
    have certifiedLeft : Certified decoded left (some (decodeBindings identify leftFacts)) :=
      by simpa [someLeft, decodeSummary] using leftKnown.2
    have certifiedRight : Certified decoded right (some (decodeBindings identify rightFacts)) :=
      by simpa [someRight, decodeSummary] using rightKnown.2
    have addedGround (child kept : Key) (opposite : Nat) (facts : Option Key)
        (cert : KeyCertified decoded identify valid opposite facts)
        (subset : ∃ out, facts = some out ∧ cells kept ⊆ cells out)
        (origins : cells child ⊆ cells incoming ++ cells kept) : Grounds valid child := by
      obtain ⟨out, rfl, retained⟩ := subset
      intro slot term present
      rcases List.mem_append.mp (origins present) with old | extra
      · exact incomingValid slot term old
      · exact cert.1.2 slot term (retained extra)
    have children : ChildRoutes decoded M (decodeBindings identify incoming) left right
        (decodeBindings identify leftKey) (decodeBindings identify rightKey) := by
      exact ⟨decodeBindings identify keptLeft, decodeBindings identify keptRight, fromRight, fromLeft,
        fun _ _ actual => holds_subset (decode_subset identify subLeft)
          (certified_sound decoded certifiedLeft actual),
        fun _ _ actual => holds_subset (decode_subset identify subRight)
          (certified_sound decoded certifiedRight actual)⟩
    exact ⟨leftNormal, rightNormal,
      addedGround leftKey keptRight right rightSummary rightKnown ⟨rightFacts, someRight, subRight⟩ originsL,
      addedGround rightKey keptLeft left leftSummary leftKnown ⟨leftFacts, someLeft, subLeft⟩ originsR, children,
      fun _ σ => both_routes_exact read certifiedLeft certifiedRight
        (decode_subset identify subLeft) (decode_subset identify subRight) fromRight fromLeft σ⟩


theorem activation_from_spec (decoded : DecodedPlan) (M : Interp) (identify : Usize → GTerm)
    (valid : Usize → Prop) (nodes : Slice plan.Instruction) (summaries : Slice (Option Key))
    (count pc : Usize) (key : Key) (size : count.val = nodes.val.length)
    (present : pc.val < nodes.val.length) (normal : Normal key) (ground : Grounds valid key)
    (known : FullReadout (KeyCertified decoded identify valid) nodes summaries.val)
    (canonical : ∀ (a b : Usize), valid a → valid b → identify a = identify b → a = b) :
    plan.activation_from count summaries pc key ⦃ allowed =>
      allowed = false → EmptyDemand decoded M ⟨pc.val, decodeBindings identify key⟩ ⦄ := by
  unfold plan.activation_from
  step with read_mandatory_spec (KeyCertified decoded identify valid) nodes count pc summaries
    size present known as ⟨summary, _, admissible⟩
  apply permits_activation_spec decoded M identify pc.val key summary valid normal admissible
  intro facts found a b slotA slotB memberA memberB equal
  have cert : KeyCertified decoded identify valid pc.val (some facts) := found ▸ admissible
  exact canonical a b (ground slotA a memberA) (cert.1.2 slotB b memberB) equal

theorem pair_from_spec (decoded : DecodedPlan) (M : Interp) (identify : Usize → GTerm)
    (valid : Usize → Prop) (nodes : Slice plan.Instruction) (summaries : Slice (Option Key))
    (count left right : Usize) (pc : Nat) (key : Key) (leftSlots rightSlots : Option demand.Slots)
    (size : count.val = nodes.val.length) (leftInRange : left.val < nodes.val.length)
    (rightInRange : right.val < nodes.val.length)
    (read : decoded.nodes[pc]? = some (.both left.val right.val))
    (normal : Normal key) (ground : Grounds valid key)
    (known : FullReadout (KeyCertified decoded identify valid) nodes summaries.val)
    (canonical : ∀ (a b : Usize), valid a → valid b → identify a = identify b → a = b) :
    plan.pair_from count summaries key left right leftSlots rightSlots ⦃ output =>
      PairAt decoded M identify valid pc left.val right.val key output ⦄ := by
  unfold plan.pair_from
  step with read_mandatory_spec (KeyCertified decoded identify valid) nodes count left summaries
    size leftInRange known as ⟨leftSummary, _, leftKnown⟩
  step with read_mandatory_spec (KeyCertified decoded identify valid) nodes count right summaries
    size rightInRange known as ⟨rightSummary, _, rightKnown⟩
  exact narrow_pair_spec decoded M identify pc left.val right.val key leftSummary rightSummary
    leftSlots rightSlots normal valid read leftKnown rightKnown canonical ground


/-- Successful native routing supplies every semantic premise of the
conjunctive scheduler obligation. The registered cursors and their
delivery horizon are provided by the agenda/storage simulation. -/
theorem pair_progress_of_service (decoded : DecodedPlan) (M : Interp) (identify : Usize → GTerm)
    (valid : Usize → Prop) (active : Demand → Prop) (obs : Observed)
    (pc left right : Nat) (incoming : Key) (result : Option (Key × Key))
    (reachable : PairAt decoded M identify valid pc left right incoming result)
    (served : ∀ l r, result = some (l, r) →
      active ⟨left, decodeBindings identify l⟩ ∧ active ⟨right, decodeBindings identify r⟩ ∧
      ∀ earlier, ∃ later, ∀ σ,
        obs earlier ⟨left, decodeBindings identify l⟩ σ →
        obs earlier ⟨right, decodeBindings identify r⟩ σ →
        obs later ⟨pc, decodeBindings identify incoming⟩ σ) :
    EmptyDemand decoded M ⟨pc, decodeBindings identify incoming⟩ ∨
      ∃ (leftFacts rightFacts leftKey rightKey : Bindings),
        Narrowed (decodeBindings identify incoming) rightFacts leftKey ∧
        Narrowed (decodeBindings identify incoming) leftFacts rightKey ∧
        (∀ depth σ, decoded.DerivesWithin M depth left σ → Holds leftFacts σ) ∧
        (∀ depth σ, decoded.DerivesWithin M depth right σ → Holds rightFacts σ) ∧
        active ⟨left, leftKey⟩ ∧ active ⟨right, rightKey⟩ ∧
        ∀ earlier, ∃ later, ∀ σ, obs earlier ⟨left, leftKey⟩ σ →
          obs earlier ⟨right, rightKey⟩ σ → obs later ⟨pc, decodeBindings identify incoming⟩ σ := by
  rcases result with _ | ⟨l, r⟩
  · exact Or.inl reachable
  · obtain ⟨leftFacts, rightFacts, routedL, routedR, mandatoryL, mandatoryR⟩ :=
      reachable.2.2.2.2.1
    obtain ⟨activeL, activeR, horizon⟩ := served l r rfl
    exact Or.inr ⟨leftFacts, rightFacts, _, _, routedL, routedR, mandatoryL, mandatoryR, activeL, activeR, horizon⟩

/-- A native call route projects keys to its formal ports and preserves
the exact same ground term handles. -/
theorem call_route_spec (identify : Usize → GTerm) (valid : Usize → Prop)
    (key : Key) (left right : Usize) (normal : Normal key) (ground : Grounds valid key) :
    demand.into_call key left right ⦃ result =>
      Normal result ∧ Grounds valid result ∧ ProjectsCall (decodeBindings identify key)
        (decodeBindings identify result) left.val right.val ⦄ := by
  apply WP.spec_mono (WP.spec_and (into_call_spec key left right normal)
    (into_call_decoded_spec identify key left right normal))
  rintro out ⟨⟨_, raw⟩, registered, projected⟩
  refine ⟨registered, ?_, projected⟩
  intro slot term stored
  rcases (raw slot term).mp stored with ⟨_, fromLeft⟩ | ⟨_, fromRight⟩
  · exact ground left term fromLeft
  · exact ground right term fromRight

/-- A native Hide route shifts every binding; overflow is a capacity
report, while success retains the original canonical ground handles. -/
theorem hide_route_spec (identify : Usize → GTerm) (valid : Usize → Prop)
    (key : Key) (count : Usize) (normal : Normal key) (ground : Grounds valid key) :
    demand.into_hidden_body key count ⦃ result =>
      match result with
      | none => ∃ slot term, (slot, term) ∈ cells key ∧ Usize.max < slot.val + count.val
      | some body => Normal body ∧ Grounds valid body ∧ Shifted count.val
          (decodeBindings identify key) (decodeBindings identify body) ⦄ := by
  apply WP.spec_mono (WP.spec_and (into_hidden_body_records_spec key count normal)
    (into_hidden_body_decoded_spec identify key count normal))
  rintro out ⟨raw, decoded⟩
  cases out with
  | none => exact raw
  | some body =>
    refine ⟨raw.1, ?_, decoded.2⟩
    intro slot term stored
    obtain ⟨parent, original, _⟩ := raw.2.1 slot term stored
    exact ground parent term original

end RwLogVerified.RuntimeRoutes
