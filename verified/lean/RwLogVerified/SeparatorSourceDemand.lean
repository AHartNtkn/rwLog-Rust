import RwLogVerified.SeparatorSession

/-!
# Source boundary demand on a closed separator path

The demand reader may extend a scratch carrier. Only coordinates in its
original prefix address the retained rows. Restriction projects an exact
source relation onto its opposite boundary.
-/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core RwLog

namespace RwLogVerified.SeparatorSourceDemand

open RwLogVerified.FiniteClosure (Fact)
open RwLogVerified.FinitePlan (FactAt FactsAt VerticesAt GroundAt decode decode_injective)
open RwLogVerified.SeparatorSession (SessionAt TermsAt Restricted OrientedPair Live)
open rwlog_core.separator_source.session
open rwlog_core.separator_source.session.source_demand

variable {nm : Option Nat → Sym} {names : Nat → Name}

def coordinate {α : Type} (side : From) (pair : α × α) : α :=
  match side with
  | .Left => pair.1
  | .Right => pair.2

def PinsAt (facts : List Fact) (side : From) (width : Nat) (pins : List Usize) : Prop :=
  ∀ position, position ∈ pins ↔ position.val < width ∧
    ∃ raw ∈ facts, coordinate side raw = position

def CandidatesAt (width : Nat) (candidates : List Usize) : Prop :=
  ∀ position, position ∈ candidates ↔ position.val < width

def DemandAt (P : Program) (demand : Rel) (side : From) (term : GTerm) : Prop :=
  ∃ pair ∈ P.pairs demand, coordinate side pair = term

def Projected (P : Program) (query demand : Rel) (boundary side : From) (term : GTerm) : Prop :=
  ∃ pin, DemandAt P demand side pin ∧ OrientedPair boundary pin term ∈ P.pairs query

private theorem coordinate_fact {terms : List GTerm} {raw : Fact} {pair : GTerm × GTerm}
    (h : FactAt terms raw pair) (side : From) :
    terms[(coordinate side raw).val]? = some (coordinate side pair) := by
  cases side
  · exact h.1
  · exact h.2

private theorem fact_at_mem {terms : List GTerm} {facts : List Fact} {pairs : List (GTerm × GTerm)}
    (h : FactsAt terms facts pairs) (raw : Fact) (hm : raw ∈ facts) :
    ∃ pair ∈ pairs, FactAt terms raw pair := by
  induction h with
  | nil => exact (List.not_mem_nil hm).elim
  | cons hf _ ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨_, List.mem_cons_self, hf⟩
    · obtain ⟨pair, hp, hf⟩ := ih hm
      exact ⟨pair, List.mem_cons_of_mem _ hp, hf⟩

private theorem pair_at_mem {terms : List GTerm} {facts : List Fact} {pairs : List (GTerm × GTerm)}
    (h : FactsAt terms facts pairs) (pair : GTerm × GTerm) (hm : pair ∈ pairs) :
    ∃ raw ∈ facts, FactAt terms raw pair := by
  induction h with
  | nil => exact (List.not_mem_nil hm).elim
  | cons hf _ ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨_, List.mem_cons_self, hf⟩
    · obtain ⟨raw, hr, hf⟩ := ih hm
      exact ⟨raw, List.mem_cons_of_mem _ hr, hf⟩

private theorem decode_prefix (terms extra : List GTerm) (position : Usize)
    (h : position.val < terms.length) :
    decode (terms ++ extra) position = decode terms position := by
  unfold decode
  rw [List.getElem?_append_left h]

private theorem owner_covers {P : Program} {q : Rel} {session : Session} {terms : List GTerm}
    (h : SessionAt nm P q session terms) (boundary : From) (witness result : GTerm)
    (hr : OrientedPair boundary witness result ∈ P.pairs q) :
    ∃ pin candidate : Usize, pin.val < session.vertices.val.length ∧
      candidate.val < session.vertices.val.length ∧
      decode terms pin = witness ∧ decode terms candidate = result := by
  rw [h.source] at hr
  obtain ⟨⟨left, right⟩, ⟨⟨hl, hr⟩, _⟩, he⟩ := hr
  cases boundary
  · have he' : (decode terms left, decode terms right) = (witness, result) := he
    exact ⟨left, right, h.width ▸ hl, h.width ▸ hr, (Prod.mk.inj he').1, (Prod.mk.inj he').2⟩
  · have he' : (decode terms left, decode terms right) = (result, witness) := he
    exact ⟨right, left, h.width ▸ hr, h.width ▸ hl, (Prod.mk.inj he').2, (Prod.mk.inj he').1⟩

/-- A projected source demand is exactly the checked restriction fed to the
closed path. New scratch coordinates cannot witness a pair in that path. -/
theorem projected_eq {P : Program} {q demand : Rel} {session : Session} {terms : List GTerm}
    (h : SessionAt nm P q session terms) (boundary side : From) (grown : List store.TermId)
    (extra : List GTerm) (facts : List Fact) (pairs : List (GTerm × GTerm))
    (hv : VerticesAt nm session.arena.nodes.val grown (terms ++ extra))
    (hf : FactsAt (terms ++ extra) facts pairs) (hd : P.pairs demand = {pair | pair ∈ pairs})
    (pins candidates : List Usize)
    (hp : PinsAt facts side session.vertices.val.length pins)
    (hc : CandidatesAt session.vertices.val.length candidates) (ground : GTerm) :
    Restricted P q terms boundary pins candidates ground ↔ Projected P q demand boundary side ground := by
  constructor
  · rintro ⟨candidate, _, he, pin, hpin, hrel⟩
    obtain ⟨hlive, raw, hraw, hcoord⟩ := (hp pin).mp hpin
    obtain ⟨pair, hpair, hfact⟩ := fact_at_mem hf raw hraw
    have hpref : pin.val < terms.length := h.vertices.length ▸ hlive
    have hvalue : decode (terms ++ extra) pin = coordinate side pair := by
      simp only [decode, ← hcoord, coordinate_fact hfact side, Option.getD_some]
    have eq := (decode_prefix terms extra pin hpref).symm.trans hvalue
    exact ⟨decode terms pin, ⟨pair, hd.symm ▸ hpair, eq.symm⟩, hrel⟩
  · rintro ⟨witness, ⟨pair, hpair, hcoord⟩, hrel⟩
    obtain ⟨pin, candidate, hpin, hcand, hvalue, hresult⟩ := owner_covers h boundary witness ground hrel
    have hw : pair ∈ pairs := by
      change pair ∈ {pair | pair ∈ pairs}
      rw [← hd]
      exact hpair
    obtain ⟨raw, hraw, hfact⟩ := pair_at_mem hf pair hw
    have hdecoded : decode (terms ++ extra) (coordinate side raw) = witness := by
      simp only [decode, coordinate_fact hfact side, Option.getD_some, hcoord]
    have hrawLive : (coordinate side raw).val < grown.length :=
      hv.length.symm ▸ (List.getElem?_eq_some_iff.mp (coordinate_fact hfact side)).1
    have hpref : pin.val < terms.length := h.vertices.length ▸ hpin
    have hpinLive : pin.val < grown.length := hv.length.symm ▸
      hpref.trans_le (by simp only [List.length_append, Nat.le_add_right])
    have he := decode_injective hv (coordinate side raw) pin hrawLive hpinLive
      (hdecoded.trans ((decode_prefix terms extra pin hpref).trans hvalue).symm)
    exact ⟨candidate, (hc candidate).mpr hcand, hresult, pin,
      (hp pin).mpr ⟨hpin, raw, hraw, he⟩, hvalue.symm ▸ hrel⟩


private theorem CandidatesAt.live {width : Nat} {positions : List Usize}
    (h : CandidatesAt width positions) : Live positions width :=
  fun position hp => (h position).mp hp

private theorem PinsAt.live {facts : List Fact} {side : From} {width : Nat} {pins : List Usize}
    (h : PinsAt facts side width pins) : Live pins width :=
  fun position hp => ((h position).mp hp).1

private theorem CandidatesAt.push {positions : List Usize} (next : Usize)
    (h : CandidatesAt next.val positions) :
    CandidatesAt (next.val + 1) (positions ++ [next]) := by
  intro position
  rw [List.mem_append, List.mem_singleton, h]
  constructor
  · rintro (hl | rfl) <;> omega
  · intro hl
    by_cases hb : position.val < next.val
    · exact Or.inl hb
    · exact Or.inr (by scalar_tac)

private theorem PinsAt.snoc {facts : List Fact} {side : From} {width : Nat} {pins : List Usize}
    (h : PinsAt facts side width pins) (raw : Fact) :
    PinsAt (facts ++ [raw]) side width
      (pins ++ if (coordinate side raw).val < width then [coordinate side raw] else []) := by
  intro position
  rw [List.mem_append, h position]
  simp only [List.mem_append, List.mem_singleton]
  by_cases hlive : (coordinate side raw).val < width
  · rw [ite_eq_left hlive, List.mem_singleton]
    constructor
    · rintro (⟨hvalid, seen, hseen, hpos⟩ | rfl)
      · exact ⟨hvalid, seen, Or.inl hseen, hpos⟩
      · exact ⟨hlive, raw, Or.inr rfl, rfl⟩
    · rintro ⟨hvalid, seen, hseen | rfl, hpos⟩
      · exact Or.inl ⟨hvalid, seen, hseen, hpos⟩
      · exact Or.inr hpos.symm
  · rw [ite_eq_right hlive, List.mem_nil_iff, or_false]
    constructor
    · rintro ⟨hvalid, seen, hseen, hpos⟩
      exact ⟨hvalid, seen, Or.inl hseen, hpos⟩
    · rintro ⟨hvalid, seen, hseen | rfl, hpos⟩
      · exact ⟨hvalid, seen, hseen, hpos⟩
      · exact (hlive (hpos.symm ▸ hvalid)).elim


private def CarrierLoopAt (vertices : List store.TermId) (handles : List store.TermId)
    (positions : List Usize) (next : Nat) : Prop :=
  next ≤ vertices.length ∧ handles = vertices.take next ∧ positions.length = next ∧
    CandidatesAt next positions

private theorem carrier_loop_spec (vertices : Slice store.TermId) (handles : Vec store.TermId)
    (positions : Vec Usize) (next : Usize)
    (h : CarrierLoopAt vertices.val handles.val positions.val next.val) :
    carrier_loop vertices handles positions next ⦃ copied indices =>
      copied.val = vertices.val ∧ indices.val.length = vertices.val.length ∧
        CandidatesAt vertices.val.length indices.val ⦄ := by
  unfold carrier_loop
  apply loop.spec_decr_nat (fun state : Vec store.TermId × Vec Usize × Usize =>
      vertices.val.length - state.2.2.val)
    (fun state => CarrierLoopAt vertices.val state.1.val state.2.1.val state.2.2.val)
  · rintro ⟨copied, indices, current⟩ ⟨hle, hcopy, hlen, hpos⟩
    change current.val ≤ vertices.val.length at hle
    change copied.val = vertices.val.take current.val at hcopy
    change indices.val.length = current.val at hlen
    change CandidatesAt current.val indices.val at hpos
    unfold carrier_loop.body
    dsimp only
    split
    · have hi : current.val < vertices.val.length := by scalar_tac
      have hroom : current.val < Usize.max := hi.trans_le vertices.length_ineq
      have hs : copied.val.length < Usize.max := by
        rw [hcopy, List.length_take, Nat.min_eq_left hle]
        exact hroom
      step with Slice.index_usize_spec vertices current hi as ⟨handle, hhandle⟩
      step with Vec.push_spec copied handle hs as ⟨nextHandles, hh⟩
      step with Vec.push_spec indices current (hlen.symm ▸ hroom) as ⟨nextPositions, hp⟩
      step with Usize.add_spec (x := current) (y := 1#usize) (by scalar_tac) as ⟨after, hafter⟩
      have ha : after.val = current.val + 1 := by scalar_tac
      refine ⟨⟨by omega, ?_, ?_, ?_⟩, by omega⟩
      · rw [hh, hcopy, ha, List.take_succ_eq_append_getElem hi, hhandle]
      · rw [hp, List.length_append, List.length_singleton, hlen, ha]
      · rw [hp, ha]
        exact CandidatesAt.push current hpos
    · have he : current.val = vertices.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr ⟨by simpa only [he, List.take_length] using hcopy, hlen.trans he,
        he ▸ hpos⟩
  · exact h

private theorem carrier_spec (vertices : Slice store.TermId) :
    carrier vertices ⦃ copied indices => copied.val = vertices.val ∧
      indices.val.length = vertices.val.length ∧ CandidatesAt vertices.val.length indices.val ⦄ := by
  apply carrier_loop_spec
  simp [CarrierLoopAt, CandidatesAt]

private theorem pick_spec (side : From) (fact : Fact) :
    (match side with
      | .Left => ok fact.1
      | .Right => ok fact.2) ⦃ position => position = coordinate side fact ⦄ := by
  cases side <;> exact (WP.spec_ok _).mpr rfl

private theorem push_pin_spec (pins : Vec Usize) (position width : Usize)
    (hroom : pins.val.length < Usize.max) :
    (if position < width then Vec.push pins position else ok pins) ⦃ next =>
      next.val = pins.val ++ (if position.val < width.val then [position] else []) ⦄ := by
  split
  · have hp : position.val < width.val := by scalar_tac
    step with Vec.push_spec pins position hroom as ⟨next, hnext⟩
    simpa only [ite_eq_left hp] using hnext
  · have hp : ¬ position.val < width.val := by scalar_tac
    exact (WP.spec_ok _).mpr (by simp only [ite_eq_right hp, List.append_nil])

private def PinLoopAt (facts : List Fact) (side : From) (width : Usize)
    (pins : Vec Usize) (next : Usize) : Prop :=
  next.val ≤ facts.length ∧ pins.val.length ≤ next.val ∧
    PinsAt (facts.take next.val) side width.val pins.val

private theorem select_pins_loop_spec (facts : Slice Fact) (side : From) (width : Usize)
    (pins : Vec Usize) (next : Usize) (h : PinLoopAt facts.val side width pins next) :
    select_pins_loop facts side width pins next ⦃ result =>
      result.val.length ≤ facts.val.length ∧ PinsAt facts.val side width.val result.val ⦄ := by
  unfold select_pins_loop
  apply loop.spec_decr_nat (fun state : Vec Usize × Usize => facts.val.length - state.2.val)
    (fun state => PinLoopAt facts.val side width state.1 state.2)
  · rintro ⟨positions, current⟩ ⟨hle, hlen, hpos⟩
    change current.val ≤ facts.val.length at hle
    change positions.val.length ≤ current.val at hlen
    change PinsAt (facts.val.take current.val) side width.val positions.val at hpos
    unfold select_pins_loop.body
    dsimp only
    split
    · have hi : current.val < facts.val.length := by scalar_tac
      step with Slice.index_usize_spec facts current hi as ⟨raw, hraw⟩
      obtain ⟨left, right⟩ := raw
      step with pick_spec side (left, right) as ⟨position, hposition⟩
      have hroom := hlen.trans_lt (hi.trans_le facts.length_ineq)
      step with push_pin_spec positions position width hroom as ⟨selected, hselected⟩
      step with Usize.add_spec (x := current) (y := 1#usize) (by scalar_tac) as ⟨after, hafter⟩
      have ha : after.val = current.val + 1 := by scalar_tac
      have hnew : selected.val.length ≤ after.val := by
        rw [hselected, ha, List.length_append]
        split <;> simp only [List.length_nil, List.length_singleton] <;> omega
      have htake : facts.val.take (current.val + 1) = facts.val.take current.val ++ [(left, right)] :=
        hraw.symm ▸ List.take_succ_eq_append_getElem hi
      refine ⟨⟨by omega, hnew, ?_⟩, by omega⟩
      rw [hselected, hposition, ha, htake]
      exact PinsAt.snoc hpos (left, right)
    · have he : current.val = facts.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr ⟨he ▸ hlen, by simpa only [he, List.take_length] using hpos⟩
  · exact h

private theorem select_pins_spec (facts : Slice Fact) (side : From) (width : Usize) :
    select_pins facts side width ⦃ result =>
      result.val.length ≤ facts.val.length ∧ PinsAt facts.val side width.val result.val ⦄ := by
  apply select_pins_loop_spec
  simp [PinLoopAt, PinsAt]

open RwLogVerified.FinitePlan (read_facts_spec readFactsBudget readFactsSlots readFactsSlots_le_budget)

def readAllowance (arena : store.Store) (demand : Rel) : Nat :=
  1 + readFactsBudget arena.nodes.val.length demand

structure Retains (nm : Option Nat → Sym) (P : Program) (q : Rel) (terms : List GTerm)
    (before after : Session) (allowance : Nat) : Prop where
  nodes : after.arena.nodes.val = before.arena.nodes.val
  vertices : after.vertices = before.vertices
  path : after.path = before.path
  suffix : after.suffix = before.suffix
  ticks : after.arena.ticks.val ≤ before.arena.ticks.val + allowance
  state : SessionAt nm P q after terms

def DemandPost (nm : Option Nat → Sym) (P : Program) (q demand : Rel) (terms : List GTerm)
    (boundary side : From) (limit : DemandLimits) (before after : Session) (result : DemandProjection) : Prop :=
  Retains nm P q terms before after (readAllowance before.arena demand) ∧
    match result with
    | .Complete handles lookups =>
      handles.val.length ≤ before.vertices.val.length ∧
      lookups.val ≤ limit.lookups.val ∧ lookups.val ≤ before.vertices.val.length * readFactsSlots demand ∧
      ∀ ground, TermsAt nm after.arena handles.val ground ↔ Projected P q demand boundary side ground
    | .Unsupported | .CapacityLimit => True

private theorem state_after_read {P : Program} {q : Rel} {session : Session} {terms : List GTerm}
    (h : SessionAt nm P q session terms) (out : store.Store) (hi : Inv out)
    (hn : out.nodes.val = session.arena.nodes.val) :
    SessionAt nm P q { session with arena := out } terms := by
  refine ⟨hi, ?_, h.path, h.width, h.root, h.closed, h.source⟩
  change VerticesAt nm out.nodes.val session.vertices.val terms
  rw [hn]
  exact h.vertices

/-- The extracted dispatcher reads the supported source restriction once.
It preserves the compiled path across accepted, unsupported, and capped demands. -/
theorem project_source_spec {P : Program} {q demand : Rel} {session : Session} {terms : List GTerm}
    (h : SessionAt nm P q session terms) (hnm : Function.Injective nm)
    (boundary side : From) (source : eval.Expr) (limits : DemandLimits)
    (he : ExprAt nm names session.arena source demand)
    (hr : Room session.arena (readAllowance session.arena demand)) :
    source_demand.Session.project_source session boundary side source limits ⦃ result next =>
      DemandPost nm P q demand terms boundary side limits session next result ⦄ := by
  have noWork : Retains nm P q terms session session (readAllowance session.arena demand) :=
    ⟨rfl, rfl, rfl, rfl, Nat.le_add_right _ _, h⟩
  unfold source_demand.Session.project_source
  dsimp only
  step with ProducerStreams.max_slots_spec as ⟨cap, hcap⟩
  split
  · exact (WP.spec_ok _).mpr ⟨noWork, trivial⟩
  split
  · exact (WP.spec_ok _).mpr ⟨noWork, trivial⟩
  step with carrier_spec session.vertices.deref as ⟨handles, candidates, hcopy, hwidth, hall⟩
  have hwidth' : candidates.val.length = session.vertices.val.length := by
    simpa only [Vec.deref, Slice.from_val] using hwidth
  have hcand : CandidatesAt session.vertices.val.length candidates.val := by
    simpa only [Vec.deref, Slice.from_val] using hall
  have hr1 : Room session.arena 1 := hr.mono (Nat.le_add_right _ _)
  step with clear_spec session.arena .A h.inv hr1 as ⟨cleared, hnodes, hticks, hI, hclear, _⟩
  have hv : VerticesAt nm cleared.nodes.val handles.val terms := by
    rw [hnodes, hcopy]
    simpa only [Vec.deref, Slice.from_val] using h.vertices
  have hroom : Room cleared (readFactsBudget cleared.nodes.val.length demand) := by
    rw [hnodes]
    unfold Room at hr ⊢
    unfold readAllowance at hr
    omega
  have hslots : (Vec.new Fact).val.length + readFactsSlots demand ≤ Usize.max := by
    have hle := readFactsSlots_le_budget session.arena.nodes.val.length demand
    unfold Room at hr
    unfold readAllowance at hr
    simp only [Vec.from_val, List.length_nil, Nat.zero_add]
    omega
  step with read_facts_spec cleared handles (Vec.new Fact) source hnm hI
    (he.extends (Extends.of_eq hnodes)) (FinitePlan.groundMemo_empty hclear)
    hv (FinitePlan.FactsAt.nil) hroom hslots as ⟨accepted, out, grown, facts, grownTerms, pairs, hread⟩
  have hn := hread.nodes.trans hnodes
  have hcost : out.ticks.val ≤ session.arena.ticks.val + readAllowance session.arena demand := by
    have hs := hread.cost
    rw [hnodes] at hs
    unfold readAllowance
    omega
  have ha := state_after_read h out hread.inv hn
  have hkeep : Retains nm P q terms session { session with arena := out } (readAllowance session.arena demand) :=
    ⟨hn, rfl, rfl, rfl, hcost, ha⟩
  split
  · rename_i hy
    split
    · exact (WP.spec_ok _).mpr ⟨hkeep, trivial⟩
    step with select_pins_spec facts.deref side session.vertices.len as ⟨pins, hpinLen, hpins⟩
    have hlen : pins.val.length ≤ facts.val.length := by
      simpa only [Vec.deref, Slice.from_val] using hpinLen
    have hpin : PinsAt facts.val side session.vertices.val.length pins.val := by
      simpa only [Vec.deref, Slice.from_val, Vec.len_val] using hpins
    have hf : FactsAt grownTerms facts.val pairs := by simpa only [List.nil_append] using hread.factsAt
    have hfactLen : facts.val.length ≤ readFactsSlots demand :=
      hf.length_eq.trans_le hread.size
    have hd := (hread.supported hy).2 P
    have resultAt := SeparatorSession.project_spec ha boundary pins.deref candidates.deref limits.lookups
    step with resultAt as ⟨result, hresult⟩
    cases result with
    | InvalidBoundary =>
      exact (hresult ⟨by simpa only [Vec.deref, Slice.from_val] using hpin.live,
        by simpa only [Vec.deref, Slice.from_val] using hcand.live⟩).elim
    | WorkLimit => exact (WP.spec_ok _).mpr ⟨hkeep, trivial⟩
    | Complete output lookups =>
      obtain ⟨_, _, hout, htested, hlimit, _, hreport⟩ := hresult
      have hb : lookups.val ≤ candidates.val.length * pins.val.length := by
        simpa only [Vec.deref, Slice.from_val] using htested
      have hbound : candidates.val.length * pins.val.length ≤ limits.lookups.val := by
        simpa only [Vec.deref, Slice.from_val] using hlimit
      have hdemand : candidates.val.length * pins.val.length ≤ session.vertices.val.length * readFactsSlots demand := by
        rw [hwidth']
        exact Nat.mul_le_mul_left _ (hlen.trans hfactLen)
      apply (WP.spec_ok _).mpr
      refine ⟨hkeep, by simpa only [Vec.deref, Slice.from_val, hwidth'] using hout,
        hb.trans hbound, hb.trans hdemand, ?_⟩
      obtain ⟨extra, hextra⟩ := hread.vertex_ext
      intro ground
      have hg : FactsAt (terms ++ extra) facts.val pairs := hextra ▸ hf
      have hV : VerticesAt nm out.nodes.val grown.val (terms ++ extra) := hextra ▸ hread.vertices
      have houtput : TermsAt nm out output.val ground ↔ Restricted P q terms boundary
          pins.val candidates.val ground := by
        simpa only [Vec.deref, Slice.from_val] using hreport ground
      exact houtput.trans
        (projected_eq ha boundary side grown.val extra facts.val pairs hV hg hd
          pins.val candidates.val hpin hcand ground)
  · exact (WP.spec_ok _).mpr ⟨hkeep, trivial⟩


/-- A later source restriction can observe the same table in either direction.
Its source arena and work allowance follow from the first call's retention proof. -/
theorem repeated_source_spec {P : Program} {q first second : Rel}
    {session : Session} {terms : List GTerm}
    (h : SessionAt nm P q session terms) (hnm : Function.Injective nm)
    (firstBoundary firstSide secondBoundary secondSide : From) (firstSource secondSource : eval.Expr)
    (firstLimits secondLimits : DemandLimits)
    (he : ExprAt nm names session.arena firstSource first)
    (hf : ExprAt nm names session.arena secondSource second)
    (hr : Room session.arena (readAllowance session.arena first + readAllowance session.arena second)) :
    (do
      let (a, middle) ← source_demand.Session.project_source session firstBoundary firstSide firstSource firstLimits
      let (b, out) ← source_demand.Session.project_source middle secondBoundary secondSide secondSource secondLimits
      ok (a, b, out)) ⦃ a b out =>
        (∃ middle, DemandPost nm P q first terms firstBoundary firstSide firstLimits session middle a ∧
          DemandPost nm P q second terms secondBoundary secondSide secondLimits middle out b) ∧
        Retains nm P q terms session out
          (readAllowance session.arena first + readAllowance session.arena second) ⦄ := by
  have hrFirst := hr.mono (Nat.le_add_right _ _)
  step with project_source_spec h hnm firstBoundary firstSide firstSource firstLimits he hrFirst
    as ⟨a, middle, hfirst⟩
  have hn := hfirst.1.nodes
  have ht := hfirst.1.ticks
  have hallow : readAllowance middle.arena second = readAllowance session.arena second := by
    unfold readAllowance
    rw [hn]
  have hrSecond : Room middle.arena (readAllowance middle.arena second) := by
    rw [hallow]
    unfold Room at hr ⊢
    omega
  step with project_source_spec hfirst.1.state hnm secondBoundary secondSide secondSource secondLimits
    (hf.extends (Extends.of_eq hn)) hrSecond as ⟨b, out, hsecond⟩
  have hcost := hsecond.1.ticks
  rw [hallow] at hcost
  exact ⟨⟨middle, hfirst, hsecond⟩, hsecond.1.nodes.trans hn,
    hsecond.1.vertices.trans hfirst.1.vertices, hsecond.1.path.trans hfirst.1.path,
    hsecond.1.suffix.trans hfirst.1.suffix, by omega, hsecond.1.state⟩

end RwLogVerified.SeparatorSourceDemand
