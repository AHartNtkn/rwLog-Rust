import RwLogVerified.SynthesisWitness.Terms

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog alloc.vec

namespace RwLogVerified.SynthesisWitness

open RwLog.Optimized.Synthesis (Syntax Provenance Observation)
open RwLog.Optimized.SynthesisIndex (Index index_exact)
open SynthesisIndex (Encodes Token RowsAt ProvenanceAt ReadCapacity)
open SynthesisPoint (GroundAt Growth)

variable {nm : Option Nat → Sym} {names : Nat → Name}

def WitnessAt {slots : Nat} (nm : Option Nat → Sym) (before after : store.Store)
    (selected : Index slots) (request : synthesis_witness.Selection) (allowance : Usize)
    (witness : synthesis_witness.Witness) : Prop :=
  witness.root = request.root ∧ witness.ordinal = request.ordinal ∧
  request.ordinal.val < selected.count ∧ witness.next.val = request.ordinal.val + 1 ∧
  witness.visited.val ≤ request.limits.visits.val ∧
  ∃ program tokens, selected.read request.ordinal.val = some program ∧ Encodes program tokens ∧
    tokens.length ≤ request.limits.tokens.val ∧ cost tokens ≤ allowance.val ∧
    Growth before after (cost tokens) ∧ GroundAt nm after witness.program program.encode

def ReadAt {slots : Nat} (nm : Option Nat → Sym) (before after : store.Store)
    (selected : Index slots) (request : synthesis_witness.Selection) (allowance : Usize) :
    core.result.Result synthesis_witness.Read synthesis_witness.Error → Prop
  | .Ok (.Witness witness) => WitnessAt nm before after selected request allowance witness
  | .Ok .Done => after = before ∧ selected.count ≤ request.ordinal.val ∧ selected.read request.ordinal.val = none
  | .Err (.Read error) => after = before ∧ request.ordinal.val < selected.count ∧ ReadCapacity error
  | .Err .ConstructionLimit => after = before ∧ request.ordinal.val < selected.count ∧
      ∃ program tokens, selected.read request.ordinal.val = some program ∧ Encodes program tokens ∧
        ¬(Room before allowance.val ∧ cost tokens ≤ allowance.val)

/-- The actual Store entry retains the checked ordinal, with failure leaving
the whole arena unchanged. Its success emits exactly one selected syntax. -/
theorem read_spec {slots cap : Nat} (arena : store.Store) (packed : synthesis_index.Index)
    (model : List (Index slots)) (grammar : Provenance slots) (request : synthesis_witness.Selection)
    (symbols : synthesis_witness.Symbols) (allowance : Usize)
    (hrows : RowsAt cap packed.rows.val model) (hgrammar : ProvenanceAt slots packed.rows.val request.root.val grammar)
    (hinv : Inv arena) (hsym : SymbolsAt nm symbols) :
    synthesis_witness.read arena packed request symbols allowance ⦃ out after =>
      ReadAt nm arena after (RwLog.Optimized.SynthesisIndex.index grammar) request allowance out ⦄ := by
  unfold synthesis_witness.read
  step with SynthesisIndex.read_provenance_spec packed request.root model grammar request.ordinal request.limits hrows hgrammar
    as ⟨selected, hselected⟩
  cases selected with
  | Err error =>
    rw [WP.spec_ok]
    exact ⟨rfl, hselected⟩
  | Ok selected =>
    cases selected with
    | Done =>
      rw [WP.spec_ok]
      exact ⟨rfl, hselected⟩
    | Witness tokens next visited =>
      obtain ⟨hord, hnext, hvisited, hlength, program, hprogram, hencode⟩ := hselected
      step with room_spec arena allowance as ⟨room, hroom⟩
      split
      · rename_i hr
        have hroom' := hroom.mp hr
        step with reserve_spec allowance tokens.deref as ⟨fits, hfits⟩
        split
        · rename_i hf
          have hcost : cost tokens.val ≤ allowance.val := by
            simpa only [Vec.deref, Slice.from_val] using hfits.mp hf
          have henough := hroom'.mono hcost
          have htokens : tokens.deref.val.drop (0#usize).val = tokens.val ++ [] := by
            have hz : (0#usize).val = 0 := by scalar_tac
            simp only [hz, Vec.deref, Slice.from_val, List.drop_zero, List.append_nil]
          step with emit_spec hencode arena tokens.deref 0#usize symbols [] hsym hinv henough htokens
            as ⟨programId, _, after, hg, _, hcode⟩
          exact ⟨rfl, rfl, hord, hnext, hvisited, program, tokens.val, hprogram, hencode, hlength, hcost, hg, hcode⟩
        · rename_i hf
          rw [WP.spec_ok]
          refine ⟨rfl, hord, program, tokens.val, hprogram, hencode, fun h => hf (hfits.mpr ?_)⟩
          simpa only [Vec.deref, Slice.from_val] using h.2
      · rename_i hr
        rw [WP.spec_ok]
        exact ⟨rfl, hord, program, tokens.val, hprogram, hencode, fun h => hr (hroom.mpr h.1)⟩

private theorem read_state {slots : Nat} {before after : store.Store} {selected : Index slots}
    {request : synthesis_witness.Selection} {allowance : Usize}
    {out : core.result.Result synthesis_witness.Read synthesis_witness.Error}
    (h : ReadAt nm before after selected request allowance out) :
    after = before ∨ ∃ ticks, Growth before after ticks := by
  cases out with
  | Ok selectedRead =>
    cases selectedRead with
    | Done => exact Or.inl h.1
    | Witness _ =>
      obtain ⟨_, _, _, _, _, _, tokens, _, _, _, _, hg, _⟩ := h
      exact Or.inr ⟨cost tokens, hg⟩
  | Err error =>
    cases error <;> exact Or.inl h.1

/-- Materialization changes only the arena of the retained evaluator. The
source definitions and memo are returned exactly. -/
theorem prepare_spec {slots cap : Nat} (session : eval.Unfolding) (P : Program)
    (packed : synthesis_index.Index) (model : List (Index slots)) (grammar : Provenance slots)
    (request : synthesis_witness.Selection) (symbols : synthesis_witness.Symbols) (allowance : Usize)
    (hrows : RowsAt cap packed.rows.val model) (hgrammar : ProvenanceAt slots packed.rows.val request.root.val grammar)
    (hs : UnfoldingAt nm names P session) (hsym : SymbolsAt nm symbols) :
    synthesis_witness.prepare session packed request symbols allowance ⦃ out next =>
      UnfoldingAt nm names P next ∧ next.definitions = session.definitions ∧ next.memo = session.memo ∧
      ReadAt nm session.arena next.arena (RwLog.Optimized.SynthesisIndex.index grammar) request allowance out ⦄ := by
  unfold synthesis_witness.prepare eval.Unfolding.prepare_synthesis_witness
  step with read_spec session.arena packed model grammar request symbols allowance
    hrows hgrammar hs.arena hsym as ⟨out, arena, hout⟩
  rcases read_state hout with he | ⟨_, hg⟩
  · subst arena
    exact ⟨hs, hout⟩
  · exact ⟨⟨hg.inv, hs.definitions.extends hg.extension, hs.memo.extends hg.extension⟩, hout⟩

/-- The selected ordinal supplies the existing source point builder's
program representation. The point denotes that syntax in the same evaluator. -/
theorem point_from_witness_spec {slots : Nat} (before : store.Store)
    (session : eval.Unfolding) (P : Program) (grammar : Provenance slots)
    (selected : synthesis_witness.Selection) (witness : synthesis_witness.Witness)
    (construction : Usize) (request : synthesis_point.Request)
    (environment : Slice U128) (symbols : synthesis_point.Symbols) (allowance : Usize)
    (observation : Observation slots)
    (h : WitnessAt nm before session.arena (RwLog.Optimized.SynthesisIndex.index grammar)
      selected construction witness)
    (hs : UnfoldingAt nm names P session) (hsy : SynthesisPoint.SymbolsAt nm symbols)
    (hprogram : request.program = witness.program) (harg : request.argument.val = observation.argument)
    (henv : environment.val.map (fun n => n.val) = observation.environment.toList) :
    ∃ program : Syntax slots,
      (RwLog.Optimized.SynthesisIndex.index grammar).read selected.ordinal.val = some program ∧
      grammar.Contains program ∧
      synthesis_point.prepare session request environment symbols allowance ⦃ out next =>
        UnfoldingAt nm names P next ∧ next.definitions = session.definitions ∧ next.memo = session.memo ∧
        SynthesisPoint.BuiltAt nm names session.arena next.arena request environment allowance program observation out ⦄ := by
  obtain ⟨_, _, _, _, _, program, _, hread, _, _, _, _, hcode⟩ := h
  have hcontains := ((index_exact grammar).2 program).mp ⟨_, hread⟩
  exact ⟨program, hread, hcontains, SynthesisPoint.prepare_spec nm names session P request environment symbols
    allowance program observation hs hsy ⟨by rwa [hprogram], harg, henv⟩⟩

end RwLogVerified.SynthesisWitness
