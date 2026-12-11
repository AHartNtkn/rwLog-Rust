import RwLogVerified.SynthesisPoint.Environment
import RwLogVerified.SynthesisObservation.Collect

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog

namespace RwLogVerified.SynthesisPoint

open RwLog.Optimized.Synthesis (Syntax Observation numeral evaluationInput)
open SynthesisObservation (PointAt pointQuery)
open RwLog.Optimized.Closure (groundPattern)

structure SymbolsAt (nm : Option Nat → Sym) (symbols : synthesis_point.Symbols) : Prop where
  zero : nm (some symbols.zero.val) = "z"
  successor : nm (some symbols.successor.val) = "s"
  run : nm (some symbols.run.val) = "run"
  example_symbol : nm (some symbols.example.val) = "example"
  environment : nm (some symbols.environment.val) = "environment"

structure InputsAt {slots : Nat} (nm : Option Nat → Sym) (arena : store.Store)
    (request : synthesis_point.Request) (environment : Slice U128)
    (code : Syntax slots) (observation : Observation slots) : Prop where
  program : GroundAt nm arena request.program code.encode
  argument : request.argument.val = observation.argument
  environment : environment.val.map (fun n => n.val) = observation.environment.toList

def BuiltAt {slots : Nat} (nm : Option Nat → Sym) (names : Nat → Name) (before after : store.Store)
    (request : synthesis_point.Request) (environment : Slice U128) (allowance : Usize)
    (p : Syntax slots) (o : Observation slots) : core.result.Result synthesis_observation.Point synthesis_point.Error → Prop
  | .Ok point => Growth before after (totalCost request.argument request.result environment.val) ∧
      point.value = request.result ∧ PointAt nm names after (.call (names request.evaluator.val)) p point o
  | .Err error => error = .CapacityLimit ∧ after = before ∧
      ¬(Room before allowance.val ∧ totalCost request.argument request.result environment.val ≤ allowance.val)

private theorem environment_term {slots : Nat} (environment : Slice U128) (o : Observation slots)
    (he : environment.val.map (fun n => n.val) = o.environment.toList) :
    foldEnvironment (.sym "environment") environment.val =
      Term.mk "environment" (o.environment.toList.map numeral) := by
  unfold foldEnvironment Term.mk
  rw [← he, List.map_map]
  rfl

/-- The exact allocation allowance and the runtime room check are completed
before any new node is created. Success builds the compiler representation
required by the source observation checker. -/
theorem build_spec {slots : Nat} (nm : Option Nat → Sym) (names : Nat → Name)
    (arena : store.Store) (request : synthesis_point.Request) (environment : Slice U128)
    (symbols : synthesis_point.Symbols) (allowance : Usize) (p : Syntax slots) (o : Observation slots)
    (hinv : Inv arena) (hsy : SymbolsAt nm symbols) (hinput : InputsAt nm arena request environment p o) :
    synthesis_point.build arena request environment symbols allowance ⦃ out after =>
      BuiltAt nm names arena after request environment allowance p o out ⦄ := by
  let cost := totalCost request.argument request.result environment.val
  unfold synthesis_point.build
  step with room_spec arena allowance as ⟨b, hb⟩
  split
  · rename_i hroom
    have hr := hb.mp hroom
    step with reserve_spec allowance request.argument environment request.result as ⟨r, hreserve⟩
    split
    · rename_i hreserved
      have hcost : Room arena cost := hr.mono (hreserve.mp hreserved)
      have enough {s : store.Store} {used next : Nat}
          (h : Growth arena s used) (hbound : used + next ≤ cost) : Room s next :=
        h.room (hcost.mono hbound)
      have hin : request.program.val < arena.nodes.val.length := hinput.program.lt
      have hfirst : Room arena 1 := hcost.mono (by unfold cost totalCost; omega)
      step with inspect_valid_spec arena request.program hin hinv hfirst as ⟨inspected, s₀, h₀, raw, hraw⟩
      rw [hraw]
      step with alloc_symbol_spec nm s₀ symbols.zero h₀.inv (enough h₀ (by unfold cost totalCost; omega))
        as ⟨zero, s₁, h₁, hz⟩
      rw [hsy.zero] at hz
      have h₀₁ := h₀.trans h₁
      step with alloc_symbol_spec nm s₁ symbols.successor h₁.inv
        (enough h₀₁ (by unfold cost totalCost; omega)) as ⟨succ, s₂, h₂, hs⟩
      rw [hsy.successor] at hs
      have h₀₂ := h₀₁.trans h₂
      step with alloc_symbol_spec nm s₂ symbols.environment h₂.inv
        (enough h₀₂ (by unfold cost totalCost; omega)) as ⟨environmentHead, s₃, h₃, he⟩
      rw [hsy.environment] at he
      have h₀₃ := h₀₂.trans h₃
      have hzero₃ : GroundAt nm s₃ zero (.sym "z") := (h₂.trans h₃).extension.repr hz
      have hsucc₃ : GroundAt nm s₃ succ (.sym "s") := h₃.extension.repr hs
      step with numeral_spec nm s₃ zero succ request.argument h₃.inv
        (enough h₀₃ (by unfold cost totalCost; omega)) hzero₃ hsucc₃ as ⟨arg, s₄, h₄, ha⟩
      have h₀₄ := h₀₃.trans h₄
      step with numeral_spec nm s₄ zero succ request.result h₄.inv
        (enough h₀₄ (by unfold cost totalCost; omega)) (h₄.extension.repr hzero₃) (h₄.extension.repr hsucc₃)
        as ⟨result, s₅, h₅, hresult⟩
      have h₀₅ := h₀₄.trans h₅
      have h₃₅ := h₄.trans h₅
      step with encode_environment_spec nm s₅ environmentHead zero succ (.sym "environment")
        environment h₅.inv (enough h₀₅ (by unfold cost totalCost; omega))
        (h₃₅.extension.repr he) (h₃₅.extension.repr hzero₃) (h₃₅.extension.repr hsucc₃)
        as ⟨values, s₆, h₆, hvalues⟩
      have h₀₆ := h₀₅.trans h₆
      have henv : GroundAt nm s₆ values (Term.mk "environment" (o.environment.toList.map numeral)) := by
        rwa [← environment_term environment o hinput.environment]
      have harg : GroundAt nm s₆ arg (numeral o.argument) := by
        rw [← hinput.argument]
        exact (h₅.trans h₆).extension.repr ha
      step with binary_spec nm s₆ symbols.example arg values (numeral o.argument)
        (Term.mk "environment" (o.environment.toList.map numeral)) h₆.inv
        (enough h₀₆ (by unfold cost totalCost; omega)) harg henv as ⟨observation, s₇, h₇, hobservation⟩
      rw [hsy.example_symbol] at hobservation
      have ho : GroundAt nm s₇ observation (Observation.encode o) := hobservation
      have h₀₇ := h₀₆.trans h₇
      step with binary_spec nm s₇ symbols.run request.program observation p.encode (Observation.encode o) h₇.inv
        (enough h₀₇ (by unfold cost totalCost; omega)) (h₀₇.extension.repr hinput.program) ho
        as ⟨input, s₈, h₈, hinputId⟩
      rw [hsy.run] at hinputId
      have h₀₈ := h₀₇.trans h₈
      step with alloc_nil_spec nm s₈ h₈.inv (enough h₀₈ (by unfold cost totalCost; omega))
        as ⟨constraints, final, h₉, hc⟩
      have h₀₉ := h₀₈.trans h₉
      have hg : Growth arena final cost := by
        convert h₀₉ using 1
        unfold cost totalCost
        omega
      have hl : GroundAt nm final input (evaluationInput p.encode o) := h₉.extension.repr hinputId
      have hresultId := (((h₆.trans h₇).trans h₈).trans h₉).extension.repr hresult
      exact ⟨hg, rfl, .and (.call request.evaluator) (.span ⟨hl, hresultId, hc⟩)⟩
    · rename_i hdeclined
      rw [WP.spec_ok]
      exact ⟨rfl, rfl, fun h => hdeclined (hreserve.mpr h.2)⟩
  · rename_i hb'
    rw [WP.spec_ok]
    exact ⟨rfl, rfl, fun h => hb' (hb.mpr h.1)⟩

/-- The public session builder preserves definitions and memo entries and
extends only the arena needed for the checked point expression. -/
theorem prepare_spec {slots : Nat} (nm : Option Nat → Sym) (names : Nat → Name)
    (session : eval.Unfolding) (P : Program) (request : synthesis_point.Request)
    (environment : Slice U128) (symbols : synthesis_point.Symbols) (allowance : Usize)
    (p : Syntax slots) (o : Observation slots)
    (hs : UnfoldingAt nm names P session) (hsy : SymbolsAt nm symbols)
    (hinput : InputsAt nm session.arena request environment p o) :
    synthesis_point.prepare session request environment symbols allowance ⦃ out next =>
      UnfoldingAt nm names P next ∧ next.definitions = session.definitions ∧ next.memo = session.memo ∧
      BuiltAt nm names session.arena next.arena request environment allowance p o out ⦄ := by
  unfold synthesis_point.prepare eval.Unfolding.prepare_synthesis_point
  step with build_spec nm names session.arena request environment symbols allowance p o
    hs.arena hsy hinput as ⟨out, arena, hp⟩
  cases out with
  | Err error =>
    have he : arena = session.arena := hp.2.1
    subst arena
    cases session
    exact ⟨hs, hp⟩
  | Ok _ =>
    have hg := hp.1
    exact ⟨⟨hg.inv, hs.definitions.extends hg.extension, hs.memo.extends hg.extension⟩, hp⟩

end RwLogVerified.SynthesisPoint
