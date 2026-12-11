import RwLog.Optimized.MacroTree.RankedTermCode

/-! Exact evaluation and reverse regular preimages of two rule-based transducers. -/

namespace RwLog.Optimized.MacroTree.Separated

open Alphabet

private def valuesCodes (width : Nat) : (params : Nat) → StateCodes (Values width params)
  | 0 => finCodes width
  | n + 1 => (valuesCodes width n).vector width

private def summaryCodes (states width params : Nat) : StateCodes (Summary states width params) :=
  (valuesCodes width params).vector states

variable {Input Look₁ Look₂ Domain₁ Domain₂ : Type} {inputArity : Input → Nat}
variable {mid inner₁ outer₁ inner₂ outer₂ states₁ params₁ states₂ params₂ width : Nat}
variable {innerAlphabet₁ : Alphabet inner₁} {outerAlphabet₁ : Alphabet outer₁}
variable {innerAlphabet₂ : Alphabet inner₂} {outerAlphabet₂ : Alphabet outer₂}

structure Pipeline (inputArity : Input → Nat) (middle : Alphabet mid) (Domain₁ Domain₂ Look₁ Look₂ : Type)
    (innerAlphabet₁ : Alphabet inner₁) (outerAlphabet₁ : Alphabet outer₁)
    (innerAlphabet₂ : Alphabet inner₂) (outerAlphabet₂ : Alphabet outer₂)
    (states₁ params₁ states₂ params₂ : Nat) where
  first : Basic inputArity Look₁ innerAlphabet₁ outerAlphabet₁ states₁ params₁
  firstDomain : BottomUp inputArity Domain₁
  second : Basic middle.arity Look₂ innerAlphabet₂ outerAlphabet₂ states₂ params₂
  secondDomain : BottomUp middle.arity Domain₂

namespace Pipeline

variable {middle : Alphabet mid}
variable (pipeline : Pipeline inputArity middle Domain₁ Domain₂ Look₁ Look₂ innerAlphabet₁ outerAlphabet₁
    innerAlphabet₂ outerAlphabet₂ states₁ params₁ states₂ params₂)

def evaluate (input : Tree inputArity) : Option GTerm :=
  if pipeline.firstDomain.accepts input then do
    let intermediate ← middle.decode (pipeline.first.evaluateInitial input)
    if pipeline.secondDomain.accepts intermediate then some (pipeline.second.evaluateInitial intermediate) else none
  else none

theorem evaluate_exact (distinct : Function.Injective middle.symbol) (input : Tree inputArity) (output : GTerm) :
    pipeline.evaluate input = some output ↔ pipeline.firstDomain.accepts input = true ∧
      ∃ intermediate : Tree middle.arity, pipeline.first.evaluateInitial input = intermediate.encode middle.symbol ∧
        pipeline.secondDomain.accepts intermediate = true ∧ pipeline.second.evaluateInitial intermediate = output := by
  cases accepted : pipeline.firstDomain.accepts input with
  | false => simp [evaluate, accepted]
  | true =>
    unfold evaluate
    rw [ite_eq_left accepted]
    constructor
    · intro evaluated
      obtain ⟨intermediate, decoded, finished⟩ := Option.bind_eq_some_iff.mp evaluated
      refine ⟨rfl, intermediate, (middle.decode_sound decoded).symm, ?_, ?_⟩
      · split at finished <;> simp_all
      · split at finished <;> simp_all
    · rintro ⟨_, intermediate, encoded, domain, result⟩
      rw [encoded]
      change (middle.decode (intermediate.encode middle.symbol)).bind _ = _
      rw [middle.decode_encode distinct, Option.bind_some, ite_eq_left domain, result]

/-- Pull back the output restriction through the second transducer before the first. -/
def preimage [DecidableEq Look₂] [DecidableEq Domain₂] (lookCodes : StateCodes Look₂) (domainCodes : StateCodes Domain₂)
    (output : TreeAutomata.Automaton (Fin width)) :=
  let downstream := pipeline.secondDomain.intersection (pipeline.second.lower.preimageInitial output pipeline.second.lowerInitial)
  let stateCodes := domainCodes.product (lookCodes.product (summaryCodes states₂ width params₂))
  let restricted := middle.codedTermAutomaton stateCodes downstream
  pipeline.firstDomain.intersection (pipeline.first.lower.preimageInitial restricted pipeline.first.lowerInitial)

theorem preimage_exact [DecidableEq Look₂] [DecidableEq Domain₂] (lookCodes : StateCodes Look₂) (domainCodes : StateCodes Domain₂)
    (distinct : Function.Injective middle.symbol) (output : TreeAutomata.Automaton (Fin width)) (input : Tree inputArity) :
    (pipeline.preimage lookCodes domainCodes output).accepts input = (pipeline.evaluate input).any output.accepts := by
  unfold preimage
  dsimp only
  rw [LookaheadMachine.restrictedInitial_exact, pipeline.first.evaluateInitial_lower]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, codedTermAutomaton_accepts_exact _ _ distinct]
  constructor
  · rintro ⟨domain₁, intermediate, encoded, accepted⟩
    rw [LookaheadMachine.restrictedInitial_exact, pipeline.second.evaluateInitial_lower, Bool.and_eq_true] at accepted
    have evaluated := (pipeline.evaluate_exact distinct input _).mpr ⟨domain₁, intermediate, encoded, accepted.1, rfl⟩
    rw [evaluated]
    exact accepted.2
  · intro accepted
    cases evaluated : pipeline.evaluate input with
    | none => simp [evaluated] at accepted
    | some result =>
      obtain ⟨domain₁, intermediate, encoded, domain₂, rfl⟩ := (pipeline.evaluate_exact distinct input result).mp evaluated
      rw [evaluated] at accepted
      refine ⟨domain₁, intermediate, encoded, ?_⟩
      rw [LookaheadMachine.restrictedInitial_exact, pipeline.second.evaluateInitial_lower, Bool.and_eq_true]
      exact ⟨domain₂, accepted⟩

end Pipeline

private def exampleAlphabet (leaf unary : Sym) : Alphabet 2 where
  symbol label := if label = 0 then leaf else unary
  arity label := label.val

private def noParameters : Alphabet 0 where
  symbol := Fin.elim0
  arity := Fin.elim0

private def allowAll : BottomUp (Fin.val : Fin 2 → Nat) (Fin 1) where
  transition _ _ := 0
  accepting _ := true

private def relabel (output : Alphabet 2) (arity : output.arity = (Fin.val : Fin 2 → Nat)) :
    Basic (Fin.val : Fin 2 → Nat) (Fin 1) noParameters output 1 0 where
  lookahead := allowAll
  state := 0
  rule label _ _ := Context.node label (fun i => Context.hole (.call 0 (i.cast (congrFun arity label)) Fin.elim0))
  initial := Context.hole ⟨0, Fin.elim0⟩

private def middleExample : Alphabet 2 := exampleAlphabet "mid-leaf" "mid-unary"
private def outputExample : Alphabet 2 := exampleAlphabet "out-leaf" "out-unary"

private def pipelineExample : Pipeline (Fin.val : Fin 2 → Nat) middleExample (Fin 1) (Fin 1) (Fin 1) (Fin 1)
    noParameters middleExample noParameters outputExample 1 0 1 0 :=
  ⟨relabel middleExample rfl, allowAll, relabel outputExample rfl, allowAll⟩

private def leafExample : Tree (Fin.val : Fin 2 → Nat) := .node 0 Fin.elim0
private def unaryExample : Tree (Fin.val : Fin 2 → Nat) := .node 1 (fun _ => leafExample)
private def expectedExample : GTerm := Term.mk "out-unary" [.sym "out-leaf"]
private def examplePreimage := pipelineExample.preimage (finCodes 1) (finCodes 1) (TreeAutomata.FiniteTerm.machine [expectedExample])

#guard pipelineExample.evaluate unaryExample == some expectedExample
#guard examplePreimage.accepts unaryExample
#guard !examplePreimage.accepts leafExample
#guard ({ pipelineExample with secondDomain := { allowAll with accepting := fun _ => false } }.evaluate unaryExample).isNone

end RwLog.Optimized.MacroTree.Separated
