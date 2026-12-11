import RwLogVerified.SynthesisWitness.Budget

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog

namespace RwLogVerified.SynthesisWitness

open RwLog.Optimized.Synthesis (Atom Syntax numeral)
open SynthesisPoint (GroundAt Growth alloc_symbol_spec alloc_app_spec)
open SynthesisIndex (Encodes Token)

variable {nm : Option Nat → Sym}

structure SymbolsAt (nm : Option Nat → Sym) (symbols : synthesis_witness.Symbols) : Prop where
  zero : nm (some symbols.zero.val) = "zero"
  argument : nm (some symbols.argument.val) = "arg"
  environment : nm (some symbols.environment.val) = "env"
  addition : nm (some symbols.addition.val) = "add"
  numeral_zero : nm (some symbols.numeral_zero.val) = "z"
  successor : nm (some symbols.successor.val) = "s"

private theorem numeral_spec (arena : store.Store) (zero successor : store.TermId)
    (value : U128) (hinv : Inv arena) (hroom : Room arena value.val)
    (hz : GroundAt nm arena zero (.sym "z")) (hs : GroundAt nm arena successor (.sym "s")) :
    synthesis_witness.numeral arena zero successor value ⦃ id final =>
      Growth arena final value.val ∧ GroundAt nm final id (numeral value.val) ⦄ := by
  simpa only [synthesis_witness.numeral, synthesis_witness.numeral_loop, synthesis_witness.numeral_loop.body,
    synthesis_point.numeral, synthesis_point.numeral_loop, synthesis_point.numeral_loop.body] using
    SynthesisPoint.numeral_spec nm arena zero successor value hinv hroom hz hs

theorem environment_spec (arena : store.Store) (symbols : synthesis_witness.Symbols) (slot : Usize)
    (hsymbols : SymbolsAt nm symbols) (hinv : Inv arena) (hroom : Room arena (4 + slot.val)) :
    synthesis_witness.environment arena symbols slot ⦃ id final =>
      Growth arena final (4 + slot.val) ∧ GroundAt nm final id (.app (.sym "env") (numeral slot.val)) ⦄ := by
  unfold synthesis_witness.environment
  step with alloc_symbol_spec nm arena symbols.environment hinv (hroom.mono (by omega))
    as ⟨head, s₁, grow₁, hhead⟩
  rw [hsymbols.environment] at hhead
  have hr₁ : Room s₁ (3 + slot.val) := grow₁.room (by convert hroom using 1; omega)
  step with alloc_symbol_spec nm s₁ symbols.numeral_zero grow₁.inv (hr₁.mono (by omega))
    as ⟨zero, s₂, grow₂, hzero⟩
  rw [hsymbols.numeral_zero] at hzero
  have hr₂ : Room s₂ (2 + slot.val) := grow₂.room (by convert hr₁ using 1; omega)
  step with alloc_symbol_spec nm s₂ symbols.successor grow₂.inv (hr₂.mono (by omega))
    as ⟨succ, s₃, grow₃, hsucc⟩
  rw [hsymbols.successor] at hsucc
  have hr₃ : Room s₃ (slot.val + 1) := grow₃.room (by convert hr₂ using 1; omega)
  step with UScalar.cast_inBounds_spec .U128 slot (usize_fits_u128 slot) as ⟨value, hvalue⟩
  have hroom' : Room s₃ value.val := by
    rw [hvalue]
    exact hr₃.mono (Nat.le_add_right _ _)
  step with numeral_spec s₃ zero succ value grow₃.inv hroom' (grow₃.extension.repr hzero) hsucc
    as ⟨number, s₄, grow₄, hnumber⟩
  rw [hvalue] at hnumber
  have hr₄ : Room s₄ 1 := grow₄.room (hvalue.symm ▸ hr₃)
  have hkeep := ((grow₂.trans grow₃).trans grow₄).extension.repr hhead
  step with alloc_app_spec nm s₄ head number (.sym "env") (numeral slot.val) grow₄.inv hr₄
    hkeep hnumber as ⟨id, final, grow₅, hout⟩
  exact ⟨by convert ((((grow₁.trans grow₂).trans grow₃).trans grow₄).trans grow₅) using 1; omega, hout⟩

private theorem next_token (tokens : Slice Token) (position : Usize) (token : Token) (rest : List Token)
    (h : tokens.val.drop position.val = token :: rest) :
    ∃ hi : position.val < tokens.val.length,
      tokens.val[position.val] = token ∧ tokens.val.drop (position.val + 1) = rest := by
  have hi : position.val < tokens.val.length := by
    by_contra! hl
    rw [List.drop_eq_nil_of_le hl] at h
    contradiction
  rw [List.drop_eq_getElem_cons hi] at h
  exact ⟨hi, (List.cons.inj h).1, (List.cons.inj h).2⟩

/-- Consuming one well-formed prefix preserves the remainder. Its exact
allocation cost is a sum of per-token costs and its root is the source term. -/
theorem emit_spec {slots : Nat} {p : Syntax slots} {encoding : List Token}
    (hencoding : Encodes p encoding) (arena : store.Store) (tokens : Slice Token) (position : Usize)
    (symbols : synthesis_witness.Symbols) (remaining : List Token)
    (hsymbols : SymbolsAt nm symbols) (hinv : Inv arena) (hroom : Room arena (cost encoding))
    (htokens : tokens.val.drop position.val = encoding ++ remaining) :
    synthesis_witness.emit arena tokens position symbols ⦃ out final =>
      Growth arena final (cost encoding) ∧ out.2.val = position.val + encoding.length ∧
      GroundAt nm final out.1 p.encode ⦄ := by
  induction hencoding generalizing arena position remaining with
  | @atom raw value hatom =>
    obtain ⟨hi, htoken, hrest⟩ := next_token tokens position (.Atom raw) remaining (by simpa using htokens)
    rw [synthesis_witness.emit.eq_def]
    step with Slice.index_usize_spec tokens position hi as ⟨token, hread⟩
    rw [hread, htoken]
    have hlen : tokens.val.length ≤ Usize.max := tokens.property
    step with Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
    cases raw with
    | Zero =>
      simp only [SynthesisIndex.atom, Except.ok.injEq] at hatom
      subst value
      have hr : Room arena 1 := by simpa only [cost_cons, tokenCost, cost_nil, Nat.add_zero] using hroom
      step with alloc_symbol_spec nm arena symbols.zero hinv hr as ⟨id, final, hg, hcode⟩
      rw [hsymbols.zero] at hcode
      exact ⟨hg, hnext, hcode⟩
    | Argument =>
      simp only [SynthesisIndex.atom, Except.ok.injEq] at hatom
      subst value
      have hr : Room arena 1 := by simpa only [cost_cons, tokenCost, cost_nil, Nat.add_zero] using hroom
      step with alloc_symbol_spec nm arena symbols.argument hinv hr as ⟨id, final, hg, hcode⟩
      rw [hsymbols.argument] at hcode
      exact ⟨hg, hnext, hcode⟩
    | Environment slot =>
      change (if h : slot.val < slots then Except.ok (Atom.environment ⟨slot.val, h⟩)
        else Except.error synthesis_index.Error.InvalidEnvironment) = Except.ok value at hatom
      split at hatom
      · simp only [Except.ok.injEq] at hatom
        subst value
        have hr : Room arena (4 + slot.val) := by
          simpa only [cost_cons, tokenCost, cost_nil, Nat.add_zero] using hroom
        step with environment_spec arena symbols slot hsymbols hinv hr as ⟨id, final, hg, hcode⟩
        exact ⟨hg, hnext, hcode⟩
      · contradiction
  | @add left right lcode rcode hleft hright ihl ihr =>
    obtain ⟨hi, htoken, hrest⟩ := next_token tokens position .Add (lcode ++ rcode ++ remaining) htokens
    have hcost : cost (.Add :: (lcode ++ rcode)) = cost lcode + cost rcode + 3 := by
      simp only [cost_cons, cost_append, tokenCost]
      omega
    rw [hcost] at hroom
    rw [synthesis_witness.emit.eq_def]
    step with Slice.index_usize_spec tokens position hi as ⟨token, hread⟩
    rw [hread, htoken]
    have hlen : tokens.val.length ≤ Usize.max := tokens.property
    step with Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
    have hleftStart : tokens.val.drop next.val = lcode ++ (rcode ++ remaining) := by
      rw [hnext]
      simpa only [List.append_assoc] using hrest
    step with ihl arena next (rcode ++ remaining) hinv (hroom.mono (by omega)) hleftStart
      as ⟨leftId, afterLeft, s₁, grow₁, hafterLeft, hl⟩
    have hrightStart : tokens.val.drop afterLeft.val = rcode ++ remaining := by
      rw [hafterLeft, ← List.drop_drop, hleftStart, List.drop_left]
    have hrightRoom : Room s₁ (cost rcode + 3) := grow₁.room (by rwa [← Nat.add_assoc])
    step with ihr s₁ afterLeft remaining grow₁.inv (hrightRoom.mono (Nat.le_add_right _ _)) hrightStart
      as ⟨rightId, afterRight, s₂, grow₂, hafterRight, hr⟩
    have hsymbolRoom : Room s₂ 3 := grow₂.room hrightRoom
    step with alloc_symbol_spec nm s₂ symbols.addition grow₂.inv (hsymbolRoom.mono (by decide))
      as ⟨addId, s₃, grow₃, hadd⟩
    rw [hsymbols.addition] at hadd
    have hpartialRoom : Room s₃ 2 := grow₃.room hsymbolRoom
    step with alloc_app_spec nm s₃ addId leftId (.sym "add") left.encode grow₃.inv
      (hpartialRoom.mono (by decide)) hadd ((grow₂.trans grow₃).extension.repr hl)
      as ⟨partialId, s₄, grow₄, hpartial⟩
    have hfinalRoom : Room s₄ 1 := grow₄.room hpartialRoom
    step with alloc_app_spec nm s₄ partialId rightId (.app (.sym "add") left.encode) right.encode
      grow₄.inv hfinalRoom hpartial ((grow₃.trans grow₄).extension.repr hr)
      as ⟨id, final, grow₅, hcode⟩
    refine ⟨?_, ?_, hcode⟩
    · rw [hcost]
      convert ((((grow₁.trans grow₂).trans grow₃).trans grow₄).trans grow₅) using 1
    · simp only [List.length_cons, List.length_append]
      omega

end RwLogVerified.SynthesisWitness
