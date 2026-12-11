import RwLogVerified.SearchInspect
import RwLogVerified.WordAutomata
import RwLog.Optimized.Closure

/-!
# Source-term classification by the native binary automaton

The classifier follows the right spine while the head is a unary bit
constructor. It stops at the nil symbol or the first unsupported shape.
The source representation and ordered alphabet identify the same words as
the pure Lean decoder.
-/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_core RwLog

namespace RwLogVerified.WordAutomataSource

open RwLog.Optimized.WordAutomata (DFA bitSymbol encode decode classify)
open RwLog.Optimized.Closure (groundPattern)
open RwLogVerified.WordAutomata (RustDfa Valid States model rowAt step_spec)

variable {nm : Option Nat → Sym}

/-- The three numeric labels name `nil/0`, `0/1`, and `1/1` in the source. -/
structure AlphabetAt (nm : Option Nat → Sym) (alphabet : word_automata.Alphabet) : Prop where
  nil : nm (some alphabet.nil.val) = "nil"
  zero : nm (some alphabet.zero.val) = "0"
  one : nm (some alphabet.one.val) = "1"

def GroundAt (nm : Option Nat → Sym) (arena : store.Store) (handle : store.TermId)
    (term : GTerm) : Prop := Repr nm arena.nodes.val handle.val (groundPattern term)

/-- A bit wrapper reads its application and head before descending. A
wrong head ends the scan after those two reads. An atom ends it after one. -/
def spineReads : GTerm → Nat
  | .app (.sym f) tail => if f = "0" ∨ f = "1" then 2 + spineReads tail else 2
  | .app _ _ => 2
  | _ => 1

theorem spineReads_pos (term : GTerm) : 0 < spineReads term := by
  match term with
  | .var v => exact v.elim
  | .sym _ => exact Nat.one_pos
  | .app (.sym _) _ => unfold spineReads; split <;> omega
  | .app (.app _ _) _ => simp [spineReads]
  | .app (.var v) _ => exact v.elim

private theorem two_le_spineReads_app (left right : GTerm) : 2 ≤ spineReads (.app left right) := by
  cases left with
  | var v => exact v.elim
  | sym f => unfold spineReads; split <;> omega
  | app l r => simp [spineReads]

@[simp] theorem spineReads_encode (word : List Bool) : spineReads (encode word) = 2 * word.length + 1 := by
  induction word with
  | nil => rfl
  | cons bit tail ih =>
    cases bit <;> simp [encode, bitSymbol, spineReads, ih] <;> omega

def observed : Option Bool → word_automata.SourceObservation
  | some accepted => .Classified accepted
  | none => .OutsideAlphabet

private def classifyFrom {State : Type} (a : DFA State) (state : State) (term : GTerm) : Option Bool :=
  classify (a.withStart state) term

private theorem classifyFrom_bit {State : Type} (a : DFA State) (state : State) (bit : Bool)
    (tail : GTerm) : classifyFrom a state (.app (.sym (bitSymbol bit)) tail) =
      classifyFrom a (a.step state bit) tail := by
  cases bit <;> simp [classifyFrom, classify, decode, bitSymbol, Option.map_map,
    Function.comp_def, DFA.withStart_accepts]
  all_goals cases decode tail <;> rfl

private theorem codeOf_name (hinj : Function.Injective nm) {first second : U32}
    (he : nm (some first.val) = nm (some second.val)) : first = second := by
  have hv := Option.some.inj (hinj he)
  scalar_tac

private theorem source_ne_of_code_ne (hinj : Function.Injective nm) {first second : U32} {f g : Sym}
    (hf : nm (some first.val) = f) (hg : nm (some second.val) = g) (hne : first ≠ second) : f ≠ g :=
  fun he => hne (codeOf_name hinj (hf.trans (he.trans hg.symm)))

private theorem list_marker_other (hinj : Function.Injective nm) {code : U32} {f : Sym}
    (h : nm (some code.val) = f) : nm none ≠ f := by
  intro he
  cases hinj (he.trans h.symm)

private theorem inspect_present_tick (arena : store.Store) (handle : store.TermId)
    (hi : Inv arena) (hb : handle.val < arena.nodes.val.length) (hr : Room arena 1) :
    store.Store.inspect arena handle ⦃ _ next => next.ticks.val = arena.ticks.val + 1 ⦄ := by
  unfold store.Store.inspect
  dsimp only
  split
  · step with read_spec arena handle hi hb hr as ⟨node, next, _, hRead⟩
    exact hRead.ticks
  · rename_i hge
    exfalso
    apply hge
    scalar_tac

/-- Reuse the arena inspection theorem and recover its exact charge when
the handle is known to be present. -/
private theorem inspect_present (arena : store.Store) (handle : store.TermId)
    (hi : Inv arena) (hb : handle.val < arena.nodes.val.length) (hr : Room arena 1) :
    store.Store.inspect arena handle ⦃ node next =>
      node = arena.nodes.val[handle.val]? ∧ next.nodes.val = arena.nodes.val ∧ Inv next ∧
      next.ticks.val = arena.ticks.val + 1 ⦄ := by
  refine WP.spec_mono (WP.spec_and (inspect_store_spec arena handle hi hr)
    (inspect_present_tick arena handle hi hb hr)) ?_
  rintro ⟨node, next⟩ ⟨⟨hnode, hn, hini, _⟩, ht⟩
  exact ⟨hnode, hn, hini, ht⟩

private theorem ground_sym {arena : store.Store} {handle : store.TermId} {f : Sym}
    (h : GroundAt nm arena handle (.sym f)) :
    (∃ code : U32, arena.nodes.val[handle.val]? = some (.Sym code) ∧ nm (some code.val) = f) ∨
      (arena.nodes.val[handle.val]? = some .Nil ∧ nm none = f) := by
  change Repr nm arena.nodes.val handle.val (.sym f) at h
  cases h with
  | sym hn => exact Or.inl ⟨_, hn, rfl⟩
  | nil hn => exact Or.inr ⟨hn, rfl⟩

private theorem ground_app {arena : store.Store} {handle : store.TermId} {l r : GTerm}
    (h : GroundAt nm arena handle (.app l r)) :
    ∃ head tail, arena.nodes.val[handle.val]? = some (.App head tail) ∧
      GroundAt nm arena head l ∧ GroundAt nm arena tail r := by
  change Repr nm arena.nodes.val handle.val (.app (groundPattern l) (groundPattern r)) at h
  cases h with
  | app hn hl hr => exact ⟨_, _, hn, hl, hr⟩

/-- A represented term receives the pure classification, with exact spine
read cost and all earlier arena nodes retained. -/
structure Classification (initial next : store.Store) (reads : Nat) (expected : Option Bool)
    (result : word_automata.SourceObservation) : Prop where
  inv : Inv next
  nodes : next.nodes.val = initial.nodes.val
  ticks : next.ticks.val = initial.ticks.val + reads
  accepted : result = observed expected

/-- The residual outcome denotes exactly the terms outside the declared
ranked alphabet. These terms remain available to an open-signature path. -/
theorem Classification.outside_iff {State : Type} {a : DFA State} {term : GTerm}
    {initial next : store.Store} {reads : Nat} {result : word_automata.SourceObservation}
    (h : Classification initial next reads (classify a term) result) :
    result = .OutsideAlphabet ↔ ∀ word, encode word ≠ term := by
  rw [h.accepted, ← RwLog.Optimized.WordAutomata.classify_eq_none_iff]
  cases classify a term <;> simp [observed]

/-- A Boolean result classifies the represented word. Rejection is a
decided Boolean result for a word in the declared alphabet. -/
theorem Classification.decided_iff {State : Type} {a : DFA State} {term : GTerm}
    {initial next : store.Store} {reads : Nat} {result : word_automata.SourceObservation}
    (h : Classification initial next reads (classify a term) result) (accepted : Bool) :
    result = .Classified accepted ↔ ∃ word, encode word = term ∧ a.accepts word = accepted := by
  rw [h.accepted, ← RwLog.Optimized.WordAutomata.classify_eq_some_iff]
  cases classify a term <;> simp [observed]

private abbrev Cursor := store.TermId × store.Store × Usize

private structure CursorAt (nm : Option Nat → Sym) (dfa : RustDfa) (hv : Valid dfa)
    (initial : store.Store) (reads : Nat) (expected : Option Bool) (cursor : Cursor) : Prop where
  inv : Inv cursor.2.1
  nodes : cursor.2.1.nodes.val = initial.nodes.val
  term : ∃ term : GTerm, ∃ hs : cursor.2.2.val < dfa.rows.val.length,
    GroundAt nm cursor.2.1 cursor.1 term ∧ Room cursor.2.1 (spineReads term) ∧
    cursor.2.1.ticks.val + spineReads term = initial.ticks.val + reads ∧
    classifyFrom (model dfa hv) ⟨cursor.2.2.val, hs⟩ term = expected

private theorem advance_bit_spec (dfa : RustDfa) (hv : Valid dfa) (initial arena : store.Store)
    (reads : Nat) (expected : Option Bool) (handle : store.TermId) (state : Usize)
    (hs : state.val < dfa.rows.val.length) (bit : Bool) (tailHandle : store.TermId) (tail : GTerm)
    (hInv : Inv arena) (hNodes : arena.nodes.val = initial.nodes.val) (hDec : tailHandle.val < handle.val)
    (hTail : GroundAt nm arena tailHandle tail) (hRoom : Room arena (spineReads tail))
    (hTicks : arena.ticks.val + spineReads tail = initial.ticks.val + reads)
    (hAccept : classifyFrom (model dfa hv) ((model dfa hv).step ⟨state.val, hs⟩ bit) tail = expected) :
    (do
      let next ← word_automata.step dfa state bit
      ok (ControlFlow.cont (tailHandle, arena, next))) ⦃ (result : ControlFlow Cursor
        (word_automata.SourceObservation × store.Store)) => match result with
      | .done out => Classification initial out.2 reads expected out.1
      | .cont next => CursorAt nm dfa hv initial reads expected next ∧ next.1.val < handle.val ⦄ := by
  step with step_spec dfa hv state bit hs as ⟨next, hn⟩
  have hb : next.val < dfa.rows.val.length := hn ▸ ((model dfa hv).step ⟨state.val, hs⟩ bit).isLt
  have he : (⟨next.val, hb⟩ : States dfa) = (model dfa hv).step ⟨state.val, hs⟩ bit := Fin.ext hn
  exact ⟨⟨hInv, hNodes, tail, hb, hTail, hRoom, hTicks, by rw [he]; exact hAccept⟩, hDec⟩

/-- A handle outside the arena returns `InvalidTerm` before any table or
term read. No alphabet, DFA, or tick allowance is needed for this case. -/
theorem classify_invalid_handle_spec (dfa : RustDfa) (alphabet : word_automata.Alphabet)
    (arena : store.Store) (handle : store.TermId) (hbad : arena.nodes.val.length ≤ handle.val) :
    word_automata.classify_source dfa alphabet arena handle ⦃ result next =>
      result = .InvalidTerm ∧ next = arena ⦄ := by
  unfold word_automata.classify_source word_automata.classify_source_loop
  apply loop.spec_decr_nat (fun _ : Cursor => 0) (fun c => c = (handle, arena, dfa.start))
  · intro cursor hc
    subst cursor
    unfold word_automata.classify_source_loop.body store.Store.inspect
    dsimp only
    have hout : ¬handle < arena.nodes.len := by scalar_tac
    rw [ite_eq_right hout]
    simp
  · rfl

/-- The native classifier implements `WordAutomata.classify` on a represented
ground term. Both success and the outside-alphabet result are exact. -/
theorem classify_source_spec (dfa : RustDfa) (hv : Valid dfa) (alphabet : word_automata.Alphabet)
    (arena : store.Store) (handle : store.TermId) (term : GTerm) (hinj : Function.Injective nm)
    (hAlphabet : AlphabetAt nm alphabet) (hi : Inv arena) (hterm : GroundAt nm arena handle term)
    (hr : Room arena (spineReads term)) : word_automata.classify_source dfa alphabet arena handle
      ⦃ result next => Classification arena next (spineReads term) (classify (model dfa hv) term) result ⦄ := by
  unfold word_automata.classify_source word_automata.classify_source_loop
  let wanted := classify (model dfa hv) term
  apply loop.spec_decr_nat (fun c : Cursor => c.1.val)
    (CursorAt nm dfa hv arena (spineReads term) wanted)
  · rintro ⟨raw, current, state⟩ ⟨hInv, hNodes, body, hs, hBody, hRoom, hSpent, hValue⟩
    unfold word_automata.classify_source_loop.body
    dsimp only at hInv hNodes hs hBody hRoom hSpent hValue ⊢
    have hRoomRoot : Room current 1 := hRoom.mono (Nat.succ_le_of_lt (spineReads_pos body))
    have hRootBound : raw.val < current.nodes.val.length := Repr.lt hBody
    step with inspect_present current raw hInv hRootBound hRoomRoot
      as ⟨root, afterRoot, hRoot, hRootNodes, hRootInv, hRootTicks⟩
    have finish (obs : word_automata.SourceObservation) (after : store.Store) (hn : after.nodes.val = current.nodes.val)
        (hi : Inv after) (ht : after.ticks.val = current.ticks.val + spineReads body)
        (ho : obs = observed (classifyFrom (model dfa hv) ⟨state.val, hs⟩ body)) :
        Classification arena after (spineReads term) wanted obs :=
      ⟨hi, hn.trans hNodes, ht.trans hSpent, ho.trans (congrArg observed hValue)⟩
    cases body with
    | var impossible => exact impossible.elim
    | sym f =>
      rcases ground_sym hBody with ⟨code, hn, hf⟩ | ⟨hn, hf⟩
      · rw [hn] at hRoot
        subst root
        dsimp only
        split
        · rename_i he
          step with Slice.index_usize_spec dfa.rows state hs as ⟨row, hrow⟩
          refine finish _ _ hRootNodes hRootInv hRootTicks ?_
          have hname : f = "nil" := hf.symm.trans (by rw [he]; exact hAlphabet.nil)
          have haccept := congrArg word_automata.Row.accepting hrow
          simpa [classifyFrom, classify, decode, hname, model, rowAt, observed] using haccept
        · rename_i he
          rw [WP.spec_ok]
          refine finish _ _ hRootNodes hRootInv hRootTicks ?_
          have hf' := source_ne_of_code_ne hinj hf hAlphabet.nil he
          simp [classifyFrom, classify, decode, hf', observed]
      · rw [hn] at hRoot
        subst root
        rw [WP.spec_ok]
        refine finish _ _ hRootNodes hRootInv hRootTicks ?_
        have hnil : f ≠ "nil" := hf ▸ list_marker_other hinj hAlphabet.nil
        simp [classifyFrom, classify, decode, hnil, observed]
    | app head tail =>
      obtain ⟨headRaw, tailRaw, hApp, hHead, hTail⟩ := ground_app hBody
      rw [hApp] at hRoot
      subst root
      have hTailLt : tailRaw.val < raw.val := (hInv.shape.fits _ _ hApp).2
      have hHeadBound : headRaw.val < afterRoot.nodes.val.length := by
        rw [hRootNodes]
        exact Repr.lt hHead
      have hRoomHead : Room afterRoot 1 := by
        have hm := two_le_spineReads_app head tail
        unfold Room at hRoom ⊢
        omega
      step with inspect_present afterRoot headRaw hRootInv hHeadBound hRoomHead
        as ⟨headNode, afterHead, hInspected, hHeadNodes, hHeadInv, hHeadTicks⟩
      have hSameNodes := hHeadNodes.trans hRootNodes
      have hReadTwo : afterHead.ticks.val = current.ticks.val + 2 := by omega
      rw [hRootNodes] at hInspected
      cases head with
      | var impossible => exact impossible.elim
      | app l r =>
        obtain ⟨_, _, hNested, _, _⟩ := ground_app hHead
        rw [hNested] at hInspected
        subst headNode
        rw [WP.spec_ok]
        refine finish _ _ hSameNodes hHeadInv hReadTwo ?_
        simp [classifyFrom, classify, decode, observed]
      | sym f =>
        have finishNotBit (hz : f ≠ "0") (ho : f ≠ "1") :
            Classification arena afterHead (spineReads term) wanted .OutsideAlphabet := by
          have ht : afterHead.ticks.val = current.ticks.val + spineReads (.app (.sym f) tail) := by
            simpa [spineReads, hz, ho] using hReadTwo
          apply finish _ _ hSameNodes hHeadInv ht
          simp [classifyFrom, classify, decode, hz, ho, observed]
        have advance (bit : Bool) (hf : f = bitSymbol bit) :
            (do
              let next ← word_automata.step { rows := dfa.rows, start := dfa.start } state bit
              ok (ControlFlow.cont (tailRaw, afterHead, next))) ⦃ (result : ControlFlow Cursor
                (word_automata.SourceObservation × store.Store)) => match result with
              | .done out => Classification arena out.2 (spineReads term) wanted out.1
              | .cont next => CursorAt nm dfa hv arena (spineReads term) wanted next ∧
                next.1.val < raw.val ⦄ := by
          have hCost : spineReads (.app (.sym f) tail) = 2 + spineReads tail := by
            cases bit <;> simp [hf, bitSymbol, spineReads]
          have hTail' : GroundAt nm afterHead tailRaw tail := by
            unfold GroundAt
            rw [hSameNodes]
            exact hTail
          have hRoomTail : Room afterHead (spineReads tail) := by
            unfold Room at hRoom ⊢
            rw [hCost] at hRoom
            omega
          have hSpentTail : afterHead.ticks.val + spineReads tail = arena.ticks.val + spineReads term := by
            rw [hCost] at hSpent
            omega
          have hValueTail := hValue
          rw [hf, classifyFrom_bit] at hValueTail
          exact advance_bit_spec dfa hv arena afterHead (spineReads term) wanted raw state hs bit tailRaw tail
            hHeadInv (hSameNodes.trans hNodes) hTailLt hTail' hRoomTail hSpentTail hValueTail
        rcases ground_sym hHead with ⟨code, hAtom, hf⟩ | ⟨hAtom, hf⟩
        · rw [hAtom] at hInspected
          subst headNode
          dsimp only
          split
          · rename_i hz
            refine WP.spec_mono (advance false (hf.symm.trans (by rw [hz]; exact hAlphabet.zero))) ?_
            intro flow hflow
            cases flow <;> exact hflow
          · rename_i hz
            split
            · rename_i ho
              refine WP.spec_mono (advance true (hf.symm.trans (by rw [ho]; exact hAlphabet.one))) ?_
              intro flow hflow
              cases flow <;> exact hflow
            · rename_i ho
              rw [WP.spec_ok]
              exact finishNotBit (source_ne_of_code_ne hinj hf hAlphabet.zero hz)
                (source_ne_of_code_ne hinj hf hAlphabet.one ho)
        · rw [hAtom] at hInspected
          subst headNode
          rw [WP.spec_ok]
          exact finishNotBit (hf ▸ list_marker_other hinj hAlphabet.zero)
            (hf ▸ list_marker_other hinj hAlphabet.one)
  · exact ⟨hi, rfl, term, hv.1, hterm, hr, rfl, rfl⟩

end RwLogVerified.WordAutomataSource
