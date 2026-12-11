import RwlogCore.Funs
import RwLogVerified.SearchInspect
import RwLog.Optimized.Synthesis
import RwLog.Optimized.Closure

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog

namespace RwLogVerified.SynthesisPoint

open RwLog.Optimized.Synthesis (numeral)
open RwLog.Optimized.Closure (groundPattern)

structure Growth (start finish : store.Store) (ticks : Nat) : Prop where
  inv : Inv finish
  extension : Extends start finish
  ticks_eq : finish.ticks.val = start.ticks.val + ticks

theorem Growth.refl (s : store.Store) (h : Inv s) : Growth s s 0 :=
  ⟨h, Extends.refl _, by simp⟩

theorem Growth.trans {s t u : store.Store} {a b : Nat} (h : Growth s t a) (h' : Growth t u b) :
    Growth s u (a + b) :=
  ⟨h'.inv, h.extension.trans h'.extension, by rw [h'.ticks_eq, h.ticks_eq, Nat.add_assoc]⟩

theorem Growth.room {s t : store.Store} {a b : Nat} (h : Growth s t a) (hr : Room s (a + b)) :
    Room t b := by
  simpa only [Nat.add_sub_cancel_left] using hr.next h.ticks_eq.le (Nat.le_add_right _ _)

abbrev GroundAt (nm : Option Nat → Sym) (s : store.Store) (id : store.TermId) (term : GTerm) : Prop :=
  Repr nm s.nodes.val id.val (groundPattern term)

theorem alloc_symbol_spec (nm : Option Nat → Sym) (s : store.Store)
    (symbol : U32) (hinv : Inv s) (hroom : Room s 1) :
    store.Store.alloc s (.Sym symbol) ⦃ id t =>
      Growth s t 1 ∧ GroundAt nm t id (.sym (nm (some symbol.val))) ⦄ := by
  step with alloc_spec s (.Sym symbol) hinv trivial hroom as ⟨id, t, ht, hticks, _, extra, hnodes, hnode⟩
  exact ⟨⟨ht, ⟨extra, hnodes⟩, hticks⟩, .sym hnode⟩

theorem alloc_nil_spec (nm : Option Nat → Sym) (s : store.Store)
    (hinv : Inv s) (hroom : Room s 1) :
    store.Store.alloc s .Nil ⦃ id t =>
      Growth s t 1 ∧ Repr nm t.nodes.val id.val (encList (nm none) []) ⦄ := by
  step with alloc_spec s .Nil hinv trivial hroom as ⟨id, t, ht, hticks, _, extra, hnodes, hnode⟩
  exact ⟨⟨ht, ⟨extra, hnodes⟩, hticks⟩, .nil hnode⟩

theorem alloc_app_spec (nm : Option Nat → Sym) (s : store.Store)
    (lhs rhs : store.TermId) (l r : GTerm)
    (hinv : Inv s) (hroom : Room s 1) (hl : GroundAt nm s lhs l) (hr : GroundAt nm s rhs r) :
    store.Store.alloc s (.App lhs rhs) ⦃ id t =>
      Growth s t 1 ∧ GroundAt nm t id (.app l r) ⦄ := by
  step with alloc_spec s (.App lhs rhs) hinv ⟨hl.lt, hr.lt⟩ hroom
    as ⟨id, t, ht, hticks, _, extra, hnodes, hnode⟩
  have hg : Growth s t 1 := ⟨ht, ⟨extra, hnodes⟩, hticks⟩
  exact ⟨hg, .app hnode (hg.extension.repr hl) (hg.extension.repr hr)⟩

theorem inspect_valid_spec (s : store.Store) (term : store.TermId)
    (hterm : term.val < s.nodes.val.length) (hinv : Inv s) (hroom : Room s 1) :
    store.Store.inspect s term ⦃ node next =>
      Growth s next 1 ∧ ∃ raw, node = some raw ⦄ := by
  unfold store.Store.inspect
  dsimp only
  split
  · step with read_spec s term hinv hterm hroom as ⟨raw, next, _, hk⟩
    exact ⟨⟨hk.inv, Extends.of_eq hk.nodes, hk.ticks⟩, raw, rfl⟩
  · exact False.elim (by scalar_tac)

theorem binary_spec (nm : Option Nat → Sym) (s : store.Store)
    (symbol : U32) (first second : store.TermId) (l r : GTerm)
    (hinv : Inv s) (hroom : Room s 3) (hl : GroundAt nm s first l) (hr : GroundAt nm s second r) :
    synthesis_point.binary s symbol first second ⦃ id t =>
      Growth s t 3 ∧ GroundAt nm t id (Term.mk (nm (some symbol.val)) [l, r]) ⦄ := by
  unfold synthesis_point.binary
  step with alloc_symbol_spec nm s symbol hinv (hroom.mono (by decide)) as ⟨head, s₁, h₁, hh⟩
  have hroom₁ : Room s₁ 2 := h₁.room hroom
  step with alloc_app_spec nm s₁ head first (.sym (nm (some symbol.val))) l h₁.inv
    (hroom₁.mono (by decide)) hh (h₁.extension.repr hl) as ⟨partialId, s₂, h₂, hp⟩
  have hroom₂ : Room s₂ 1 := h₂.room hroom₁
  step with alloc_app_spec nm s₂ partialId second (.app (.sym (nm (some symbol.val))) l) r h₂.inv hroom₂
    hp ((h₁.trans h₂).extension.repr hr) as ⟨id, t, h₃, ht⟩
  exact ⟨(h₁.trans h₂).trans h₃, ht⟩

structure NumeralState (nm : Option Nat → Sym) (arena : store.Store) (value : U128)
    (state : store.Store × U128 × store.TermId) : Prop where
  bound : state.2.1.val ≤ value.val
  growth : Growth arena state.1 (value.val - state.2.1.val)
  encoded : GroundAt nm state.1 state.2.2 (numeral (value.val - state.2.1.val))

theorem numeral_spec (nm : Option Nat → Sym) (arena : store.Store) (zero successor : store.TermId)
    (value : U128) (hinv : Inv arena) (hroom : Room arena value.val)
    (hz : GroundAt nm arena zero (.sym "z")) (hs : GroundAt nm arena successor (.sym "s")) :
    synthesis_point.numeral arena zero successor value ⦃ id final =>
      Growth arena final value.val ∧ GroundAt nm final id (numeral value.val) ⦄ := by
  unfold synthesis_point.numeral synthesis_point.numeral_loop
  apply loop.spec_decr_nat (fun (state : store.Store × U128 × store.TermId) => state.2.1.val)
    (NumeralState nm arena value)
  · rintro ⟨s, remaining, term⟩ ⟨hle, hg, hterm⟩
    unfold synthesis_point.numeral_loop.body
    dsimp only at hle hg hterm ⊢
    split
    · rename_i hn
      have hsum : value.val - remaining.val + remaining.val = value.val := by omega
      have hremaining : Room s remaining.val := hg.room (hsum.symm ▸ hroom)
      have hpositive : 1 ≤ remaining.val := by scalar_tac
      step with alloc_app_spec nm s successor term (.sym "s") (numeral (value.val - remaining.val))
        hg.inv (hremaining.mono hpositive) (hg.extension.repr hs) hterm as ⟨next, t, hadd, hnum⟩
      step with U128.sub_spec (x := remaining) (y := 1#u128) (by scalar_tac) as ⟨rest, hr⟩
      have hnext : value.val - rest.val = value.val - remaining.val + 1 := by scalar_tac
      have hvalid : rest.val ≤ value.val := by scalar_tac
      have hdecr : rest.val < remaining.val := by scalar_tac
      refine ⟨⟨hvalid, hnext.symm ▸ hg.trans hadd, ?_⟩, hdecr⟩
      rw [hnext]
      exact hnum
    · rename_i hzero
      have hh : remaining.val = 0 := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨by simpa [hh] using hg, by simpa [hh] using hterm⟩
  · refine ⟨le_rfl, ?_, ?_⟩
    · simpa using Growth.refl arena hinv
    · simpa [numeral] using hz

end RwLogVerified.SynthesisPoint
