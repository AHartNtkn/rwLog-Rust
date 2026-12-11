import RwLogVerified.SynthesisPoint.Budget
import RwLogVerified.SynthesisPoint.Terms

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog

namespace RwLogVerified.SynthesisPoint

open RwLog.Optimized.Synthesis (numeral)

def foldEnvironment (start : GTerm) (values : List U128) : GTerm :=
  (values.map fun v => numeral v.val).foldl Term.app start

theorem environmentCost_append (left right : List U128) :
    environmentCost (left ++ right) = environmentCost left + environmentCost right := by
  simp [environmentCost]

private theorem environmentCost_take_le (values : List U128) (position : Nat) :
    environmentCost (values.take position) ≤ environmentCost values := by
  have h := environmentCost_append (values.take position) (values.drop position)
  rw [List.take_append_drop] at h
  omega

private structure EnvironmentState (nm : Option Nat → Sym) (arena : store.Store)
    (head : GTerm) (values : Slice U128) (state : store.Store × store.TermId × Usize) : Prop where
  bound : state.2.2.val ≤ values.val.length
  growth : Growth arena state.1 (environmentCost (values.val.take state.2.2.val))
  encoded : GroundAt nm state.1 state.2.1 (foldEnvironment head (values.val.take state.2.2.val))

theorem encode_environment_spec (nm : Option Nat → Sym) (arena : store.Store)
    (start zero successor : store.TermId) (head : GTerm) (values : Slice U128)
    (hinv : Inv arena) (hroom : Room arena (environmentCost values.val))
    (hh : GroundAt nm arena start head) (hz : GroundAt nm arena zero (.sym "z"))
    (hs : GroundAt nm arena successor (.sym "s")) :
    synthesis_point.encode_environment arena start zero successor values ⦃ id final =>
      Growth arena final (environmentCost values.val) ∧ GroundAt nm final id (foldEnvironment head values.val) ⦄ := by
  unfold synthesis_point.encode_environment synthesis_point.encode_environment_loop
  apply loop.spec_decr_nat (fun (state : store.Store × store.TermId × Usize) => values.val.length - state.2.2.val)
    (EnvironmentState nm arena head values)
  · rintro ⟨s, term, position⟩ ⟨hle, hg, hterm⟩
    unfold synthesis_point.encode_environment_loop.body
    dsimp only at hle hg hterm ⊢
    split
    · rename_i hlt
      have hi : position.val < values.val.length := by scalar_tac
      step with Slice.index_usize_spec values position hi as ⟨value, hvalue⟩
      have htake : values.val.take (position.val + 1) = values.val.take position.val ++ [value] := by
        rw [List.take_succ_eq_append_getElem hi, hvalue]
      have hcost : environmentCost (values.val.take (position.val + 1)) =
          environmentCost (values.val.take position.val) + (value.val + 1) := by
        rw [htake, environmentCost_append]
        rfl
      have hroom' : Room s (value.val + 1) := by
        apply hg.room
        rw [← hcost]
        exact hroom.mono (environmentCost_take_le _ _)
      step with numeral_spec nm s zero successor value hg.inv
        (hroom'.mono (Nat.le_add_right _ _)) (hg.extension.repr hz) (hg.extension.repr hs)
        as ⟨item, s₁, hitem, hnum⟩
      have hroom₁ : Room s₁ 1 := hitem.room hroom'
      step with alloc_app_spec nm s₁ term item (foldEnvironment head (values.val.take position.val))
        (numeral value.val) hitem.inv hroom₁ (hitem.extension.repr hterm) hnum
        as ⟨nextTerm, s₂, hadd, hnextTerm⟩
      step with Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
      have hnext : next.val = position.val + 1 := by scalar_tac
      have hbound : next.val ≤ values.val.length := by omega
      have hdecr : values.val.length - next.val < values.val.length - position.val := by omega
      refine ⟨⟨hbound, ?_, ?_⟩, hdecr⟩
      · rw [hnext, hcost]
        exact hg.trans (hitem.trans hadd)
      · rw [hnext, htake]
        simpa [foldEnvironment, List.foldl_append] using hnextTerm
    · rename_i hge
      have hend : position.val = values.val.length := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨by simpa [hend] using hg, by simpa [hend] using hterm⟩
  · refine ⟨by simp, ?_, ?_⟩
    · simpa [environmentCost] using Growth.refl arena hinv
    · simpa [foldEnvironment] using hh

end RwLogVerified.SynthesisPoint
