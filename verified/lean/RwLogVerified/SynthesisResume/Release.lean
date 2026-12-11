import RwLogVerified.SynthesisResume.Model

open Aeneas Aeneas.Std Result rwlog_core

namespace RwLogVerified.SynthesisResume

theorem release_spec (state : State) :
    synthesis_resume.release state ⦃ session provenance =>
      session = state.session ∧ provenance = state.provenance ⦄ := by
  unfold synthesis_resume.release
  rw [WP.spec_ok]
  exact ⟨rfl, rfl⟩

end RwLogVerified.SynthesisResume
