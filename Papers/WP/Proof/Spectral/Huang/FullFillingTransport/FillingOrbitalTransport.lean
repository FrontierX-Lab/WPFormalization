import Papers.WP.Proof.Spectral.Huang.FullFillingTransport.FullFillingTransport
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangCarrierObjects

/-! Exact original filling orbital finite sum is transported, for all real
tests and cutoffs, after literal FullFilling invariance has been PROVED. -/
noncomputable section
set_option autoImplicit false
universe u v
namespace WP.V5.Spectral.FullFillingTransportProof
open Set Finset WP.External.HyperbolicPacking WP.External.PantsCluster
open WP.External.ShortFillingGeometry WP.External.ShortFullFillingGeometry

variable {h a k h' a' k' : ℕ} {x : Fin k→ℝ} {y : Fin k'→ℝ}

/-- Exact equality of the original actual Huang orbital, including the
finite primitive catalogue, repetition cutoff and all physical lengths. -/
theorem huangFillingOrbital_eq (S : HuangBorderedSurface.{u,v} h a k x)
    (U : HuangBorderedSurface.{u,v} h' a' k' y) (e : PantsIsometry S.model U.model)
    (jmap : Fin S.model.boundaries ≃ Fin U.model.boundaries)
    (hj : ∀ j, e.primitive (S.boundary.curve j)=U.boundary.curve (jmap j))
    (f : ℝ→ℝ) (T : ℝ) : huangFillingOrbital S f T=huangFillingOrbital U f T := by
  unfold huangFillingOrbital
  apply Finset.sum_equiv e.primitive
  · intro γ
    simp only [Finset.mem_filter,S.model.curves.mem_short,U.model.curves.mem_short]
    change (S.model.curves.length γ ≤ T ∧ FullFilling S.model S.boundary γ) ↔
      (U.model.curves.length (e.primitive γ) ≤ T ∧ FullFilling U.model U.boundary (e.primitive γ))
    rw [e.length,fullFilling_iff e S.boundary U.boundary jmap hj γ]
  · intro γ _hγ
    rw [e.length]

end WP.V5.Spectral.FullFillingTransportProof
