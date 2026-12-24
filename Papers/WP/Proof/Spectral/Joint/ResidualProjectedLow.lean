import Papers.WP.Proof.Spectral.Cusps.CuspBandSpan
import Papers.WP.Proof.Spectral.Joint.MeasurableCoreProjectedLow

/-! Projected band counts are the residual spectral measure of the same family.
The order of the primitive cusp labels can vary arbitrarily with the surface. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Task2.CriticalMoving.Joint.MeasurableCore

open Set MeasureTheory WP.V5.Local.Representation PartialSpectral ActualOperator

universe u

variable {Ω : Type u} {group : Ω → SurfaceGroup} {ι : Type*}
    (F : LiftedFamily group) (C : ∀ X, Cusps.CuspAtlas (F.lift X).group)
    (σ : ∀ X, ι ≃ Fin (C X).count) (X : Ω)

/-- Reindexing the projected band vectors preserves their actual span. -/
theorem projectedBandSpace_eq_residualEigenspace (e : LowEnergy) :
    projectedBandSpace F (fun Y j => Cusps.cuspBand (C Y) (σ Y j)) X e.val =
      Cusps.residualEigenspace (C X) (F.graph X) e.val := by
  rw [Cusps.residualEigenspace_eq_cuspBand_span (C X) (F.graph X) e]
  unfold projectedBandSpace projectedSpan
  dsimp only
  apply congrArg (Submodule.span ℂ)
  ext u
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨σ X i, rfl⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨i, rfl⟩ := (σ X).surjective j
    exact ⟨i, rfl⟩

/-- The original residual measure, with the original zero-energy convention. -/
theorem projectedLowMeasure_eq_residualLowMeasure :
    projectedLowMeasure F (fun Y j => Cusps.cuspBand (C Y) (σ Y j)) X =
      Cusps.residualLowMeasure (C X) (F.graph X) := by
  unfold projectedLowMeasure Cusps.residualLowMeasure
  apply congrArg Measure.sum
  funext e
  rw [projectedBandSpace_eq_residualEigenspace F C σ X e]

end WP.V5.Task2.CriticalMoving.Joint.MeasurableCore
