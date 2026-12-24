import Papers.WP.Proof.External.Classical.ActualScalarPlanarSard
import Papers.WP.Proof.Spectral.ActualQuotientPDE

/-! Simultaneous regular values at both signs of a smooth real section. -/

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped UpperHalfPlane MatrixGroups ContDiff

namespace WP.V5.Spectral.Classical

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Sard applied to the original lift gives regular levels simultaneously
at both signs of almost every scalar level. -/
theorem actual_smooth_section_ae_symmetric_regular_levels
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u) :
    let f (w : ℂ) := (ActualPDE.zeroExtendedLift Γ u w).re
    ∀ᵐ r : ℝ ∂volume, ∀ z : ℍ, f z = r ∨ f z = -r → fderiv ℝ f (z : ℂ) ≠ 0 := by
  intro f
  let Z := f '' {w ∈ ActualPDE.upperHalfPlaneSet | fderiv ℝ f w = 0}
  have hf : ContDiffOn ℝ 2 f ActualPDE.upperHalfPlaneSet :=
    Complex.reCLM.contDiff.comp_contDiffOn (hu.1.of_le (by simp))
  have hNull : volume Z = 0 :=
    WP.External.Classical.scalarPlanarSard_actual _ UpperHalfPlane.isOpen_upperHalfPlaneSet f hf
  have hAvoid : ∀ᵐ r : ℝ ∂volume, r ∉ Z := by
    rw [ae_iff]
    simpa using hNull
  have hNeg : ∀ᵐ r : ℝ ∂volume, -r ∉ Z :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.tendsto_ae.eventually hAvoid
  filter_upwards [hAvoid, hNeg] with r hPos hNeg
  intro z hz hDeriv
  rcases hz with hz | hz
  · exact hPos ⟨(z : ℂ), ⟨z.im_pos, hDeriv⟩, hz⟩
  · exact hNeg ⟨(z : ℂ), ⟨z.im_pos, hDeriv⟩, hz⟩

end WP.V5.Spectral.Classical
