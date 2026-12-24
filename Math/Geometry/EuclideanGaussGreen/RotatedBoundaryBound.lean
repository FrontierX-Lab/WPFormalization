import Math.Geometry.EuclideanGaussGreen.HorizontalBoundaryBound
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal MeasureTheory

namespace WP.Geometry.Classical

/-- A real linear isometry transports the exact horizontal estimate, keeping
the Lebesgue measure on the region and the Hausdorff measure on its frontier. -/
theorem abs_integral_isometric_derivative_le_frontier
    (r : ℂ ≃ₗᵢ[ℝ] ℂ) (E : Set ℂ) (hE : MeasurableSet E)
    (hfront : ∀ K : Set ℂ, IsCompact K →
      (μH[1] : Measure ℂ) (frontier E ∩ K) ≠ ∞)
    (φ : ℂ → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    |∫ z in E, fderiv ℝ φ z (r 1)| ≤ ∫ z in frontier E, |φ z| ∂(μH[1] : Measure ℂ) := by
  let S := r ⁻¹' E
  let ψ := φ ∘ r
  let L : ℂ →L[ℝ] ℂ := r.toContinuousLinearEquiv.toContinuousLinearMap
  have hVol : MeasurePreserving r (volume : Measure ℂ) volume := r.measurePreserving
  have hH : MeasurePreserving r (μH[1] : Measure ℂ) (μH[1] : Measure ℂ) :=
    r.toIsometryEquiv.measurePreserving_hausdorffMeasure 1
  have hEmb : MeasurableEmbedding r := r.toHomeomorph.measurableEmbedding
  have hInt (μ : Measure ℂ) (hμ : MeasurePreserving r μ μ) (A : Set ℂ)
      (hA : MeasurableSet A) (g : ℂ → ℝ) :
      (∫ z in r ⁻¹' A, g (r z) ∂μ) = ∫ z in A, g z ∂μ :=
    (hμ.restrict_preimage hA).integral_comp hEmb g
  have hS : MeasurableSet S := hE.preimage r.continuous.measurable
  have hFrontS : frontier S = r ⁻¹' frontier E := (r.toHomeomorph.preimage_frontier E).symm
  have hLocalS (K : Set ℂ) (hK : IsCompact K) :
      (μH[1] : Measure ℂ) (frontier S ∩ K) ≠ ∞ := by
    have hSet : frontier S ∩ K = r ⁻¹' (frontier E ∩ r '' K) := by
      rw [hFrontS, preimage_inter, preimage_image_eq _ r.injective]
    rw [hSet, hH.measure_preimage (isClosed_frontier.measurableSet.inter
      (hK.image r.continuous).measurableSet).nullMeasurableSet]
    exact hfront _ (hK.image r.continuous)
  have hψ : ContDiff ℝ 1 ψ := hφ.comp L.contDiff
  have hψc : HasCompactSupport ψ := hc.comp_homeomorph r.toHomeomorph
  have hDerivative :
      (fun z => fderiv ℝ ψ z 1) = fun z => fderiv ℝ φ (r z) (r 1) := by
    funext z
    have hA : HasFDerivAt φ (fderiv ℝ φ (r z)) (L z) :=
      (hφ.differentiable (by norm_num) (r z)).hasFDerivAt
    exact congrArg (fun D : ℂ →L[ℝ] ℝ => D 1) (hA.comp z L.hasFDerivAt).fderiv
  have h := abs_integral_horizontal_derivative_le_frontier S hS hLocalS ψ hψ hψc
  rw [hDerivative, hFrontS] at h
  change |∫ z in r ⁻¹' E, fderiv ℝ φ (r z) (r 1)| ≤
    ∫ z in r ⁻¹' frontier E, |φ (r z)| ∂(μH[1] : Measure ℂ) at h
  have hLeft := hInt volume hVol E hE (fun z => fderiv ℝ φ z (r 1))
  have hRight := hInt _ hH (frontier E) isClosed_frontier.measurableSet (fun z => |φ z|)
  rw [← hLeft, ← hRight]
  exact h

/-- The estimate in any prescribed unit direction. -/
theorem abs_integral_unit_derivative_le_frontier
    (a : Circle) (E : Set ℂ) (hE : MeasurableSet E)
    (hfront : ∀ K : Set ℂ, IsCompact K →
      (μH[1] : Measure ℂ) (frontier E ∩ K) ≠ ∞)
    (φ : ℂ → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    |∫ z in E, fderiv ℝ φ z (a : ℂ)| ≤ ∫ z in frontier E, |φ z| ∂(μH[1] : Measure ℂ) := by
  simpa only [rotation_apply, mul_one] using
    abs_integral_isometric_derivative_le_frontier (rotation a) E hE hfront φ hφ hc

end WP.Geometry.Classical
