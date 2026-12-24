import Papers.WP.Proof.Geometry.HyperbolicMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Unfolding integrals through the original quotient transversal and
cancelling the literal upper-half-plane volume density. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open WP.Geometry.HyperbolicModel
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal Topology

namespace WP.V5.Task2.CriticalMoving.ActualOperator

/-- Unfold the integrable sum of all actual deck translates. Absolute
integrability follows from the same fundamental-domain decomposition
applied to the norm. -/
theorem integral_deck_sum (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    {F : ℍ → ℂ} (hF : Integrable F) :
    (∫ z in OrbitSurface.fundamentalDomain Γ, ∑' γ : Γ, F (γ • z)) =
      ∫ z, F z := by
  let D := OrbitSurface.fundamentalDomain Γ
  have hD := OrbitSurface.isFundamentalDomain Γ
  have hInt (γ : Γ) : Integrable (fun z : ℍ => F (γ • z)) (volume.restrict D) :=
    ((measurePreserving_smul γ (volume : Measure ℍ)).integrable_comp_of_integrable hF).restrict
  rw [integral_tsum (fun γ => (hInt γ).aestronglyMeasurable)]
  · exact (hD.integral_eq_tsum'' F hF).symm
  · rw [← hD.lintegral_eq_tsum'' (fun z : ℍ => ‖F z‖ₑ)]
    exact hF.hasFiniteIntegral.ne

/-- In the actual upper half-plane, multiplication by y² cancels the exact
Poincaré area density for a Euclidean integrand supported in that chart. -/
theorem integral_upper_y_sq_cancel (F : ℂ → ℂ) (hF : Measurable F)
    (hZero : ∀ z : ℂ, z.im ≤ 0 → F z = 0) :
    (∫ z : ℍ, (((z.im ^ 2 : ℝ) : ℂ) * F (z : ℂ))) = ∫ z, F z := by
  let ρ (z : ℍ) : ℝ≥0 := (1 / ⟨z.im,z.im_pos.le⟩) ^ 2
  have hρ : Measurable ρ := by
    unfold ρ
    fun_prop
  let μ : Measure ℍ := (volume : Measure ℂ).comap UpperHalfPlane.coe
  let D := range (fun z : ℍ => (z : ℂ))
  have hMap : MeasurePreserving (fun z : ℍ => (z : ℂ)) μ ((volume : Measure ℂ).restrict D) :=
    ⟨UpperHalfPlane.measurable_coe,by rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]⟩
  have hD : MeasurableSet D := UpperHalfPlane.measurableEmbedding_coe.measurableSet_range
  have hDy (z : ℂ) (hz : z ∉ D) : z.im ≤ 0 := by
    apply le_of_not_gt
    intro hz'
    exact hz ⟨⟨z,hz'⟩,rfl⟩
  calc
    _ = ∫ z : ℍ, (ρ z : ℝ) • (((z.im ^ 2 : ℝ) : ℂ) * F (z : ℂ)) ∂μ := by
      rw [UpperHalfPlane.volume_def]
      exact integral_withDensity_eq_integral_smul (μ := μ) hρ _
    _ = ∫ z : ℍ, F (z : ℂ) ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      have hz : (ρ z : ℝ) * z.im ^ 2 = 1 := by
        change (1 / z.im) ^ 2 * z.im ^ 2 = 1
        field_simp [z.im_ne_zero]
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, hz, Complex.ofReal_one, one_mul]
    _ = ∫ z in D, F z := by
      rw [← hMap.map_eq]
      exact (integral_map hMap.measurable.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ z, F z := by
      rw [← integral_indicator hD]
      apply integral_congr_ae
      filter_upwards with z
      by_cases hz : z ∈ D
      · simp [Set.indicator_of_mem hz]
      · simp [Set.indicator_of_notMem hz,hZero z (hDy z hz)]

end WP.V5.Task2.CriticalMoving.ActualOperator
