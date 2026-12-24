import Papers.WP.Proof.Geometry.ActualNeumannOuterCoefficients.OriginalOuterExtension

/-! The literal original boundary coefficients agree with Mathlib's proved
Fourier coefficients on [0,1]. Full Parseval supplies the actual L2 trace
limit, not a new Fourier leaf or a desired convergence assumption. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate

namespace WP.V5.Stage1.FermiCollar

theorem mathlib_fourier_period_one (k : ℤ) (theta : ℝ) :
    fourier k (theta : AddCircle (1 : ℝ)) = circleMode k theta := by
  rw [fourier_coe_apply, circleMode]
  congr 1
  push_cast
  ring

theorem actualCircleCoefficient_eq_mathlib (f : ℝ → ℂ) (k : ℤ) :
    actualCircleCoefficient f k = fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) f k := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul, smul_eq_mul]
  unfold actualCircleCoefficient
  apply intervalIntegral.integral_congr
  intro theta _
  dsimp only
  rw [circleMode_conj]
  simp only [fourier_coe_apply, sub_zero]
  unfold circleMode
  congr 2
  push_cast
  ring

theorem actualCircleCoefficients_full_parseval (f : ℝ → ℂ) (hf : Continuous f) :
    HasSum (fun k : ℤ => ‖actualCircleCoefficient f k‖ ^ 2)
      (∫ theta in (0 : ℝ)..1, ‖f theta‖ ^ 2) := by
  have hm : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
      ((hf.norm.pow 2).intervalIntegrable 0 1).1
  have h := hasSum_sq_fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) hm
  simpa only [← actualCircleCoefficient_eq_mathlib, sub_zero, inv_one, one_smul] using h

/-- Arbitrary finite sets ordered by inclusion recover the ORIGINAL complete
boundary function in mean square; no artificial truncation loses modes. -/
theorem actualCircleProjection_residual_tendsto_zero (f : ℝ → ℂ) (hf : Continuous f) :
    Tendsto (fun s : Finset ℤ => ∫ theta in (0 : ℝ)..1,
      ‖f theta - actualCircleProjection s f theta‖ ^ 2) atTop (𝓝 0) := by
  have hs := actualCircleCoefficients_full_parseval f hf
  simp_rw [actualCircleProjection_residual _ f hf]
  have ht : Tendsto (fun s : Finset ℤ => ∑ k ∈ s, ‖actualCircleCoefficient f k‖ ^ 2)
      atTop (𝓝 (∫ theta in (0 : ℝ)..1, ‖f theta‖ ^ 2)) := hs
  have hc : Tendsto (fun _ : Finset ℤ => ∫ theta in (0 : ℝ)..1, ‖f theta‖ ^ 2)
      atTop (𝓝 (∫ theta in (0 : ℝ)..1, ‖f theta‖ ^ 2)) := tendsto_const_nhds
  simpa only [sub_self] using hc.sub ht

private theorem continuous_memLp_circle (f : ℝ → ℂ) (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)) := by
  rw [← restrict_Ioc_eq_restrict_Icc]
  exact (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    ((hf.norm.pow 2).intervalIntegrable 0 1).1

private theorem circle_lpNorm_eq_sqrt (f : ℝ → ℂ) (hf : Continuous f) :
    lpNorm f 2 (volume.restrict (Icc (0 : ℝ) 1)) =
      Real.sqrt (∫ theta in (0 : ℝ)..1, ‖f theta‖ ^ 2) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one]
  rw [Real.sqrt_eq_rpow]
  congr 1
  norm_num

/-- L2 convergence uses the same unrenormalized period-one circle measure as
the approved trace target, including its a.e. endpoint convention. -/
theorem actualCircleProjection_eLpNorm_tendsto_zero (f : ℝ → ℂ) (hf : Continuous f) :
    Tendsto (fun s : Finset ℤ => eLpNorm
      (fun theta => actualCircleProjection s f theta - f theta) 2
      (volume.restrict (Icc (0 : ℝ) 1))) atTop (𝓝 0) := by
  have hsq := actualCircleProjection_residual_tendsto_zero f hf
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsqrt
  simp only [Real.sqrt_zero, ENNReal.ofReal_zero] at hlim
  convert hlim using 1
  funext s
  let g : ℝ → ℂ := fun theta => actualCircleProjection s f theta - f theta
  have hg : Continuous g := (continuous_actualCircleProjection s f).sub hf
  rw [← ENNReal.ofReal_toReal (continuous_memLp_circle g hg).eLpNorm_ne_top]
  change ENNReal.ofReal (lpNorm g 2 (volume.restrict (Icc (0 : ℝ) 1))) = _
  rw [circle_lpNorm_eq_sqrt g hg]
  congr 2
  apply intervalIntegral.integral_congr
  intro theta _
  exact congrArg (fun x : ℝ => x ^ 2) (norm_sub_rev _ _)

end WP.V5.Stage1.FermiCollar
