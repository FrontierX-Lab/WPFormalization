import Papers.WP.Proof.Geometry.ActualWeakOuterFourier.OriginalL2TraceFourier

/-! The original complete finite projections converge to an arbitrary true
L2 trace in the SAME circle eLpNorm used by the H1 completion interface. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace WP.V5.Stage1.FermiCollar

theorem original_L2_circle_lpNorm_eq_sqrt (f : ℝ → ℂ)
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1))) :
    lpNorm f 2 (volume.restrict (Ioc (0 : ℝ) 1)) =
      Real.sqrt (∫ theta in (0 : ℝ)..1, ‖f theta‖ ^ 2) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two,
    intervalIntegral.integral_of_le zero_le_one]
  rw [Real.sqrt_eq_rpow]
  congr 1
  norm_num

theorem actualCircleProjection_eLpNorm_tendsto_zero_L2 (f : ℝ → ℂ)
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1))) :
    Tendsto (fun s : Finset ℤ => eLpNorm
      (fun theta => actualCircleProjection s f theta - f theta) 2
      (volume.restrict (Icc (0 : ℝ) 1))) atTop (𝓝 0) := by
  rw [← restrict_Ioc_eq_restrict_Icc]
  have hsq := actualCircleProjection_residual_tendsto_zero_L2 f hf
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsqrt
  simp only [Real.sqrt_zero, ENNReal.ofReal_zero] at hlim
  convert hlim using 1
  funext s
  let P := actualCircleProjection s f
  have hP := continuous_actualCircleProjection s f
  have hp : MemLp P 2 (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (memLp_two_iff_integrable_sq_norm hP.aestronglyMeasurable).mpr
      ((hP.norm.pow 2).intervalIntegrable 0 1).1
  let g : ℝ → ℂ := fun theta => actualCircleProjection s f theta - f theta
  have hg : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) 1)) := hp.sub hf
  rw [← ENNReal.ofReal_toReal hg.eLpNorm_ne_top]
  change ENNReal.ofReal (lpNorm g 2 (volume.restrict (Ioc (0 : ℝ) 1))) = _
  rw [original_L2_circle_lpNorm_eq_sqrt g hg]
  congr 2
  apply intervalIntegral.integral_congr
  intro theta _
  exact congrArg (fun x : ℝ => x ^ 2) (norm_sub_rev _ _)

end WP.V5.Stage1.FermiCollar
