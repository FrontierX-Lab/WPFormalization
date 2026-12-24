import Papers.WP.Proof.Geometry.ActualCompactCalibration.CuspError
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace WP.V5.Stage1.CompactCalibration

/-- The logarithmic cutoff error is genuinely integrable on any Borel
coordinate region of finite actual y^-2 area, and has a proved C/R integral
bound. Finite area is a normal region hypothesis, not a cap-flux premise. -/
theorem actual_cusp_cutoff_bulk_error_bound
    (E : Set ℂ) (hE : MeasurableSet E) (hpos : E ⊆ {z : ℂ | 0 < z.im})
    (harea : IntegrableOn (fun z : ℂ => 1/z.im^2) E) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ R M : ℝ, 0 < R → 0 < M →
      IntegrableOn (fun z : ℂ => fderiv ℝ (cuspCutoff R M) z Complex.I / z.im) E ∧
      |∫ z in E, fderiv ℝ (cuspCutoff R M) z Complex.I / z.im| ≤
        C/R * ∫ z in E, 1/z.im^2 := by
  obtain ⟨C, hC, herr⟩ := actual_cusp_cutoff_error_bound
  refine ⟨C, hC, fun R M hR hM => ?_⟩
  have hc : Continuous (fun z : ℂ => fderiv ℝ (cuspCutoff R M) z Complex.I) :=
    ((cuspCutoff_contDiff R M hR hM).continuous_fderiv (by simp)).clm_apply continuous_const
  have hm : AEStronglyMeasurable
      (fun z : ℂ => fderiv ℝ (cuspCutoff R M) z Complex.I / z.im) (volume.restrict E) :=
    (hc.measurable.div Complex.continuous_im.measurable).aestronglyMeasurable
  have hbound : ∀ᵐ z ∂volume.restrict E,
      ‖fderiv ℝ (cuspCutoff R M) z Complex.I / z.im‖ ≤ C/R * (1/z.im^2) := by
    apply ae_restrict_of_forall_mem hE
    intro z hz
    simpa only [Real.norm_eq_abs] using herr R M hR z (hpos hz)
  refine ⟨(harea.const_mul (C/R)).mono' hm hbound, ?_⟩
  simpa only [Real.norm_eq_abs, integral_const_mul] using
    norm_integral_le_of_norm_le (harea.const_mul (C/R)) hbound

/-- The concrete bulk error tends to zero for every positive horizontal
scale sequence. This proves no assertion about flux at every cap radius. -/
theorem actual_cusp_cutoff_bulk_error_tendsto_zero
    (E : Set ℂ) (hE : MeasurableSet E) (hpos : E ⊆ {z : ℂ | 0 < z.im})
    (harea : IntegrableOn (fun z : ℂ => 1/z.im^2) E)
    (M : ℕ → ℝ) (hM : ∀ n, 0 < M n) :
    Tendsto (fun n : ℕ => ∫ z in E,
      fderiv ℝ (cuspCutoff (n+1 : ℝ) (M n)) z Complex.I / z.im) atTop (𝓝 0) := by
  obtain ⟨C, _, herr⟩ := actual_cusp_cutoff_bulk_error_bound E hE hpos harea
  have ht : Tendsto (fun n : ℕ => (n+1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => C/(n+1 : ℝ) * ∫ z in E, 1/z.im^2) atTop (𝓝 0) := by
    have hq : Tendsto (fun n : ℕ => C/(n+1 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ht
    simpa only [zero_mul] using hq.mul_const (∫ z in E, 1/z.im^2)
  apply squeeze_zero_norm' ?_ hlim
  exact Eventually.of_forall fun n => by
    simpa only [Real.norm_eq_abs] using (herr (n+1 : ℝ) (M n) (by positivity) (hM n)).2

end WP.V5.Stage1.CompactCalibration
