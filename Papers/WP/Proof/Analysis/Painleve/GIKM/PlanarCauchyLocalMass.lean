import Papers.WP.Proof.Analysis.Painleve.GIKM.OffContourCauchyIntegral
import Papers.WP.Proof.Analysis.Painleve.GIKM.PlanarCauchyKernelMass

/-! The full Cauchy transform of an integrable density has uniformly bounded local area mass. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveCauchyActual

open Complex MeasureTheory Metric Set
open scoped ENNReal

private theorem enorm_div_le_enorm_mul_inv (a b : ℂ) :
    ‖a / b‖ₑ ≤ ‖a‖ₑ * ‖b‖ₑ⁻¹ := by
  by_cases hb : b = 0
  · simp [hb]
  · rw [div_eq_mul_inv, enorm_mul]
    have he : ‖b⁻¹‖ₑ = ‖b‖ₑ⁻¹ := by
      simp only [← ofReal_norm, norm_inv]
      exact ENNReal.ofReal_inv_of_pos (norm_pos_iff.mpr hb)
    rw [he]

/-- The original contour integral is measurable in the spectral variable. -/
theorem measurable_offContourCauchyIntegral {T : Type} [MeasurableSpace T]
    {μ : Measure T} [SFinite μ] {γ g : T → ℂ}
    (hγ : Measurable γ) (hg : Integrable g μ) :
    Measurable (offContourCauchyIntegral μ γ g) := by
  let g₀ := hg.aestronglyMeasurable.mk g
  have hm : Measurable g₀ := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he : g =ᵐ[μ] g₀ := hg.aestronglyMeasurable.ae_eq_mk
  have hEq : offContourCauchyIntegral μ γ g = offContourCauchyIntegral μ γ g₀ := by
    funext z
    exact integral_congr_ae (he.mono fun _ ht => congrArg (· / _) ht)
  rw [hEq]
  have hM : Measurable (fun t : ℂ × T => g₀ t.2 / (γ t.2 - t.1)) :=
    (hm.comp measurable_snd).div ((hγ.comp measurable_snd).sub measurable_fst)
  exact hM.stronglyMeasurable.integral_prod_right'.measurable

/-- The exact scalar contour integral has a common bound for its integral over
unit planar disks, from the original integrability of the oriented density. -/
theorem exists_uniform_local_mass_offContourCauchyIntegral {T : Type}
    [MeasurableSpace T] {μ : Measure T} [SFinite μ] {γ g : T → ℂ}
    (hγ : Measurable γ) (hg : Integrable g μ) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ p : ℂ,
      (∫⁻ z in ball p 1, ‖offContourCauchyIntegral μ γ g z‖ₑ) ≤ C := by
  let g₀ := hg.aestronglyMeasurable.mk g
  have hm : Measurable g₀ := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he : g =ᵐ[μ] g₀ := hg.aestronglyMeasurable.ae_eq_mk
  have hi : Integrable g₀ μ := hg.congr he
  have hEq (z : ℂ) : offContourCauchyIntegral μ γ g z = offContourCauchyIntegral μ γ g₀ z :=
    integral_congr_ae (he.mono fun _ ht => congrArg (· / _) ht)
  obtain ⟨K, hK, hUniform⟩ := exists_uniform_lintegral_ball_inverse_distance
  refine ⟨K * (∫⁻ t, ‖g₀ t‖ₑ ∂μ), ENNReal.mul_lt_top hK hi.hasFiniteIntegral, ?_⟩
  intro p
  let ν := (volume : Measure ℂ).restrict (ball p 1)
  let H (z : ℂ) (t : T) : ℝ≥0∞ := ‖g₀ t‖ₑ * ‖γ t - z‖ₑ⁻¹
  have hH : Measurable (Function.uncurry H) :=
    (hm.comp measurable_snd).enorm.mul ((hγ.comp measurable_snd).sub measurable_fst).enorm.inv
  have hM (t : T) : Measurable (fun z : ℂ => ‖γ t - z‖ₑ⁻¹) :=
    (measurable_const.sub measurable_id).enorm.inv
  calc
    _ ≤ ∫⁻ z, ∫⁻ t, H z t ∂μ ∂ν := by
      apply lintegral_mono
      intro z
      change ‖offContourCauchyIntegral μ γ g z‖ₑ ≤ ∫⁻ t, H z t ∂μ
      rw [hEq z]
      exact (enorm_integral_le_lintegral_enorm _).trans
        (lintegral_mono fun t => enorm_div_le_enorm_mul_inv (g₀ t) (γ t - z))
    _ = ∫⁻ t, ∫⁻ z, H z t ∂ν ∂μ := lintegral_lintegral_swap hH.aemeasurable
    _ ≤ ∫⁻ t, K * ‖g₀ t‖ₑ ∂μ := by
      apply lintegral_mono
      intro t
      dsimp only [H]
      rw [lintegral_const_mul _ (hM t), mul_comm K]
      exact mul_le_mul' le_rfl (hUniform p (γ t))
    _ = _ := lintegral_const_mul _ hm.enorm

end WP.Analysis.PainleveCauchyActual
