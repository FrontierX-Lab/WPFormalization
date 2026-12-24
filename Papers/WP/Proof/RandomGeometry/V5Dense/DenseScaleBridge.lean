import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCoefficientBase

noncomputable section
set_option autoImplicit false
namespace WP.V5.DenseCapCount
open WP.RandomGeometry WP.V5.DenseGeometry Set Filter
open scoped Topology

theorem pantsScale_positive (g n : ℕ) (hg : 1 ≤ g) (hn : 2 ≤ n) :
    0 < pantsScale g n := by
  have hgR : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc := Analysis.volume_profile_C_pos ((n : ℝ)/g) (by positivity)
  unfold pantsScale
  exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)

/-- The actual paper A_g and S are not defined equal: their exact quotient
retains q_g/Q. The common M2 cancels by proved positivity. -/
theorem actual_scale_quotient (P : PsiTheory) (g n : ℕ) (hg : 1 ≤ g) (hn : 2 ≤ n) :
    supercriticalScale P g n / denseS P g n =
      physicalP * Real.sqrt (pantsScale g n / denseQ g n) := by
  have hp := dense_parameters_positive P g n hg hn
  have hM := hp.2.2.2.1
  have hq := hp.2.2.1
  have hps := pantsScale_positive g n hg hn
  unfold supercriticalScale denseS
  rw [mul_div_assoc, ← Real.sqrt_div (mul_nonneg hps.le hM.le)]
  congr 1
  congr 1
  field_simp [hM.ne']

/-- Source A_g~P*S, without replacing the scaled spectral assertion by an
unscaled one. No dense upper cusp cutoff is imposed on this scale bridge. -/
theorem actual_scale_quotient_tendsto (P : PsiTheory) (n : ℕ → ℕ)
    (hn : ∀ᶠ g in atTop, 2 ≤ n g) :
    Tendsto (fun g => supercriticalScale P g (n g)/denseS P g (n g))
      atTop (𝓝 physicalP) := by
  have hr := (primitive_planar_scale_ratio_tendsto_one n hn).inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  simp only [inv_div, inv_one] at hr
  have hs := (Real.continuous_sqrt.continuousAt.tendsto.comp hr).const_mul physicalP
  simp only [Real.sqrt_one, mul_one] at hs
  apply hs.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ), hn] with g hg hng
  exact (actual_scale_quotient P g (n g) hg hng).symm

/-- A genuinely diverging lower scale for the SAME actual S. This uses the
proved M2>=1 and actual Q divergence; no endpoint asymptotic is postulated. -/
theorem denseS_tendsto_atTop (P : PsiTheory) (n : ℕ → ℕ)
    (hn : Tendsto (fun g : ℕ => (n g : ℝ)/Real.sqrt g) atTop atTop) :
    Tendsto (fun g => denseS P g (n g)) atTop atTop := by
  have hq := Real.tendsto_sqrt_atTop.comp (primitive_planar_scale_tendsto_atTop n hn)
  apply tendsto_atTop_mono' atTop _ hq
  filter_upwards [eventually_ge_atTop (1 : ℕ), WP.Spectral.fast_cusps_eventually_two n hn]
    with g hg hng
  have hp := dense_parameters_positive P g (n g) hg hng
  have hM := areaMoment_two_ge_one P _ ⟨hp.1.1.le,hp.1.2⟩
  unfold denseS
  apply Real.sqrt_le_sqrt
  exact le_mul_of_one_le_right hp.2.2.1.le hM

#print axioms pantsScale_positive
#print axioms actual_scale_quotient
#print axioms actual_scale_quotient_tendsto
#print axioms denseS_tendsto_atTop
end WP.V5.DenseCapCount
