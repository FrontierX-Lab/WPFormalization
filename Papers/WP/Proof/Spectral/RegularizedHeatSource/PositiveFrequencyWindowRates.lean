import Papers.WP.Proof.Spectral.RegularizedHeatSource.PositivePhaseDiscardedLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Second Fourier moments make the growing-window truncation errors
vanish at the rates needed by the physical cusp logarithm. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set MeasureTheory
open scoped Topology

namespace WP.V5.Stage1.RegularizedHeat

/-- A uniformly linear cutoff coefficient times the omitted Fourier
weight tends to zero when the Fourier test has a second moment. -/
theorem frequencyWindow_linear_tail_tendsto_zero
    (H : ℝ→ℝ) (hH₀ : ∀ r,0≤H r) (hH : Integrable H)
    (hH₂ : Integrable (fun r => H r*r^2))
    (c : ℕ→ℝ) (B : ℝ) (hB : 0≤B)
    (hc : ∀ n,0≤c n ∧ c n≤B*((n:ℝ)+1)) :
    Tendsto (fun n => c n*(∫ r in (frequencyWindow n)ᶜ,H r)) atTop (𝓝 0) := by
  have hTo : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hLim : Tendsto (fun n : ℕ => (B*(∫ r,H r*r^2))*((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using (tendsto_inv_atTop_zero.comp hTo).const_mul (B*(∫ r,H r*r^2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
  · exact Eventually.of_forall fun n => mul_nonneg (hc n).1 (integral_nonneg hH₀)
  · exact Eventually.of_forall fun n => by
      let R := (n:ℝ)+1
      have hR : 0<R := by dsimp [R]; positivity
      have hInt (r : ℝ) (hr : r ∈ (frequencyWindow n)ᶜ) : H r≤R^(-(2:ℤ))*(H r*r^2) := by
        have hAbs : R≤|r| := le_of_not_ge (fun h => hr (abs_le.mp h))
        have hRR := (sq_le_sq₀ hR.le (abs_nonneg r)).mpr hAbs
        rw [sq_abs] at hRR
        rw [zpow_neg,zpow_ofNat,←div_eq_inv_mul]
        apply (le_div_iff₀ (sq_pos_of_pos hR)).mpr
        nlinarith only [mul_le_mul_of_nonneg_left hRR (hH₀ r)]
      have hTail : (∫ r in (frequencyWindow n)ᶜ,H r)≤R^(-(2:ℤ))*(∫ r,H r*r^2) := by
        rw [←integral_const_mul]
        trans ∫ r in (frequencyWindow n)ᶜ,R^(-(2:ℤ))*(H r*r^2)
        · apply setIntegral_mono_on hH.integrableOn (hH₂.const_mul _).integrableOn
            measurableSet_Icc.compl
          exact fun _ hr => hInt _ hr
        · exact setIntegral_le_integral (hH₂.const_mul _) (ae_of_all _ fun r =>
            mul_nonneg (by positivity) (mul_nonneg (hH₀ r) (sq_nonneg r)))
      have h := mul_le_mul (hc n).2 hTail (integral_nonneg hH₀) (mul_nonneg hB hR.le)
      refine h.trans_eq ?_
      change B*R*(R^(-(2:ℤ))*(∫ r,H r*r^2))=(B*(∫ r,H r*r^2))*R⁻¹
      rw [zpow_neg,zpow_ofNat]
      field_simp [hR.ne']

/-- A uniformly bounded trace divided by a nonzero real frequency has
vanishing weighted contribution outside the growing window. -/
theorem frequencyWindow_inverse_frequency_tail
    (H : ℝ→ℝ) (hH₀ : ∀ r,0≤H r) (hH : Integrable H)
    (O : ℕ→ℝ→ℝ) (hO : ∀ n,Integrable (fun r => H r*O n r))
    (B : ℝ) (hB : 0≤B) (hBound : ∀ n r,r≠0 → |O n r|≤B/|r|) :
    Tendsto (fun n => ∫ r in (frequencyWindow n)ᶜ,‖H r*O n r‖) atTop (𝓝 0) := by
  have hTo : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hLim : Tendsto (fun n : ℕ => (B*(∫ r,H r))*((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using (tendsto_inv_atTop_zero.comp hTo).const_mul (B*(∫ r,H r))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
  · exact Eventually.of_forall fun n => integral_nonneg fun r => norm_nonneg _
  · exact Eventually.of_forall fun n => by
      let R := (n:ℝ)+1
      have hR : 0<R := by dsimp [R]; positivity
      have hR' : (∫ r in (frequencyWindow n)ᶜ,‖H r*O n r‖)≤
          (B/R)*(∫ r,H r) := by
        rw [←integral_const_mul]
        trans ∫ r in (frequencyWindow n)ᶜ,(B/R)*H r
        · apply setIntegral_mono_on (hO n).norm.integrableOn (hH.const_mul _).integrableOn
            measurableSet_Icc.compl
          intro r hr
          have hAbs : R≤|r| := le_of_not_ge (fun hn => hr (abs_le.mp hn))
          have hr₀ : r≠0 := abs_pos.mp (hR.trans_le hAbs)
          rw [norm_mul,Real.norm_of_nonneg (hH₀ r),Real.norm_eq_abs,mul_comm (B/R)]
          exact mul_le_mul_of_nonneg_left
            ((hBound n r hr₀).trans (div_le_div_of_nonneg_left hB hR hAbs)) (hH₀ r)
        · exact setIntegral_le_integral (hH.const_mul _) (ae_of_all _ fun r =>
            mul_nonneg (div_nonneg hB hR.le) (hH₀ r))
      exact hR'.trans_eq (by change B/R*(∫ r,H r)=(B*(∫ r,H r))*R⁻¹; ring)

end WP.V5.Stage1.RegularizedHeat
