import Papers.WP.Proof.Spectral.RegularizedHeatSource.PolynomialMassWeight
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A polynomial critical-frequency window bound gives an integrable
inverse-power weight for the compact Fourier test limit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set MeasureTheory
open scoped ENNReal Topology

namespace WP.V5.Stage1.RegularizedHeat

/-- The standard inverse power used to dominate the compact Fourier tests. -/
def criticalFourierWeight (r : ℝ) : ℝ := (1+|r|)^(-(5:ℤ))

theorem measurable_critical_fourier_weight : Measurable criticalFourierWeight :=
  (show Continuous (fun r : ℝ => 1+|r|) from continuous_const.add continuous_abs).measurable.pow_const _

theorem critical_fourier_weight_nonneg (r : ℝ) : 0≤criticalFourierWeight r := by
  unfold criticalFourierWeight
  positivity

/-- Symmetric cubic window mass yields absolute integrability after
multiplication by the fifth inverse-frequency power. -/
theorem cubic_window_fourier_weight_integrable
    (S : ℝ→ℝ) (hS : Continuous S) (hS₀ : ∀ r,0≤S r) (B : ℝ) (hB : 0≤B)
    (hWin : ∀ R : ℝ,0≤R → ∫ r in Icc (-R) R,S r ≤ B*(R+1)^3) :
    Integrable (fun r => criticalFourierWeight r*S r) := by
  let v (r : ℝ) := ENNReal.ofReal (S r)
  have hv : Measurable v := hS.measurable.ennreal_ofReal
  let μ := (volume : Measure ℝ).withDensity v
  let e (r : ℝ) := |r|
  have he : Measurable e := continuous_abs.measurable
  let ν := μ.map e
  have hNeg : ν (Iio 0)=0 := by
    rw [Measure.map_apply he measurableSet_Iio]
    have hE : e ⁻¹' Iio 0=∅ := by
      ext r
      simp [e,not_lt.mpr (abs_nonneg r)]
    rw [hE,measure_empty]
  have hMass (n : ℕ) : ν (Icc 0 ((n:ℝ)+1))≤ENNReal.ofReal ((8*B)*((n:ℝ)+1)^3) := by
    let R := (n:ℝ)+1
    have hR : 1≤R := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hEq : e ⁻¹' Icc 0 R=Icc (-R) R := by
      ext r
      simp only [mem_preimage,mem_Icc,e,abs_nonneg,true_and]
      exact abs_le
    rw [Measure.map_apply he measurableSet_Icc,hEq,withDensity_apply _ measurableSet_Icc,
      ←ofReal_integral_eq_lintegral_ofReal (hS.continuousOn.integrableOn_compact isCompact_Icc)
        (ae_of_all _ hS₀)]
    apply ENNReal.ofReal_le_ofReal
    have hh := pow_le_pow_left₀ (by positivity : 0≤R+1) (by linarith : R+1≤2*R) 3
    rw [mul_pow] at hh
    exact (hWin R (zero_le_one.trans hR)).trans ((mul_le_mul_of_nonneg_left hh hB).trans_eq (by ring))
  have h := (polynomial_mass_inverse_square_weight ν hNeg (8*B) (by positivity) 3 hMass).comp_aemeasurable
    he.aemeasurable
  have hW : Integrable criticalFourierWeight μ := by
    apply h.congr
    exact ae_of_all _ fun r => by
      simp [Function.comp_apply,e,criticalFourierWeight,max_eq_right (abs_nonneg r)]
  have hSW := (integrable_withDensity_iff_integrable_smul' hv
    (ae_of_all _ fun r => (ENNReal.ofReal_lt_top (r := S r)))).mp hW
  apply hSW.congr
  exact ae_of_all _ fun r => by
    change (ENNReal.ofReal (S r)).toReal • criticalFourierWeight r=criticalFourierWeight r*S r
    rw [ENNReal.toReal_ofReal (hS₀ r),smul_eq_mul,mul_comm]

/-- The ordinary quadratic weight on the critical axis fits the same
Fourier majorant as the actual phase. -/
theorem critical_fourier_quadratic_integrable :
    Integrable (fun r => criticalFourierWeight r*(1+r^2)) := by
  apply cubic_window_fourier_weight_integrable (fun r => 1+r^2) (by fun_prop) (fun _ => by positivity) 2 (by norm_num)
  intro R hR
  let I := Icc (-R) R
  have hI : MeasurableSet I := measurableSet_Icc
  have hF : IntegrableOn (fun r : ℝ => 1+r^2) I :=
    (by fun_prop : Continuous (fun r : ℝ => 1+r^2)).continuousOn.integrableOn_compact isCompact_Icc
  have hC : IntegrableOn (fun _ : ℝ => 1+R^2) I :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have h : (∫ r in I,1+r^2)≤∫ _ in I,1+R^2 := by
    apply setIntegral_mono_on hF hC hI
    intro r hr
    have hr' := (sq_le_sq₀ (abs_nonneg r) hR).mpr (abs_le.mpr hr)
    rw [sq_abs] at hr'
    linarith
  have hVol : (∫ _ in I,1+R^2)=2*R*(1+R^2) := by
    simp only [integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul,I,Real.volume_Icc]
    rw [ENNReal.toReal_ofReal (by linarith)]
    ring
  refine h.trans (hVol.le.trans ?_)
  nlinarith only [sq_nonneg R,mul_nonneg hR (sq_nonneg R)]

/-- Every measurable density bounded by a quadratic has an integrable
majorant from the same inverse Fourier weight. -/
theorem critical_fourier_weight_mul_of_quadratic_bound
    (W : ℝ→ℝ) (hW : Measurable W) (B : ℝ) (hB : 0≤B)
    (hBound : ∀ r,‖W r‖≤B*(1+r^2)) : Integrable (fun r => criticalFourierWeight r*‖W r‖) := by
  apply (critical_fourier_quadratic_integrable.const_mul B).mono'
    (measurable_critical_fourier_weight.mul hW.norm).aestronglyMeasurable
  exact ae_of_all _ fun r => by
    change ‖criticalFourierWeight r*‖W r‖‖≤B*(criticalFourierWeight r*(1+r^2))
    rw [Real.norm_of_nonneg (mul_nonneg (critical_fourier_weight_nonneg r) (norm_nonneg _))]
    exact (mul_le_mul_of_nonneg_left (hBound r) (critical_fourier_weight_nonneg r)).trans_eq (by ring)

/-- Uniform zeroth and fifth Fourier estimates give dominated convergence
against any fixed weight integrable with the critical inverse power. -/
theorem original_weighted_fourier_integral_limit
    (H : ℕ→ℝ→ℝ) (G W : ℝ→ℝ)
    (hH : ∀ m,Measurable (H m)) (hW : Measurable W)
    (hLim : ∀ r,Tendsto (fun m => H m r) atTop (𝓝 (G r)))
    (B : ℝ) (hB : 0≤B) (h₀ : ∀ m r,|H m r|≤B) (h₅ : ∀ m r,|r|^5*|H m r|≤B)
    (hI : Integrable (fun r => criticalFourierWeight r*‖W r‖)) :
    Tendsto (fun m => ∫ r,H m r*W r) atTop (𝓝 (∫ r,G r*W r)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun r => (2^5*B)*(criticalFourierWeight r*‖W r‖))
  · exact Eventually.of_forall fun m => ((hH m).mul hW).aestronglyMeasurable
  · exact Eventually.of_forall fun m => ae_of_all _ fun r => by
      rw [norm_mul,Real.norm_eq_abs (H m r),←mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simp only [criticalFourierWeight,zpow_neg,zpow_ofNat,←div_eq_mul_inv]
      apply (le_div_iff₀ (by positivity : 0<(1+|r|)^5)).mpr
      by_cases h : |r|≤1
      · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith : 1+|r|≤2) 5)
          (abs_nonneg _)).trans ((mul_le_mul_of_nonneg_right (h₀ m r) (by positivity)).trans_eq (mul_comm _ _))
      · have hR : 1+|r|≤2*|r| := by linarith
        refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hR 5) (abs_nonneg _)).trans ?_
        rw [mul_pow,show |H m r| * (2^5 * |r|^5)=2^5 * (|r|^5 * |H m r|) by ring]
        exact mul_le_mul_of_nonneg_left (h₅ m r) (by positivity)
  · exact hI.const_mul _
  · exact ae_of_all _ fun r => (hLim r).mul_const _

end WP.V5.Stage1.RegularizedHeat
