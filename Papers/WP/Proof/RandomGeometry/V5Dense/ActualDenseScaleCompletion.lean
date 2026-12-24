import Papers.WP.Proof.RandomGeometry.V5Dense.ActualMomentCriticalBounds
import Papers.WP.Proof.RandomGeometry.V5Dense.DensePhysicalWaist
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseScaleBridge

noncomputable section
set_option autoImplicit false
namespace WP.V5.DensePositiveMoments
open Set Filter WP.Analysis WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseCapCount WP.V5.DenseShifts WP.V5.DenseM2 WP.V5.DenseScales
open scoped Topology

/-- The literal coefficient in the paper's asymptotic S formula. -/
def denseSLeadingConstant : ℝ := Real.rpow (y₀/5) (1/4 : ℝ)/(2*Real.pi)

theorem denseSLeadingConstant_pos : 0 < denseSLeadingConstant := by
  unfold denseSLeadingConstant
  exact div_pos (Real.rpow_pos_of_pos (div_pos y₀_pos (by norm_num)) _) (by positivity)

/-- Identifies the original quarter-power constant without an arbitrary
normalization of S or the physical P. -/
theorem denseSLeadingConstant_fourth : denseSLeadingConstant^4 =
    (xCritical/(4*physicalP)*Real.sqrt (2/(criticalB*xCritical)))^2/(5/2 : ℝ) := by
  have hroot : (Real.rpow (y₀/5) (1/4 : ℝ))^4=y₀/5 := by
    rw [Real.rpow_eq_pow,← Real.rpow_natCast,← Real.rpow_mul (div_pos y₀_pos (by norm_num)).le]
    norm_num
  have hleft : denseSLeadingConstant^4=y₀/(80*Real.pi^4) := by
    unfold denseSLeadingConstant
    rw [div_pow,hroot]
    field_simp [Real.pi_ne_zero]
    ring
  have hright : (xCritical/(4*physicalP)*Real.sqrt (2/(criticalB*xCritical)))^2/(5/2 : ℝ)=y₀/(80*Real.pi^4) := by
    rw [mul_pow,div_pow,Real.sq_sqrt (div_nonneg (by norm_num) (mul_pos criticalB_pos critical_x_pos).le),
      criticalB_eq_radius_div_root]
    unfold physicalP
    field_simp [critical_x_pos.ne',y₀_pos.ne',Real.pi_ne_zero]
    ring
  exact hleft.trans hright.symm

/-- Actual fourth-power S scaling at the original integer saddle. -/
theorem actual_S_fourth_scale (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n) :
    Tendsto (fun g => denseS P g (n g)^4*(g : ℝ)/(n g : ℝ)^3) atTop (𝓝 (denseSLeadingConstant^4)) := by
  have ht := ((actual_squaredS_moment_scale P n hn).pow 2).div
    (actual_epsilon_cusp_genus_ratio n hn) (by norm_num : (5/2 : ℝ) ≠ 0)
  rw [← denseSLeadingConstant_fourth] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hg hng
  have hpos := dense_parameters_positive P g (n g) hg hng
  have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast (show g≠0 by omega)
  have hn0 : (n g : ℝ) ≠ 0 := by exact_mod_cast (show n g≠0 by omega)
  simp only [Pi.div_apply,mul_pow,div_pow]
  rw [Real.sq_sqrt hpos.2.1.le]
  field_simp [hpos.2.1.ne',hg0,hn0] <;> ring

/-- Literal S asymptotic, with the original coefficient n^(3/4)g^(-1/4). -/
theorem dense_S_equivalent (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n) :
    Asymptotics.IsEquivalent atTop (fun g => denseS P g (n g))
      (fun g => Real.rpow (y₀/5) (1/4 : ℝ)/(2*Real.pi)*
        Real.rpow (n g : ℝ) (3/4 : ℝ)*Real.rpow (g : ℝ) (-1/4 : ℝ)) := by
  let f := fun g : ℕ => denseS P g (n g)/(denseSLeadingConstant*
    Real.rpow (n g : ℝ) (3/4 : ℝ)*Real.rpow (g : ℝ) (-1/4 : ℝ))
  have hC := denseSLeadingConstant_pos
  have ht := (actual_S_fourth_scale P n hn).div_const (denseSLeadingConstant^4)
  rw [div_self (pow_ne_zero 4 hC.ne')] at ht
  have hfourth : Tendsto (fun g => (f g)^4) atTop (𝓝 1) := by
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hg hng
    have hgr : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
    have hnr : (0 : ℝ) < n g := by exact_mod_cast (show 0 < n g by omega)
    have hnPow : (Real.rpow (n g : ℝ) (3/4 : ℝ))^4=(n g : ℝ)^3 := by
      rw [Real.rpow_eq_pow,← Real.rpow_natCast,← Real.rpow_mul hnr.le]
      norm_num [Real.rpow_neg_one]
    have hgPow : (Real.rpow (g : ℝ) (-1/4 : ℝ))^4=(g : ℝ)⁻¹ := by
      rw [Real.rpow_eq_pow,← Real.rpow_natCast,← Real.rpow_mul hgr.le]
      norm_num [Real.rpow_neg_one]
    dsimp only [f]
    rw [div_pow,mul_pow,mul_pow,hnPow,hgPow]
    field_simp [hgr.ne',hnr.ne',hC.ne'] <;> ring
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp
    (Real.continuous_sqrt.continuousAt.tendsto.comp hfourth)
  simp only [Real.sqrt_one] at hroot
  have hlimit : Tendsto f atTop (𝓝 1) := by
    apply hroot.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hg hng
    have hgr : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
    have hnr : (0 : ℝ) < n g := by exact_mod_cast (show 0 < n g by omega)
    have hf : 0 ≤ f g := div_nonneg (Real.sqrt_nonneg _) (mul_pos
      (mul_pos hC (Real.rpow_pos_of_pos hnr _)) (Real.rpow_pos_of_pos hgr _)).le
    change Real.sqrt (Real.sqrt ((f g)^4))=f g
    rw [show (f g)^4=((f g)^2)^2 by ring,Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq hf]
  apply Asymptotics.isEquivalent_of_tendsto_one
  change Tendsto f atTop (𝓝 1)
  exact hlimit

/-- Source A_g~P*S, keeping the original distinct q_g and Q definitions. -/
theorem dense_A_equivalent (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n) :
    Asymptotics.IsEquivalent atTop (fun g => supercriticalScale P g (n g))
      (fun g => physicalP*denseS P g (n g)) := by
  have hP : physicalP ≠ 0 := by unfold physicalP;positivity
  have ht := (actual_scale_quotient_tendsto P n ((dense_cusps_tendsto n hn).eventually_ge_atTop 2)).div_const physicalP
  rw [div_self hP] at ht
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply ht.congr'
  filter_upwards with g
  simp only [Pi.div_apply]
  ring

/-- Whole dense-scales statement: the six clauses have their original
actual quantities, constants, real-order ranges and unrestricted dense
hypothesis. No own limit, moment or spectrum is a field or admission. -/
theorem dense_scales_proved (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n) :
    Asymptotics.IsEquivalent atTop (fun g => denseEpsilon g (n g))
      (fun g => 5*(g : ℝ)/(2*(n g : ℝ))) ∧
    Asymptotics.IsEquivalent atTop (fun g => areaMoment P 2 (primitiveSaddleX g (n g)))
      (fun g => Real.sqrt (2/((xCritical/y₀)*xCritical))*Real.rpow (denseEpsilon g (n g)) (-1/2 : ℝ)) ∧
    Asymptotics.IsEquivalent atTop (fun g => denseS P g (n g))
      (fun g => Real.rpow (y₀/5) (1/4 : ℝ)/(2*Real.pi)*Real.rpow (n g : ℝ) (3/4 : ℝ)*Real.rpow (g : ℝ) (-1/4 : ℝ)) ∧
    Tendsto (fun g => denseQ g (n g)/pantsScale g (n g)) atTop (𝓝 1) ∧
    Asymptotics.IsEquivalent atTop (fun g => supercriticalScale P g (n g))
      (fun g => physicalP*denseS P g (n g)) ∧
    (∀ a : ℝ, 2 ≤ a → (fun g => areaMoment P a (primitiveSaddleX g (n g))) =O[atTop]
      (fun g => Real.rpow (denseEpsilon g (n g)) (-(a-3/2)))) := by
  exact ⟨dense_epsilon_equivalent n hn,dense_momentTwo_equivalent P n hn,dense_S_equivalent P n hn,
    primitive_planar_scale_ratio_tendsto_one n ((dense_cusps_tendsto n hn).eventually_ge_atTop 2),
    dense_A_equivalent P n hn,dense_all_real_moment_bound P n hn⟩

#print axioms denseSLeadingConstant
#print axioms denseSLeadingConstant_pos
#print axioms denseSLeadingConstant_fourth
#print axioms actual_S_fourth_scale
#print axioms dense_S_equivalent
#print axioms dense_A_equivalent
#print axioms dense_scales_proved
end WP.V5.DensePositiveMoments
