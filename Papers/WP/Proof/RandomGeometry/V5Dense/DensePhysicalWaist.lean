import Papers.WP.Proof.RandomGeometry.V5Dense.DenseEpsilonScale

noncomputable section
set_option autoImplicit false
namespace WP.V5.DenseScales
open Set Filter WP.Analysis WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseCapCount WP.V5.DenseShifts WP.V5.DenseM2
open scoped Topology

/-- Original Q/n approaches xc/(4P), with P=2pi². -/
theorem actual_Q_cusp_ratio (n : ℕ → ℕ) (hn : DenseGrowth n) :
    Tendsto (fun g => denseQ g (n g)/(n g : ℝ)) atTop (𝓝 (xCritical/(4*physicalP))) := by
  have ht := ((dense_saddle_tendsto_left n hn).mono_right nhdsWithin_le_nhds).div_const (4*physicalP)
  apply ht.congr'
  filter_upwards [(dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hng
  unfold denseQ primitivePlanarEffectiveScale physicalP
  have hnne : (n g : ℝ) ≠ 0 := by exact_mod_cast (show n g≠0 by omega)
  field_simp

/-- Actual S² sqrt(eps)/n has its positive critical limit. -/
theorem actual_squaredS_moment_scale (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n) :
    Tendsto (fun g => denseS P g (n g)^2*Real.sqrt (denseEpsilon g (n g))/(n g : ℝ))
      atTop (𝓝 (xCritical/(4*physicalP)*Real.sqrt (2/(criticalB*xCritical)))) := by
  have ht := (actual_Q_cusp_ratio n hn).mul (dense_momentTwo_critical_leading P n hn)
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hg hng
  have hpos := dense_parameters_positive P g (n g) hg hng
  have hsq : denseS P g (n g)^2=denseQ g (n g)*areaMoment P 2 (primitiveSaddleX g (n g)) :=
    Real.sq_sqrt (mul_pos hpos.2.2.1 hpos.2.2.2.1).le
  rw [hsq]
  ring

/-- A scale identity giving eps*S its source subcubic threshold. Every
quantity here is the original physical scale, with its positive limit. -/
theorem normalized_epsilonS_fourth (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n) :
    Tendsto (fun g => (denseEpsilon g (n g)*denseS P g (n g))^4*((n g : ℝ)/(g : ℝ)^3))
      atTop (𝓝 ((5/2 : ℝ)^3*(xCritical/(4*physicalP)*Real.sqrt (2/(criticalB*xCritical)))^2)) := by
  have ht := ((actual_epsilon_cusp_genus_ratio n hn).pow 3).mul ((actual_squaredS_moment_scale P n hn).pow 2)
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hg hng
  have hpos := dense_parameters_positive P g (n g) hg hng
  have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast (show g≠0 by omega)
  have hn0 : (n g : ℝ) ≠ 0 := by exact_mod_cast (show n g≠0 by omega)
  simp only [mul_pow,div_pow]
  rw [Real.sq_sqrt hpos.2.1.le]
  field_simp

/-- Actual epsilon*S diverges in the paper's dense subcubic regime.
This is proved from the original critical moment and exact physical S. -/
theorem subcubic_epsilonS_tendsto (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hsub : Tendsto (fun g => (n g : ℝ)/(g : ℝ)^3) atTop (𝓝 0)) :
    Tendsto (fun g => denseEpsilon g (n g)*denseS P g (n g)) atTop atTop := by
  have hright : Tendsto (fun g => (n g : ℝ)/(g : ℝ)^3) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hsub,?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hg hng
    have hgr : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
    have hnr : (0 : ℝ) < n g := by exact_mod_cast (show 0 < n g by omega)
    exact div_pos hnr (pow_pos hgr _)
  have hc : 0 < (5/2 : ℝ)^3*(xCritical/(4*physicalP)*Real.sqrt (2/(criticalB*xCritical)))^2 := by
    have hD : 0 < xCritical/(4*physicalP)*Real.sqrt (2/(criticalB*xCritical)) := by
      unfold physicalP
      exact mul_pos (div_pos critical_x_pos (by positivity))
        (Real.sqrt_pos.mpr (div_pos (by norm_num) (mul_pos criticalB_pos critical_x_pos)))
    exact mul_pos (by norm_num) (sq_pos_of_pos hD)
  have hpow := (normalized_epsilonS_fourth P n hn).pos_mul_atTop hc (tendsto_inv_nhdsGT_zero.comp hright)
  have hfourth : Tendsto (fun g => (denseEpsilon g (n g)*denseS P g (n g))^4) atTop atTop := by
    apply hpow.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hg hng
    have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast (show g≠0 by omega)
    have hn0 : (n g : ℝ) ≠ 0 := by exact_mod_cast (show n g≠0 by omega)
    simp only [Function.comp_apply,inv_div]
    field_simp
  have ht := Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp hfourth)
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hg hng
  have hpos := dense_parameters_positive P g (n g) hg hng
  have hz : 0 ≤ denseEpsilon g (n g)*denseS P g (n g) := (mul_pos hpos.2.1 hpos.2.2.2.2).le
  simp only [Function.comp_apply]
  rw [show (denseEpsilon g (n g)*denseS P g (n g))^4=((denseEpsilon g (n g)*denseS P g (n g))^2)^2 by ring,
    Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq hz]

/-- The actual physical compact-mark waist tends to zero. -/
theorem subcubic_physical_waist_zero (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hsub : Tendsto (fun g => (n g : ℝ)/(g : ℝ)^3) atTop (𝓝 0)) (R b : ℝ) :
    Tendsto (fun g => R*b/(denseEpsilon g (n g)*denseS P g (n g))) atTop (𝓝 0) :=
  (subcubic_epsilonS_tendsto P n hn hsub).const_div_atTop (R*b)

#print axioms actual_Q_cusp_ratio
#print axioms actual_squaredS_moment_scale
#print axioms normalized_epsilonS_fourth
#print axioms subcubic_epsilonS_tendsto
#print axioms subcubic_physical_waist_zero
end WP.V5.DenseScales
