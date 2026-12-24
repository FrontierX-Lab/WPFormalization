import Papers.WP.Proof.RandomGeometry.V5Dense.DenseMomentAsymptotic

noncomputable section
set_option autoImplicit false
namespace WP.V5.DenseM2
open Set Filter WP.Analysis WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseCapCount
open scoped Topology

/-- Exact identification of the paper's b=-X''(y0)=xc/y0. -/
theorem criticalB_eq_radius_div_root : criticalB=xCritical/y₀ := by
  have he : xCritical=y₀*criticalB := XR_eq_neg_mul_second y₀
  rw [he]
  field_simp [y₀_pos.ne']

/-- The literal second component of dense-scales, including the original
constant and rpow normalization. Remaining S and all-a clauses are separate. -/
theorem dense_momentTwo_equivalent (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n) :
    Asymptotics.IsEquivalent atTop (fun g => areaMoment P 2 (primitiveSaddleX g (n g)))
      (fun g => Real.sqrt (2/((xCritical/y₀)*xCritical))*
        Real.rpow (denseEpsilon g (n g)) (-1/2 : ℝ)) := by
  have hC : 0 < Real.sqrt (2/(criticalB*xCritical)) :=
    Real.sqrt_pos.mpr (div_pos (by norm_num) (mul_pos criticalB_pos critical_x_pos))
  have ht := (dense_momentTwo_critical_leading P n hn).div_const (Real.sqrt (2/(criticalB*xCritical)))
  rw [div_self hC.ne'] at ht
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ),(DenseShifts.dense_cusps_tendsto n hn).eventually_ge_atTop 2]
    with g hg hng
  have hpos := dense_parameters_positive P g (n g) hg hng
  have hε := hpos.2.1
  have hr : Real.rpow (denseEpsilon g (n g)) (-1/2 : ℝ) = (Real.sqrt (denseEpsilon g (n g)))⁻¹ := by
    rw [Real.rpow_eq_pow,show (-1/2 : ℝ)=-(1/2) by ring,Real.rpow_neg hε.le,← Real.sqrt_eq_rpow]
  change (Real.sqrt (denseEpsilon g (n g))*areaMoment P 2 (primitiveSaddleX g (n g))) /
    Real.sqrt (2/(criticalB*xCritical)) = _
  simp only [Pi.div_apply]
  rw [hr,← criticalB_eq_radius_div_root]
  field_simp [(Real.sqrt_pos.mpr hε).ne',hC.ne']

#print axioms criticalB_eq_radius_div_root
#print axioms dense_momentTwo_equivalent
end WP.V5.DenseM2
