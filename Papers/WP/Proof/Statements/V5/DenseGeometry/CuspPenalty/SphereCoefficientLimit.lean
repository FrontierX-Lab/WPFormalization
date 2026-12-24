import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.SphereInverseDictionary
import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.ActualCoefficientRoot

set_option autoImplicit false
noncomputable section
namespace WP.V5.DenseGeometry.SphereVolume
open Set Filter WP.Analysis WP.V5.Brownian.BC.CoefficientRoot
open scoped Topology

lemma planar_coefficient_limit (P : PsiTheory) :
    Tendsto (fun n : ℕ => realCoeff (PositiveConvolution.planarInverse P) n * xCritical^n /
      Real.rpow (n : ℝ) (-3/2 : ℝ)) atTop (𝓝 (Real.pi^2*WP.V5.Brownian.coefficientConstant)) := by
  have he (n : ℕ) : (WP.V5.Brownian.BC.treeCoefficient n 0).toReal = realCoeff actualInverseGerm n := by
    have h := congrArg Complex.re (actual_cell_marked_coefficient 0 ⟨le_rfl,Real.pi_pos⟩ n)
    simpa [markedEntire_zero_angle,realCoeff] using h
  have h := actual_tree_coefficient_limit 0 ⟨le_rfl,Real.pi_pos⟩
  have hH : WP.V5.Brownian.H 0 = 1 := by rw [←criticalH_eq_native,WP.V5.BC.criticalH_zero]
  simp only [hH,one_mul,he] at h
  have ht := h.mul_const (Real.pi^2*WP.V5.Brownian.coefficientConstant)
  simp only [one_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  rw [actual_inverse_planar_coefficient P n,←criticalXi_eq_native,WP.V5.BC.criticalXi,div_pow]
  have hr : Real.rpow (n:ℝ) (-3/2:ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<n by omega)) _).ne'
  have hc := coefficientConstant_positive.ne'
  have hp : Real.pi^2 ≠ 0 := by positivity
  simp only [Real.rpow_eq_pow] at hr ⊢
  field_simp [hr,hc,hp]
  <;> ring

end WP.V5.DenseGeometry.SphereVolume
