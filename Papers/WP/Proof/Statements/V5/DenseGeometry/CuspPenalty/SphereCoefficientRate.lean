import Papers.WP.Proof.External.SingularInverseRelativeRate
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.SphereInverseDictionary
import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.ActualCellBesselIdentification
import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.AnalyticCoefficientLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.SizeBoundFromZeroLimit

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace WP.V5.DenseGeometry.SphereVolume
open Set Filter WP.Analysis WP.V5.Brownian.BC.CoefficientRoot
open scoped Topology

lemma actual_inverse_coefficient_real (n : ℕ) :
    WP.coeff actualInverseGerm n = (realCoeff actualInverseGerm n : ℂ) := by
  have h := actual_cell_marked_coefficient 0 ⟨le_rfl, Real.pi_pos⟩ n
  simp only [markedEntire_zero_angle] at h
  have hre := congrArg Complex.re h
  change (WP.V5.Brownian.BC.treeCoefficient n 0).toReal = realCoeff actualInverseGerm n at hre
  rw [← hre]
  exact h.symm

lemma actual_inverse_coefficient_relative_rate :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      |WP.V5.Brownian.xiCrit ^ n * realCoeff actualInverseGerm n /
        (WP.V5.Brownian.coefficientConstant * Real.rpow (n : ℝ) (-3 / 2 : ℝ)) - 1| ≤ C / (n : ℝ) := by
  have h0 := besselReciprocal_coeff_positive 0
  have h1 := besselReciprocal_coeff_positive 1
  have h2 := besselReciprocal_coeff_positive 2
  have ht := Classical.ordinary_singular_inverse_relative_rate
    besselReciprocal actualInverseGerm reciprocalRadius WP.V5.BC.criticalZ
    WP.V5.BC.criticalZ_pos criticalZ_lt_reciprocalRadius besselReciprocal_analytic
    (fun n => ⟨(besselReciprocal_coeff_positive n).1,
      (besselReciprocal_coeff_positive n).2.le⟩)
    (by simpa [WP.coeff] using h0.2) (by simpa [WP.coeff] using h1.2)
    (by simpa [WP.coeff] using h2.2) besselReciprocal_characteristic
    besselReciprocal_critical_positive besselReciprocal_critical_second_positive
    actualInverseGerm_analytic actualInverseGerm_zero actualInverseGerm_implicit
    (fun z : ℂ => z) differentiable_id (by simp)
  simp only [deriv_id'', one_mul, reciprocal_critical_radius, criticalXi_eq_native,
    reciprocal_critical_amplitude] at ht
  obtain ⟨C, hC, N₀, hN₀, ht⟩ := ht
  refine ⟨C, hC, N₀, hN₀, fun n hn => ?_⟩
  have h := ht n hn
  change ‖(WP.V5.Brownian.xiCrit : ℂ) ^ n * WP.coeff actualInverseGerm n /
    ((WP.V5.Brownian.coefficientConstant : ℂ) * (Real.rpow (n : ℝ) (-3 / 2 : ℝ) : ℂ)) - 1‖ ≤ _ at h
  rw [actual_inverse_coefficient_real] at h
  simpa only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using h

lemma planar_coefficient_relative_rate (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      |realCoeff (PositiveConvolution.planarInverse P) n * xCritical ^ n /
        ((Real.pi ^ 2 * WP.V5.Brownian.coefficientConstant) *
          Real.rpow (n : ℝ) (-3 / 2 : ℝ)) - 1| ≤ C / (n : ℝ) := by
  obtain ⟨C, hC, N₀, hN₀, ht⟩ := actual_inverse_coefficient_relative_rate
  refine ⟨C, hC, N₀, hN₀, fun n hn => ?_⟩
  have h := ht n hn
  rw [actual_inverse_planar_coefficient P n, ← criticalXi_eq_native, WP.V5.BC.criticalXi,
    div_pow] at h
  have hr : Real.rpow (n : ℝ) (-3 / 2 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _).ne'
  have hc := coefficientConstant_positive.ne'
  have hp : Real.pi ^ 2 ≠ 0 := by positivity
  convert h using 1
  congr 2
  simp only [Real.rpow_eq_pow] at hr ⊢
  field_simp [hr, hc, hp]
  <;> ring

end WP.V5.DenseGeometry.SphereVolume
