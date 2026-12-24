import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.RealInverseGerm
import Papers.WP.Proof.Volumes.PlanarInverse
import Papers.WP.Proof.Volumes.CriticalLogZ
import Papers.WP.Proof.Analysis.CoefficientScaling

noncomputable section
namespace WP.V5.DenseGeometry.SphereVolume
open Set Filter WP.Analysis WP.V5.Brownian.BC.CoefficientRoot
open scoped Topology

lemma actual_inverse_planar_germ (P : PsiTheory) :
    actualInverseGerm =ᶠ[𝓝 0] (fun z : ℂ =>
      ((Real.pi ^ 2)⁻¹ : ℝ) * PositiveConvolution.planarInverse P ((Real.pi ^ 2 : ℝ) * z)) := by
  have ha : AnalyticAt ℂ (fun z : ℂ => ((Real.pi^2)⁻¹ : ℝ) *
      PositiveConvolution.planarInverse P ((Real.pi^2 : ℝ)*z)) 0 := by
    apply analyticAt_const.mul
    exact (PositiveConvolution.planarInverse_analyticAt P 0
      (by simpa using xCritical_pos_parameter)).comp_of_eq
      (analyticAt_const.mul analyticAt_id) (by simp)
  apply complex_germ_identity_of_real_right _ _ actualInverseGerm_analytic ha
  have hEq := actualInverseGerm_real_right
  rw [eventually_nhdsWithin_iff] at hEq
  have hSmall : ∀ᶠ x : ℝ in 𝓝 0, Real.pi^2*x<xCritical :=
    (by fun_prop : ContinuousAt (fun x : ℝ => Real.pi^2*x) 0).tendsto.eventually
      (by simpa using (eventually_lt_nhds xCritical_pos_parameter))
  filter_upwards [hEq,hSmall] with x he hx hpos
  rw [(he hpos).1]
  have harg : Real.pi^2*x ∈ Ico (0:ℝ) xCritical := ⟨by positivity,hx⟩
  rw [←Complex.ofReal_mul,PositiveConvolution.planarInverse_ofReal P _ harg]
  simp only [scaledRealInverse,Complex.ofReal_mul,Complex.ofReal_inv,mul_comm,div_eq_mul_inv]

lemma actual_inverse_planar_coefficient (P : PsiTheory) (n : ℕ) :
    realCoeff actualInverseGerm n =
      (Real.pi^2)⁻¹ * ((Real.pi^2)^n * realCoeff (PositiveConvolution.planarInverse P) n) := by
  have h := congrArg Complex.re (coeff_congr_of_eventuallyEq _ _ (actual_inverse_planar_germ P) n)
  change realCoeff actualInverseGerm n = realCoeff (fun z : ℂ =>
    ((Real.pi^2)⁻¹ : ℝ) * PositiveConvolution.planarInverse P ((Real.pi^2 : ℝ)*z)) n at h
  rw [realCoeff_const_mul,realCoeff_comp_mul_left] at h
  exact h

end WP.V5.DenseGeometry.SphereVolume
