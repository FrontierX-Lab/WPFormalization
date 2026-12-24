import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.ActualInverseGerm
import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.ReciprocalCoefficients
import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.CriticalAmplitude
import Papers.WP.Proof.External.BCSingularInverseComposition

/-! Fixed-angle coefficient transfer for the genuine analytic inverse germ.
This theorem concerns its Taylor coefficients; the actual cell-coefficient
identification is a separate OWN obligation, not a premise or a model field. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CoefficientRoot
open WP WP.Analysis WP.V5.BC Set Filter
open scoped Topology

lemma reciprocal_critical_second_identity :
    criticalXi*(iteratedDeriv 2 besselReciprocal (criticalZ:ℂ)).re+
      (iteratedDeriv 2 scaledInverseMap (criticalZ:ℂ)).re*(criticalZ/criticalXi)=0 := by
  have ha:=besselReciprocal_analytic _ besselReciprocal_critical_mem
  have he:=scaledInverseMap_reciprocal_critical_event.iteratedDeriv_eq 2
  rw [iteratedDeriv_fun_mul (scaledInverseMap_entire.analyticAt _).contDiffAt ha.contDiffAt] at he
  norm_num [Finset.sum_range_succ,iteratedDeriv_zero,iteratedDeriv_one,
    scaledInverseMap_critical_deriv,scaledInverseMap_critical,iteratedDeriv_fun_id] at he
  have hre:=congrArg Complex.re he
  rw [besselReciprocal_critical] at hre
  simpa only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_mul,sub_zero,Complex.zero_re] using hre

lemma reciprocal_critical_amplitude :
    Real.sqrt (2*(besselReciprocal (criticalZ:ℂ)).re/
      (iteratedDeriv 2 besselReciprocal (criticalZ:ℂ)).re)/
      (2*Real.sqrt Real.pi)=coefficientConstant := by
  have he := reciprocal_critical_second_identity
  have hratio : 2*(besselReciprocal (criticalZ:ℂ)).re/
      (iteratedDeriv 2 besselReciprocal (criticalZ:ℂ)).re =
      2*criticalXi/(-(iteratedDeriv 2 scaledInverseMap (criticalZ:ℂ)).re) := by
    rw [besselReciprocal_critical,Complex.ofReal_re]
    apply (div_eq_div_iff besselReciprocal_critical_second_positive.ne'
      (neg_pos.mpr scaledInverseMap_critical_second_neg).ne').mpr
    nlinarith [he]
  rw [hratio,critical_fold_amplitude,critical_amplitude_coefficient_constant]

lemma reciprocal_critical_radius :
    criticalZ/(besselReciprocal (criticalZ:ℂ)).re=criticalXi := by
  rw [besselReciprocal_critical,Complex.ofReal_re]
  field_simp [criticalZ_pos.ne',criticalXi_pos.ne']

lemma analytic_marked_coefficient_limit (θ:ℝ) (hθ:θ∈Ico 0 Real.pi) :
    Tendsto (fun N:ℕ=>
      (xiCrit:ℂ)^N*WP.coeff (fun z=>markedEntire θ (actualInverseGerm z)) N/
        ((H θ*coefficientConstant*(N:ℝ)^(-3/2:ℝ):ℝ):ℂ))
      atTop (𝓝 1) := by
  have h0:=besselReciprocal_coeff_positive 0
  have h1:=besselReciprocal_coeff_positive 1
  have h2:=besselReciprocal_coeff_positive 2
  have hψ : deriv (markedEntire θ) (criticalZ:ℂ)≠0 := by
    rw [markedEntire_critical_deriv]
    exact_mod_cast (criticalH_pos θ hθ).ne'
  have ht := Classical.ordinary_singular_inverse_composition
    besselReciprocal actualInverseGerm reciprocalRadius criticalZ criticalZ_pos
    criticalZ_lt_reciprocalRadius besselReciprocal_analytic
    (fun n=>⟨(besselReciprocal_coeff_positive n).1,
      (besselReciprocal_coeff_positive n).2.le⟩)
    h0.2 h1.2 h2.2 besselReciprocal_characteristic
    besselReciprocal_critical_positive besselReciprocal_critical_second_positive
    actualInverseGerm_analytic actualInverseGerm_zero actualInverseGerm_implicit
    (markedEntire θ) (markedEntire_entire θ) hψ
  simpa only [reciprocal_critical_radius,criticalXi_eq_native,
    reciprocal_critical_amplitude,markedEntire_critical_deriv,criticalH_eq_native,
    Complex.ofReal_mul] using ht

end WP.V5.Brownian.BC.CoefficientRoot
