import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.CriticalDictionary

/-! The actual inverse-fold amplitude and its exact BC normalization. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CoefficientRoot
open WP WP.Analysis WP.V5.BC Set Filter
open scoped Topology

lemma critical_fold_ode :
    (- (iteratedDeriv 2 scaledInverseMap (criticalZ:ℂ)).re)*criticalZ=
      Real.pi^2*criticalXi := by
  have h := congrArg Complex.re (X_complex_ode (y₀:ℂ))
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.zero_re] at h
  rw [scaledInverseMap_second_deriv,critical_scaled_argument]
  rw [show (Real.pi:ℂ)^2=(Real.pi^2:ℝ) by push_cast; rfl]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  change -(Real.pi^2*(iteratedDeriv 2 X (y₀:ℂ)).re)*(y₀/Real.pi^2)=
    Real.pi^2*(XR y₀/Real.pi^2)
  dsimp only [XR] at *
  field_simp
  linear_combination -h

lemma critical_fold_amplitude_square :
    2*criticalXi/(-(iteratedDeriv 2 scaledInverseMap (criticalZ:ℂ)).re)=
      (firstJ₀Zero/(Real.sqrt 2*Real.pi^2))^2 := by
  have hneg := neg_pos.mpr scaledInverseMap_critical_second_neg
  have hmain : 2*criticalXi/(-(iteratedDeriv 2 scaledInverseMap (criticalZ:ℂ)).re)=
      2*criticalZ/Real.pi^2 := by
    apply (div_eq_div_iff hneg.ne' (pow_ne_zero 2 Real.pi_ne_zero)).mpr
    nlinarith [critical_fold_ode]
  rw [hmain,criticalZ_eq_firstJ0]
  simp only [div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  field_simp

lemma critical_fold_amplitude :
    Real.sqrt (2*criticalXi/(-(iteratedDeriv 2 scaledInverseMap (criticalZ:ℂ)).re))=
      firstJ₀Zero/(Real.sqrt 2*Real.pi^2) := by
  rw [critical_fold_amplitude_square,Real.sqrt_sq]
  exact (div_pos firstJ0Zero_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num))
    (sq_pos_of_pos Real.pi_pos))).le

lemma critical_amplitude_coefficient_constant :
    (firstJ₀Zero/(Real.sqrt 2*Real.pi^2))/(2*Real.sqrt Real.pi)=
      coefficientConstant := by
  have hpow : Real.pi^(5/2:ℝ)=Real.pi^2*Real.sqrt Real.pi := by
    rw [show (5/2:ℝ)=2+(1/2:ℝ) by norm_num,Real.rpow_add Real.pi_pos,
      Real.sqrt_eq_rpow]
    norm_num
  rw [coefficientConstant,hpow]
  ring

end WP.V5.Brownian.BC.CoefficientRoot
