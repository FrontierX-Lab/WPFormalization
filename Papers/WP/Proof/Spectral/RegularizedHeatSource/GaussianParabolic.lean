import Papers.WP.Proof.Statements.V5.CoefficientsWindows.ScalarDefinitions
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The actual parabolic log(2) heat correction, in the unshifted convention.
This is a scalar normalization proof; it assumes no scattering/trace identity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace WP.V5.Stage1.RegularizedHeat
open Complex Real Set MeasureTheory WP.Task2.CoefficientsWindows

lemma sqrt_positive_real_mul (a : ℝ) (ha : 0<a) (z : ℂ) (hz : z≠0) :
    Complex.sqrt ((a : ℂ)*z)=Complex.sqrt (a : ℂ)*Complex.sqrt z := by
  have hane : (a : ℂ)≠0 := Complex.ofReal_ne_zero.mpr ha.ne'
  simp only [Complex.sqrt,Complex.cpow_def_of_ne_zero (mul_ne_zero hane hz),
    Complex.cpow_def_of_ne_zero hane,Complex.cpow_def_of_ne_zero hz,
    Complex.log_ofReal_mul ha hz,add_mul,Complex.exp_add]
  rw [Complex.ofReal_log ha.le]

lemma sqrt_real_nonnegative (a : ℝ) (ha : 0≤a) :
    Complex.sqrt (a : ℂ)=(Real.sqrt a : ℂ) := by
  apply Complex.sqrt_of_nonneg
  exact_mod_cast ha

lemma gaussian_heat_sqrt_factor (z : ℂ) (hz : 0<z.re) :
    (1/(2*(Real.pi : ℂ)))*(Real.pi/z)^(1/2 : ℂ)=
      1/Complex.sqrt (4*(Real.pi : ℂ)*z) := by
  have hzne : z≠0 := by intro h;simp only [h,Complex.zero_re,lt_self_iff_false] at hz
  have harg : z.arg≠Real.pi := by
    have hlt := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hz)
    linarith [Real.pi_pos]
  have hinv : Complex.sqrt z⁻¹=(Complex.sqrt z)⁻¹ :=
    Complex.inv_cpow z (2⁻¹ : ℂ) harg
  have hpi : (Real.sqrt Real.pi : ℂ)≠0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsz : Complex.sqrt z≠0 := by
    simp only [Complex.sqrt,ne_eq,Complex.cpow_eq_zero_iff,not_and_or]
    exact Or.inl hzne
  have hpisq : (Real.sqrt Real.pi : ℂ)^2=(Real.pi : ℂ) := by
    exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  have h4 : Real.sqrt (4*Real.pi)=2*Real.sqrt Real.pi := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ)≤4)]
    norm_num
  rw [show (1/2 : ℂ)=(2⁻¹ : ℂ) by norm_num,←Complex.sqrt,
    show (Real.pi : ℂ)/z=(Real.pi : ℂ)*z⁻¹ by rw [div_eq_mul_inv],
    sqrt_positive_real_mul Real.pi Real.pi_pos z⁻¹ (inv_ne_zero hzne),hinv,
    sqrt_real_nonnegative Real.pi Real.pi_pos.le,
    show 4*(Real.pi : ℂ)*z=((4*Real.pi : ℝ) : ℂ)*z by push_cast;ring,
    sqrt_positive_real_mul (4*Real.pi) (by positivity) z hzne,
    sqrt_real_nonnegative (4*Real.pi) (by positivity),h4]
  push_cast
  field_simp [hpi,hsz]
  linear_combination hpisq

lemma spectral_heat_integrable (z : ℂ) (hz : 0<z.re) :
    Integrable (fun r : ℝ=>Complex.exp (-z*((1/4 : ℂ)+(r : ℂ)^2))) := by
  have he (r : ℝ) : Complex.exp (-z*((1/4 : ℂ)+(r : ℂ)^2))=
      Complex.exp (-z/4)*Complex.exp (-z*(r : ℂ)^2) := by
    rw [←Complex.exp_add]
    congr 1
    ring
  simp_rw [he]
  exact (integrable_cexp_neg_mul_sq hz).const_mul _

/-- Exact bridge from the source's log(2) density integral to HJL Prop5.1's
G_z(0) correction, for EVERY complex time in the right half-plane. -/
theorem spectral_heat_integral_eq_geodesic_zero (z : ℂ) (hz : 0<z.re) :
    (1/(2*(Real.pi : ℂ)))*
      (∫r : ℝ,Complex.exp (-z*((1/4 : ℂ)+(r : ℂ)^2)))=geodesicHeatKernel z 0 := by
  have he (r : ℝ) : Complex.exp (-z*((1/4 : ℂ)+(r : ℂ)^2))=
      Complex.exp (-z/4)*Complex.exp (-z*(r : ℂ)^2) := by
    rw [←Complex.exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [integral_const_mul,integral_gaussian_complex hz]
  have hs:=gaussian_heat_sqrt_factor z hz
  unfold geodesicHeatKernel
  simp only [Complex.ofReal_zero,zero_pow (by norm_num : 2≠0),zero_div,sub_zero]
  calc
    _ = Complex.exp (-z/4)*((1/(2*(Real.pi : ℂ)))*(Real.pi/z)^(1/2 : ℂ)) := by ring
    _ = _ := by rw [hs];ring

/-- All cusp counts, including zero; the physical log(2) and unshifted
exp(-z/4) are retained. No heat/scattering assertion is a premise. -/
theorem parabolic_log_two_heat_identity (n : ℕ) (z : ℂ) (hz : 0<z.re) :
    ((n : ℂ)/(2*(Real.pi : ℂ)))*
      (∫r : ℝ,Complex.exp (-z*((1/4 : ℂ)+(r : ℂ)^2))*(Real.log 2 : ℂ))=
      (n : ℂ)*(Real.log 2 : ℂ)*geodesicHeatKernel z 0 := by
  rw [integral_mul_const]
  have h:=spectral_heat_integral_eq_geodesic_zero z hz
  calc
    _ = (n : ℂ)*(Real.log 2 : ℂ)*((1/(2*(Real.pi : ℂ)))*
        (∫r : ℝ,Complex.exp (-z*((1/4 : ℂ)+(r : ℂ)^2)))) := by ring
    _ = _ := by rw [h]

end WP.V5.Stage1.RegularizedHeat
