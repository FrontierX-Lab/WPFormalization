import Papers.WP.Proof.Statements.V5.CoefficientsWindows.ScalarDefinitions

/-! Exact actual heat kernel normalization. This is a partial component of
the paper's long-repetition tail, not a free Gaussian-test assumption. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace WP.V5.Stage1.OrbitalGaussian
open WP.Task2.CoefficientsWindows Set Filter
open scoped Topology

lemma principal_sqrt_norm (z : ℂ) : ‖Complex.sqrt z‖=Real.sqrt ‖z‖ := by
  rw [Complex.sqrt,show (2⁻¹ : ℂ)=((1/2 : ℝ) : ℂ) by norm_num,
    Complex.norm_cpow_real,←Real.sqrt_eq_rpow]

lemma heat_exponent_re (z : ℂ) (u : ℝ) :
    (-z/4-(u : ℂ)^2/(4*z)).re=-z.re/4-u^2*(1/(4*z)).re := by
  have he : (u : ℂ)^2/(4*z)=(u^2 : ℝ)*(1/(4*z)) := by push_cast;ring
  rw [he]
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  norm_num [div_eq_mul_inv,Complex.mul_re,Complex.mul_im]

/-- Exact norm, keeping exp(-z/4) and the original principal square root. -/
lemma geodesicHeatKernel_norm (z : ℂ) (u : ℝ) :
    ‖geodesicHeatKernel z u‖=
      Real.exp (-z.re/4-u^2*(1/(4*z)).re)/Real.sqrt (4*Real.pi*‖z‖) := by
  unfold geodesicHeatKernel
  rw [norm_div,Complex.norm_exp,heat_exponent_re,principal_sqrt_norm,norm_mul,norm_mul,
    Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]

end WP.V5.Stage1.OrbitalGaussian
