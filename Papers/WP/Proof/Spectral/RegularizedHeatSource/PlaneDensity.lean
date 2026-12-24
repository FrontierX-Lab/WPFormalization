import Papers.WP.Proof.Statements.V5.CoefficientsWindows.PlaneDefinitions
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace WP.V5.Stage1.RegularizedHeat
open Complex Real Set MeasureTheory WP.Task2.CoefficientsWindows

lemma tanh_pi_mul_real (r : ℝ) :
    Complex.tanh ((Real.pi : ℂ)*(r : ℂ))=(Real.tanh (Real.pi*r) : ℂ) := by
  rw [←Complex.ofReal_mul,←Complex.ofReal_tanh]

lemma spectral_heat_norm (z : ℂ) (r : ℝ) :
    ‖Complex.exp (-z*((1/4 : ℂ)+(r : ℂ)^2))‖=
      Real.exp (-z.re*((1/4 : ℝ)+r^2)) := by
  have he : (1/4 : ℂ)+(r : ℂ)^2=(((1/4 : ℝ)+r^2) : ℝ) := by push_cast;ring
  rw [he,Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

lemma plane_heat_integrand_norm_bound (c : ℝ) (_hc : 0<c) (z : ℂ) (hz : c≤z.re) (r : ℝ) :
    ‖Complex.exp (-z*((1/4 : ℂ)+(r : ℂ)^2))*(r : ℂ)*Complex.tanh (Real.pi*r)‖≤
      Real.exp (-c/4)*‖(r : ℂ)*Complex.exp (-(c : ℂ)*(r : ℂ)^2)‖ := by
  rw [tanh_pi_mul_real,norm_mul,norm_mul,spectral_heat_norm,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,
    norm_cexp_neg_mul_sq,Complex.ofReal_re]
  have he : Real.exp (-z.re*((1/4 : ℝ)+r^2))≤Real.exp (-c*((1/4 : ℝ)+r^2)) := by
    apply Real.exp_le_exp.mpr
    have hh:=mul_le_mul_of_nonneg_right hz (show 0≤(1/4 : ℝ)+r^2 by positivity)
    linarith
  have hh:=mul_le_mul he (Real.abs_tanh_lt_one (Real.pi*r)).le
    (abs_nonneg _) (Real.exp_pos _).le
  have hh':=mul_le_mul_of_nonneg_right hh (abs_nonneg r)
  have hexp : Real.exp (-c*((1/4 : ℝ)+r^2))=Real.exp (-c/4)*Real.exp (-c*r^2) := by
    rw [←Real.exp_add]
    congr 1
    ring
  rw [hexp] at hh'
  nlinarith only [hh']

/-- The original hyperbolic-plane heat integrand is genuinely Bochner
integrable for EVERY complex time in the right half-plane. -/
theorem plane_heat_integrand_integrable (z : ℂ) (hz : 0<z.re) :
    Integrable (fun r : ℝ=>Complex.exp (-z*((1/4 : ℂ)+(r : ℂ)^2))*(r : ℂ)*
      Complex.tanh (Real.pi*r)) := by
  have hg : Integrable (fun r : ℝ=>Real.exp (-z.re/4)*
      ‖(r : ℂ)*Complex.exp (-(z.re : ℂ)*(r : ℂ)^2)‖) :=
    (integrable_mul_cexp_neg_mul_sq (show 0<(z.re : ℂ).re by simpa using hz)).norm.const_mul _
  apply hg.mono'
  · simp_rw [tanh_pi_mul_real]
    have hcont : Continuous (fun r : ℝ=>Real.tanh (Real.pi*r)) := by
      simp only [Real.tanh_eq_sinh_div_cosh]
      apply Continuous.div
      · fun_prop
      · fun_prop
      · intro r
        exact (Real.cosh_pos _).ne'
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · exact Filter.Eventually.of_forall (plane_heat_integrand_norm_bound z.re hz z le_rfl)

/-- A uniform actual bound on every closed right half-plane Re z>=c>0.
The bound is a genuine fixed Gaussian integral, not a source assumption. -/
theorem hyperbolicPlaneHeatDensity_bound (c : ℝ) (hc : 0<c) (z : ℂ) (hz : c≤z.re) :
    ‖hyperbolicPlaneHeatDensity z‖≤
      (1/(4*Real.pi))*Real.exp (-c/4)*
        (∫r : ℝ,‖(r : ℂ)*Complex.exp (-(c : ℂ)*(r : ℂ)^2)‖) := by
  have hi:=plane_heat_integrand_integrable z (hc.trans_le hz)
  have hg : Integrable (fun r : ℝ=>Real.exp (-c/4)*
      ‖(r : ℂ)*Complex.exp (-(c : ℂ)*(r : ℂ)^2)‖) :=
    (integrable_mul_cexp_neg_mul_sq (show 0<(c : ℂ).re by simpa using hc)).norm.const_mul _
  unfold hyperbolicPlaneHeatDensity
  rw [norm_mul,norm_div,norm_one,norm_mul,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  calc
    _ ≤ (1/(4*Real.pi))*(∫r : ℝ,
        ‖Complex.exp (-z*((1/4 : ℂ)+(r : ℂ)^2))*(r : ℂ)*Complex.tanh (Real.pi*r)‖) :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ (1/(4*Real.pi))*(∫r : ℝ,Real.exp (-c/4)*
        ‖(r : ℂ)*Complex.exp (-(c : ℂ)*(r : ℂ)^2)‖) :=
      mul_le_mul_of_nonneg_left (integral_mono_ae hi.norm hg
        (Filter.Eventually.of_forall (plane_heat_integrand_norm_bound c hc z hz))) (by positivity)
    _ = _ := by rw [integral_const_mul];ring

end WP.V5.Stage1.RegularizedHeat
