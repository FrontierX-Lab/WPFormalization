import Papers.WP.Proof.Spectral.Huang.ActualResolvent.Multiplier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The exact fixed-pole vertical resolvent is the TRUE positive-half-axis
Laplace integral. No contour/residue identity is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.ModelCauchy
open MeasureTheory Set Complex Filter
open scoped _root_.Topology

lemma resolvent_exponential_integrable (sigma delta r : ℝ) (hd : delta < sigma) :
    IntegrableOn (fun u : ℝ => Complex.exp (((delta-sigma : ℝ) : ℂ)*(u : ℂ)) *
      Complex.exp (Complex.I*(r : ℂ)*(u : ℂ))) (Ioi 0) := by
  have he (u : ℝ) : Complex.exp (((delta-sigma : ℝ) : ℂ)*(u : ℂ)) *
      Complex.exp (Complex.I*(r : ℂ)*(u : ℂ)) =
      Complex.exp ((((delta-sigma : ℝ) : ℂ)+Complex.I*(r : ℂ))*(u : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  simp_rw [he]
  apply integrableOn_exp_mul_complex_Ioi
  simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero] using sub_neg.mpr hd

lemma resolvent_exponential_integral (sigma delta r : ℝ) (hd : delta < sigma) :
    (∫ u : ℝ in Ioi 0, Complex.exp (((delta-sigma : ℝ) : ℂ)*(u : ℂ)) *
      Complex.exp (Complex.I*(r : ℂ)*(u : ℂ))) =
      ((sigma : ℂ)-Complex.I*(r : ℂ)-(delta : ℂ))⁻¹ := by
  have he (u : ℝ) : Complex.exp (((delta-sigma : ℝ) : ℂ)*(u : ℂ)) *
      Complex.exp (Complex.I*(r : ℂ)*(u : ℂ)) =
      Complex.exp ((((delta-sigma : ℝ) : ℂ)+Complex.I*(r : ℂ))*(u : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  simp_rw [he]
  have hr : ((((delta-sigma : ℝ) : ℂ)+Complex.I*(r : ℂ))).re < 0 := by
    simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero] using sub_neg.mpr hd
  rw [integral_exp_mul_complex_Ioi hr 0, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hneg : (((delta-sigma : ℝ) : ℂ)+Complex.I*(r : ℂ)) =
      -((sigma : ℂ)-Complex.I*(r : ℂ)-(delta : ℂ)) := by push_cast; ring
  rw [hneg]
  simp only [div_neg, neg_div, neg_neg, one_div]

lemma resolvent_exponential_norm (sigma delta r u : ℝ) :
    ‖Complex.exp (((delta-sigma : ℝ) : ℂ)*(u : ℂ)) *
      Complex.exp (Complex.I*(r : ℂ)*(u : ℂ))‖ = Real.exp ((delta-sigma)*u) := by
  rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, Complex.I_re, zero_mul, Complex.I_im, Real.exp_zero, mul_one]

end WP.V5.Spectral.ModelCauchy
