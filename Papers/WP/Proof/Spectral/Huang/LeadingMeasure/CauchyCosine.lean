import Papers.WP.Proof.Spectral.Huang.LeadingMeasure.CauchyFourier
import Papers.WP.Proof.Spectral.Huang.LeadingMeasure.CauchyDifferenceBudget
import Mathlib.MeasureTheory.Integral.Bochner.L1

/-! Continuous integration against the original Cauchy cosine test. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.Spectral.LeadingMeasure
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

private abbrev RealL1 := ℝ →₁[(volume : Measure ℝ)] ℝ

set_option maxHeartbeats 2000000 in
-- Taking the real part requires normalizing the complex characteristic and its integral.
/-- The real form of the Cauchy characteristic, including zero scale. -/
theorem cauchy_cosine_integral (s : ℝ≥0) (u : ℝ) :
    (∫ r : ℝ, Real.cos (r*u) ∂cauchyMeasure 0 s) = Real.exp (-(s : ℝ)*|u|) := by
  let w (r : ℝ) := Complex.exp (-(r*u)*Complex.I)
  have hC : Continuous w := by unfold w; fun_prop
  have hNorm (r : ℝ) : ‖w r‖ ≤ 1 := by
    simp [w, Complex.norm_exp, Complex.mul_re]
  have hi : Integrable w (cauchyMeasure 0 s) :=
    Integrable.of_bound hC.aestronglyMeasurable 1 (ae_of_all _ hNorm)
  have hc := congrArg Complex.re (cauchy_spectral_characteristic s u)
  change RCLike.re (∫ r : ℝ, w r ∂cauchyMeasure 0 s) = _ at hc
  rw [← integral_re hi] at hc
  simpa [w, RCLike.re_to_complex, Complex.exp_re, Complex.mul_re, Complex.mul_im, Real.cos_neg]
    using hc

private theorem l1_integral_norm (f : RealL1) : (∫ r : ℝ, ‖f r‖) = ‖f‖ := by
  have hi := L1.integrable_coeFn f
  rw [L1.norm_def]
  simp_rw [← ofReal_norm]
  rw [← ofReal_integral_eq_lintegral_ofReal hi.norm
    (ae_of_all _ fun r => norm_nonneg (f r)),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]

private theorem cosine_weight_integrable (u : ℝ) (f : RealL1) :
    Integrable fun r => f r * Real.cos (r*u) := by
  have hC : Continuous (fun r : ℝ => Real.cos (r*u)) := by fun_prop
  apply (L1.integrable_coeFn f).mul_bdd hC.aestronglyMeasurable
  exact ae_of_all _ (fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

set_option maxHeartbeats 2000000 in
-- The pairing proof works through the L¹ quotient and the integral norm bound.
/-- The genuine continuous linear pairing of a real L¹ density with cos(ru). -/
def cauchyCosinePairing (u : ℝ) : RealL1 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ r : ℝ, f r * Real.cos (r*u)
      map_add' := by
        intro f g
        rw [← integral_add (cosine_weight_integrable u f) (cosine_weight_integrable u g)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add f g] with r hr
        rw [hr,Pi.add_apply,add_mul]
      map_smul' := by
        intro a f
        change (∫ r, (a • f) r * Real.cos (r*u)) = a * ∫ r, f r * Real.cos (r*u)
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul a f] with r hr
        rw [hr,Pi.smul_apply,smul_eq_mul,mul_assoc] }
    1 (by
      intro f
      change ‖(∫ r : ℝ, f r * Real.cos (r*u))‖ ≤ 1 * ‖f‖
      rw [one_mul, ← l1_integral_norm f]
      apply (norm_integral_le_integral_norm (fun r : ℝ => f r * Real.cos (r*u))).trans
      apply integral_mono (cosine_weight_integrable u f).norm (L1.integrable_coeFn f).norm
      intro r
      change ‖f r * Real.cos (r*u)‖ ≤ ‖f r‖
      rw [norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      rw [Real.norm_eq_abs]
      exact Real.abs_cos_le_one _)

/-- Evaluation on the actual density class uses the original representative. -/
theorem cauchy_cosine_pairing_toL1 (u : ℝ) (f : ℝ → ℝ) (hf : Integrable f) :
    cauchyCosinePairing u (hf.toL1 f) = ∫ r : ℝ, f r * Real.cos (r*u) := by
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toL1] with r hr
  rw [hr]

set_option maxHeartbeats 2000000 in
-- The normalization rewrites the Cauchy law to its exact density under the integral.
/-- The Cauchy cosine transform written as an integral against its actual L¹ density. -/
theorem cauchy_scale_density_cosine (s u : ℝ) (hs : 0 < s) :
    (∫ r : ℝ, cauchyScaleDensity s r * Real.cos (r*u)) = Real.exp (-s*|u|) := by
  let S : ℝ≥0 := ⟨s,hs.le⟩
  have hs' : S ≠ 0 := by intro h; exact hs.ne' (congrArg NNReal.toReal h)
  have hc := cauchy_cosine_integral S u
  rw [cauchyMeasure_of_scale_ne_zero 0 hs',
    integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF 0 S)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hc
  calc
    _ = ∫ r : ℝ, (cauchyPDF 0 S r).toReal • Real.cos (r*u) := by
      apply integral_congr_ae
      filter_upwards with r
      have hPos : 0 ≤ cauchyScaleDensity s r := by unfold cauchyScaleDensity; positivity
      rw [cauchyPDF, ← cauchyScaleDensity_eq_pdf s hs.le, ENNReal.toReal_ofReal hPos]
      rfl
    _ = _ := hc

end WP.V5.Spectral.LeadingMeasure
