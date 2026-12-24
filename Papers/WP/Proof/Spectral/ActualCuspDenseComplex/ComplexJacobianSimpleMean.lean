import Papers.WP.Proof.Spectral.ActualCuspDenseComplex.SignedJacobianSimpleMean

/-! Complex tests use the same actual simple catalog and physical density.
Both components and the actual Bochner integrals are reconstructed; no
complex expectation identity or limit is a hypothesis. -/
noncomputable section
set_option autoImplicit false
universe u v w a
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace WP.V5.Stage1.RegularizedHeat.CuspDenseComplex
open WP WP.External WP.Task2.CoefficientsWindows
open WP.V5.Stage1.SimpleFirstMean WP.V5.Stage1.SmallWaist
open WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
open WP.V5.Stage1.RegularizedHeat.CuspDenseWaist

lemma complex_jacobian_re_integrable (R : ℝ) (f : ℝ → ℂ)
    (hJac : IntegrableOn (fun t => f t * (t : ℂ)) (Icc (0 : ℝ) R)) :
    IntegrableOn (fun t => (f t).re * t) (Icc (0 : ℝ) R) := by
  simpa only [RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] using hJac.re

lemma complex_jacobian_im_integrable (R : ℝ) (f : ℝ → ℂ)
    (hJac : IntegrableOn (fun t => f t * (t : ℂ)) (Icc (0 : ℝ) R)) :
    IntegrableOn (fun t => (f t).im * t) (Icc (0 : ℝ) R) := by
  simpa only [RCLike.im_eq_complex_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_add] using hJac.im

lemma critical_complex_jacobian_integrable (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (R : ℝ) (f : ℝ → ℂ)
    (hJac : IntegrableOn (fun t => f t * (t : ℂ)) (Icc (0 : ℝ) R)) :
    IntegrableOn (fun t => f t * (t : ℂ) * (criticalPlanarDensity P G t : ℂ))
      (Icc (0 : ℝ) R) := by
  apply Integrable.re_im_iff.mp
  constructor
  · simpa only [IntegrableOn, RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero] using
      critical_jacobian_test_integrable P G R (fun t => (f t).re)
        (complex_jacobian_re_integrable R f hJac)
  · simpa only [IntegrableOn, RCLike.im_eq_complex_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add] using
      critical_jacobian_test_integrable P G R (fun t => (f t).im)
        (complex_jacobian_im_integrable R f hJac)

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G)
  (T : MulticurveTopology.{u, v, w, a} G H) (MI : MirzakhaniIntegration G H T)

lemma original_simpleSum_re {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) (R : ℝ) (f : ℝ → ℂ) :
    (simpleSum H X R f).re = simpleSum H X R (fun t => (f t).re) := by
  unfold simpleSum
  exact map_sum Complex.reCLM _ _

lemma original_simpleSum_im {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) (R : ℝ) (f : ℝ → ℂ) :
    (simpleSum H X R f).im = simpleSum H X R (fun t => (f t).im) := by
  unfold simpleSum
  exact map_sum Complex.imCLM _ _

include T MI in
theorem theta_zero_complex_simple_mean (gs ns : ℕ → ℕ)
    (hgp : ∀ᶠ j in atTop, 2 ≤ gs j) (hn : Tendsto ns atTop atTop)
    (hz : Tendsto (fun j => (gs j : ℝ) / (ns j : ℝ)) atTop (𝓝 0))
    (R : ℝ) (hR : 0 ≤ R) (f : ℝ → ℂ) (hf : Measurable f)
    (hJac : IntegrableOn (fun t => f t * (t : ℂ)) (Icc (0 : ℝ) R)) :
    (∀ᶠ j in atTop, Integrable (fun X : G.Moduli (gs j) (ns j) (fun _ => 0) =>
      simpleSum H X R f) (wpProbability G (gs j) (ns j))) ∧
    Tendsto (fun j => (∫ X : G.Moduli (gs j) (ns j) (fun _ => 0), simpleSum H X R f
      ∂wpProbability G (gs j) (ns j)) / (ns j : ℂ)) atTop
      (𝓝 (∫ t in Icc (0 : ℝ) R, f t * (t : ℂ) * (criticalPlanarDensity P G t : ℂ))) := by
  have hr := theta_zero_signed_simple_mean H T MI gs ns hgp hn hz R hR
    (fun t => (f t).re) (Complex.measurable_re.comp hf) (complex_jacobian_re_integrable R f hJac)
  have hi := theta_zero_signed_simple_mean H T MI gs ns hgp hn hz R hR
    (fun t => (f t).im) (Complex.measurable_im.comp hf) (complex_jacobian_im_integrable R f hJac)
  have hI : ∀ᶠ j in atTop, Integrable (fun X : G.Moduli (gs j) (ns j) (fun _ => 0) =>
      simpleSum H X R f) (wpProbability G (gs j) (ns j)) := by
    filter_upwards [hr.1, hi.1] with j hrj hij
    apply Integrable.re_im_iff.mp
    constructor
    · simpa only [RCLike.re_eq_complex_re, original_simpleSum_re] using hrj
    · simpa only [RCLike.im_eq_complex_im, original_simpleSum_im] using hij
  refine ⟨hI, ?_⟩
  have htarget := critical_complex_jacobian_integrable P G R f hJac
  have htr := integral_re htarget
  have hti := integral_im htarget
  simp only [RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] at htr
  simp only [RCLike.im_eq_complex_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_add] at hti
  have ht := hr.2.ofReal.add (hi.2.ofReal.mul_const Complex.I)
  have heq : ((∫ t in Icc (0 : ℝ) R, (f t).re * t * criticalPlanarDensity P G t : ℝ) : ℂ) +
      ((∫ t in Icc (0 : ℝ) R, (f t).im * t * criticalPlanarDensity P G t : ℝ) : ℂ) * Complex.I =
      ∫ t in Icc (0 : ℝ) R, f t * (t : ℂ) * (criticalPlanarDensity P G t : ℂ) := by
    rw [htr, hti]
    exact Complex.re_add_im _
  rw [heq] at ht
  apply ht.congr'
  filter_upwards [hI] with j hj
  have hjr := integral_re hj
  have hji := integral_im hj
  simp only [RCLike.re_eq_complex_re, original_simpleSum_re] at hjr
  simp only [RCLike.im_eq_complex_im, original_simpleSum_im] at hji
  rw [hjr, hji]
  have hc : (ns j : ℂ) = ((ns j : ℝ) : ℂ) := by norm_cast
  rw [hc]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.div_ofReal_re, Complex.div_ofReal_im, mul_zero,
      mul_one, add_zero, zero_add, sub_zero]

end WP.V5.Stage1.RegularizedHeat.CuspDenseComplex
