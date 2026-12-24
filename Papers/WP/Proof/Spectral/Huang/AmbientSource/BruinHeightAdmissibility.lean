import Papers.WP.Proof.Spectral.Huang.AmbientSource.BruinHeightTransform
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.PolynomialFourierDerivative
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The literal Huang inverse Abel kernel has a Selberg–Harish-Chandra
transform satisfying Bruin's §3.1 strip condition. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.AmbientSpectral

open WP.V5.Spectral WP.V5.Spectral.CriticalCountProof
open WP.V5.Spectral.ActualTraceDeterministic WP.V5.Spectral.ActualMeanCorrection
open WP.V5.Task2.CriticalMoving
open MeasureTheory Set Filter
open scoped _root_.Topology

private def compactLaplace (f : ℝ → ℂ) (w : ℂ) : ℂ :=
  ∫ x : ℝ, f x * Complex.exp (w * (x : ℂ))

private theorem continuous_laplace_integrand {f : ℝ → ℂ} (hf : Continuous f) (w : ℂ) :
    Continuous (fun x : ℝ => f x * Complex.exp (w * (x : ℂ))) :=
  hf.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))

private theorem compactLaplace_entire {f : ℝ → ℂ}
    (hf : Continuous f) (hSupport : HasCompactSupport f) :
    Differentiable ℂ (compactLaplace f) := by
  intro w₀
  let F (w : ℂ) (x : ℝ) := f x * Complex.exp (w * (x : ℂ))
  let F' (w : ℂ) (x : ℝ) := f x * (Complex.exp (w * (x : ℂ)) * (x : ℂ))
  let M (x : ℝ) := ‖f x‖ * (Real.exp ((‖w₀‖ + 1) * |x|) * |x|)
  have hF (w : ℂ) : Integrable (F w) :=
    (continuous_laplace_integrand hf w).integrable_of_hasCompactSupport hSupport.mul_right
  have hF' : AEStronglyMeasurable (F' w₀) := by
    have h : Continuous (F' w₀) := by unfold F'; fun_prop
    exact h.aestronglyMeasurable
  have hM : Integrable M := by
    have h : Continuous M := by unfold M; fun_prop
    exact h.integrable_of_hasCompactSupport hSupport.norm.mul_right
  have hDeriv (x : ℝ) (w : ℂ) : HasDerivAt (fun z => F z x) (F' w x) w := by
    simpa only [F, F', Function.comp_apply, id_eq, one_mul] using
      (((Complex.hasDerivAt_exp _).comp w ((hasDerivAt_id w).mul_const (x : ℂ))).const_mul (f x))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := F) (F' := F') (x₀ := w₀) (s := Metric.ball w₀ 1)
    (bound := M) (Metric.ball_mem_nhds _ zero_lt_one)
    (Eventually.of_forall fun w => (hF w).aestronglyMeasurable) (hF w₀) hF'
    (ae_of_all _ ?_) hM (ae_of_all _ fun x w _ => hDeriv x w)).2.differentiableAt
  intro x w hw
  have hdist : ‖w - w₀‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
  have hnorm : ‖w‖ ≤ ‖w₀‖ + 1 := by
    calc
      ‖w‖ = ‖(w - w₀) + w₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - w₀‖ + ‖w₀‖ := norm_add_le _ _
      _ ≤ ‖w₀‖ + 1 := by linarith
  have hExp : (w * (x : ℂ)).re ≤ (‖w₀‖ + 1) * |x| := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    calc
      w.re * x ≤ |w.re| * |x| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ (‖w₀‖ + 1) * |x| :=
        mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm w).trans hnorm) (abs_nonneg _)
  dsimp [F', M]
  rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hExp) (abs_nonneg _)) (norm_nonneg _)

private theorem compactLaplace_neg {f : ℝ → ℂ} (hf : Function.Even f) (w : ℂ) :
    compactLaplace f (-w) = compactLaplace f w := by
  unfold compactLaplace
  rw [← integral_neg_eq_self (fun x : ℝ => f x * Complex.exp (-w * (x : ℂ))) volume]
  simp only [hf.eq, Complex.ofReal_neg, neg_mul_neg]

private theorem compactLaplace_deriv {f : ℝ → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hSupport : HasCompactSupport f) (w : ℂ) :
    compactLaplace (deriv f) w = -w * compactLaplace f w := by
  let e (x : ℝ) := Complex.exp (w * (x : ℂ))
  have he : Continuous e := Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hE' (x : ℝ) : HasDerivAt e (w * e x) x := by
    have h :=
      ((Complex.hasDerivAt_exp (w * (x : ℂ))).comp (x : ℂ)
        ((hasDerivAt_id (x : ℂ)).const_mul w)).comp_ofReal
    simpa only [e, Function.comp_apply, mul_one, mul_comm] using h
  have hI : Integrable (f * e) := (hf.continuous.mul he).integrable_of_hasCompactSupport hSupport.mul_right
  have hI' : Integrable (deriv f * e) :=
    ((hf.continuous_deriv (by simp)).mul he).integrable_of_hasCompactSupport hSupport.deriv.mul_right
  have hIE : Integrable (f * fun x => w * e x) :=
    (hI.const_mul w).congr (ae_of_all _ fun x => by
      change w * (f x * e x) = f x * (w * e x)
      exact mul_left_comm _ _ _)
  have h :=
    integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ => (hf.differentiable (by simp) x).hasDerivAt) (fun x _ => hE' x) hIE hI' hI
  change (∫ x, f x * (w * e x)) = -compactLaplace (deriv f) w at h
  simp_rw [mul_left_comm (f _) w] at h
  rw [integral_const_mul] at h
  change w * compactLaplace f w = -compactLaplace (deriv f) w at h
  calc
    compactLaplace (deriv f) w = -(w * compactLaplace f w) := by rw [h, neg_neg]
    _ = _ := by rw [neg_mul]

private theorem compactLaplace_power {f : ℝ → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hSupport : HasCompactSupport f) (w : ℂ) (k : ℕ) :
    compactLaplace (iteratedDeriv k f) w = (-w)^k * compactLaplace f w := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', ih (contDiff_infty_iff_deriv.mp hf).2 hSupport.deriv,
      compactLaplace_deriv hf hSupport, ← mul_assoc, pow_succ]

private theorem compactLaplace_strip_norm {f : ℝ → ℂ}
    (hf : Continuous f) (hSupport : HasCompactSupport f) (w : ℂ) (hw : |w.re| ≤ 1) :
    ‖compactLaplace f w‖ ≤ ∫ x : ℝ, ‖f x‖ * Real.exp |x| := by
  have hM : Integrable (fun x : ℝ => ‖f x‖ * Real.exp |x|) :=
    (hf.norm.mul (Real.continuous_exp.comp continuous_abs)).integrable_of_hasCompactSupport
      hSupport.norm.mul_right
  have hF : Integrable (fun x : ℝ => f x * Complex.exp (w * (x : ℂ))) :=
    (continuous_laplace_integrand hf w).integrable_of_hasCompactSupport hSupport.mul_right
  refine (norm_integral_le_integral_norm _).trans (integral_mono hF.norm hM fun x => ?_)
  rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  calc
    w.re * x ≤ |w.re| * |x| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ 1 * |x| := mul_le_mul_of_nonneg_right hw (abs_nonneg _)
    _ = |x| := one_mul _

private theorem huangBruinHeightTransform_eq_compactLaplace (b : HuangBump)
    (p : Polynomial ℝ) (s : ℂ) :
    huangBruinHeightTransform b p s =
      compactLaplace (fun x => (huangPolynomialTest b (Polynomial.X * p) x : ℂ)) (1/2-s) := by
  let r := -Complex.I * (s - 1/2)
  have hParam : 1/2 + Complex.I * r = s := by
    calc
      _ = 1/2 - Complex.I^2 * (s - 1/2) := by unfold r; ring
      _ = _ := by rw [Complex.I_sq]; ring
  have hFourier : (traceMovingMultiplier b).f r =
      huangSourceFourierComplex (huangBumpConvolution b) r := by
    change (∫ x : ℝ, (huangBumpConvolution b x : ℂ) * Complex.exp (-Complex.I*r*(x:ℂ))) = _
    unfold huangSourceFourierComplex
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change (huangBumpConvolution b x : ℂ) * Complex.exp (-Complex.I * r * (x : ℂ)) =
        Complex.exp (-(r * (x : ℂ)) * Complex.I) * (huangBumpConvolution b x : ℂ)
      rw [show -Complex.I*r*(x:ℂ) = -(r*(x:ℂ))*Complex.I by ring, mul_comm]
  calc
    huangBruinHeightTransform b p s = huangBruinHeightTransform b p (1/2 + Complex.I * r) := by rw [hParam]
    _ = huangSourceFourierComplex (huangPolynomialTest b (Polynomial.X * p)) r := by
      rw [huangBruinHeightTransform_eq_polynomial, hFourier, huang_original_polynomial_fourier b _ (by simp)]
    _ = _ := by
      unfold huangSourceFourierComplex compactLaplace
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      change Complex.exp (-(r * (x : ℂ)) * Complex.I) *
          (huangPolynomialTest b (Polynomial.X * p) x : ℂ) =
        (huangPolynomialTest b (Polynomial.X * p) x : ℂ) * Complex.exp ((1/2-s)*(x:ℂ))
      rw [show -(r*(x:ℂ))*Complex.I = (1/2-s)*(x:ℂ) by
        calc
          _ = Complex.I^2 * (s - 1/2) * (x:ℂ) := by unfold r; ring
          _ = _ := by rw [Complex.I_sq]; ring, mul_comm]

/-- Bruin §3.1 applied to the literal Huang height transform. The
admissible strip is `-1/2 < s.re < 3/2` and the decay exponent is two. -/
theorem huang_bruin_height_admissible (b : HuangBump) (p : Polynomial ℝ) :
    Differentiable ℂ (huangBruinHeightTransform b p) ∧
    (∀ s : ℂ, huangBruinHeightTransform b p (1-s) = huangBruinHeightTransform b p s) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, -(1/2 : ℝ) < s.re → s.re < 3/2 →
      ‖huangBruinHeightTransform b p s‖ * ‖s * (1-s)‖^2 ≤ C := by
  let f : ℝ → ℂ := fun x => (huangPolynomialTest b (Polynomial.X*p) x:ℂ)
  obtain ⟨L,hL,hB,hTests⟩ := huang_original_convolution_bounds b
  have hTest := polynomial_test_admissible b L _ (zero_le_one.trans hL) hB hTests
    (Polynomial.X*p) (Polynomial.X*p).natDegree le_rfl
  have hS : HasCompactSupport f := (huang_test_hasCompactSupport hTest).comp_left Complex.ofReal_zero
  have hF : ContDiff ℝ (⊤ : ℕ∞) f := Complex.ofRealCLM.contDiff.comp
    (original_polynomial_test_smooth b (Polynomial.X*p))
  have hEven : Function.Even f := fun x => congrArg Complex.ofReal (hTest.2.2.2.1 x)
  have hRead (s : ℂ) : huangBruinHeightTransform b p s = compactLaplace f (1/2-s) :=
    huangBruinHeightTransform_eq_compactLaplace b p s
  have hSmooth4 : Continuous (iteratedDeriv 4 f) := hF.continuous_iteratedDeriv 4 (by simp)
  have hSupportIter (k : ℕ) : HasCompactSupport (iteratedDeriv k f) := by
    induction k with
    | zero => simpa using hS
    | succ k hk => rw [iteratedDeriv_succ]; exact hk.deriv
  let C₀ := ∫ x : ℝ, ‖f x‖ * Real.exp |x|
  let C₄ := ∫ x : ℝ, ‖iteratedDeriv 4 f x‖ * Real.exp |x|
  have hC₀ : 0 ≤ C₀ := integral_nonneg fun _ => by positivity
  have hC₄ : 0 ≤ C₄ := integral_nonneg fun _ => by positivity
  refine ⟨?_, ?_, 2*(C₀+C₄), by positivity, ?_⟩
  · rw [show huangBruinHeightTransform b p = compactLaplace f ∘ (fun s : ℂ => 1/2-s)
        from funext hRead]
    exact (compactLaplace_entire hF.continuous hS).comp ((differentiable_const (1/2 : ℂ)).sub differentiable_id)
  · intro s
    rw [hRead, hRead, show (1/2:ℂ)-(1-s) = -(1/2-s) by ring, compactLaplace_neg hEven]
  · intro s hLo hHi
    let w : ℂ := 1/2-s
    have hStrip : |w.re| ≤ 1 := by
      have hRe : w.re = 1/2 - s.re := by norm_num [w, Complex.div_re]
      rw [hRe, abs_le]
      constructor <;> linarith
    have h₀ : ‖compactLaplace f w‖ ≤ C₀ := compactLaplace_strip_norm hF.continuous hS w hStrip
    have h₄ : ‖w‖^4 * ‖compactLaplace f w‖ ≤ C₄ := by
      have h := compactLaplace_strip_norm hSmooth4 (hSupportIter 4) w hStrip
      rw [compactLaplace_power hF hS, norm_mul, norm_pow, norm_neg] at h
      exact h
    have hProduct : ‖s * (1-s)‖ ≤ 1 + ‖w‖^2 := by
      rw [show s*(1-s) = (1/4:ℂ) - w^2 by unfold w; ring]
      calc
        _ ≤ ‖(1/4:ℂ)‖ + ‖w^2‖ := norm_sub_le _ _
        _ ≤ _ := by rw [norm_pow, norm_div]; norm_num
    have hProductSq : ‖s * (1-s)‖^2 ≤ 2*(1+‖w‖^4) := by
      calc
        _ ≤ (1+‖w‖^2)^2 := pow_le_pow_left₀ (norm_nonneg _) hProduct 2
        _ ≤ _ := by nlinarith [sq_nonneg (1 - ‖w‖^2)]
    rw [hRead]
    change ‖compactLaplace f w‖ * ‖s * (1-s)‖^2 ≤ _
    calc
      _ ≤ ‖compactLaplace f w‖ * (2*(1+‖w‖^4)) :=
        mul_le_mul_of_nonneg_left hProductSq (norm_nonneg _)
      _ = 2*(‖compactLaplace f w‖ + ‖w‖^4*‖compactLaplace f w‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h₀ h₄) (by norm_num)

end WP.V5.AmbientSpectral
