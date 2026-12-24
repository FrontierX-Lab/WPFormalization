import Papers.WP.Proof.Spectral.RegularizedHeatSource.GaussianCutoffDerivative
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! Inverse-power control of the original Gaussian cutoff Fourier integrals. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Filter
open scoped ContDiff FourierTransform

namespace WP.V5.Stage1.RegularizedHeat

private theorem iteratedDeriv_ofReal_apply (k : ℕ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    iteratedDeriv k (fun y => (f y : ℂ)) x = ((iteratedDeriv k f x : ℝ) : ℂ) := by
  change iteratedDeriv k (Complex.ofRealCLM ∘ f) x = _
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    Complex.ofRealCLM.iteratedFDeriv_comp_left hf.contDiffAt (by simp : (k : ℕ∞ω) ≤ ∞)]
  rfl

private theorem real_fourier_eq_angular_frequency (f : ℝ → ℂ) (r : ℝ) :
    𝓕 f (r/(2*Real.pi)) = ∫ x : ℝ, f x * Complex.exp (-Complex.I*(r:ℂ)*(x:ℂ)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change Complex.exp (↑(-2 * Real.pi * x * (r / (2 * Real.pi))) * Complex.I) • f x =
    f x * Complex.exp (-Complex.I*(r:ℂ)*(x:ℂ))
  rw [smul_eq_mul, mul_comm]
  congr 2
  have h := (Real.pi_ne_zero : Real.pi ≠ 0)
  have hR : -2 * Real.pi * x * (r / (2 * Real.pi)) = -r*x := by
    field_simp
  rw [hR]
  push_cast
  ring

/-- All ordinary Fourier powers of the original cutoff Gaussian are bounded uniformly
in the cutoff parameter and real frequency. -/
theorem gaussianCutoff_fourier_pow_bound {q : ℝ} (hq : 0 < q) (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ a r : ℝ,
      ‖r‖^k * ‖∫ x : ℝ,
        (↑(Real.smoothTransition (a-x^2)*Real.exp (-q*x^2)) : ℂ) *
          Complex.exp (-Complex.I*(r:ℂ)*(x:ℂ))‖ ≤ D := by
  let f (a x : ℝ) := Real.smoothTransition (a-x^2)*Real.exp (-q*x^2)
  let F (a x : ℝ) : ℂ := f a x
  have hf (a : ℝ) : ContDiff ℝ ∞ (f a) := by
    unfold f
    fun_prop
  have hF (a : ℝ) : ContDiff ℝ ∞ (F a) :=
    Complex.ofRealCLM.contDiff.comp (hf a)
  have hmaj (j : ℕ) : ∃ w : ℝ → ℝ, Integrable w ∧ (∀ x, 0 ≤ w x) ∧
      ∀ a x : ℝ, ‖iteratedDeriv j (F a) x‖ ≤ w x := by
    obtain ⟨w,hw,hn,hb⟩ := gaussianCutoff_iteratedDeriv_domination hq j
    refine ⟨w,hw,hn,fun a x => ?_⟩
    rw [show iteratedDeriv j (F a) x = ((iteratedDeriv j (f a) x : ℝ) : ℂ) from
      iteratedDeriv_ofReal_apply j (hf a) x, Complex.norm_real]
    exact hb a x
  have hi (a : ℝ) (j : ℕ) : Integrable (iteratedDeriv j (F a)) := by
    obtain ⟨w,hw,_,hb⟩ := hmaj j
    exact hw.mono' ((hF a).continuous_iteratedDeriv j (by simp)).aestronglyMeasurable
      (ae_of_all _ (hb a))
  obtain ⟨w,hw,hn,hb⟩ := hmaj k
  refine ⟨∫ x, w x, integral_nonneg hn, fun a r => ?_⟩
  have hD := congrFun (Real.fourier_iteratedDeriv (n := k) (N := (⊤ : ENat))
    (hF a) (fun j _ => hi a j) le_top) (r/(2*Real.pi))
  have hFreq : (2 * (Real.pi : ℂ) * Complex.I * ((r/(2*Real.pi) : ℝ) : ℂ)) =
      Complex.I*(r:ℂ) := by
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [hFreq] at hD
  have hNorm : ‖𝓕 (iteratedDeriv k (F a)) (r/(2*Real.pi))‖ =
      ‖r‖^k * ‖𝓕 (F a) (r/(2*Real.pi))‖ := by
    rw [hD, norm_smul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
  change ‖r‖^k * ‖∫ x : ℝ, F a x * Complex.exp (-Complex.I*(r:ℂ)*(x:ℂ))‖ ≤ _
  rw [← real_fourier_eq_angular_frequency, ← hNorm]
  have hI : ‖𝓕 (iteratedDeriv k (F a)) (r/(2*Real.pi))‖ ≤
      ∫ x : ℝ, ‖iteratedDeriv k (F a) x‖ := by
    rw [Real.fourier_real_eq]
    exact (norm_integral_le_integral_norm _).trans (le_of_eq (by simp))
  exact hI.trans (integral_mono (hi a k).norm hw (hb a))

end WP.V5.Stage1.RegularizedHeat
