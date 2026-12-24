import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Tactic

/-! The Cauchy probability measure's exact transform in the original spectral normalization. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.Spectral.LeadingMeasure
open Set MeasureTheory Complex ProbabilityTheory
open scoped FourierTransform RealInnerProductSpace NNReal ENNReal

private def bilateralExponential (s : ℝ≥0) (x : ℝ) : ℂ :=
  Complex.exp (↑(-(2 * Real.pi * (s : ℝ)) * |x|) : ℂ)

private theorem bilateralExponential_integrable (s : ℝ≥0) (hs : 0 < s) :
    Integrable (bilateralExponential s) := by
  let c : ℝ := 2 * Real.pi * (s : ℝ)
  have hc : 0 < c := by unfold c; positivity
  have hi : IntegrableOn (bilateralExponential s) (Ioi 0) := by
    have h := integrableOn_exp_mul_complex_Ioi (a := ((-c : ℝ) : ℂ))
      (by simpa using neg_lt_zero.mpr hc) 0
    refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only [bilateralExponential, abs_of_pos (show 0 < x from hx), ← Complex.ofReal_mul, c]
  have hj : IntegrableOn (bilateralExponential s) (Iic 0) := by
    have h := integrableOn_exp_mul_complex_Iic (a := (c : ℂ)) (by simpa using hc) 0
    refine h.congr_fun (fun x hx => ?_) measurableSet_Iic
    simp only [bilateralExponential, abs_of_nonpos (show x ≤ 0 from hx), neg_mul_neg,
      ← Complex.ofReal_mul, c]
  exact integrableOn_univ.mp (by simpa using hj.union hi)

private theorem bilateralExponential_fourier (s : ℝ≥0) (hs : 0 < s) (r : ℝ) :
    𝓕 (bilateralExponential s) r = ↑(cauchyPDFReal 0 s r) := by
  let c : ℝ := 2 * Real.pi * (s : ℝ)
  let d : ℝ := 2 * Real.pi * r
  let a : ℂ := -↑c - ↑d * Complex.I
  let b : ℂ := ↑c - ↑d * Complex.I
  have hc : 0 < c := by unfold c; positivity
  have ha : a.re < 0 := by simpa [a, Complex.mul_re] using neg_lt_zero.mpr hc
  have hb : 0 < b.re := by simpa [b, Complex.mul_re] using hc
  have hp : Integrable (fun x : ℝ => Complex.exp (↑(-2 * Real.pi * ⟪x,r⟫) * Complex.I) •
      bilateralExponential s x) := (Real.fourierIntegral_convergent_iff r).mpr
        (bilateralExponential_integrable s hs) |>.congr (ae_of_all _ (fun x => by
          dsimp only
          rw [Circle.smul_def, Real.fourierChar_apply]
          congr 2
          push_cast
          ring))
  rw [Real.fourier_eq', ← integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hp, compl_Ioi]
  have h₁ : (∫ x in Ioi (0 : ℝ), Complex.exp (↑(-2*Real.pi*⟪x,r⟫) * Complex.I) •
        bilateralExponential s x) = ∫ x : ℝ in Ioi 0, Complex.exp (a * x) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [smul_eq_mul, bilateralExponential, abs_of_pos (show 0 < x from hx), ← Complex.exp_add]
    congr 1
    simp only [Real.inner_apply, a, c, d]
    push_cast
    ring
  have h₂ : (∫ x in Iic (0 : ℝ), Complex.exp (↑(-2*Real.pi*⟪x,r⟫) * Complex.I) •
        bilateralExponential s x) = ∫ x : ℝ in Iic 0, Complex.exp (b * x) := by
    apply setIntegral_congr_fun measurableSet_Iic
    intro x hx
    dsimp only
    rw [smul_eq_mul, bilateralExponential, abs_of_nonpos (show x ≤ 0 from hx), ← Complex.exp_add]
    congr 1
    simp only [Real.inner_apply, b, c, d]
    push_cast
    ring
  rw [h₁,h₂,integral_exp_mul_complex_Ioi ha,integral_exp_mul_complex_Iic hb]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, cauchyPDFReal_def, sub_zero]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hsum : 0 < (r : ℝ)^2 + (s : ℝ)^2 := by positivity
  have hsum' : ((r : ℂ)^2 + (↑(s : ℝ) : ℂ)^2) ≠ 0 := by exact_mod_cast hsum.ne'
  have haz : a ≠ 0 := fun h => by simp [h] at ha
  have hbz : b ≠ 0 := fun h => by simp [h] at hb
  have hprod : a * b = -(4 * (Real.pi : ℂ)^2) * ((r : ℂ)^2 + (↑(s : ℝ) : ℂ)^2) := by
    unfold a b c d
    push_cast
    have hI := Complex.I_sq
    linear_combination (4 * (Real.pi : ℂ)^2 * (r : ℂ)^2) * hI
  calc
    -1 / a + 1 / b = (a - b) / (a * b) := by field_simp [haz,hbz]; ring
    _ = _ := by
      rw [hprod]
      unfold a b c d
      push_cast
      field_simp [hπ,hsum']
      ring

/-- The original Cauchy transform, including the scale-zero endpoint. -/
theorem cauchy_spectral_characteristic (s : ℝ≥0) (t : ℝ) :
    (∫ r : ℝ, Complex.exp (-(r * t) * Complex.I) ∂cauchyMeasure 0 s) =
      Complex.exp (↑(-(s : ℝ) * |t|)) := by
  by_cases hs : s = 0
  · subst s
    rw [cauchyMeasure_zero_scale, integral_dirac]
    simp
  have hs' : 0 < s := pos_iff_ne_zero.mpr hs
  have hF : 𝓕 (bilateralExponential s) = (fun r => (cauchyPDFReal 0 s r : ℂ)) :=
    funext (bilateralExponential_fourier s hs')
  have hi : Integrable (𝓕 (bilateralExponential s)) := by
    rw [hF]
    exact (integrable_cauchyPDFReal 0).ofReal
  have hC : Continuous (bilateralExponential s) := by unfold bilateralExponential; fun_prop
  let u := -t / (2 * Real.pi)
  have h := (bilateralExponential_integrable s hs').fourierInv_fourier_eq hi
    (v := u) hC.continuousAt
  rw [Real.fourierInv_eq', hF] at h
  rw [cauchyMeasure_of_scale_ne_zero 0 hs,
    integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF 0 s)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  convert h using 1
  · apply integral_congr_ae
    filter_upwards with r
    have hpos : 0 ≤ cauchyPDFReal 0 s r := by unfold cauchyPDFReal; positivity
    simp only [Real.inner_apply, smul_eq_mul, Complex.real_smul, cauchyPDF,
      ENNReal.toReal_ofReal hpos]
    rw [mul_comm]
    congr 2
    unfold u
    push_cast
    field_simp [Real.pi_ne_zero]
  · unfold bilateralExponential u
    rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < (2 * Real.pi : ℝ))]
    congr 2
    field_simp [Real.pi_ne_zero]

end WP.V5.Spectral.LeadingMeasure
