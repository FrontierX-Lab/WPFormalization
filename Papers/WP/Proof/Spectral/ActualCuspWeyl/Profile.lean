import Papers.WP.Proof.Spectral.ActualCuspWeyl.RadialConjugation
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Oscillatory profiles for approximate eigenfunctions on an original cusp. -/

noncomputable section
set_option autoImplicit false
open Filter Function Set
open scoped ContDiff Topology

namespace WP.Analysis

/-- A fixed envelope translated and dilated in logarithmic height, multiplied
by a unit-modulus oscillatory factor. -/
def cuspWeylProfile (χ : ℝ → ℂ) (k c L t : ℝ) : ℂ :=
  χ ((t - c) / L) * Complex.exp ((Complex.I * (k : ℂ)) * (t : ℂ))

/-- The oscillation preserves the pointwise envelope norm. -/
theorem norm_cuspWeylProfile (χ : ℝ → ℂ) (k c L t : ℝ) :
    ‖cuspWeylProfile χ k c L t‖ = ‖χ ((t - c) / L)‖ := by
  unfold cuspWeylProfile
  rw [norm_mul, Complex.norm_exp]
  have h : ((Complex.I * (k : ℂ)) * (t : ℂ)).re = 0 := by
    simp [Complex.mul_re]
  rw [h, Real.exp_zero, mul_one]

private theorem hasDerivAt_cuspWeyl_oscillation (k t : ℝ) :
    let a := Complex.I * (k : ℂ)
    let W := fun r : ℝ => Complex.exp (a * (r : ℂ))
    HasDerivAt W (a * W t) t := by
  intro a W
  have hArg : HasDerivAt (fun s : ℝ => a * (s : ℂ)) a t := by
    have h := (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt.const_mul a
    simpa using h
  have hD := (((Complex.hasDerivAt_exp (a * (t : ℂ))).hasFDerivAt).restrictScalars ℝ)
    |>.comp_hasDerivAt t hArg
  simpa [W, Function.comp_def, mul_comm] using hD

theorem contDiff_cuspWeylProfile (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (k c L : ℝ) :
    ContDiff ℝ ∞ (cuspWeylProfile χ k c L) := by
  have hT : ContDiff ℝ ∞ (fun t : ℝ => (t - c) / L) :=
    (contDiff_id.sub contDiff_const).div_const L
  have hPhase : ContDiff ℝ ∞ (fun t : ℝ => (Complex.I * (k : ℂ)) * (t : ℂ)) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  have hExp : ContDiff ℝ ∞ Complex.exp := Complex.contDiff_exp
  exact (hχ.comp hT).mul (hExp.comp hPhase)

/-- On the logarithmic line, the two envelope derivatives are the exact
residual at spectral parameter `1/4 + k²`. -/
theorem iteratedDeriv_cuspWeylProfile_residual (χ : ℝ → ℂ) (hχ : ContDiff ℝ 2 χ)
    (k c L t : ℝ) :
    let a := Complex.I * (k : ℂ)
    let z := (t - c) / L
    (-iteratedDeriv 2 (cuspWeylProfile χ k c L) t - (k ^ 2 : ℝ) • cuspWeylProfile χ k c L t =
      -(((L⁻¹ : ℝ) : ℂ) ^ 2 * iteratedDeriv 2 χ z + 2 * a * (L⁻¹ : ℝ) * deriv χ z) *
        Complex.exp (a * (t : ℂ))) := by
  intro a z
  let T (s : ℝ) := (s - c) / L
  let W (s : ℝ) := Complex.exp (a * (s : ℂ))
  let d : ℂ := (L⁻¹ : ℝ)
  have hχD := hχ.differentiable (by norm_num)
  have hχ1 : ContDiff ℝ 1 (deriv χ) := hχ.deriv'
  have hχ1D := hχ1.differentiable (by norm_num)
  have hT (s : ℝ) : HasDerivAt T L⁻¹ s := by
    simpa only [id_eq, one_div] using ((hasDerivAt_id s).sub_const c).div_const L
  have hW (s : ℝ) : HasDerivAt W (a * W s) s := hasDerivAt_cuspWeyl_oscillation k s
  have hFirst (s : ℝ) : HasDerivAt (cuspWeylProfile χ k c L)
      ((d * deriv χ (T s) + a * χ (T s)) * W s) s := by
    have h := ((hχD (T s)).hasDerivAt.scomp s (hT s)).mul (hW s)
    change HasDerivAt (cuspWeylProfile χ k c L)
      ((L⁻¹ : ℝ) • deriv χ (T s) * W s + χ (T s) * (a * W s)) s at h
    convert h using 1
    simp only [Complex.real_smul, d]
    ring
  have hDeriv : deriv (cuspWeylProfile χ k c L) =
      fun s => (d * deriv χ (T s) + a * χ (T s)) * W s :=
    funext fun s => (hFirst s).deriv
  have hEnvelope : HasDerivAt (fun s => d * deriv χ (T s) + a * χ (T s))
      (d * ((L⁻¹ : ℝ) • deriv (deriv χ) (T t)) +
        a * ((L⁻¹ : ℝ) • deriv χ (T t))) t :=
    (((hχ1D (T t)).hasDerivAt.scomp t (hT t)).const_mul d).add
      (((hχD (T t)).hasDerivAt.scomp t (hT t)).const_mul a)
  have hSecond : deriv (fun s => (d * deriv χ (T s) + a * χ (T s)) * W s) t =
      (d * ((L⁻¹ : ℝ) • deriv (deriv χ) (T t)) +
        a * ((L⁻¹ : ℝ) • deriv χ (T t))) * W t +
        (d * deriv χ (T t) + a * χ (T t)) * (a * W t) :=
    (hEnvelope.mul (hW t)).deriv
  have hTwo (f : ℝ → ℂ) (s : ℝ) : iteratedDeriv 2 f s = deriv (deriv f) s := by
    rw [show 2 = 1 + 1 by decide, iteratedDeriv_succ', iteratedDeriv_one]
  rw [hTwo, hDeriv, hSecond, hTwo]
  have hA : a ^ 2 = -((k : ℂ) ^ 2) := by
    dsimp [a]
    rw [mul_pow, Complex.I_sq, neg_one_mul]
  have hProfile : cuspWeylProfile χ k c L t = χ z * W t := rfl
  have hK : (k : ℂ) ^ 2 = -(a ^ 2) := by rw [hA, neg_neg]
  rw [hProfile]
  simp only [Complex.real_smul, Complex.ofReal_pow, hK]
  change -((d * (d * deriv (deriv χ) z) + a * (d * deriv χ z)) * W t +
      (d * deriv χ z + a * χ z) * (a * W t)) - (-a ^ 2) * (χ z * W t) = _
  change _ = -(d ^ 2 * deriv (deriv χ) z + 2 * a * d * deriv χ z) * W t
  ring

end WP.Analysis
