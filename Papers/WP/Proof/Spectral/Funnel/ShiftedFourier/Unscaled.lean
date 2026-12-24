import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Papers.WP.Proof.Spectral.MultiplierProperties.RealFourier

/-! Exact Fourier inversion with the paper's exp(-iru) convention.
No shifted-contour inversion or inversion-result assumption. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.ShiftedFourier
open MeasureTheory Set Complex
open scoped FourierTransform SchwartzMap

def unscaledTransform (g : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ u : ℝ, g u * Complex.exp (-Complex.I * z * (u : ℂ))

lemma transform_real_frequency (g : ℝ → ℂ) (r : ℝ) :
    unscaledTransform g (r : ℂ) = 𝓕 g (r / (2 * Real.pi)) :=
  MultiplierProperties.unscaled_eq_fourier g r

/-- True inversion and integrability of the same unscaled Fourier transform.
The Schwartz condition is discharged from actual smooth compact tests below. -/
theorem schwartz_unscaled_inversion (g : 𝓢(ℝ, ℂ)) (u : ℝ) :
    Integrable (fun r : ℝ => unscaledTransform g (r : ℂ)) ∧
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ r : ℝ, unscaledTransform g (r : ℂ) * Complex.exp (Complex.I * (r : ℂ) * (u : ℂ))) = g u := by
  have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hi : Integrable (𝓕 (g : ℝ → ℂ)) := by
    simpa only [← SchwartzMap.fourier_coe] using (𝓕 g).integrable
  have hir : Integrable (fun r : ℝ => unscaledTransform g (r : ℂ)) := by
    simp_rw [transform_real_frequency]
    exact (integrable_comp_div_iff _ hp).2 hi
  refine ⟨hir, ?_⟩
  let Q : ℝ → ℂ := fun r => Complex.exp (((2 * Real.pi * (r * u) : ℝ) : ℂ) * Complex.I) *
    𝓕 (g : ℝ → ℂ) r
  have he (r : ℝ) : unscaledTransform g (r : ℂ) *
      Complex.exp (Complex.I * (r : ℂ) * (u : ℂ)) = Q (r / (2 * Real.pi)) := by
    rw [transform_real_frequency]
    dsimp [Q]
    rw [mul_comm]
    congr 1
    congr 1
    push_cast
    field_simp
  simp_rw [he]
  rw [Measure.integral_comp_div Q (2 * Real.pi), abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have hQ : (∫ r : ℝ, Q r) = (𝓕⁻ (𝓕 (g : ℝ → ℂ))) u := by
    rw [Real.fourierInv_eq']
    simp only [Q, smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hQ]
  have hinv := congrFun (g.continuous.fourierInv_fourier_eq g.integrable hi) u
  rw [hinv]
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]
  field_simp

end WP.V5.Spectral.ShiftedFourier
