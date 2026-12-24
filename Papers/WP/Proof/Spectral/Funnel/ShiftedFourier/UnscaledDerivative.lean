import Papers.WP.Proof.Spectral.Funnel.ShiftedFourier.Unscaled
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! Differentiation in the project's exact unscaled Fourier normalization. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.Spectral.FiniteCauchy
open MeasureTheory ShiftedFourier
open scoped FourierTransform

lemma unscaled_fourier_deriv (g : ℝ → ℂ) (hg : Integrable g)
    (hd : Differentiable ℝ g) (hdi : Integrable (deriv g)) (r : ℝ) :
    unscaledTransform (deriv g) (r : ℂ) =
      Complex.I*(r : ℂ)*unscaledTransform g (r : ℂ) := by
  rw [transform_real_frequency, transform_real_frequency, Real.fourier_deriv hg hd hdi]
  simp only [smul_eq_mul]
  congr 1
  push_cast
  field_simp

end WP.V5.Spectral.FiniteCauchy
