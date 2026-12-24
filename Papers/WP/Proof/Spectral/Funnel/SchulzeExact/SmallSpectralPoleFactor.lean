import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The original spectral parameter and its exact simple-pole correction
on the right half-plane. -/

noncomputable section
set_option autoImplicit false

open Complex

namespace WP.V5.Spectral.SchulzeExact

theorem right_spectral_parameter_im (z : ℂ) :
    (z * (1 - z)).im = (1 - 2 * z.re) * z.im := by
  simp only [Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,zero_sub]
  ring

/-- On `Re z > 1/2`, the actual parameter `z(1-z)` is nonreal unless
`z` is real, and at a real `z` it is strictly below the quarter threshold. -/
theorem right_spectral_parameter_real_iff (z : ℂ) (hz : 1 / 2 < z.re) :
    (z * (1 - z)).im = 0 ↔ z.im = 0 := by
  rw [right_spectral_parameter_im,mul_eq_zero]
  exact or_iff_right (by linarith only [hz])

theorem right_real_spectral_parameter_lt_quarter (z : ℂ) (hz : 1 / 2 < z.re)
    (hReal : z.im = 0) : (z * (1 - z)).re < 1 / 4 := by
  simp only [Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
    hReal,sub_zero,mul_zero]
  nlinarith only [sq_pos_of_pos (sub_pos.mpr hz)]

/-- The second root of an actual small spectral factor is outside the
right half-plane. The remaining factor is the genuine simple divisor. -/
theorem right_small_spectral_linear_factor (t : ℝ) (z₀ z : ℂ)
    (hRoot : (t : ℂ) = z₀ * (1 - z₀)) (h₀ : 1 / 2 < z₀.re) (hz : 1 / 2 < z.re) :
    (t : ℂ) - z * (1 - z) = (z - z₀) * (z + z₀ - 1) ∧ z + z₀ - 1 ≠ 0 := by
  refine ⟨by rw [hRoot]; ring,?_⟩
  intro h
  have hRe := congrArg Complex.re h
  simp only [Complex.add_re,Complex.sub_re,Complex.one_re,Complex.zero_re] at hRe
  linarith

/-- An actual spectral factor of multiplicity one contributes precisely
one simple pole to its logarithmic derivative. Multiplication by the
actual eigenspace dimension therefore gives the full residue. -/
theorem right_small_spectral_logarithmic_pole (t : ℝ) (z₀ z : ℂ)
    (hRoot : (t : ℂ) = z₀ * (1 - z₀)) (h₀ : 1 / 2 < z₀.re) (hz : 1 / 2 < z.re)
    (hne : z ≠ z₀) :
    (2 * z - 1) / ((t : ℂ) - z * (1 - z)) = (z - z₀)⁻¹ + (z + z₀ - 1)⁻¹ := by
  obtain ⟨hFactor,hOther⟩ := right_small_spectral_linear_factor t z₀ z hRoot h₀ hz
  rw [hFactor]
  field_simp [sub_ne_zero.mpr hne,hOther]
  ring

end WP.V5.Spectral.SchulzeExact
