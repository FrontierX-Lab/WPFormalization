import Papers.WP.Proof.Geometry.ActualFermiCollar.ActualFermiCoordinates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The two physical sides of a short cylinder separate in the original
distance. The common area coordinates expose the factor needed in
opposite-side Hilbert–Schmidt bounds. -/

noncomputable section
set_option autoImplicit false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Stage1.FermiCollar

private theorem fermiPoint_coordinate_square_sum (r s : ℝ) :
    (fermiPoint r s).re ^ 2 + (fermiPoint r s).im ^ 2 = Real.exp s ^ 2 := by
  change (Real.exp s * Real.sinh r / Real.cosh r) ^ 2 +
    (Real.exp s / Real.cosh r) ^ 2 = _
  calc
    _ = Real.exp s ^ 2 * (Real.sinh r ^ 2 + 1) / Real.cosh r ^ 2 := by
      field_simp [(Real.cosh_pos r).ne']
    _ = _ := by
      rw [show Real.sinh r ^ 2 + 1 = Real.cosh r ^ 2 by
        nlinarith [Real.cosh_sq_sub_sinh_sq r]]
      exact mul_div_cancel_right₀ _ (pow_ne_zero _ (Real.cosh_pos r).ne')

/-- The exact hyperbolic distance law for two points in the common
physical Fermi coordinate chart before quotienting by the period. -/
theorem fermi_cosh_distance_of_coordinates (r₁ r₂ s₁ s₂ : ℝ) :
    Real.cosh (dist (fermiPoint r₁ s₁) (fermiPoint r₂ s₂)) =
      Real.cosh r₁ * Real.cosh r₂ * Real.cosh (s₁ - s₂) - Real.sinh r₁ * Real.sinh r₂ := by
  let z := fermiPoint r₁ s₁
  let w := fermiPoint r₂ s₂
  rw [UpperHalfPlane.cosh_dist']
  change ((z.re - w.re) ^ 2 + z.im ^ 2 + w.im ^ 2) / (2 * z.im * w.im) = _
  have hSum : (z.re - w.re) ^ 2 + z.im ^ 2 + w.im ^ 2 =
      (z.re ^ 2 + z.im ^ 2) + (w.re ^ 2 + w.im ^ 2) - 2 * z.re * w.re := by ring
  rw [hSum, fermiPoint_coordinate_square_sum, fermiPoint_coordinate_square_sum]
  change (Real.exp s₁ ^ 2 + Real.exp s₂ ^ 2 -
      2 * (Real.exp s₁ * Real.sinh r₁ / Real.cosh r₁) *
        (Real.exp s₂ * Real.sinh r₂ / Real.cosh r₂)) /
      (2 * (Real.exp s₁ / Real.cosh r₁) * (Real.exp s₂ / Real.cosh r₂)) = _
  rw [Real.cosh_eq (s₁ - s₂), Real.exp_sub, show -(s₁ - s₂) = s₂ - s₁ by ring, Real.exp_sub]
  field_simp [(Real.cosh_pos r₁).ne', (Real.cosh_pos r₂).ne',
    (Real.exp_pos s₁).ne', (Real.exp_pos s₂).ne'] <;> ring

/-- Across the physical waist, the squared hyperbolic displacement has
both the original integer-translate majorant and the inverse-waist
separation needed for the complementary trace. -/
theorem fermi_opposite_side_displacement_lower (ell r₁ r₂ s₁ s₂ : ℝ) (hEll : 0 < ell)
    (hSides : Real.sinh r₁ * Real.sinh r₂ ≤ 0) :
    let a := ell * Real.sinh r₁
    let b := ell * Real.sinh r₂
    |a * b| * (((s₁ - s₂) / ell) ^ 2 + 4 / ell ^ 2) ≤
      2 * (Real.cosh (dist (fermiPoint r₁ s₁) (fermiPoint r₂ s₂)) - 1) := by
  rw [fermi_cosh_distance_of_coordinates]
  let u := Real.sinh r₁
  let v := Real.sinh r₂
  let B := Real.cosh r₁ * Real.cosh r₂
  let d := s₁ - s₂
  have hU : u * v ≤ 0 := hSides
  have hBpos : 0 < B := mul_pos (Real.cosh_pos _) (Real.cosh_pos _)
  have hBSq : B ^ 2 = (1 + u ^ 2) * (1 + v ^ 2) := by
    dsimp only [B]
    rw [mul_pow]
    rw [show Real.cosh r₁ ^ 2 = 1 + u ^ 2 by nlinarith [Real.cosh_sq_sub_sinh_sq r₁],
      show Real.cosh r₂ ^ 2 = 1 + v ^ 2 by nlinarith [Real.cosh_sq_sub_sinh_sq r₂]]
  have hB : 1 - u * v ≤ B := by
    apply (sq_le_sq₀ (by linarith) hBpos.le).mp
    rw [hBSq]
    nlinarith [sq_nonneg (u + v)]
  have hSinh (x : ℝ) : x ^ 2 ≤ Real.sinh x ^ 2 := by
    by_cases hx : 0 ≤ x
    · exact (sq_le_sq₀ hx (Real.sinh_nonneg_iff.mpr hx)).mpr (Real.self_le_sinh_iff.mpr hx)
    · have h : 0 ≤ -x := neg_nonneg.mpr (le_of_not_ge hx)
      simpa only [Real.sinh_neg, neg_sq] using
        (sq_le_sq₀ h (Real.sinh_nonneg_iff.mpr h)).mpr (Real.self_le_sinh_iff.mpr h)
  have hC : 1 + d ^ 2 / 2 ≤ Real.cosh d := by
    rw [show d = 2 * (d / 2) by ring, Real.cosh_two_mul]
    nlinarith [Real.cosh_sq_sub_sinh_sq (d / 2),hSinh (d / 2)]
  have hAbs : |ell * u * (ell * v)| = ell ^ 2 * (-(u * v)) := by
    rw [show ell * u * (ell * v) = ell ^ 2 * (u * v) by ring,abs_mul,
      abs_of_nonneg (sq_nonneg ell),abs_of_nonpos hU]
  change |ell * u * (ell * v)| * ((d / ell) ^ 2 + 4 / ell ^ 2) ≤
    2 * (B * Real.cosh d - u * v - 1)
  rw [hAbs, div_pow]
  have hScale : ell ^ 2 * (-(u * v)) * (d ^ 2 / ell ^ 2 + 4 / ell ^ 2) =
      -(u * v) * (d ^ 2 + 4) := by field_simp [hEll.ne'] <;> ring
  rw [hScale]
  have hGrow : B * (1 + d ^ 2 / 2) ≤ B * Real.cosh d :=
    mul_le_mul_of_nonneg_left hC hBpos.le
  have hCoeff : -(u * v) * d ^ 2 ≤ B * d ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg d)
  nlinarith only [hB, hGrow, hCoeff]

end WP.V5.Spectral.SchulzeExact
