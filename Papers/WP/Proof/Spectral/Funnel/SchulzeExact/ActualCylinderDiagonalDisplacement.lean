import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PinchingCylinderDiagonal
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.CylinderOppositeSideDisplacement
import Papers.WP.Proof.Geometry.HyperbolicAxis
import Papers.WP.Proof.Spectral.Funnel.PingPong.ParabolicComplexAction

/-! The diagonal displacement formula is for the actual normalized deck
translations on the physical hyperbolic plane, through both cusp limits. -/

noncomputable section
set_option autoImplicit false

open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar WP.V5.Spectral.FunnelPingPongProof

/-- The positive waist model uses the exact physical signed area
coordinate `a = ell * sinh r` and the actual n-th deck translate. -/
theorem actual_axial_repetition_diagonal_displacement
    (ell r x : ℝ) (hEll : 0 < ell) (n : ℤ) :
    let z := fermiPoint r x
    2 * (Real.cosh (dist z (diagonal ((n : ℝ) * ell) • z)) - 1) =
      pinchingCylinderDiagonalDisplacement ell (ell * Real.sinh r) n := by
  dsimp only
  let t := (n : ℝ) * ell
  change 2 * (Real.cosh (dist (fermiPoint r x) (diagonal t • fermiPoint r x)) - 1) = _
  rw [diagonal_smul, ← fermiPoint_shift, fermi_cosh_distance_of_coordinates,
    show x - (x + t) = -t by ring, Real.cosh_neg,
    pinchingCylinderDiagonalDisplacement_pos_waist _ _ _ hEll.ne']
  have hCosh : Real.cosh r ^ 2 = 1 + Real.sinh r ^ 2 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq r]
  have hDouble : Real.cosh t = 1 + 2 * Real.sinh (t / 2) ^ 2 := by
    have h := Real.cosh_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h
    nlinarith [Real.cosh_sq_sub_sinh_sq (t / 2)]
  rw [hDouble]
  change 2 * (Real.cosh r * Real.cosh r * (1 + 2 * Real.sinh (t / 2) ^ 2) -
      Real.sinh r * Real.sinh r - 1) =
    4 * (ell ^ 2 + (ell * Real.sinh r) ^ 2) * (Real.sinh (t / 2) / ell) ^ 2
  calc
    _ = 4 * Real.cosh r ^ 2 * Real.sinh (t / 2) ^ 2 := by
      rw [← sq, ← sq, hCosh]
      ring
    _ = _ := by
      rw [hCosh]
      field_simp [hEll.ne']

/-- The zero-waist value is the exact distance to the corresponding
nonzero-width parabolic deck translate at physical height `1 / |a|`. -/
theorem actual_parabolic_repetition_diagonal_displacement
    (a x : ℝ) (ha : a ≠ 0) (n : ℤ) :
    let z : ℍ := ⟨⟨x, |a|⁻¹⟩, inv_pos.mpr (abs_pos.mpr ha)⟩
    2 * (Real.cosh (dist z (parabolicA (n : ℝ) • z)) - 1) =
      pinchingCylinderDiagonalDisplacement 0 a n := by
  dsimp only
  let z : ℍ := ⟨⟨x, |a|⁻¹⟩, inv_pos.mpr (abs_pos.mpr ha)⟩
  have hRe : (parabolicA (n : ℝ) • z).re = x + (n : ℝ) := by
    change (parabolicA (n : ℝ) • z).re = z.re + (n : ℝ)
    simpa only [Complex.add_re,Complex.ofReal_re,UpperHalfPlane.coe_re] using
      congrArg Complex.re (parabolicA_coe_smul (n : ℝ) z)
  have hIm : (parabolicA (n : ℝ) • z).im = |a|⁻¹ := by
    change (parabolicA (n : ℝ) • z).im = z.im
    simpa only [Complex.add_im,Complex.ofReal_im,add_zero,UpperHalfPlane.coe_im] using
      congrArg Complex.im (parabolicA_coe_smul (n : ℝ) z)
  change 2 * (Real.cosh (dist z (parabolicA (n : ℝ) • z)) - 1) =
    pinchingCylinderDiagonalDisplacement 0 a n
  rw [UpperHalfPlane.cosh_dist', hRe, hIm, pinchingCylinderDiagonalDisplacement_zero]
  change 2 * (((x - (x + (n : ℝ))) ^ 2 + (|a|⁻¹ : ℝ) ^ 2 + (|a|⁻¹ : ℝ) ^ 2) /
    (2 * |a|⁻¹ * |a|⁻¹) - 1) = (a * (n : ℝ)) ^ 2
  have hAbs : |a| ≠ 0 := abs_ne_zero.mpr ha
  rw [mul_pow, ← sq_abs a]
  field_simp [hAbs] <;> ring

end WP.V5.Spectral.SchulzeExact
