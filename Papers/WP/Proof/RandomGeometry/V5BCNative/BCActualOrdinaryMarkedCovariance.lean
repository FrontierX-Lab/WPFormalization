import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedGaussianCharacter

/-! The exact two-dimensional covariance of the original marked
increment, including its strictly positive determinant. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory

namespace WP.V5.Brownian.BC.OrdinaryOffspring

/-- The cross covariance of the two actual marked increments, obtained
by polarization of their true centered quadratic form. -/
def actualBCMarkedCrossCovariance : ℝ :=
  (actualBCMarkedProjectionVariance (1, 1) - actualBCMarkedProjectionVariance (1, 0) -
    actualBCMarkedProjectionVariance (0, 1)) / 2

/-- The true quadratic form has the covariance coefficients of the two
actual increment coordinates. -/
theorem actualBCMarkedProjectionVariance_quadratic (r s : ℝ) :
    actualBCMarkedProjectionVariance (r, s) =
      actualBCMarkedProjectionVariance (1, 0) * r^2 +
        2 * actualBCMarkedCrossCovariance * r * s +
        actualBCMarkedProjectionVariance (0, 1) * s^2 := by
  let μ := actualBCMarkedOffspring
  let Q (u : ℝ × ℝ) (m : ℕ × ℕ) := (actualBCMarkedCenteredProjection u m)^2
  have hI (u : ℝ × ℝ) : Integrable (Q u) μ := by
    convert actualBCMarkedOffspring_affine_sq_integrable u.1 u.2
      (u.2 * actualBCMarkedRedMean) using 1
    funext m
    unfold Q actualBCMarkedCenteredProjection
    ring
  have hExpand (m : ℕ × ℕ) : Q (r, s) m = (r^2 - r * s) * Q (1, 0) m +
      (s^2 - r * s) * Q (0, 1) m + r * s * Q (1, 1) m := by
    unfold Q actualBCMarkedCenteredProjection
    simp only [one_mul, zero_mul, add_zero, zero_add]
    ring
  have hEq : (∫ m, Q (r, s) m ∂μ) =
      (r^2 - r * s) * (∫ m, Q (1, 0) m ∂μ) +
        (s^2 - r * s) * (∫ m, Q (0, 1) m ∂μ) + r * s * (∫ m, Q (1, 1) m ∂μ) := by
    let f : ℕ × ℕ → ℝ := fun m => (r^2 - r * s) * Q (1, 0) m
    let g : ℕ × ℕ → ℝ := fun m => (s^2 - r * s) * Q (0, 1) m
    let h : ℕ × ℕ → ℝ := fun m => r * s * Q (1, 1) m
    have hf : Integrable f μ := (hI (1, 0)).const_mul _
    have hg : Integrable g μ := (hI (0, 1)).const_mul _
    have hh : Integrable h μ := (hI (1, 1)).const_mul _
    have hFn : Q (r, s) = (f + g) + h := funext hExpand
    change (∫ m, Q (r, s) m ∂μ) = _
    rw [hFn]
    calc
      (∫ m, ((f + g) + h) m ∂μ) =
          (∫ m, (f + g) m ∂μ) + (∫ m, h m ∂μ) := integral_add (hf.add hg) hh
      _ = (∫ m, f m ∂μ) + (∫ m, g m ∂μ) + (∫ m, h m ∂μ) :=
        congrArg (fun v : ℝ => v + ∫ m, h m ∂μ) (integral_add hf hg)
      _ = _ := by simp only [f, g, h, integral_const_mul]
  change actualBCMarkedProjectionVariance (r, s) = _
  change actualBCMarkedProjectionVariance (r, s) =
      (r^2 - r * s) * actualBCMarkedProjectionVariance (1, 0) +
        (s^2 - r * s) * actualBCMarkedProjectionVariance (0, 1) +
          r * s * actualBCMarkedProjectionVariance (1, 1) at hEq
  rw [hEq, actualBCMarkedCrossCovariance]
  ring

/-- The determinant of the actual centered marked covariance. -/
def actualBCMarkedCovarianceDeterminant : ℝ :=
  actualBCMarkedProjectionVariance (1, 0) * actualBCMarkedProjectionVariance (0, 1) -
    actualBCMarkedCrossCovariance^2

/-- The original covariance determinant is strictly positive. -/
theorem actualBCMarkedCovarianceDeterminant_pos : 0 < actualBCMarkedCovarianceDeterminant := by
  let A := actualBCMarkedProjectionVariance (1, 0)
  let B := actualBCMarkedCrossCovariance
  let C := actualBCMarkedProjectionVariance (0, 1)
  have hA : 0 < A := actualBCMarkedProjectionVariance_pos _ (Or.inl one_ne_zero)
  have hQ := actualBCMarkedProjectionVariance_pos (-B / A, 1) (Or.inr one_ne_zero)
  rw [actualBCMarkedProjectionVariance_quadratic] at hQ
  change 0 < A * (-B / A)^2 + 2 * B * (-B / A) * 1 + C * 1^2 at hQ
  have hEq : A * (-B / A)^2 + 2 * B * (-B / A) * 1 + C * 1^2 =
      (A * C - B^2) / A := by
    field_simp [hA.ne']
    ring
  rw [hEq, lt_div_iff₀ hA, zero_mul] at hQ
  exact hQ

/-- Completing the square in the true marked covariance uses the exact
positive Schur complement of the first increment variance. -/
theorem actualBCMarkedProjectionVariance_complete_sq (r s : ℝ) :
    actualBCMarkedProjectionVariance (r, s) =
      actualBCMarkedProjectionVariance (1, 0) *
        (r + actualBCMarkedCrossCovariance / actualBCMarkedProjectionVariance (1, 0) * s)^2 +
      (actualBCMarkedCovarianceDeterminant / actualBCMarkedProjectionVariance (1, 0)) * s^2 := by
  have hA := actualBCMarkedProjectionVariance_pos (1, 0) (Or.inl one_ne_zero)
  rw [actualBCMarkedProjectionVariance_quadratic, actualBCMarkedCovarianceDeterminant]
  field_simp [hA.ne']
  ring

end WP.V5.Brownian.BC.OrdinaryOffspring
