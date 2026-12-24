import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleExactModesDerivative

/-! Quantitative readouts of the diagonal cancellation in the original spectral equation. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Matrix PainleveInfinityActual PainleveKapaevActual

/-- The model logarithmic derivative is the sum of the two simple inverse distances. -/
theorem saddleSpectralModel_deriv_div (a : ℝ) {z : ℂ}
    (hz : z + 2 * (a : ℂ) ∈ slitPlane) (ha : z - (a : ℂ) ≠ 0) :
    deriv (saddleSpectralModelEigenvalue a) z / saddleSpectralModelEigenvalue a z =
      (z - a)⁻¹ + (2 * (z + 2 * (a : ℂ)))⁻¹ := by
  let u := branchRoot (z + 2 * (a : ℂ))
  have hu : u ≠ 0 := branchRoot_ne_zero (slitPlane_ne_zero hz)
  have hu2 : u ^ 2 = z + 2 * (a : ℂ) := branchRoot_sq _
  rw [(saddleSpectralModelEigenvalue_hasDerivAt a hz).deriv]
  change (2 * u + (z - a) / u) / (2 * (z - a) * u) = (z - a)⁻¹ + (2 * (z + 2 * (a : ℂ)))⁻¹
  rw [← hu2]
  field_simp [hu, ha]

/-- The diagonal derivative loses the leading inverse-distance term. -/
theorem norm_saddleExactModeLogScaleDerivative_le (k : ℤ) (a : ℝ) {z : ℂ}
    (ha : z - (a : ℂ) ≠ 0) (hy : z - actualKapaevY k (-6 * (a : ℂ) ^ 2) ≠ 0) :
    let x := -6 * (a : ℂ) ^ 2
    let d := saddleSpectralModelEigenvalue a
    let e := saddleSpectralDiscriminantError k a
    ‖saddleExactModeLogScaleDerivative k a z‖ ≤
      ‖actualKapaevY k x - a‖ / (‖z - a‖ * ‖z - actualKapaevY k x‖) +
        ‖e‖ * ‖deriv d z‖ / (‖d z‖ ^ 3 * ‖1 + e / (d z) ^ 2‖) := by
  let x := -6 * (a : ℂ) ^ 2
  let y := actualKapaevY k x
  let d := saddleSpectralModelEigenvalue a
  let e := saddleSpectralDiscriminantError k a
  have hy' : z - y ≠ 0 := hy
  have hEq : (z - (a : ℂ))⁻¹ - (z - y)⁻¹ = ((a : ℂ) - y) / ((z - a) * (z - y)) := by
    field_simp [ha, hy']
    ring
  change ‖(z - a)⁻¹ - (z - y)⁻¹ - e * deriv d z / (d z ^ 3 * (1 + e / d z ^ 2))‖ ≤ _
  rw [hEq]
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_div, norm_mul, norm_sub_rev (a : ℂ) y, norm_div, norm_mul, norm_mul, norm_pow]

/-- The original shear term has one further inverse square root. -/
theorem norm_saddleExactModeLogShearDerivative (k : ℤ) (a : ℝ) (z : ℂ) :
    let x := -6 * (a : ℂ) ^ 2
    ‖saddleExactModeLogShearDerivative k a z‖ =
      ‖deriv (actualKapaevY k) x‖ / (2 * ‖z - actualKapaevY k x‖ ^ 2) /
        (‖saddleExactModeRelativeScale k a z‖ * ‖branchRoot (z + 2 * a)‖) := by
  unfold saddleExactModeLogShearDerivative
  rw [norm_div, norm_div, norm_mul, norm_mul, Complex.norm_two, norm_pow]

/-- A diagonal entry in the exact basis contains only the two small triangular-gauge terms. -/
theorem norm_saddleExactModeLogDerivative_diag_le (k : ℤ) (a : ℝ) (z : ℂ) (i : Fin 2) :
    ‖saddleExactModeLogDerivative k a z i i‖ ≤
      (‖saddleExactModeLogScaleDerivative k a z‖ + ‖saddleExactModeLogShearDerivative k a z‖) / 2 := by
  fin_cases i
  · simpa [saddleExactModeLogDerivative, sigma1, norm_div, Complex.norm_two] using
      div_le_div_of_nonneg_right (norm_add_le (saddleExactModeLogScaleDerivative k a z)
        (saddleExactModeLogShearDerivative k a z)) (by norm_num : 0 ≤ (2 : ℝ))
  · simpa [saddleExactModeLogDerivative, sigma1, norm_div, Complex.norm_two] using
      div_le_div_of_nonneg_right (norm_sub_le (saddleExactModeLogScaleDerivative k a z)
        (saddleExactModeLogShearDerivative k a z)) (by norm_num : 0 ≤ (2 : ℝ))

end WP.Analysis.PainleveKapaevSaddleActual
