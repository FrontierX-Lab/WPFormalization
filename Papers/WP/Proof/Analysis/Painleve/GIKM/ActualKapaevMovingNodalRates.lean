import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMovingNodalLimit

/-! Quantitative coefficients of the original nodal equation in its coupled deformation time. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix PainleveKapaevActual
open scoped Topology Matrix.Norms.Elementwise

/-- After changing the time variable to the tenth power, the reduced error in the scalar mode. -/
def actualNodalScalarError (b : ℂ) : ℂ :=
  actualKapaevY 0 (nodalDeformationPath b) / b ^ 4 - 1

/-- The normalized diagonal error of the original coupled equation. -/
def actualNodalDiagonalError (p b : ℂ) : ℂ :=
  (4 * p / 10) * (deriv (actualKapaevY 0) (nodalDeformationPath b) / b ^ 6) + (1 / 10) / b ^ 10

/-- In the moving frame the diagonal and off-diagonal terms keep their exact separate sizes. -/
theorem actualMovingNodal_normalized_error_entries (p : ℂ) {b : ℂ} (hb : b ≠ 0) :
    let e := actualNodalScalarError b
    let d := actualNodalDiagonalError p b
    (10 * b ^ 9)⁻¹ • actualMovingNodalCoefficient 0 p b - movingNodalLeadingCoefficient p =
      !![-d, ((8 * p ^ 2 + 8 * p * (e + 2) - 96) / 10) * e;
        (-(8 * p / 10)) * e, d] := by
  rw [actualMovingNodalCoefficient_entries 0 p hb, movingNodalLeadingCoefficient_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [actualNodalScalarError, actualNodalDiagonalError, Matrix.smul_apply, smul_eq_mul] <;>
    field_simp [hb] <;> ring

private theorem nodalDeformationPath_real (b : ℝ) :
    nodalDeformationPath (b : ℂ) = -6 * ((b ^ 4 : ℝ) : ℂ) ^ 2 := by
  unfold nodalDeformationPath
  rw [ofReal_pow, ← pow_mul]

/-- The scalar error is inverse-square in the exact time variable `b ^ 10`. -/
theorem actualNodalScalarError_real_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ b : ℝ in atTop, ‖actualNodalScalarError (b : ℂ)‖ ≤ C / b ^ 20 := by
  obtain ⟨C, hC, hB⟩ := actualKapaevY_negative_ray_bound
  let r := Real.rpow 6 (-1 / 5 : ℝ)
  let D := C * (6 * r)⁻¹ ^ 2
  have hRadius : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hD : 0 < D := mul_pos hC (sq_pos_of_pos (inv_pos.mpr (mul_pos (by norm_num) hRadius)))
  refine ⟨D, hD, ?_⟩
  have ht : Tendsto (fun b : ℝ => b ^ 4) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [ht.eventually hB, eventually_gt_atTop (0 : ℝ)] with b hb hb₀
  have hb' : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb₀.ne'
  have hB' : ‖actualKapaevY 0 (nodalDeformationPath (b : ℂ)) - (b : ℂ) ^ 4‖ ≤ D / b ^ 16 := by
    rw [nodalDeformationPath_real, ← ofReal_pow b 4]
    refine hb.2.trans_eq ?_
    change C * (6 * r * (b ^ 4) ^ 2) ^ (-2 : ℝ) = _
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_two]
    unfold D
    field_simp [hRadius.ne', hb₀.ne']
  rw [actualNodalScalarError, show actualKapaevY 0 (nodalDeformationPath (b : ℂ)) / (b : ℂ) ^ 4 - 1 =
    (actualKapaevY 0 (nodalDeformationPath (b : ℂ)) - (b : ℂ) ^ 4) / (b : ℂ) ^ 4 by
      field_simp [hb']]
  rw [norm_div, norm_pow, norm_real, Real.norm_of_nonneg hb₀.le]
  refine (div_le_div_of_nonneg_right hB' (pow_nonneg hb₀.le _)).trans_eq ?_
  rw [div_div, ← pow_add]

/-- The exact diagonal error is inverse-linear in the coupled time variable. -/
theorem actualNodalDiagonalError_real_bound (p : ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ b : ℝ in atTop, ‖actualNodalDiagonalError p (b : ℂ)‖ ≤ C / b ^ 10 := by
  obtain ⟨C, hC, hB⟩ := actualKapaevY_negative_ray_derivative_bound
  let K := ‖4 * p / 10‖ * C + (1 / 10 : ℝ)
  refine ⟨K, by unfold K; positivity, ?_⟩
  have ht : Tendsto (fun b : ℝ => b ^ 4) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [ht.eventually hB, eventually_gt_atTop (0 : ℝ)] with b hb hb₀
  have hDeriv : ‖deriv (actualKapaevY 0) (nodalDeformationPath (b : ℂ))‖ ≤ C / b ^ 4 := by
    rw [nodalDeformationPath_real, div_eq_mul_inv]
    exact hb
  have hNorm : ‖(b : ℂ)‖ = b := by rw [norm_real, Real.norm_of_nonneg hb₀.le]
  unfold actualNodalDiagonalError
  refine (norm_add_le _ _).trans ?_
  have hPow (k : ℕ) : ‖(b : ℂ) ^ k‖ = b ^ k := by rw [norm_pow, hNorm]
  rw [norm_mul, norm_div (deriv (actualKapaevY 0) (nodalDeformationPath (b : ℂ))),
    norm_div (1 / 10 : ℂ), hPow 6, hPow 10,
    show ‖(1 / 10 : ℂ)‖ = (1 / 10 : ℝ) by norm_num [norm_div]]
  have hTail : C / b ^ 4 / b ^ 6 = C / b ^ 10 := by rw [div_div, ← pow_add]
  calc
    _ ≤ ‖4 * p / 10‖ * (C / b ^ 4 / b ^ 6) + (1 / 10 : ℝ) / b ^ 10 :=
      add_le_add_left (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hDeriv (pow_nonneg hb₀.le _)) (norm_nonneg _)) _
    _ = K / b ^ 10 := by rw [hTail, ← mul_div_assoc, ← add_div]

end WP.Analysis.PainleveKapaevSaddleActual
