import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleExactSpectralModes
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevOrderedHamiltonian

/-! Uniform rates for the three literal original inputs to the spectral saddle comparison. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter PainleveKapaevActual

/-- The original scalar, its derivative and the Hamiltonian discriminant error have fixed rates. -/
theorem exists_actualSaddleSpectralData_uniform_rates :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a : ℝ in atTop,
      let x := -6 * (a : ℂ) ^ 2
      x ∈ actualKapaevRegularSet 0 ∧
      ‖actualKapaevY 0 x - a‖ ≤ C / a ^ 4 ∧
      ‖deriv (actualKapaevY 0) x‖ ≤ C / a ∧
      ‖saddleSpectralDiscriminantError 0 a‖ ≤ C / a ^ 2 := by
  obtain ⟨A, hA, hY⟩ := actualKapaevY_negative_ray_bound
  obtain ⟨B, hB, hV⟩ := actualKapaevY_negative_ray_derivative_bound
  obtain ⟨K, hK, hH⟩ := exists_actualKapaevOrdered_H_bare_bound
  let r := Real.rpow 6 (-1 / 5 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  let D := A * (6 * r)⁻¹ ^ 2
  let C := D + B + 2 * K
  have hD : 0 ≤ D := by unfold D; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [hY, hV, hH, eventually_gt_atTop (0 : ℝ)] with a hYa hva hHa ha
  let x := -6 * (a : ℂ) ^ 2
  have hD' : ‖actualKapaevY 0 x - a‖ ≤ D / a ^ 4 := by
    refine hYa.2.trans_eq ?_
    change A * (6 * r * a ^ 2) ^ (-2 : ℝ) = _
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_two]
    unfold D
    field_simp [hr.ne', ha.ne']
  have hV' : ‖deriv (actualKapaevY 0) x‖ ≤ B / a := by simpa only [div_eq_mul_inv] using hva
  have hE : ‖saddleSpectralDiscriminantError 0 a‖ ≤ (2 * K) / a ^ 2 := by
    rw [saddleSpectralDiscriminantError, norm_mul, Complex.norm_two, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hHa.1 (by norm_num)
  refine ⟨hYa.1, hD'.trans ?_, hV'.trans ?_, hE.trans ?_⟩
  · apply div_le_div_of_nonneg_right _ (by positivity)
    dsimp [C]
    linarith
  · apply div_le_div_of_nonneg_right _ ha.le
    dsimp [C]
    linarith
  · apply div_le_div_of_nonneg_right _ (by positivity)
    dsimp [C]
    linarith

end WP.Analysis.PainleveKapaevSaddleActual
