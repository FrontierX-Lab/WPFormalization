import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextBesselComparison

/-! Transport the signed row error through the second kernel by centering. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel

open PowerSeries
local notation "cf" => PowerSeries.coeff

variable {U E : PowerSeries ℝ} {n : ℕ}

theorem transport (c r : ℝ)
    (he : ∀ j ≤ n, (c - r) * cf j U ≤ cf j E ∧ cf j E ≤ (c + r) * cf j U) :
    |cf n (K 2 * E) - c * cf n (K 2 * U)| ≤ r * cf n (mk u * U) := by
  rw [cf_mul, cf_mul, cf_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  obtain ⟨hl,hu⟩ := he (n - i) (Nat.sub_le n i)
  have hx : |cf (n - i) E - c * cf (n - i) U| ≤ r * cf (n - i) U := by
    rw [abs_le]
    constructor <;> linarith
  rw [coeff_mk, mul_left_comm c, ← mul_sub, abs_mul, mul_left_comm r]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

theorem eta_bounds (hw : ∀ j ≤ n, 0 ≤ cf j (K 0 * U))
    (hu : ∀ j ≤ n, cf j U ≤ cf n U)
    (he : ∀ j ≤ n, -(1 / 15) * cf j U ≤ cf j E ∧ cf j E ≤ 0.16 * cf j U) :
    -0.45 * cf n (K 2 * U) ≤ cf n (K 2 * E) ∧
      cf n (K 2 * E) ≤ 0.55 * cf n (K 2 * U) := by
  have ht := transport (U := U) (E := E) (n := n) (0.14 / 3) (0.34 / 3) (by
    rw [show (0.14 : ℝ) / 3 - 0.34 / 3 = -(1 / 15) by norm_num,
      show (0.14 : ℝ) / 3 + 0.34 / 3 = 0.16 by norm_num]
    exact he)
  obtain ⟨hl,hh⟩ := abs_le.mp ht
  constructor <;> linarith [K_absolute hw hu, K_nonneg hw]

theorem eta_ratio (hw : ∀ j ≤ n, 0 ≤ cf j (K 0 * U))
    (hu : ∀ j ≤ n, cf j U ≤ cf n U)
    (he : ∀ j ≤ n, -(1 / 15) * cf j U ≤ cf j E ∧ cf j E ≤ 0.16 * cf j U) :
    -0.45 ≤ cf n (K 2 * E) / cf n (K 2 * U) ∧
      cf n (K 2 * E) / cf n (K 2 * U) ≤ 0.55 := by
  rcases (K_nonneg hw).eq_or_lt with hz | hp
  · rw [← hz, div_zero]
    norm_num
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  exact eta_bounds hw hu he

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel
