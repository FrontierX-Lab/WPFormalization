import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextBesselModelComparison

/-! Uniform row bound and the separately relaxed last coefficient. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel

open PowerSeries
local notation "cf" => PowerSeries.coeff

variable {g n : ℕ} {U : PowerSeries ℝ}

theorem U_step {p : ℝ}
    (h : ∀ j ≤ n, (2 * (g : ℝ) - 1) * cf j U + cf j (deltaSeries g U) ≤ p * cf j U) :
    cf n (derivative U) ≤ B * p * cf n (P 1 * U) := by
  have hl : cf n (P 1 * (C (2 * (g : ℝ) - 1) * U + deltaSeries g U)) ≤
      cf n (P 1 * (C p * U)) := by
    apply compare_P
    intro j hj
    rw [map_add, coeff_C_mul, coeff_C_mul]
    exact h j hj
  rw [mul_left_comm (P 1) _ U, coeff_C_mul] at hl
  rw [U_equation g, mul_assoc, coeff_C_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hl B_pos.le

theorem U_upper (hg : 2 ≤ g)
    (he : ∀ j < n, cf j (deltaSeries g U) ≤ 0.23 * cf j U) :
    cf n U ≤ cf 0 U * T (2 * (g : ℝ) - 0.77) n := by
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  apply upper_model (by linarith)
  intro j hj
  apply U_step (g := g)
  intro i hi
  linarith [he _ (hi.trans_lt hj)]

theorem U_end (hg : 2 ≤ g) (hu : ∀ j ≤ n, 0 ≤ cf j U)
    (he : ∀ j < n, cf j (deltaSeries g U) ≤ 0.23 * cf j U)
    (hf : cf n (deltaSeries g U) ≤ 2 / 3 * cf n U) :
    cf (n + 1) U ≤ 3 * cf 0 U * T (2 * (g : ℝ) - 0.77) (n + 1) := by
  let p := 2 * (g : ℝ) - 0.77
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hp : 0 ≤ p := by unfold p; linarith
  let V := C (cf 0 U) * mk (T p)
  have hl : cf n (P 1 * U) ≤ cf n (P 1 * V) := by
    apply compare_P
    intro j hj
    unfold V
    rw [coeff_C_mul, coeff_mk]
    exact U_upper hg (fun _ hx => he _ (hx.trans_le hj))
  have hs : cf n (derivative U) ≤ B * (3 * p) * cf n (P 1 * U) := by
    apply U_step (g := g)
    intro j hj
    have hj' : cf j (deltaSeries g U) ≤ 2 / 3 * cf j U := by
      rcases hj.eq_or_lt with rfl|hj
      · exact hf
      linarith [he _ hj, hu _ hj.le]
    unfold p
    nlinarith [hu j hj]
  have ht := hs.trans (mul_le_mul_of_nonneg_left hl (mul_nonneg B_pos.le (by positivity)))
  have hh : cf n (derivative U) ≤ 3 * cf n (derivative V) := by
    unfold V
    rw [model_deriv]
    dsimp only [V] at ht
    linarith
  rw [coeff_derivative, coeff_derivative] at hh
  unfold V at hh
  rw [coeff_C_mul, coeff_mk] at hh
  apply le_of_mul_le_mul_right _ (show 0 < (n : ℝ) + 1 by positivity)
  unfold p at hh
  linarith

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel
