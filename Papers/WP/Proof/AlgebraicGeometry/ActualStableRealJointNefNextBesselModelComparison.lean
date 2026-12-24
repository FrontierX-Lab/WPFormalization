import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextBesselModel

/-! Comparison by a first-order coefficient inequality through any finite degree. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel

open PowerSeries
local notation "cf" => PowerSeries.coeff

variable {p : ℝ} {n : ℕ} {U V : PowerSeries ℝ}

theorem compare_P (hle : ∀ j ≤ n, cf j U ≤ cf j V) :
    cf n (P 1 * U) ≤ cf n (P 1 * V) := by
  rw [cf_mul, cf_mul]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hle _ (Nat.sub_le n _)) (P_nonneg _ _)

theorem compare_deriv (hp : 0 ≤ p) (h₀ : cf 0 U ≤ cf 0 V)
    (hu : ∀ j < n, cf j (derivative U) ≤ B * p * cf j (P 1 * U))
    (hv : ∀ j < n, B * p * cf j (P 1 * V) ≤ cf j (derivative V)) :
    cf n U ≤ cf n V := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact h₀
    | succ n =>
      apply le_of_mul_le_mul_right _ (show 0 < (n : ℝ) + 1 by positivity)
      rw [← coeff_derivative, ← coeff_derivative]
      refine (hu n (Nat.lt_succ_self n)).trans (le_trans ?_ (hv n (Nat.lt_succ_self n)))
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg B_pos.le hp)
      exact compare_P (fun i hi => ih i (by omega)
        (fun _ hk => hu _ (by omega)) (fun _ hk => hv _ (by omega)))

theorem model_deriv (p c : ℝ) (n : ℕ) :
    cf n (derivative (C c * mk (T p))) = B * p * cf n (P 1 * (C c * mk (T p))) := by
  rw [coeff_derivative, coeff_C_mul, mul_assoc, ← coeff_derivative, T_deriv, coeff_C_mul,
    mul_left_comm (P 1), coeff_C_mul, mul_comm (P 1)]
  ring

theorem upper_model (hp : 0 ≤ p)
    (hu : ∀ j < n, cf j (derivative U) ≤ B * p * cf j (P 1 * U)) :
    cf n U ≤ cf 0 U * T p n := by
  have h := compare_deriv (U := U) (V := C (cf 0 U) * mk (T p)) hp
    (by rw [coeff_C_mul, coeff_mk, T_zero, mul_one]) hu
    (fun j _ => (model_deriv p _ j).ge)
  simpa only [coeff_C_mul, coeff_mk] using h

theorem lower_model (hp : 0 ≤ p)
    (hu : ∀ j < n, B * p * cf j (P 1 * U) ≤ cf j (derivative U)) :
    cf 0 U * T p n ≤ cf n U := by
  have h := compare_deriv (U := C (cf 0 U) * mk (T p)) (V := U) hp
    (by rw [coeff_C_mul, coeff_mk, T_zero, mul_one])
    (fun j _ => (model_deriv p _ j).le) hu
  simpa only [coeff_C_mul, coeff_mk] using h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel
