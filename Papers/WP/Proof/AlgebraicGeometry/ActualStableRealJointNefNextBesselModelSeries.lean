import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextBesselDelta

/-! A finite recurrence for the comparison family, with its additive convolution law. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel

open PowerSeries
local notation "cf" => PowerSeries.coeff

def T (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => B * p / ((n : ℝ) + 1) *
      ∑ i : Fin (n + 1), T p i.val * cf (n - i.val) (P 1)
termination_by n => n
decreasing_by exact i.isLt

theorem T_zero (p : ℝ) : T p 0 = 1 := by rw [T]

theorem T_step (p : ℝ) (n : ℕ) :
    T p (n + 1) = B * p / ((n : ℝ) + 1) *
      ∑ j ∈ Finset.range (n + 1), T p j * cf (n - j) (P 1) := by
  rw [T, ← Fin.sum_univ_eq_sum_range]

theorem T_deriv (p : ℝ) :
    derivative (mk (T p)) = C (B * p) * (mk (T p) * P 1) := by
  ext n
  rw [coeff_derivative, coeff_mk, T_step, coeff_C_mul, cf_mul]
  simp only [coeff_mk]
  field_simp

theorem T_unique (p : ℝ) (F : PowerSeries ℝ) (h₀ : cf 0 F = 1)
    (hf : derivative F = C (B * p) * (F * P 1)) :
    F = mk (T p) := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [h₀, coeff_mk, T_zero]
    | succ n =>
      apply mul_right_cancel₀ (show (n : ℝ) + 1 ≠ 0 by positivity)
      rw [← coeff_derivative, ← coeff_derivative, hf, T_deriv, coeff_C_mul, coeff_C_mul,
        cf_mul, cf_mul]
      refine congrArg (B * p * ·) (Finset.sum_congr rfl fun i hi => ?_)
      rw [ih i (Finset.mem_range.mp hi)]

theorem T_mul (p q : ℝ) : mk (T p) * mk (T q) = mk (T (p + q)) := by
  apply T_unique
  · rw [cf_mul]
    simp [T_zero]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, T_deriv, T_deriv,
    mul_add B, map_add]
  ring

theorem T_conv (p q : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), T p j * T q (n - j)) = T (p + q) n := by
  have he := congrArg (cf n) (T_mul p q)
  simpa only [cf_mul, coeff_mk] using he

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Bessel
