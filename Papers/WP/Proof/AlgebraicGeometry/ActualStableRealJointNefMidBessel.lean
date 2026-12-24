import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefMidRatDefs

/-! Recover the real Bessel coefficients from their rational recurrences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid

local notation "cf" => PowerSeries.coeff

theorem k_real (r n : ℕ) :
    cf n (Bessel.K r) = (k r n : ℝ) * (Real.pi ^ 2 / 2) ^ n := by
  rw [Bessel.K_coeff, k_eq]
  push_cast
  rw [← neg_one_mul (Real.pi ^ 2 / 2), mul_pow]
  ring

private theorem convolution_real {l n : ℕ} (hl : l ≤ n + 1)
    (a b : ℕ → ℚ) (f g : ℕ → ℝ)
    (hf : ∀ i, i < l → f i = (a i : ℝ) * (Real.pi ^ 2 / 2) ^ i)
    (hg : ∀ j, g j = (b j : ℝ) * (Real.pi ^ 2 / 2) ^ j) :
    (∑ i : Fin l, f i.val * g (n - i.val)) =
      ((∑ i : Fin l, a i.val * b (n - i.val) : ℚ) : ℝ) * (Real.pi ^ 2 / 2) ^ n := by
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : i.val ≤ n := Nat.le_of_lt_succ (i.isLt.trans_le hl)
  rw [hf i.val i.isLt, hg, mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hi]

theorem p_real (n : ℕ) :
    cf n (Bessel.P 1) = (p n : ℝ) * (Real.pi ^ 2 / 2) ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have he := congrArg (cf n) (Bessel.P_mul 1)
    rw [Bessel.cf_mul, Finset.sum_range_succ, Nat.sub_self, Bessel.K_zero, mul_one,
      ← Fin.sum_univ_eq_sum_range] at he
    have hs := convolution_real (Nat.le_succ n) p (k 1) (fun i => cf i (Bessel.P 1))
      (fun j => cf j (Bessel.K 1)) ih (k_real 1)
    rw [hs, show (1 : ℕ) + 1 = 2 by decide, k_real] at he
    rw [p_eq, Rat.cast_sub, sub_mul]
    exact eq_sub_of_add_eq' he

theorem t_real (x : ℚ) (n : ℕ) :
    Bessel.T (x : ℝ) n = (t x n : ℝ) * (Real.pi ^ 2 / 2) ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [Bessel.T_zero, t_zero, Rat.cast_one, pow_zero, mul_one]
    | succ n =>
      have hs := convolution_real (le_refl (n + 1)) (t x) p (Bessel.T (x : ℝ))
        (fun j => cf j (Bessel.P 1)) ih p_real
      rw [Bessel.T_step, ← Fin.sum_univ_eq_sum_range, hs, t_succ, Bessel.B, pow_succ]
      push_cast
      ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid
