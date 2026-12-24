import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefMidRatSpec

/-! Recover the signed rational kernel and quotient from their natural number tables. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid

open WP.External WP.Analysis.DifferentialPolynomials

theorem k_scaled (r n : ℕ) (hr : 1 ≤ r) (hu : r ≤ 2) (hn : n ≤ 64) :
    k r n * (D : ℚ) ^ n = (-1 : ℚ) ^ n * kn r n := by
  have he := congrArg (Nat.cast : ℕ → ℚ) (Hkn r n hr hu hn)
  push_cast at he
  have ho : (oddFactorial (r + n) : ℚ) ≠ 0 := by
    exact_mod_cast oddFactorial_ne_zero (r + n)
  have hf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [k_eq, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hf ho)]
  rw [mul_assoc ((-1 : ℚ) ^ n) (kn r n : ℚ), he]
  ring

private theorem parity_split (n a : ℕ) :
    (-1 : ℚ) ^ n * a =
      ((if n % 2 = 0 then a else 0 : ℕ) : ℚ) -
        ((if n % 2 = 0 then 0 else a : ℕ) : ℚ) := by
  by_cases he : n % 2 = 0
  · rw [ite_eq_left he, ite_eq_left he, show n = 2 * (n / 2) by omega, pow_mul]
    norm_num
  rw [ite_eq_right he, ite_eq_right he, show n = 2 * (n / 2) + 1 by omega, pow_succ, pow_mul]
  norm_num

theorem p_scaled (n : ℕ) (hn : n ≤ 64) : p n * (D : ℚ) ^ n = (pn n : ℚ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hs (i : Fin n) :
        p i.val * k 1 (n - i.val) * (D : ℚ) ^ n =
          ((if (n - i.val) % 2 = 0 then pn i.val * kn 1 (n - i.val) else 0 : ℕ) : ℚ) -
          ((if (n - i.val) % 2 = 0 then 0 else pn i.val * kn 1 (n - i.val) : ℕ) : ℚ) := by
      have hd : (D : ℚ) ^ n = (D : ℚ) ^ i.val * (D : ℚ) ^ (n - i.val) := by
        rw [← pow_add, Nat.add_sub_of_le i.isLt.le]
      rw [hd, mul_mul_mul_comm, ih _ i.isLt (by omega),
        k_scaled 1 _ le_rfl (by decide) (by omega), ← parity_split, Nat.cast_mul]
      ring
    have he := congrArg (Nat.cast : ℕ → ℚ) (Hpn n hn)
    simp only [Nat.cast_add] at he
    rw [p_eq, sub_mul, k_scaled 2 n (by decide) le_rfl hn, parity_split, Finset.sum_mul,
      Finset.sum_congr rfl (fun i _ => hs i), Finset.sum_sub_distrib,
      ← Nat.cast_sum, ← Nat.cast_sum]
    linarith only [he]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid
