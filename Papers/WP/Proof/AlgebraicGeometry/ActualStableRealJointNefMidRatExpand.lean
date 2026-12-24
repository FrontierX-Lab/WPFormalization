import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefMidRatExpandP

/-! Transfer the natural coefficient recurrence to the rational comparison family. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid

private theorem rational_step {x s n d y : ℚ} (hn : 0 < n + 1)
    (he : 4500 * (n + 1) * y = d * x * s) :
    1 / 5 * (x / 900) / (n + 1) * s * d = y := by
  field_simp
  linarith only [he]

theorem t_scaled (x n : ℕ) (h : good x n) (hn : n ≤ 64) :
    t ((x : ℚ) / 900) n * (D : ℚ) ^ n = (tn x n : ℚ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [t_zero, pow_zero, one_mul, tn_zero, Nat.cast_one]
    | succ n =>
      have hs : (∑ i : Fin (n + 1), t ((x : ℚ) / 900) i.val * p (n - i.val)) *
          (D : ℚ) ^ n = ((∑ i : Fin (n + 1), tn x i.val * pn (n - i.val) : ℕ) : ℚ) := by
        rw [Finset.sum_mul, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hd : (D : ℚ) ^ n = (D : ℚ) ^ i.val * (D : ℚ) ^ (n - i.val) := by
          rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]
        rw [hd, mul_mul_mul_comm, ih _ i.isLt (h.mono i.isLt.le) (by omega),
          p_scaled _ (by omega), Nat.cast_mul]
      have he := congrArg (Nat.cast : ℕ → ℚ) (Htn x n h)
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at he
      rw [t_succ, pow_succ, ← mul_assoc, mul_assoc _ _ ((D : ℚ) ^ n), hs]
      exact rational_step (by positivity) he

theorem t_eq_nat (x n : ℕ) (h : good x n) (hn : n ≤ 64) :
    t ((x : ℚ) / 900) n = (tn x n : ℚ) / (D : ℚ) ^ n := by
  have hd : (D : ℚ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by decide)
  exact (eq_div_iff (pow_ne_zero _ hd)).mpr (t_scaled x n h hn)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid
