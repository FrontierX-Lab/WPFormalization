import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextShiftedOrder

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

/-- A shift of the input sequence turns the adjacent determinant into
the order comparison for the rational convolution. -/
theorem forward_log_concave {W : ℕ → ℝ} {m : ℕ}
    (hp : ∀ i ≤ m + 2, 0 < W i)
    (hl : ∀ i ≤ m, W (i + 2) * W i ≤ W (i + 1) ^ 2) :
    forwardRow W (m + 2) * forwardRow W m ≤ forwardRow W (m + 1) ^ 2 := by
  let X := fun j : ℕ => if j = 0 then (0 : ℝ) else -W (j - 1)
  have hx (j) : forwardRow X (j + 1) = -forwardRow W j := by
    unfold forwardRow
    rw [Finset.sum_range_succ']
    simp [X, Finset.sum_neg_distrib]
  have he (j : ℕ) (hj : j ≤ m + 1) :
      X (j + 1) * W j ≤ X j * W (j + 1) := by
    cases j with
    | zero => simp [X, sq_nonneg, ← sq]
    | succ j =>
      simp only [X, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      linarith only [hl j (by omega)]
  have h := adjacent_transfer (m + 1) hp he
  rw [hx, hx] at h
  linarith

theorem low_half_of_child_log_concave (P : PsiTheory) {g k : ℕ} (hg : 2 ≤ g)
    (hk : 3 ≤ k) (hhalf : 2 * k + 1 ≤ 3 * g - 2)
    (hl : let W := scaledChild P g []
          ∀ i, i + k + 1 ≤ 3 * g - 2 → W (i + 2) * W i ≤ W (i + 1) ^ 2) :
    mixedJ P g (k - 1) * mixedJ P g (k + 1) ≤ mixedJ P g k ^ 2 := by
  let m := 3 * g - 2 - (k + 1)
  let d := 3 * g - 2
  let W := scaledChild P g []
  have hd : k + (m + 1) = d := by unfold m d; omega
  have hp (i) (hi : i ≤ m + 2) : 0 < W i := scaledChild_pos P hg (by unfold m at hi; omega)
  have ho := forward_log_concave hp (fun i hi => hl i (by unfold m at hi; omega))
  have hA : ratioWeight (2 * (d : ℝ) + 1) (m + 1) ≤ ratioWeight (2 * (d : ℝ) + 1) m := by
    have hmd : (d : ℝ) ≤ 2 * (m : ℝ) + 1 := by
      exact_mod_cast (by unfold d m; omega : d ≤ 2 * m + 1)
    simp only [ratioWeight, Nat.cast_add, Nat.cast_one]
    linarith
  have ha : 0 ≤ ratioWeight (2 * (d : ℝ) + 1) (m + 1) := by
    have hh : (m : ℝ) + 1 ≤ d := by exact_mod_cast (by omega : m + 1 ≤ d)
    simp only [ratioWeight, Nat.cast_add, Nat.cast_one]
    exact mul_nonneg (by positivity) (by linarith)
  have ht := (mul_le_mul_of_nonneg_left ho ha).trans
    (mul_le_mul_of_nonneg_right hA (sq_nonneg _))
  unfold d at hd
  rw [mixedJ_rational_row P hg (k - 1) (m + 2) (by omega),
    mixedJ_rational_row P hg (k + 1) m (by omega), mixedJ_rational_row P hg k (m + 1) hd]
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hh : 0 < (oddFactorial l : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (oddFactorial_ne_zero _))
  unfold d W at ht
  rw [← hd] at ht
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.factorial_succ, oddFactorial_succ,
    Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, ratioWeight] at ht ⊢
  field_simp
  convert ht using 1 <;> ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
