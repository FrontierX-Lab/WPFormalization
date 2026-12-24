import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextShiftedKernel

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

theorem correction_order {W : ℕ → ℝ} {m : ℕ}
    (hp : ∀ i ≤ m + 1, 0 < W i)
    (hl : ∀ i < m, W (i + 2) * W i ≤ W (i + 1) ^ 2) :
    0 ≤ shiftedRow (forwardRow W) m ∧
      shiftedRow (forwardRow W) m * W (m + 1) ≤ shiftedRow (forwardRow W) (m + 1) * W m := by
  have hi (i : ℕ) (him : i ≤ m) : W i * W (m + 1) ≤ W (i + 1) * W m := by
    rw [mul_comm]
    apply (div_le_div_iff₀ (hp m (by omega)) (hp i (by omega))).mp
    suffices h : ∀ j, i ≤ j → j ≤ m → W (j + 1) / W j ≤ W (i + 1) / W i from
      h m him le_rfl
    intro j hij hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      apply le_trans _ (ih (by omega))
      apply (div_le_div_iff₀ (hp _ (by omega)) (hp _ (by omega))).mpr
      rw [← sq]
      exact hl _ (by omega)
  rw [correction_expansion, correction_expansion]
  constructor
  · apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (correction_nonneg j) (hp _ (by omega)).le
  conv_rhs => rw [Finset.sum_range_succ, add_mul]
  apply le_add_of_le_of_nonneg
  · rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [mul_assoc, mul_assoc, show m + 1 - j = m - j + 1 by omega]
    exact mul_le_mul_of_nonneg_left (hi _ (by omega)) (correction_nonneg j)
  exact mul_nonneg (mul_nonneg (correction_nonneg _) (hp _ (by omega)).le) (hp _ (by omega)).le

theorem late_order {d m : ℕ} {W : ℕ → ℝ} (hm : m + 2 ≤ d) (hmid : d ≤ 2 * m + 1)
    (hp : ∀ i ≤ m + 2, 0 < W i)
    (hl : ∀ i ≤ m, W (i + 2) * W i ≤ W (i + 1) ^ 2) :
    orderNumerator d W (m + 1) * W m ≤ orderNumerator d W m * W (m + 1) := by
  let b := 2 * (d : ℝ) + 1
  have hB : 2 * (d : ℝ) - 2 - 4 * m ≤ 0 := by
    have h : (d : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast hmid
    linarith
  have ha : ratioWeight b (m + 1) ≤ ratioWeight b m := by
    simp only [ratioWeight, b, Nat.cast_add, Nat.cast_one]
    linarith
  have h₀ : 0 ≤ ratioWeight b (m + 1) := by
    have h : (m : ℝ) + 2 ≤ d := by exact_mod_cast hm
    simp only [ratioWeight, b, Nat.cast_add, Nat.cast_one]
    exact mul_nonneg (by positivity) (by linarith)
  obtain ⟨hr, hc⟩ := correction_order (m := m) (W := W)
    (fun i hi => hp i (by omega)) (fun i hi => hl i hi.le)
  have hnn := mul_nonneg hr (hp (m + 1) (by omega)).le
  have hs := mul_le_mul_of_nonpos_left hc (show
    2 * (d : ℝ) - 2 - 4 * ((m : ℝ) + 1) ≤ 0 by linarith)
  have hw := mul_le_mul_of_nonneg_left (hl m le_rfl) h₀
  have hx := mul_le_mul_of_nonneg_right ha (sq_nonneg (W (m + 1)))
  rw [numerator_formula, numerator_formula, Nat.cast_add, Nat.cast_one]
  unfold b at hw hx
  linarith only [hw, hx, hnn, hs]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
