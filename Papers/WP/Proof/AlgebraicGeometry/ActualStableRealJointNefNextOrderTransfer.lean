import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextThetaOrder

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

theorem determinant_transfer (s : Finset ℕ) (K L X Y : ℕ → ℝ)
    (hK : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → K j * L i ≤ K i * L j)
    (hX : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → X j * Y i ≤ X i * Y j) :
    (∑ j ∈ s, L j * X j) * (∑ i ∈ s, K i * Y i) ≤
      (∑ i ∈ s, K i * X i) * (∑ j ∈ s, L j * Y j) := by
  have h (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
      L j * X j * (K i * Y i) + L i * X i * (K j * Y j) ≤
      K i * X i * (L j * Y j) + K j * X j * (L i * Y i) := by
    rcases le_total i j with he|he
    · linarith only [mul_nonneg (sub_nonneg.mpr (hK i hi j hj he))
        (sub_nonneg.mpr (hX i hi j hj he))]
    linarith only [mul_nonneg (sub_nonneg.mpr (hK j hj i hi he))
      (sub_nonneg.mpr (hX j hj i hi he))]
  have hs := Finset.sum_le_sum fun i hi => Finset.sum_le_sum (h i hi)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hs
  linarith

def toeplitzEntry (m j : ℕ) : ℝ :=
  if j ≤ m then (rationalTheta (m - j) : ℝ) else 0

theorem toeplitz_entry_order (m i j : ℕ) (hij : i ≤ j) :
    toeplitzEntry m j * toeplitzEntry (m + 1) i ≤
      toeplitzEntry m i * toeplitzEntry (m + 1) j := by
  unfold toeplitzEntry
  by_cases hj : j ≤ m
  · simp only [hj, hij.trans hj, show j ≤ m + 1 by omega, show i ≤ m + 1 by omega, ite_true]
    rw [show m + 1 - i = m - i + 1 by omega, show m + 1 - j = m - j + 1 by omega,
      mul_comm (rationalTheta (m - i) : ℝ)]
    exact rationalTheta_toeplitz _ _ (by omega) 1
  simp only [hj, ite_false, zero_mul]
  split_ifs <;> first | exact mul_nonneg (rationalTheta_pos _).le (rationalTheta_pos _).le | simp

def forwardRow (u : ℕ → ℝ) (m : ℕ) :=
  ∑ j ∈ Finset.range (m + 1), (rationalTheta (m - j) : ℝ) * u j

theorem forward_preserves_order (X Y : ℕ → ℝ) (m : ℕ)
    (h : ∀ i ≤ m + 1, ∀ j ≤ m + 1, i ≤ j → X j * Y i ≤ X i * Y j) :
    forwardRow X (m + 1) * forwardRow Y m ≤ forwardRow X m * forwardRow Y (m + 1) := by
  have h₀ (u : ℕ → ℝ) :
      ∑ j ∈ Finset.range (m + 2), toeplitzEntry m j * u j = forwardRow u m := by
    rw [Finset.sum_range_succ]
    simp only [toeplitzEntry, Nat.not_succ_le_self, ite_false, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun j hj => by
      rw [ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  have h₁ (u : ℕ → ℝ) :
      ∑ j ∈ Finset.range (m + 2), toeplitzEntry (m + 1) j * u j = forwardRow u (m + 1) := by
    exact Finset.sum_congr rfl fun j hj => by
      rw [toeplitzEntry, ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  rw [← h₁, ← h₁, ← h₀, ← h₀]
  exact determinant_transfer _ _ _ _ _ (fun i _ j _ => toeplitz_entry_order m i j)
    (fun i hi j hj => h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
