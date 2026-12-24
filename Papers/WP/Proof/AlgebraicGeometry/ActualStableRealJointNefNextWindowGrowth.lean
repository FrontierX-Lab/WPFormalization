import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextWindowGap

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

def priorRow (W : ℕ → ℝ) (i : ℕ) := if i = 0 then 0 else W (i - 1)

def rowWeightBase (d : ℕ) := 2 * (d : ℝ) + 1

def Growth (d n : ℕ) (W : ℕ → ℝ) : Prop :=
  ∀ i ≤ n, let t := (d : ℝ) - i - 3
           13 / 20 * t * W i + 3 / 5 * (t - 1) * priorRow W i ≤ ((i : ℝ) + 1) * W (i + 1)

theorem raw_growth (P : PsiTheory) {g n : ℕ} (hg : 4 ≤ g) (hn : n + 6 ≤ 3 * g - 2) :
    Growth (3 * g - 2) n (rawChild P g) := by
  intro i hi
  let t := 3 * g - 2 - (3 + i)
  have he : t + 3 + i = 3 * g - 2 := by unfold t; omega
  have he' : ((3 * g - 2 : ℕ) : ℝ) - i - 3 = t := by
    rw [← he]
    push_cast
    ring
  dsimp only
  rw [he']
  cases i with
  | zero =>
    have h := raw_mass_lower P (by omega) he
    simp only [priorRow, ite_true, mul_zero, add_zero, Nat.cast_zero, zero_add, one_mul] at h ⊢
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_gt_d4]) (Nat.cast_nonneg _))
      (rawChild_pos P (by omega) (by omega)).le).trans h
  | succ i =>
    simp only [priorRow, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
      Nat.cast_succ, add_assoc, one_add_one_eq_two]
    exact raw_two_lower P (by omega) he

theorem growth_transfer {d n : ℕ} {z : ℝ} {U V : ℕ → ℝ}
    (hu : Growth d n U) (hz : 0 < z)
    (hp : ∀ i ≤ n + 2, 0 < V i)
    (h₀ : V 0 = U 0) (hr : ∀ i ≤ n + 1, V (i + 1) = U (i + 1) + z * V i) :
    Growth d n V := by
  intro i hi
  induction i with
  | zero =>
    have h := hu 0 hi
    simp only [priorRow, ite_true, mul_zero, add_zero, Nat.cast_zero, zero_add, one_mul] at h ⊢
    rw [hr 0 (by omega)]
    conv_lhs => rw [h₀]
    exact h.trans (le_add_of_nonneg_right (mul_pos hz (hp _ (by omega))).le)
  | succ i ih =>
    have h := hu (i + 1) hi
    have hprev : 0 ≤ priorRow V i := by
      unfold priorRow
      split
      · exact le_rfl
      exact (hp _ (by omega)).le
    have he : U i = V i - z * priorRow V i := by
      cases i with
      | zero => simp [h₀, priorRow]
      | succ i => simp [priorRow, hr i (by omega)]
    have he' : U (i + 1) = V (i + 1) - z * V i := by
      linear_combination -hr i (by omega)
    simp only [priorRow, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, Nat.cast_succ] at h ⊢
    rw [he', he] at h
    rw [hr (i + 1) (by omega)]
    linear_combination h + z * ih (by omega) + 13 / 20 * z * (hp i (by omega)).le +
      3 / 5 * z * hprev + z * (hp (i + 1) (by omega)).le

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
