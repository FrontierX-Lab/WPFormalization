import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextKdVTwo

/-! Positivity of the projected separating terms and the exact second row. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression

theorem projected_separate_nonneg (P : PsiTheory) (g i : ℕ) :
    0 ≤ F g (jetSeparating P g) (i - 1) := by
  have hp (j) (hj : j ≤ g) : 0 ≤ F g (rawJetB P j) (i - 1) := by
    rw [jetF_reduce hj (fun k hk => rawJetB_excess P j k (by omega))]
    exact projectedB_nonneg P j i
  have hq (j) : 0 ≤ q P j 0 :=
    normalized_nonneg_nonempty P j [0] (by simp) 0 ⟨le_rfl,y₀_pos.le⟩
  simp only [F, jetSeparating, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro j hj
  have hn := add_nonneg (mul_nonneg (hq j) (hp (g - j) (Nat.sub_le _ _)))
    (mul_nonneg (hp j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (hq (g - j)))
  simp only [F, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib] at hn
  apply le_trans hn
  apply Finset.sum_le_sum
  intro k _
  exact le_of_eq (by ring)

theorem projected_two_pair (P : PsiTheory) {g : ℕ} (hg : 2 ≤ g) {i : ℕ} (hi : 2 ≤ i) :
    pair P g (i - 1) 2 = (2 * (i : ℝ) - 1) * Progression.W P g i +
      2 * drift P g i + 1 / 2 * projectedC P (g - 1) i +
      1 / 2 * F g (jetSeparating P g) (i - 1) := by
  unfold projectedC
  rw [← jetF_reduce (g := g) (Nat.sub_le g 1) (rawJetC_excess P (g - 1))]
  simp only [pair, Progression.W, F, drift, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum]
  have h := projected_two_mark P hg (i - 1 + j)
  unfold F at h
  rw [h, show i - 1 + j + 1 = i + j by omega, Nat.cast_add, Nat.cast_sub (by omega)]
  push_cast
  ring

theorem projectedC_bound (P : PsiTheory) {g i : ℕ} (hg : 2 ≤ g) (hi : 2 ≤ i)
    (hG : Progression.G P g (i - 1) 2 ≤ 1 / 3 * Progression.W P g i) :
    projectedC P (g - 1) i ≤ 16 / 3 * Progression.W P g i := by
  unfold Progression.G at hG
  rw [projected_two_pair P hg hi, show i - 1 + 2 - 1 = i by omega,
    Nat.cast_sub (by omega : 1 ≤ i)] at hG
  push_cast at hG
  linarith only [hG, projected_separate_nonneg P g i]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
