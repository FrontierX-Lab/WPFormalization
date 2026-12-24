import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossBase

/-! Bounds for the disconnected convolution of the highest one-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

theorem cross_product {f : ℕ → ℝ} {b : ℝ} (hb : -1 ≤ b)
    (hf : ∀ g, 1 ≤ g → 0 < f g)
    (hs : ∀ g, 1 ≤ g → f (g + 1) = crossStep b g * f g)
    {a h k : ℕ} (ha : 1 ≤ a) (hh : a ≤ h) (hk : a ≤ k) :
    f h * f k ≤ f a * f (h + k - a) := by
  have H (i j : ℕ) (hi : a ≤ i) (hj : i ≤ j) :
      f i * f j ≤ f a * f (i + j - a) := by
    induction i, hi using Nat.le_induction generalizing j with
    | base => simp
    | succ i hi ih =>
      have hi' := ha.trans hi
      have hj' : 1 ≤ j := by omega
      calc
        f (i + 1) * f j = crossStep b i * (f i * f j) := by rw [hs i hi', mul_assoc]
        _ ≤ crossStep b j * (f i * f j) :=
          mul_le_mul_of_nonneg_right (crossStep_mono hb hi' (by omega))
            (mul_nonneg (hf i hi').le (hf j hj').le)
        _ = f i * f (j + 1) := by rw [hs j hj', mul_left_comm]
        _ ≤ f a * f (i + 1 + j - a) := by
          rw [show i + 1 + j = i + (j + 1) by omega]
          exact ih (j + 1) (by omega)
  rcases le_total h k with h' | h'
  · exact H h k hh h'
  rw [mul_comm, add_comm]
  exact H k h hk h'

theorem four_edges {g a : ℕ} (hg : a + 4 ≤ g) (f : ℕ → ℝ)
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ i, a + 2 ≤ i → i + 3 ≤ g → f i ≤ B) :
    ∑ i ∈ Finset.Icc a (g - 1), f i ≤
      f a + (f (a + 1) + (g * B + f (g - 2) + f (g - 1))) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Nat.sub_add_cancel (by omega),
    Finset.sum_eq_sum_Ico_succ_bot (by omega : a < g),
    Finset.sum_eq_sum_Ico_succ_bot (by omega : a + 1 < g)]
  have h₁ := Finset.sum_Ico_succ_top (by omega : a + 2 ≤ g - 1) f
  have h₂ := Finset.sum_Ico_succ_top (by omega : a + 2 ≤ g - 2) f
  rw [show g - 1 + 1 = g by omega] at h₁
  rw [show g - 2 + 1 = g - 1 by omega] at h₂
  rw [h₁, h₂]
  gcongr
  calc
    _ ≤ ∑ _i ∈ Finset.Ico (a + 2) (g - 2), B := Finset.sum_le_sum fun i hi =>
      h i (Finset.mem_Ico.mp hi).1 (by have := (Finset.mem_Ico.mp hi).2; omega)
    _ ≤ (g : ℝ) * B := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
      gcongr
      omega

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
