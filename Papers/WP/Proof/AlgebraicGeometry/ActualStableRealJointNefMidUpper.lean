import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefMidBessel

/-! Restore the rational row bounds on the support of each coefficient family. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid

private theorem row_le {x A r : ℝ} {d i : ℕ} {f : ℕ → ℝ}
    (h : CrossRow Bessel.T x A r d f) (hi : 2 ≤ i) (hr : 0 ≤ r)
    (hA : 1 ≤ A) (hx : 0 ≤ x) (hm : ((d - i : ℕ) : ℝ) ≤ A) :
    f i ≤ r * (1 - ((d - i : ℕ) : ℝ) / A) * Bessel.T x (d - i) := by
  by_cases he : f i = 0
  · rw [he]
    have ht := sub_nonneg.mpr ((div_le_one (by linarith : 0 < A)).mpr hm)
    exact mul_nonneg (mul_nonneg hr ht) (Bessel.model.nonneg hx _)
  exact ((h i hi).2 he).2.2

theorem u_real (h : ℕ) : crossU h = (u h : ℝ) := by
  rw [crossU, u]
  push_cast
  rfl

theorem b_bound (h i : ℕ) (hh : 1 ≤ h) (hi : 2 ≤ i) (f : ℕ → ℝ)
    (hf : CrossRow Bessel.T (crossBP h) (crossBA h) (crossR h) (3 * h) f) :
    f i ≤ (b h i : ℝ) * (Real.pi ^ 2 / 2) ^ (3 * h - i) := by
  by_cases hd : i ≤ 3 * h
  · obtain ⟨ha, hp, _⟩ := cross_B_axes hh
    have hm : ((3 * h - i : ℕ) : ℝ) ≤ crossBA h := by
      rw [Nat.cast_sub hd, crossBA]
      push_cast
      linarith [show (2 : ℝ) ≤ i by exact_mod_cast hi]
    refine (row_le hf hi (crossR_pos hh).le ha hp hm).trans_eq ?_
    have he : crossBP h = ((if h = 1 then 5 / 9 else 2 * h - 77 / 100 : ℚ) : ℝ) := by
      unfold crossBP
      split <;> push_cast <;> rfl
    rw [he, t_real, crossR, u_real, crossBA, b, ite_eq_left hd]
    push_cast
    ring
  have hz : f i = 0 := Classical.byContradiction fun hn => hd ((hf i hi).2 hn).1
  rw [hz, b, ite_eq_right hd, Rat.cast_zero, zero_mul]

theorem w_bound (h i : ℕ) (hh : 2 ≤ h) (hi : 2 ≤ i) (f : ℕ → ℝ)
    (hf : CrossRow Bessel.T (crossWP h) (crossWA h) (crossU h) (3 * h - 2) f) :
    f i ≤ (w h i : ℝ) * (Real.pi ^ 2 / 2) ^ (3 * h - 2 - i) := by
  by_cases hd : i ≤ 3 * h - 2
  · obtain ⟨ha, hp, _⟩ := cross_W_axes hh
    have hm : ((3 * h - 2 - i : ℕ) : ℝ) ≤ crossWA h := by
      rw [Nat.cast_sub hd, Nat.cast_sub (by omega : 2 ≤ 3 * h), crossWA]
      push_cast
      linarith [show (2 : ℝ) ≤ i by exact_mod_cast hi]
    refine (row_le hf hi (crossU_pos h).le ha hp hm).trans_eq ?_
    have he : crossWP h = ((2 * h - 29 / 20 : ℚ) : ℝ) := by
      rw [crossWP]
      push_cast
      rfl
    rw [he, t_real, u_real, crossWA, w, ite_eq_left hd]
    push_cast
    ring
  have hz : f i = 0 := Classical.byContradiction fun hn => hd ((hf i hi).2 hn).1
  rw [hz, w, ite_eq_right hd, Rat.cast_zero, zero_mul]

theorem lo_real (g m : ℕ) :
    crossU g * crossShape Bessel.T g m = (lo g m : ℝ) * (Real.pi ^ 2 / 2) ^ m := by
  have he : crossTarget g = ((2 * g - 49 / 20 : ℚ) : ℝ) := by
    rw [crossTarget]
    push_cast
    rfl
  rw [crossShape, he, t_real, u_real, crossLow, lo]
  push_cast
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid
