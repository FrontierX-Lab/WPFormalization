import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextKdVBbound
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossProjected

/-! Bounds for the disconnected convolution of the highest one-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

open Progression

structure CrossLower (P : PsiTheory) (T : ℝ → ℕ → ℝ) (h : ℕ) : Prop where
  b : CrossRow T (crossBP h) (crossBA h) (crossR h) (3 * h) (projectedB P h)
  w : 2 ≤ h → CrossRow T (crossWP h) (crossWA h) (crossU h) (3 * h - 2) (Progression.W P h)
  c : 2 ≤ h → ∀ i, 2 ≤ i → projectedC P (h - 1) i ≤ 16 / 3 * Progression.W P h i

theorem cross_bound_from_lower (P : PsiTheory) {T : ℝ → ℕ → ℝ} (L : CrossModel T)
    {g m k l : ℕ} (hg : 30 ≤ g) (hk : 2 ≤ k) (hl : 2 ≤ l) (he : k + l + m = 3 * g - 1)
    (h : ∀ j, 1 ≤ j → j < g → CrossLower P T j)
    (ha : crossU g * crossShape T g m ≤ Progression.W P g (k + l - 1)) :
    -(1 / 10) * Progression.W P g (k + l - 1) ≤ Progression.G P g k l ∧
      Progression.G P g k l ≤ 6 / 25 * Progression.W P g (k + l - 1) := by
  refine projected_cross_bounds P L hg hk hl he (fun j hj ht => (h j hj ht).b) ?_
    (fun j hj ht => (h j (by omega) ht).w hj) ha
  intro j hj ht v hv
  exact ⟨projectedC_nonneg P _ _ hv, (h (j + 1) (by omega) ht).c (by omega) v hv⟩

theorem cross_B_identity {h i : ℕ} (hh : 1 ≤ h) (hi : i ≤ 3 * h) :
    crossR h * (1 - ((3 * h - i : ℕ) : ℝ) / crossBA h) =
      (2 * i - 1 : ℝ) * crossU h := by
  have hp : 1 ≤ (h : ℝ) := by exact_mod_cast hh
  have ha : 0 < 3 * (h : ℝ) - 1 / 2 := by linarith
  unfold crossR crossBA
  rw [Nat.cast_sub hi]
  push_cast
  let A := 3 * (h : ℝ) - 1 / 2
  have hA : A ≠ 0 := ha.ne'
  rw [show 6 * (h : ℝ) - 1 = 2 * A by unfold A; ring]
  change 2 * A * crossU h * (1 - (3 * (h : ℝ) - i) / A) = _
  rw [mul_sub, mul_one, mul_right_comm (2 : ℝ) A (crossU h),
    mul_assoc (2 * crossU h) A ((3 * (h : ℝ) - i) / A), mul_div_cancel₀ _ hA]
  unfold A
  ring

theorem cross_genus_one (P : PsiTheory) {T : ℝ → ℕ → ℝ}
    (h₀ : T (5 / 9) 0 = 1) (h₁ : T (5 / 9) 1 = Real.pi ^ 2 / 18) :
    CrossLower P T 1 := by
  refine ⟨?_, fun h => by omega, fun h => by omega⟩
  intro i hi
  refine ⟨projectedB_nonneg P _ _, fun hn => ?_⟩
  have hh : i ≤ 3 * 1 := le_of_not_gt fun h => hn (projectedB_excess P h)
  refine ⟨hh, ?_, ?_⟩
  · rw [Nat.cast_sub hh, crossBA]
    push_cast
    linarith [show (2 : ℝ) ≤ i by exact_mod_cast hi]
  rw [cross_B_identity le_rfl hh, crossBP, ite_eq_left rfl, crossU_values.1]
  have hc : (0 : ℝ) ∈ Set.Icc 0 y₀ := ⟨le_rfl, y₀_pos.le⟩
  rcases show i = 2 ∨ i = 3 by omega with rfl | rfl
  · have hX : (iteratedDeriv 2 X 0).re = -1 := by
      rw [iteratedDeriv_X_zero_re 2 (by norm_num)]
      norm_num
    rw [projectedB_two P le_rfl, q, (initial_amplitudes P 0 hc).2.2,
      theta_one 0 ⟨le_rfl, y₀_pos⟩, Complex.ofReal_zero, hX, r_zero_parameter, a_zero,
      show 3 * 1 - 2 = 1 by decide, h₁]
    push_cast
    exact le_of_eq (by ring)
  have h := projectedB_bound P (g := 1) (i := 3) hi hh (by
    intro j hj
    have he : j = 0 := by omega
    rw [he, projected_G_zero P le_rfl (by decide)])
  rw [q, show 3 - 2 = 1 by decide, (initial_amplitudes P 0 hc).2.1] at h
  rw [Nat.sub_self, h₀, mul_one]
  exact h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
