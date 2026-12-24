import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossLower

/-! Bounds for the disconnected convolution of the highest one-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

open Progression

theorem cross_lower_of_G (P : PsiTheory) {T : ℝ → ℕ → ℝ} {h : ℕ} (hh : 2 ≤ h)
    (hG : ∀ i v : ℕ, 2 ≤ i → 2 ≤ v → i + v ≤ 3 * h - 1 →
      Progression.G P h i v ≤ 1 / 3 * Progression.W P h (i + v - 1))
    (hq : ∀ i : ℕ, 2 ≤ i → i ≤ 3 * h →
      q P h (i - 2) ≤ (if i = 2 then 3 else 1) * crossU h * T (crossBP h) (3 * h - i))
    (hw : CrossRow T (crossWP h) (crossWA h) (crossU h) (3 * h - 2) (Progression.W P h)) :
    CrossLower P T h := by
  refine ⟨?_, fun _ => hw, ?_⟩
  · intro i hi
    refine ⟨projectedB_nonneg P h i, fun hn => ?_⟩
    have ht : i ≤ 3 * h := le_of_not_gt fun hc => hn (projectedB_excess P hc)
    refine ⟨ht, ?_, ?_⟩
    · rw [Nat.cast_sub ht, crossBA]
      push_cast
      linarith [show (2 : ℝ) ≤ i by exact_mod_cast hi]
    rw [cross_B_identity (by omega) ht]
    have hq' := hq i hi ht
    by_cases hi' : i = 2
    · subst i
      rw [projectedB_two P (by omega)]
      norm_num at hq' ⊢
      exact hq'
    rw [ite_eq_right hi', one_mul] at hq'
    rw [mul_assoc]
    have hp : 0 ≤ (2 * (i : ℝ) - 1) :=
      by linarith [show (2 : ℝ) ≤ i by exact_mod_cast hi]
    refine le_trans (projectedB_bound P hi ht ?_) (mul_le_mul_of_nonneg_left hq' hp)
    intro j hj
    have h₀ := Progression.W_nonneg P hh (by omega : i - 2 + j ≤ 3 * h - 2)
    by_cases hj₀ : j = 0
    · rw [hj₀, projected_G_zero P (by omega) (by omega),
        show i - 1 - 1 = i - 2 + 0 by omega]
    by_cases hj₁ : j = 1
    · rw [hj₁, projected_G_one P (by omega)]
      rw [hj₁] at h₀
      exact h₀
    have ha := hG j (i - 1) (by omega) (by omega) (by omega)
    rw [show j + (i - 1) - 1 = i - 2 + j by omega] at ha
    linarith
  intro _ i hi
  have hp := (hw i hi).1
  by_cases ht : 3 * h - 2 < i
  · rw [projectedC_excess P (by omega : 3 * (h - 1) + 1 < i)]
    exact mul_nonneg (by norm_num) hp
  refine projectedC_bound P hh hi ?_
  by_cases hi' : i = 2
  · rw [show i - 1 = 1 by omega, projected_G_one P (by omega)]
    exact mul_nonneg (by norm_num) hp
  have ha := hG (i - 1) 2 (by omega) le_rfl (by omega)
  rw [show i - 1 + 2 - 1 = i by omega] at ha
  exact ha

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
