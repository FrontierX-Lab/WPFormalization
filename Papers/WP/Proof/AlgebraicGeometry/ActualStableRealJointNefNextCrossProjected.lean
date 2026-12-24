import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossJetBounds
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossBound
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossJetGreen

/-! Bounds for the disconnected convolution of the highest one-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

open Progression

theorem cross_shape_nonneg {T : ℝ → ℕ → ℝ} (L : CrossModel T)
    {g m : ℕ} (hg : 30 ≤ g) (hm : m ≤ 3 * g - 5) : 0 ≤ crossShape T g m := by
  have h₀ : (30 : ℝ) ≤ g := by exact_mod_cast hg
  have h₁ : (m : ℝ) + 5 ≤ 3 * g := by exact_mod_cast (show m + 5 ≤ 3 * g by omega)
  refine mul_nonneg ?_ (L.nonneg (by unfold crossTarget; linarith) m)
  exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < 3 * (g : ℝ) - 147 / 40)).mpr
    (by linarith))

theorem cross_scaled_squeeze {g : ℕ} (hg : 30 ≤ g) {A G : ℝ} (ha : 0 ≤ A)
    (h₁ : -(61 / 40) * crossM g * A - (32 / 9) * (17 / 4) * crossT g * A ≤ G)
    (h₂ : G ≤ (61 / 20) * crossM g * A) : -(1 / 10) * A ≤ G ∧ G ≤ 6 / 25 * A := by
  rcases ha.eq_or_lt with h | h
  · rw [← h] at h₁ h₂ ⊢
    simp only [mul_zero, sub_zero] at h₁ h₂ ⊢
    exact ⟨h₁, h₂⟩
  have hl : -(61 / 40) * crossM g - (32 / 9) * (17 / 4) * crossT g ≤ G / A := by
    rw [le_div_iff₀ h, sub_mul]
    exact h₁
  have hu : G / A ≤ (61 / 20) * crossM g := (div_le_iff₀ h).mpr h₂
  obtain ⟨hp, hq⟩ := cross_squeeze hg hl hu
  exact ⟨(le_div_iff₀ h).mp hp, (div_le_iff₀ h).mp hq⟩

theorem projected_cross_bounds (P : PsiTheory) {T : ℝ → ℕ → ℝ} (L : CrossModel T)
    {g m k l : ℕ} (hg : 30 ≤ g) (hk : 2 ≤ k) (hl : 2 ≤ l) (he : k + l + m = 3 * g - 1)
    (hb : CrossB T (projectedB P) g) (hc : CrossC P g)
    (hu : CrossW T (Progression.W P) g)
    (ha : crossU g * crossShape T g m ≤ Progression.W P g (k + l - 1)) :
    -(1 / 10) * Progression.W P g (k + l - 1) ≤ Progression.G P g k l ∧
      Progression.G P g k l ≤ 6 / 25 * Progression.W P g (k + l - 1) := by
  have hw := cross_green_weight hk hl rfl
  have hw' := (cross_mirror hw (projectedB P g) (projectedB P g)).1
  have hm : m ≤ 3 * g - 5 := by omega
  have hv := cross_projected_green P (by omega : 1 ≤ g) hk hl rfl
  dsimp only at hv
  have hr := cross_B_total L hg he hm hw hb ha
  have hr' := cross_B_total L hg he hm hw' hb ha
  have hs := cross_W_total L hg he hm hw hu ha
  obtain ⟨ha₀, ha₁⟩ := crossDB_bounds P hg hw
  obtain ⟨hb₀, hb₁⟩ := crossDB_bounds P hg hw'
  obtain ⟨hc₀, hc₁⟩ := crossCC_bounds P hg hw hc
  have hp := mul_nonneg (crossU_pos g).le (cross_shape_nonneg L hg hm)
  refine cross_scaled_squeeze hg (hp.trans ha) ?_ ?_
  · linarith only [ha₀, hb₀, hc₁, hr, hr', hs, hv]
  linarith only [ha₁, hb₁, hc₀, hr, hr', hv]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
