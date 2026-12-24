import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefShortStep4
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefShortSqueeze

/-! Propagate the one-point bounds from lower genera for all g ≥ 24. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

open Progression

theorem short_cross_scaled_squeeze {g : ℕ} (hg : 24 ≤ g) {A G : ℝ} (ha : 0 ≤ A)
    (h₁ : -(151 / 100) * crossM g * A - (32 / 9) * (207 / 50) * crossT g * A ≤ G)
    (h₂ : G ≤ (151 / 50) * crossM g * A) : -(1 / 10) * A ≤ G ∧ G ≤ 6 / 25 * A := by
  rcases ha.eq_or_lt with h | h
  · rw [← h] at h₁ h₂ ⊢
    simp only [mul_zero, sub_zero] at h₁ h₂ ⊢
    exact ⟨h₁, h₂⟩
  have hl : -(151 / 100) * crossM g - (32 / 9) * (207 / 50) * crossT g ≤ G / A := by
    rw [le_div_iff₀ h, sub_mul]
    exact h₁
  have hu : G / A ≤ (151 / 50) * crossM g := (div_le_iff₀ h).mpr h₂
  obtain ⟨hp, hq⟩ := short_cross_squeeze hg hl hu
  exact ⟨(le_div_iff₀ h).mp hp, (div_le_iff₀ h).mp hq⟩

theorem short_projected_cross_bounds (P : PsiTheory) {T : ℝ → ℕ → ℝ} (L : CrossModel T)
    {g m k l : ℕ} (hg : 24 ≤ g) (hk : 2 ≤ k) (hl : 2 ≤ l) (he : k + l + m = 3 * g - 1)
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
  have hr := short_cross_B_total L hg he hm hw hb ha
  have hr' := short_cross_B_total L hg he hm hw' hb ha
  have hs := short_cross_W_total L hg he hm hw hu ha
  obtain ⟨ha₀, ha₁⟩ := short_crossDB_bounds P hg hw
  obtain ⟨hb₀, hb₁⟩ := short_crossDB_bounds P hg hw'
  obtain ⟨hc₀, hc₁⟩ := short_crossCC_bounds P hg hw hc
  have hp := mul_nonneg (crossU_pos g).le (short_cross_shape_nonneg L hg hm)
  refine short_cross_scaled_squeeze hg (hp.trans ha) ?_ ?_
  · linarith only [ha₀, hb₀, hc₁, hr, hr', hs, hv]
  linarith only [ha₁, hb₁, hc₀, hr, hr', hv]

theorem short_cross_bound_from_lower (P : PsiTheory) {T : ℝ → ℕ → ℝ} (L : CrossModel T)
    {g m k l : ℕ} (hg : 24 ≤ g) (hk : 2 ≤ k) (hl : 2 ≤ l) (he : k + l + m = 3 * g - 1)
    (h : ∀ j, 1 ≤ j → j < g → CrossLower P T j)
    (ha : crossU g * crossShape T g m ≤ Progression.W P g (k + l - 1)) :
    -(1 / 10) * Progression.W P g (k + l - 1) ≤ Progression.G P g k l ∧
      Progression.G P g k l ≤ 6 / 25 * Progression.W P g (k + l - 1) := by
  refine short_projected_cross_bounds P L hg hk hl he (fun j hj ht => (h j hj ht).b) ?_
    (fun j hj ht => (h j (by omega) ht).w hj) ha
  intro j hj ht v hv
  exact ⟨projectedC_nonneg P _ _ hv, (h (j + 1) (by omega) ht).c (by omega) v hv⟩

namespace Progression

theorem short_valid_large (P : PsiTheory) (g : ℕ) (hg : 24 ≤ g)
    (prev : ∀ j, 2 ≤ j → j < g → Valid P j) : Valid P g := by
  apply prior_box P (by omega)
  intro i v hi hv ht hthin
  let m := 3 * g - 1 - (i + v)
  have he : i + v + m = 3 * g - 1 := by omega
  have he' : 3 * g - 2 - m = i + v - 1 := by omega
  have ha := Bessel.cross_lower P (g := g) (m := m) (by omega) (by omega)
    (by rw [he']; exact hthin)
  rw [he'] at ha
  have lo (j : ℕ) (hj : 1 ≤ j) (hl : j < g) : CrossLower P Bessel.T j := by
    rcases hj.eq_or_lt with rfl|hs
    · exact cross_genus_one P (Bessel.T_zero _) Bessel.T_one
    exact lower_valid P (by omega) (prev j hs hl)
  have h := short_cross_bound_from_lower P Bessel.model hg hi hv he lo ha
  rw [show (-0.10 : ℝ) = -(1 / 10) by norm_num, show (0.24 : ℝ) = 6 / 25 by norm_num]
  exact h

end Progression

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
