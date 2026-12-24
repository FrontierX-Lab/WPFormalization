import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

noncomputable section
open Set

namespace WP.Geometry.HyperbolicGaussBonnet

/-- An ordinary affine numerator divided by a scalar affine denominator. -/
def fractionalAffine (N : ℂ → ℂ) (D : ℂ → ℝ) (z : ℂ) : ℂ := (D z)⁻¹ • N z

theorem fractionalAffine_combo (N : ℂ → ℂ) (D : ℂ → ℝ)
    (hN : ∀ x y : ℂ, ∀ a b : ℝ, a + b = 1 →
      N (a • x + b • y) = a • N x + b • N y)
    (hD : ∀ x y : ℂ, ∀ a b : ℝ, a + b = 1 →
      D (a • x + b • y) = a * D x + b * D y)
    (x y : ℂ) (a b : ℝ) (hab : a + b = 1) (hx : D x ≠ 0) (hy : D y ≠ 0) :
    fractionalAffine N D (a • x + b • y) =
      (a * D x / (a * D x + b * D y)) • fractionalAffine N D x +
      (b * D y / (a * D x + b * D y)) • fractionalAffine N D y := by
  simp only [fractionalAffine, hN x y a b hab, hD x y a b hab,
    smul_add, smul_smul]
  congr 1 <;> congr 1 <;> field_simp

/-- Positive denominators turn affine combinations into affine combinations
with nonnegative reweighted coefficients. -/
theorem fractionalAffine_mem_convex (N : ℂ → ℂ) (D : ℂ → ℝ)
    (hN : ∀ x y : ℂ, ∀ a b : ℝ, a + b = 1 →
      N (a • x + b • y) = a • N x + b • N y)
    (hD : ∀ x y : ℂ, ∀ a b : ℝ, a + b = 1 →
      D (a • x + b • y) = a * D x + b * D y)
    (T : Set ℂ) (hT : Convex ℝ T) (x y : ℂ) (hx : 0 < D x) (hy : 0 < D y)
    (hFx : fractionalAffine N D x ∈ T) (hFy : fractionalAffine N D y ∈ T)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    fractionalAffine N D (a • x + b • y) ∈ T := by
  have hd : 0 < a * D x + b * D y := by
    rcases ha.eq_or_lt with rfl | ha
    · have hb' : b = 1 := by linarith
      simpa [hb'] using hy
    · positivity
  rw [fractionalAffine_combo N D hN hD x y a b hab hx.ne' hy.ne']
  apply hT hFx hFy (div_nonneg (mul_nonneg ha hx.le) hd.le)
    (div_nonneg (mul_nonneg hb hy.le) hd.le)
  rw [← add_div, div_self hd.ne']

/-- The hull inclusion is proved from the usual affine formulas, rather than
assuming preservation of convex hulls. -/
theorem fractionalAffine_image_convexHull_subset (N : ℂ → ℂ) (D : ℂ → ℝ)
    (hN : ∀ x y : ℂ, ∀ a b : ℝ, a + b = 1 →
      N (a • x + b • y) = a • N x + b • N y)
    (hD : ∀ x y : ℂ, ∀ a b : ℝ, a + b = 1 →
      D (a • x + b • y) = a * D x + b * D y)
    (S : Set ℂ) (hS : Convex ℝ S) (hDpos : ∀ x ∈ S, 0 < D x)
    (s : Set ℂ) (hs : s ⊆ S) :
    fractionalAffine N D '' convexHull ℝ s ⊆ convexHull ℝ (fractionalAffine N D '' s) := by
  let T := convexHull ℝ (fractionalAffine N D '' s)
  have hsub : convexHull ℝ s ⊆ S ∩ fractionalAffine N D ⁻¹' T := by
    apply convexHull_min
    · intro x hx
      exact ⟨hs hx, subset_convexHull ℝ _ ⟨x, hx, rfl⟩⟩
    · intro x hx y hy a b ha hb hab
      refine ⟨hS hx.1 hy.1 ha hb hab, ?_⟩
      exact fractionalAffine_mem_convex N D hN hD T (convex_convexHull ℝ _)
        x y (hDpos x hx.1) (hDpos y hy.1) hx.2 hy.2 a b ha hb hab
  rintro _ ⟨x, hx, rfl⟩
  exact (hsub hx).2

end WP.Geometry.HyperbolicGaussBonnet
