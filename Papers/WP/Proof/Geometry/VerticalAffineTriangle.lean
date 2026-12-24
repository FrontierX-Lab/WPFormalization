import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

noncomputable section
open Set

namespace WP.Geometry.HyperbolicGaussBonnet

def affineSideHeight (a c d : ℝ) (z : ℂ) : ℝ := a + (d - a) * (z.re / c)

def affineVerticalTriangle (a b c d : ℝ) : Set ℂ :=
  {z | 0 ≤ z.re ∧ affineSideHeight a c d z ≤ z.im ∧ z.im ≤ affineSideHeight b c d z}

theorem affineSideHeight_combo (a c d α β : ℝ) (h : α + β = 1) (z w : ℂ) :
    affineSideHeight a c d (α • z + β • w) =
      α * affineSideHeight a c d z + β * affineSideHeight a c d w := by
  simp only [affineSideHeight, Complex.add_re, Complex.smul_re, smul_eq_mul, add_div]
  linear_combination -a * h

theorem convex_affineVerticalTriangle (a b c d : ℝ) : Convex ℝ (affineVerticalTriangle a b c d) := by
  intro z hz w hw α β hα hβ hsum
  change 0 ≤ (α • z + β • w).re ∧
    affineSideHeight a c d (α • z + β • w) ≤ (α • z + β • w).im ∧
    (α • z + β • w).im ≤ affineSideHeight b c d (α • z + β • w)
  rw [affineSideHeight_combo a c d α β hsum, affineSideHeight_combo b c d α β hsum]
  simp only [Complex.add_re, Complex.smul_re, Complex.add_im, Complex.smul_im, smul_eq_mul]
  exact ⟨add_nonneg (mul_nonneg hα hz.1) (mul_nonneg hβ hw.1),
    add_le_add (mul_le_mul_of_nonneg_left hz.2.1 hα) (mul_le_mul_of_nonneg_left hw.2.1 hβ),
    add_le_add (mul_le_mul_of_nonneg_left hz.2.2 hα) (mul_le_mul_of_nonneg_left hw.2.2 hβ)⟩

/-- A genuine planar triangle described by its three affine supporting
half-planes equals the ordinary convex hull of its three vertices. -/
theorem affineVerticalTriangle_eq_convexHull (a b c d : ℝ) (hab : a < b) (hc : 0 < c) :
    affineVerticalTriangle a b c d = convexHull ℝ
      { (⟨0, a⟩ : ℂ), (⟨0, b⟩ : ℂ), (⟨c, d⟩ : ℂ) } := by
  apply Subset.antisymm
  · intro z hz
    let t := z.re / c
    let s := (z.im - a - (d - a) * t) / (b - a)
    have ht : 0 ≤ t := div_nonneg hz.1 hc.le
    have hs : 0 ≤ s := by
      apply div_nonneg _ (sub_pos.mpr hab).le
      have h := hz.2.1
      change a + (d - a) * t ≤ z.im at h
      linarith
    have hleft : 0 ≤ 1 - t - s := by
      have he : 1 - t - s = (b + (d - b) * t - z.im) / (b - a) := by
        dsimp only [s]
        field_simp [sub_ne_zero.mpr hab.ne']
        ring
      rw [he]
      apply div_nonneg _ (sub_pos.mpr hab).le
      have h := hz.2.2
      change z.im ≤ b + (d - b) * t at h
      linarith
    let weights : Fin 3 → ℝ := ![1 - t - s, s, t]
    let vertices : Fin 3 → ℂ := ![⟨0, a⟩, ⟨0, b⟩, ⟨c, d⟩]
    have hmem := (convex_convexHull ℝ
      ({(⟨0, a⟩ : ℂ), (⟨0, b⟩ : ℂ), (⟨c, d⟩ : ℂ)} : Set ℂ)).sum_mem
      (t := Finset.univ) (w := weights) (z := vertices)
      (by intro i _; fin_cases i; exact hleft; exact hs; exact ht)
      (by simp [weights, Fin.sum_univ_three])
      (by intro i _; apply subset_convexHull; fin_cases i <;> simp [vertices])
    have he : (∑ i ∈ (Finset.univ : Finset (Fin 3)), weights i • vertices i) = z := by
      simp only [Fin.sum_univ_three]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
        change (1 - t - s) * 0 + s * 0 + t * c = z.re
        dsimp only [t]
        field_simp
        ring
      · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
        change (1 - t - s) * a + s * b + t * d = z.im
        dsimp only [s]
        field_simp [sub_ne_zero.mpr hab.ne']
        ring
    exact he ▸ hmem
  · apply convexHull_min _ (convex_affineVerticalTriangle a b c d)
    intro z hz
    rcases hz with rfl | rfl | rfl
    · simp [affineVerticalTriangle, affineSideHeight, hab.le]
    · simp [affineVerticalTriangle, affineSideHeight, hab.le]
    · simp [affineVerticalTriangle, affineSideHeight, hc.ne', hc.le]

end WP.Geometry.HyperbolicGaussBonnet
