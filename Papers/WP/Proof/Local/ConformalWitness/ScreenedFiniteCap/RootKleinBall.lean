import Papers.WP.Proof.Geometry.HyperbolicDirichletGeometry

/-! The original hyperbolic root ball is convex in the Klein chart. In
particular the whole contact-testing segment stays in the same ball. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet

private theorem klein_norm_sq_rootDist (z : ℍ) :
    ‖klein z‖ ^ 2 = 1 - (Real.cosh (dist UpperHalfPlane.I z))⁻¹ ^ 2 := by
  have h : Real.cosh (dist UpperHalfPlane.I z) = kleinDenom z / (2 * z.im) := by
    rw [UpperHalfPlane.cosh_dist']
    simp only [UpperHalfPlane.I_re, UpperHalfPlane.I_im, zero_sub, neg_sq, one_pow,
      mul_one, kleinDenom]
    ring
  rw [h, inv_div, div_pow, mul_pow]
  have he := klein_normSq_identity z
  rw [Complex.normSq_eq_norm_sq] at he
  norm_num at he ⊢
  linarith only [he]

private theorem klein_norm_le_iff_rootDist_le (z w : ℍ) :
    ‖klein z‖ ≤ ‖klein w‖ ↔ dist UpperHalfPlane.I z ≤ dist UpperHalfPlane.I w := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    klein_norm_sq_rootDist, klein_norm_sq_rootDist]
  have hZ := Real.cosh_pos (dist UpperHalfPlane.I z)
  have hW := Real.cosh_pos (dist UpperHalfPlane.I w)
  rw [sub_le_sub_iff_left, sq_le_sq₀ (inv_pos.mpr hW).le (inv_pos.mpr hZ).le,
    inv_le_inv₀ hW hZ, Real.cosh_le_cosh, abs_of_nonneg dist_nonneg,
    abs_of_nonneg dist_nonneg]

/-- A Klein segment with both endpoints in the actual hyperbolic
closed root ball is wholly inside it, with no radius enlargement. -/
theorem kleinSegment_in_rootBall (R : ℝ) (x y : ℍ)
    (hx : dist UpperHalfPlane.I x ≤ R) (hy : dist UpperHalfPlane.I y ≤ R)
    (t : unitInterval) : dist UpperHalfPlane.I (kleinSegment x y t) ≤ R := by
  have hBound : ‖klein (kleinSegment x y t)‖ ≤ max ‖klein x‖ ‖klein y‖ := by
    rw [klein_kleinSegment]
    calc
      _ ≤ ‖(1 - (t : ℝ)) • klein x‖ + ‖(t : ℝ) • klein y‖ := norm_add_le _ _
      _ = (1 - (t : ℝ)) * ‖klein x‖ + (t : ℝ) * ‖klein y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr t.property.2), abs_of_nonneg t.property.1]
      _ ≤ (1 - (t : ℝ)) * max ‖klein x‖ ‖klein y‖ +
          (t : ℝ) * max ‖klein x‖ ‖klein y‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr t.property.2))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) t.property.1)
      _ = _ := by ring
  rcases le_total ‖klein x‖ ‖klein y‖ with h | h
  · rw [max_eq_right h] at hBound
    exact ((klein_norm_le_iff_rootDist_le _ _).mp hBound).trans hy
  · rw [max_eq_left h] at hBound
    exact ((klein_norm_le_iff_rootDist_le _ _).mp hBound).trans hx

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
