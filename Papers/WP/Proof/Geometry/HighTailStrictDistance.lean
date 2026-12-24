import Papers.WP.Proof.Geometry.HighTailDistanceBounds

noncomputable section
open scoped UpperHalfPlane
open Set Metric

namespace WP.Geometry.HyperbolicDirichlet

/-- Strict domination on the closed original half-period strip. Lower sites use the
strict quadratic bound; same-height sites are strictly beyond one whole period. -/
theorem dist_lt_of_high_strip_site (z o s : ℍ) (T δ : ℝ) (hT : 0 ≤ T) (hδ : 0 < δ)
    (hx : |z.re - o.re| ≤ T / 2)
    (hy : o.im * ((T / 2) ^ 2 + o.im ^ 2) < δ * z.im ^ 2)
    (hs : s.im ≤ o.im - δ ∨ (s.im = o.im ∧ T < |s.re - o.re|)) :
    dist z o < dist z s := by
  have hp : distancePolynomial o s z < 0 := by
    rw [distancePolynomial_centered]
    rcases hs with hlo | ⟨heq, hfar⟩
    · have hxs := square_bound_of_strip (z.re - o.re) T hT hx
      have hC : 0 ≤ (T / 2) ^ 2 + o.im ^ 2 := by positivity
      have h₁ := mul_le_mul_of_nonneg_left (add_le_add_right hxs (o.im ^ 2)) s.im_pos.le
      have h₂ := mul_le_mul_of_nonneg_right (show s.im ≤ o.im by linarith) hC
      have h₃ := mul_le_mul_of_nonneg_right (show δ ≤ o.im - s.im by linarith)
        (sq_nonneg z.im)
      have h₄ : 0 ≤ o.im * ((z.re - s.re) ^ 2 + s.im ^ 2) := by positivity
      nlinarith only [h₁, h₂, h₃, h₄, hy]
    · rw [heq]
      have hsq : (z.re - o.re) ^ 2 < (z.re - s.re) ^ 2 := by
        rw [abs_le] at hx
        rcases lt_abs.mp hfar with hleft | hright
        · have hm : 0 < (s.re - o.re) * (s.re + o.re - 2 * z.re) :=
            mul_pos (by linarith) (by linarith)
          nlinarith only [hm]
        · have hm : 0 < (o.re - s.re) * (2 * z.re - s.re - o.re) :=
            mul_pos (by linarith) (by linarith)
          nlinarith only [hm]
      have hm := mul_lt_mul_of_pos_left hsq o.im_pos
      nlinarith only [hm]
  apply lt_of_not_ge
  intro hle
  have hn := (dist_le_iff_distancePolynomial_nonpos s o z).mp hle
  have hanti : distancePolynomial s o z = -distancePolynomial o s z := by
    dsimp only [distancePolynomial]
    ring
  rw [hanti] at hn
  linarith

end WP.Geometry.HyperbolicDirichlet
