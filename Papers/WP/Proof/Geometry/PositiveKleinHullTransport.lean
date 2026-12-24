import Papers.WP.Proof.Geometry.SLTwoIdealAngleTransport
import Papers.WP.Proof.Geometry.KleinConvexHull

noncomputable section
open Set

namespace WP.Geometry.HyperbolicGaussBonnet

/-- Positive real affine denominators give an actual convex image, by inverse
reweighting of convex coefficients. This also applies to genuine ideal vertices. -/
theorem convex_fractionalAffine_image (N : ℂ → ℂ) (D : ℂ → ℝ)
    (hN : ∀ x y : ℂ, ∀ a b : ℝ, a + b = 1 →
      N (a • x + b • y) = a • N x + b • N y)
    (hD : ∀ x y : ℂ, ∀ a b : ℝ, a + b = 1 →
      D (a • x + b • y) = a * D x + b * D y)
    (S : Set ℂ) (hS : Convex ℝ S) (hpos : ∀ x ∈ S, 0 < D x) :
    Convex ℝ (fractionalAffine N D '' S) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  have hxD := hpos x hx
  have hyD := hpos y hy
  let q := a / D x + b / D y
  have hq : 0 < q := by
    rcases ha.eq_or_lt with rfl | ha'
    · have hb' : b = 1 := by linarith
      simpa only [q, zero_div, zero_add, hb'] using one_div_pos.mpr hyD
    · exact add_pos_of_pos_of_nonneg (div_pos ha' hxD) (div_nonneg hb hyD.le)
  let α := (a / D x) / q
  let β := (b / D y) / q
  have hα : 0 ≤ α := div_nonneg (div_nonneg ha hxD.le) hq.le
  have hβ : 0 ≤ β := div_nonneg (div_nonneg hb hyD.le) hq.le
  have hsum : α + β = 1 := by
    dsimp only [α, β]
    rw [← add_div]
    exact div_self hq.ne'
  have hαD : α * D x = a / q := by dsimp only [α]; field_simp
  have hβD : β * D y = b / q := by dsimp only [β]; field_simp
  have hden : α * D x + β * D y = 1 / q := by rw [hαD, hβD, ← add_div, hab]
  have hca : α * D x / (α * D x + β * D y) = a := by
    rw [hden, hαD]
    field_simp
  have hcb : β * D y / (α * D x + β * D y) = b := by
    rw [hden, hβD]
    field_simp
  refine ⟨α • x + β • y, hS hx hy hα hβ hsum, ?_⟩
  rw [fractionalAffine_combo N D hN hD x y α β hsum hxD.ne' hyD.ne', hca, hcb]

theorem fractionalAffine_image_convexHull_eq (N : ℂ → ℂ) (D : ℂ → ℝ)
    (hN : ∀ x y : ℂ, ∀ a b : ℝ, a + b = 1 →
      N (a • x + b • y) = a • N x + b • N y)
    (hD : ∀ x y : ℂ, ∀ a b : ℝ, a + b = 1 →
      D (a • x + b • y) = a * D x + b * D y)
    (s : Set ℂ) (hpos : ∀ x ∈ convexHull ℝ s, 0 < D x) :
    fractionalAffine N D '' convexHull ℝ s = convexHull ℝ (fractionalAffine N D '' s) := by
  refine (fractionalAffine_image_convexHull_subset N D hN hD (convexHull ℝ s)
    (convex_convexHull ℝ s) hpos s (subset_convexHull ℝ s)).antisymm ?_
  apply convexHull_min
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, subset_convexHull ℝ s hx, rfl⟩
  · exact convex_fractionalAffine_image N D hN hD _ (convex_convexHull ℝ s) hpos

theorem kleinAction_polynomial_norm_identity (g : GL (Fin 2) ℝ) (w : ℂ) :
    kleinActionDenom g w ^ 2 - Complex.normSq (kleinActionNumer g w) =
      4 * (g 0 0 * g 1 1 - g 0 1 * g 1 0) ^ 2 * (1 - Complex.normSq w) := by
  simp only [kleinActionDenom, kleinActionNumer, Complex.normSq_apply]
  ring

/-- The actual rational Klein action retains the ideal circle wherever its genuine
denominator is nonzero; no fictitious projective action or boundary field is assumed. -/
theorem norm_kleinAction_of_norm_one (g : GL (Fin 2) ℝ) (w : ℂ)
    (hd : kleinActionDenom g w ≠ 0) (hw : ‖w‖ = 1) : ‖kleinAction g w‖ = 1 := by
  have hnorm : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw]; norm_num
  have hpoly := kleinAction_polynomial_norm_identity g w
  rw [hnorm] at hpoly
  have hN : Complex.normSq (kleinActionNumer g w) = kleinActionDenom g w ^ 2 := by
    nlinarith
  have hn : Complex.normSq (kleinAction g w) =
      (kleinActionDenom g w)⁻¹ ^ 2 * Complex.normSq (kleinActionNumer g w) := by
    simp only [kleinAction, fractionalAffine, Complex.normSq_apply,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  rw [hN] at hn
  have he : (kleinActionDenom g w)⁻¹ ^ 2 * kleinActionDenom g w ^ 2 = 1 := by
    field_simp
  rw [he, Complex.normSq_eq_norm_sq] at hn
  nlinarith [norm_nonneg (kleinAction g w)]

end WP.Geometry.HyperbolicGaussBonnet
