import Papers.WP.Proof.Geometry.KleinMobiusFormula

noncomputable section
open scoped UpperHalfPlane
open Matrix Set

namespace WP.Geometry.HyperbolicGaussBonnet

theorem kleinActionDenom_combo (g : GL (Fin 2) ℝ) (x y : ℂ) (a b : ℝ)
    (hab : a + b = 1) :
    kleinActionDenom g (a • x + b • y) = a * kleinActionDenom g x + b * kleinActionDenom g y := by
  simp only [kleinActionDenom, Complex.add_re, Complex.add_im, Complex.smul_re,
    Complex.smul_im, smul_eq_mul]
  linear_combination -(g 0 0 ^ 2 + g 1 0 ^ 2 + g 0 1 ^ 2 + g 1 1 ^ 2) * hab

theorem kleinActionNumer_combo (g : GL (Fin 2) ℝ) (x y : ℂ) (a b : ℝ)
    (hab : a + b = 1) :
    kleinActionNumer g (a • x + b • y) = a • kleinActionNumer g x + b • kleinActionNumer g y := by
  apply Complex.ext
  · simp only [kleinActionNumer, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, smul_eq_mul]
    linear_combination -(2 * g 0 0 * g 1 0 + 2 * g 0 1 * g 1 1) * hab
  · simp only [kleinActionNumer, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, smul_eq_mul]
    linear_combination -(g 0 0 ^ 2 - g 1 0 ^ 2 + g 0 1 ^ 2 - g 1 1 ^ 2) * hab

theorem kleinAction_mem_ball (g : GL (Fin 2) ℝ) {w : ℂ} (hw : w ∈ Metric.ball 0 1) :
    kleinAction g w ∈ Metric.ball 0 1 := by
  have hw' : ‖w‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hw
  rw [← klein_inverseKlein w hw', kleinAction_klein]
  simpa only [Metric.mem_ball, dist_zero_right] using klein_norm_lt_one
    (g • (⟨inverseKlein w, inverseKlein_im_pos w hw'⟩ : ℍ))

theorem kleinAction_inv (g : GL (Fin 2) ℝ) {w : ℂ} (hw : w ∈ Metric.ball 0 1) :
    kleinAction g⁻¹ (kleinAction g w) = w := by
  have hw' : ‖w‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hw
  rw [← klein_inverseKlein w hw', kleinAction_klein, kleinAction_klein, inv_smul_smul]

theorem kleinAction_inv_image (g : GL (Fin 2) ℝ) (s : Set ℂ) (hs : s ⊆ Metric.ball 0 1) :
    kleinAction g⁻¹ '' (kleinAction g '' s) = s := by
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    simpa only [kleinAction_inv g (hs hy)] using hy
  · intro hx
    exact ⟨kleinAction g x, ⟨x, hx, rfl⟩, kleinAction_inv g (hs hx)⟩

theorem kleinAction_image_convexHull_subset (g : GL (Fin 2) ℝ) (s : Set ℂ)
    (hs : s ⊆ Metric.ball 0 1) :
    kleinAction g '' convexHull ℝ s ⊆ convexHull ℝ (kleinAction g '' s) := by
  apply fractionalAffine_image_convexHull_subset (kleinActionNumer g) (kleinActionDenom g)
    (kleinActionNumer_combo g) (kleinActionDenom_combo g) (Metric.ball 0 1)
    (convex_ball (0 : ℂ) 1) _ s hs
  intro x hx
  exact kleinActionDenom_pos g x (by simpa only [Metric.mem_ball, dist_zero_right] using hx)

/-- The true GL action preserves genuine Euclidean convex hulls in Klein
coordinates. Both determinant signs are included. -/
theorem kleinAction_image_convexHull (g : GL (Fin 2) ℝ) (s : Set ℂ)
    (hs : s ⊆ Metric.ball 0 1) :
    kleinAction g '' convexHull ℝ s = convexHull ℝ (kleinAction g '' s) := by
  apply Subset.antisymm (kleinAction_image_convexHull_subset g s hs)
  have hs' : kleinAction g '' s ⊆ Metric.ball 0 1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact kleinAction_mem_ball g (hs hx)
  intro w hw
  have hwball : w ∈ Metric.ball 0 1 := convexHull_min hs' (convex_ball (0 : ℂ) 1) hw
  have hwi : kleinAction g⁻¹ w ∈ convexHull ℝ s := by
    rw [← kleinAction_inv_image g s hs]
    exact kleinAction_image_convexHull_subset g⁻¹ (kleinAction g '' s) hs' ⟨w, hw, rfl⟩
  refine ⟨kleinAction g⁻¹ w, hwi, ?_⟩
  simpa only [inv_inv] using kleinAction_inv g⁻¹ hwball

end WP.Geometry.HyperbolicGaussBonnet
