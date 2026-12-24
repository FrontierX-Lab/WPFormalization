import Papers.WP.Proof.Geometry.KleinCoordinates

noncomputable section
open scoped UpperHalfPlane
open Set

namespace WP.Geometry.HyperbolicGaussBonnet

theorem klein_inverseKlein (w : ℂ) (hw : ‖w‖ < 1) :
    klein (⟨inverseKlein w, inverseKlein_im_pos w hw⟩ : ℍ) = w := by
  let z : ℍ := ⟨inverseKlein w, inverseKlein_im_pos w hw⟩
  have hd : 0 < 1 - w.im := sub_pos.mpr ((Complex.im_le_norm w).trans_lt hw)
  have hn : 0 ≤ 1 - Complex.normSq w := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  have hz : z.re ^ 2 + z.im ^ 2 = (1 + w.im) / (1 - w.im) := by
    change (w.re / (1 - w.im)) ^ 2 + (Real.sqrt (1 - Complex.normSq w) / (1 - w.im)) ^ 2 = _
    rw [div_pow, div_pow, Real.sq_sqrt hn]
    simp only [Complex.normSq_apply]
    field_simp
    ring
  have hD : kleinDenom z = 2 / (1 - w.im) := by
    unfold kleinDenom
    rw [hz]
    field_simp
    ring
  change klein z = w
  apply Complex.ext
  · change 2 * z.re / kleinDenom z = w.re
    rw [hD]
    change 2 * (w.re / (1 - w.im)) / (2 / (1 - w.im)) = _
    field_simp
  · change (z.re ^ 2 + z.im ^ 2 - 1) / kleinDenom z = w.im
    rw [hz, hD]
    field_simp
    ring

theorem continuous_inverseKlein_ball :
    Continuous (fun w : Metric.ball (0 : ℂ) 1 => inverseKlein (w : ℂ)) := by
  have hd : ∀ w : Metric.ball (0 : ℂ) 1, 1 - (w : ℂ).im ≠ 0 := by
    intro w
    have hw : ‖(w : ℂ)‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using w.property
    exact (sub_pos.mpr ((Complex.im_le_norm (w : ℂ)).trans_lt hw)).ne'
  have hc : Continuous (fun w : Metric.ball (0 : ℂ) 1 =>
      (((w : ℂ).re / (1 - (w : ℂ).im) : ℝ) : ℂ) +
      ((Real.sqrt (1 - Complex.normSq (w : ℂ)) / (1 - (w : ℂ).im) : ℝ) : ℂ) * Complex.I) := by
    fun_prop (disch := first | exact hd | exact hd _)
  convert hc using 1
  funext w
  exact (Complex.re_add_im (inverseKlein (w : ℂ))).symm

/-- The actual homeomorphism from the original upper-half-plane to the
Euclidean open Klein disk. No metric, area, or convexity is redefined. -/
def kleinHomeomorph : ℍ ≃ₜ Metric.ball (0 : ℂ) 1 where
  toFun z := ⟨klein z, by simpa only [Metric.mem_ball, dist_zero_right] using klein_norm_lt_one z⟩
  invFun w := ⟨inverseKlein (w : ℂ), inverseKlein_im_pos (w : ℂ)
    (by simpa only [Metric.mem_ball, dist_zero_right] using w.property)⟩
  left_inv z := UpperHalfPlane.coe_injective (inverseKlein_klein z)
  right_inv w := Subtype.ext (klein_inverseKlein (w : ℂ)
    (by simpa only [Metric.mem_ball, dist_zero_right] using w.property))
  continuous_toFun := continuous_klein.subtype_mk (fun z =>
    by simpa only [Metric.mem_ball, dist_zero_right] using klein_norm_lt_one z)
  continuous_invFun :=
    UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr continuous_inverseKlein_ball

end WP.Geometry.HyperbolicGaussBonnet
