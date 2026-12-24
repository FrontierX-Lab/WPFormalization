import Papers.WP.Proof.Geometry.KleinHomeomorph

noncomputable section
open scoped UpperHalfPlane
open Set

namespace WP.Geometry.HyperbolicGaussBonnet

/-- Affine line equation of a real-centered hyperbolic semicircle in actual
Klein coordinates. -/
def kleinCircleForm (c R : ℝ) (w : ℂ) : ℝ :=
  (1 + c ^ 2 - R ^ 2) + (1 - c ^ 2 + R ^ 2) * w.im - 2 * c * w.re

def kleinVerticalForm (a : ℝ) (w : ℂ) : ℝ := w.re - a * (1 - w.im)

theorem kleinCircleForm_identity (c R : ℝ) (z : ℍ) :
    kleinDenom z * kleinCircleForm c R (klein z) =
      2 * ((z.re - c) ^ 2 + z.im ^ 2 - R ^ 2) := by
  have hd := kleinDenom_pos z
  dsimp only [kleinCircleForm, klein, kleinDenom] at *
  field_simp
  ring

theorem kleinVerticalForm_identity (a : ℝ) (z : ℍ) :
    kleinDenom z * kleinVerticalForm a (klein z) = 2 * (z.re - a) := by
  have hd := kleinDenom_pos z
  dsimp only [kleinVerticalForm, klein, kleinDenom] at *
  field_simp
  ring

theorem kleinCircleForm_zero_iff (c R : ℝ) (z : ℍ) :
    kleinCircleForm c R (klein z) = 0 ↔ (z.re - c) ^ 2 + z.im ^ 2 = R ^ 2 := by
  have h := kleinCircleForm_identity c R z
  have hd := kleinDenom_pos z
  constructor <;> intro he <;> nlinarith

theorem kleinCircleForm_pos_iff (c R : ℝ) (z : ℍ) :
    0 < kleinCircleForm c R (klein z) ↔ R ^ 2 < (z.re - c) ^ 2 + z.im ^ 2 := by
  have h := kleinCircleForm_identity c R z
  have hd := kleinDenom_pos z
  constructor <;> intro he <;> nlinarith

theorem kleinCircleForm_nonneg_iff (c R : ℝ) (z : ℍ) :
    0 ≤ kleinCircleForm c R (klein z) ↔ R ^ 2 ≤ (z.re - c) ^ 2 + z.im ^ 2 := by
  have h := kleinCircleForm_identity c R z
  have hd := kleinDenom_pos z
  constructor <;> intro he <;> nlinarith

theorem kleinVerticalForm_zero_iff (a : ℝ) (z : ℍ) :
    kleinVerticalForm a (klein z) = 0 ↔ z.re = a := by
  have h := kleinVerticalForm_identity a z
  have hd := kleinDenom_pos z
  constructor <;> intro he <;> nlinarith

theorem kleinVerticalForm_pos_iff (a : ℝ) (z : ℍ) :
    0 < kleinVerticalForm a (klein z) ↔ a < z.re := by
  have h := kleinVerticalForm_identity a z
  have hd := kleinDenom_pos z
  constructor <;> intro he <;> nlinarith

/-- The entire genuine semicircular geodesic maps to the corresponding
Euclidean chord, with no endpoints on the ideal boundary added. -/
theorem klein_image_semicircle (c R : ℝ) :
    klein '' {z : ℍ | (z.re - c) ^ 2 + z.im ^ 2 = R ^ 2} =
      Metric.ball (0 : ℂ) 1 ∩ {w : ℂ | kleinCircleForm c R w = 0} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨by simpa only [Metric.mem_ball, dist_zero_right] using klein_norm_lt_one z,
      (kleinCircleForm_zero_iff c R z).mpr hz⟩
  · rintro ⟨hw, he⟩
    have hn : ‖w‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hw
    let z : ℍ := ⟨inverseKlein w, inverseKlein_im_pos w hn⟩
    have hz : klein z = w := klein_inverseKlein w hn
    refine ⟨z, ?_, hz⟩
    exact (kleinCircleForm_zero_iff c R z).mp (hz.symm ▸ he)

theorem klein_image_vertical (a : ℝ) :
    klein '' {z : ℍ | z.re = a} =
      Metric.ball (0 : ℂ) 1 ∩ {w : ℂ | kleinVerticalForm a w = 0} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨by simpa only [Metric.mem_ball, dist_zero_right] using klein_norm_lt_one z,
      (kleinVerticalForm_zero_iff a z).mpr hz⟩
  · rintro ⟨hw, he⟩
    have hn : ‖w‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hw
    let z : ℍ := ⟨inverseKlein w, inverseKlein_im_pos w hn⟩
    have hz : klein z = w := klein_inverseKlein w hn
    refine ⟨z, ?_, hz⟩
    exact (kleinVerticalForm_zero_iff a z).mp (hz.symm ▸ he)

end WP.Geometry.HyperbolicGaussBonnet
