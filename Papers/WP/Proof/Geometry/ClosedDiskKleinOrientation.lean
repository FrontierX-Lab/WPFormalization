import Papers.WP.Proof.Geometry.ActualFreeSidePairing
import Papers.WP.Proof.Geometry.DeterminantGeometry

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric Matrix
open WP.Geometry.EuclideanConvexFan

namespace WP.Geometry.HyperbolicGaussBonnet

set_option maxHeartbeats 0 in
-- Clearing three genuine denominators leaves the accepted finite polynomial identity.
/-- The original accepted polygon determinant identity, transported with narrow imports.
All three actual denominators and both determinant signs are retained. -/
theorem kleinAction_orient_scaled (g : GL (Fin 2) ℝ) (a b c : ℂ)
    (ha : kleinActionDenom g a ≠ 0) (hb : kleinActionDenom g b ≠ 0)
    (hc : kleinActionDenom g c ≠ 0) :
    kleinActionDenom g a * kleinActionDenom g b * kleinActionDenom g c *
      orient (kleinAction g a) (kleinAction g b) (kleinAction g c) =
      8 * g.val.det ^ 3 * orient a b c := by
  simp only [orient, kleinAction, fractionalAffine, cross, Complex.sub_re, Complex.sub_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  field_simp
  dsimp only [kleinActionDenom, kleinActionNumer]
  rw [Matrix.det_fin_two]
  ring

/-- The actual rational action has the original determinant sign on every triple in the
whole closed Euclidean Klein disk, including ideal points. -/
theorem kleinAction_orient_sign_closed (g : GL (Fin 2) ℝ) (a b c : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    (0 < orient (kleinAction g a) (kleinAction g b) (kleinAction g c) ↔
      0 < g.val.det ^ 3 * orient a b c) ∧
    (orient (kleinAction g a) (kleinAction g b) (kleinAction g c) < 0 ↔
      g.val.det ^ 3 * orient a b c < 0) := by
  have hA := kleinActionDenom_pos_closed g a ha
  have hB := kleinActionDenom_pos_closed g b hb
  have hC := kleinActionDenom_pos_closed g c hc
  have hp : 0 < kleinActionDenom g a * kleinActionDenom g b * kleinActionDenom g c :=
    mul_pos (mul_pos hA hB) hC
  have he := kleinAction_orient_scaled g a b c hA.ne' hB.ne' hC.ne'
  constructor
  · constructor <;> intro hh
    · have hh' := mul_pos hp hh
      rw [he] at hh'
      nlinarith
    · have hh' : 0 < 8 * (g.val.det ^ 3 * orient a b c) := by positivity
      rw [← mul_assoc, ← he] at hh'
      exact (mul_pos_iff_of_pos_left hp).mp hh'
  · constructor <;> intro hh
    · have hh' := mul_neg_of_pos_of_neg hp hh
      rw [he] at hh'
      nlinarith
    · have hh' : 8 * (g.val.det ^ 3 * orient a b c) < 0 := by linarith
      rw [← mul_assoc, ← he] at hh'
      by_contra hn
      exact (not_le_of_gt hh') (mul_nonneg hp.le (le_of_not_gt hn))

/-- SL2 preserves the strict orientation of actual closed-disk triples. -/
theorem slKlein_orient_negative_iff (S : SL(2, ℝ)) (a b c : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    orient (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) a)
      (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) b)
      (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) c) < 0 ↔ orient a b c < 0 := by
  simpa using (kleinAction_orient_sign_closed (Matrix.SpecialLinearGroup.mapGL ℝ S)
    a b c ha hb hc).2

/-- The true rational action maps the full closed segment to the segment of its actual
images. Positivity on the whole closed disk includes both ideal endpoints. -/
theorem kleinAction_image_segment_closed (g : GL (Fin 2) ℝ) (a b : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    kleinAction g '' segment ℝ a b = segment ℝ (kleinAction g a) (kleinAction g b) := by
  have hs : ({a, b} : Set ℂ) ⊆ closedBall 0 1 := by
    intro z hz
    rcases mem_insert_iff.mp hz with rfl | hz
    · simpa using ha
    · have hh : z = b := mem_singleton_iff.mp hz
      subst z
      simpa using hb
  have hd (w : ℂ) (hw : w ∈ convexHull ℝ ({a, b} : Set ℂ)) :
      0 < kleinActionDenom g w := by
    have hm := convexHull_min hs (convex_closedBall (0 : ℂ) 1) hw
    exact kleinActionDenom_pos_closed g w (by simpa using hm)
  have he := fractionalAffine_image_convexHull_eq (kleinActionNumer g) (kleinActionDenom g)
    (kleinActionNumer_combo g) (kleinActionDenom_combo g) ({a, b} : Set ℂ) hd
  simpa only [kleinAction, convexHull_pair, image_insert_eq, image_singleton] using he

end WP.Geometry.HyperbolicGaussBonnet
