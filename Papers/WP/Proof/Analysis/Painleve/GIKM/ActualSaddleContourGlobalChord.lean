import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleContourRegularArc

/-! The quadratic growth of the original saddle contour gives a stronger global chord bound. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Set

private lemma saddleD_monotoneOn_nonneg : MonotoneOn saddleD (Ici (0 : ℝ)) := by
  intro s hs t ht hst
  unfold saddleD
  apply Real.sqrt_le_sqrt
  have h₂ : s ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs hst 2
  have h₄ : s ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ hs hst 4
  linarith

private lemma saddleP_monotoneOn_nonneg : MonotoneOn saddleP (Ici (0 : ℝ)) := by
  intro s hs t ht hst
  unfold saddleP
  apply Real.sqrt_le_sqrt
  have h₂ : s ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs hst 2
  have hD := saddleD_monotoneOn_nonneg hs ht hst
  linarith

lemma abs_le_saddleP (q : ℝ) : |q| ≤ saddleP q := by
  have hP := saddleP_ge_one q
  have hD := saddleD_ge_one q
  have hSq := saddleP_sq q
  by_contra! h
  have hLt := pow_lt_pow_left₀ h (by linarith : 0 ≤ saddleP q) (by norm_num : (2 : ℕ) ≠ 0)
  rw [sq_abs] at hLt
  linarith

private lemma saddleP_weighted_difference_nonneg {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ((s + t) / 2) * (t - s) ≤ saddleP t * t - saddleP s * s := by
  have hP : saddleP s ≤ saddleP t :=
    saddleP_monotoneOn_nonneg hs (hs.trans hst) hst
  have ht : 0 ≤ t := hs.trans hst
  have hPt : t ≤ saddleP t := by simpa only [abs_of_nonneg ht] using abs_le_saddleP t
  have hMul := mul_le_mul_of_nonneg_right hP hs
  calc
    _ ≤ t * (t - s) :=
      mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hst)
    _ ≤ saddleP t * (t - s) := mul_le_mul_of_nonneg_right hPt (sub_nonneg.mpr hst)
    _ ≤ _ := by nlinarith only [hMul]

private lemma saddleP_weighted_difference_of_le {s t : ℝ} (hst : s ≤ t) :
    ((|s| + |t|) / 2) * (t - s) ≤ saddleP t * t - saddleP s * s := by
  by_cases hs : 0 ≤ s
  · simpa only [abs_of_nonneg hs, abs_of_nonneg (hs.trans hst)] using
      saddleP_weighted_difference_nonneg hs hst
  by_cases ht : t ≤ 0
  · have hu : 0 ≤ -t := neg_nonneg.mpr ht
    have huv : -t ≤ -s := neg_le_neg hst
    have h := saddleP_weighted_difference_nonneg hu huv
    rw [saddleP_even, saddleP_even] at h
    rw [abs_of_nonpos (hst.trans ht), abs_of_nonpos ht]
    convert h using 1 <;> ring
  · have hs' : s ≤ 0 := (lt_of_not_ge hs).le
    have ht' : 0 ≤ t := (lt_of_not_ge ht).le
    have hS : -s ≤ saddleP s := by simpa only [abs_of_nonpos hs'] using abs_le_saddleP s
    have hT : t ≤ saddleP t := by simpa only [abs_of_nonneg ht'] using abs_le_saddleP t
    have hsMul := mul_le_mul_of_nonneg_right hS (neg_nonneg.mpr hs')
    have htMul := mul_le_mul_of_nonneg_right hT ht'
    rw [abs_of_nonpos hs', abs_of_nonneg ht']
    nlinarith only [hsMul, htMul, sq_nonneg (s + t)]

/-- The imaginary part of the actual saddle contour supplies a quadratic,
global chord bound, including pairs on opposite sides of the saddle. -/
theorem saddleContour_global_weighted_chord_lower {a : ℝ} (ha : 0 < a) (s t : ℝ) :
    3 * a * (|s| + |t|) * |t - s| ≤ ‖saddleContour a t - saddleContour a s‖ := by
  have hOrdered (u v : ℝ) (h : u ≤ v) :
      3 * a * (|u| + |v|) * (v - u) ≤ ‖saddleContour a v - saddleContour a u‖ := by
    have hd := saddleP_weighted_difference_of_le h
    have hScale := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 6 * a)
    have hIm : 3 * a * (|u| + |v|) * (v - u) ≤
        -((saddleContour a v).im - (saddleContour a u).im) := by
      rw [saddleContour_im, saddleContour_im]
      nlinarith only [hScale]
    rw [← sub_im] at hIm
    exact hIm.trans ((neg_le_abs _).trans (abs_im_le_norm _))
  rcases le_total s t with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact hOrdered s t h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub, norm_sub_rev, add_comm |s| |t|]
    exact hOrdered t s h

/-- Global saddle chords grow at least linearly in both parameter separation
and the combined radius, uniformly in the original positive deformation scale. -/
theorem saddleContour_global_chord_with_radius {a : ℝ} (ha : 0 < a) (s t : ℝ) :
    (3 * a / 2) * (1 + |s| + |t|) * |t - s| ≤ ‖saddleContour a t - saddleContour a s‖ := by
  have h₁ := saddleContour_chord_lower ha s t
  have h₂ := saddleContour_global_weighted_chord_lower ha s t
  have hp : 0 ≤ a * |t - s| := mul_nonneg ha.le (abs_nonneg _)
  nlinarith only [h₁, h₂, hp]

end WP.Analysis.PainleveKapaevSaddleActual
