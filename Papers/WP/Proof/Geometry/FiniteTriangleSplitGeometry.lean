import Papers.WP.Proof.Geometry.FiniteTriangleSLNormalization
import Mathlib.Analysis.Convex.Join

noncomputable section
open scoped UpperHalfPlane
open Set MeasureTheory
open WP.Geometry.EuclideanConvexFan

namespace WP.Geometry.HyperbolicGaussBonnet

theorem finite_segment_split (a b c : ℂ) (hb : b ∈ openSegment ℝ a c) :
    segment ℝ a c = segment ℝ a b ∪ segment ℝ b c := by
  have hline : b ∈ range (AffineMap.lineMap a c : ℝ → ℂ) := by
    rw [openSegment_eq_image_lineMap] at hb
    obtain ⟨t, _, he⟩ := hb
    exact ⟨t, he⟩
  apply Subset.antisymm
  · intro x hx
    rw [← insert_endpoints_openSegment] at hx
    rcases hx with hx | hx | hx
    · rw [hx]; exact Or.inl (left_mem_segment ℝ a b)
    · rw [hx]; exact Or.inr (right_mem_segment ℝ b c)
    have hh := openSegment_subset_union (𝕜 := ℝ) a c hline hx
    rcases hh with he | h | h
    · rw [he]; exact Or.inl (right_mem_segment ℝ a b)
    · exact Or.inl (openSegment_subset_segment _ _ _ h)
    · exact Or.inr (openSegment_subset_segment _ _ _ h)
  · apply union_subset
    · exact (convex_segment (𝕜 := ℝ) a c).segment_subset (left_mem_segment ℝ a c)
        (openSegment_subset_segment _ _ _ hb)
    · exact (convex_segment (𝕜 := ℝ) a c).segment_subset (openSegment_subset_segment _ _ _ hb)
        (right_mem_segment ℝ a c)

/-- Exact original convex-hull split along a genuine point on one side. -/
theorem finite_triangle_split (a b d c : ℂ) (hb : b ∈ openSegment ℝ a d) :
    convexHull ℝ {a, d, c} = convexHull ℝ {a, b, c} ∪ convexHull ℝ {b, d, c} := by
  rw [← convexJoin_segment_singleton, finite_segment_split a b d hb,
    convexJoin_union_left, convexJoin_segment_singleton, convexJoin_segment_singleton]

theorem finite_hull_swap (a b c : ℂ) :
    convexHull ℝ {a, b, c} = convexHull ℝ {b, a, c} := by rw [Set.insert_comm a b]

theorem finite_vertical_klein_height (p q : ℍ) (hp : p.re = 0) (hq : q.re = 0)
    (hh : p.im < q.im) : (klein p).im < (klein q).im := by
  have hsq : p.im ^ 2 < q.im ^ 2 := by nlinarith [p.im_pos, q.im_pos]
  change (p.re ^ 2 + p.im ^ 2 - 1) / kleinDenom p <
    (q.re ^ 2 + q.im ^ 2 - 1) / kleinDenom q
  rw [div_lt_div_iff₀ (kleinDenom_pos p) (kleinDenom_pos q)]
  dsimp only [kleinDenom]
  rw [hp, hq]
  nlinarith

theorem finite_vertical_klein_between (p q : ℍ) (hp : p.re = 0) (hq : q.re = 0)
    (hh : p.im < q.im) : klein q ∈ openSegment ℝ (klein p) Complex.I := by
  let a := (klein p).im
  let b := (klein q).im
  have hab : a < b := finite_vertical_klein_height p q hp hq hh
  have hb : b < 1 := (Complex.im_le_norm _).trans_lt (klein_norm_lt_one q)
  have ha : a < 1 := hab.trans hb
  let t := (b - a) / (1 - a)
  have ht : 0 < t := div_pos (sub_pos.mpr hab) (sub_pos.mpr ha)
  have ht1 : t < 1 := (div_lt_one (sub_pos.mpr ha)).mpr (by linarith)
  refine ⟨1 - t, t, by linarith, ht, by ring, ?_⟩
  apply Complex.ext
  · simp [klein, hp, hq]
  · simp only [Complex.add_im, Complex.smul_im, Complex.I_im, smul_eq_mul]
    change (1 - t) * a + t * 1 = b
    dsimp only [t]
    field_simp [(sub_pos.mpr ha).ne']
    ring

theorem finite_opposite_triangles_inter_line (a d b c : ℂ)
    (ha : 0 < orient b c a) (hd : orient b c d < 0) :
    convexHull ℝ {a, b, c} ∩ convexHull ℝ {d, b, c} ⊆ {z | orient b c z = 0} := by
  rintro z ⟨hza, hzd⟩
  have h₁ := convexHull_orient_nonneg b c {a, b, c} (by
    intro x hx
    rcases hx with rfl | rfl | rfl
    exacts [ha.le, by simp, by simp]) z hza
  have h₂ := convexHull_orient_nonneg c b {d, b, c} (by
    intro x hx
    rcases hx with rfl | rfl | rfl
    · rw [orient_reverse]; linarith
    · simp
    · simp) z hzd
  rw [orient_reverse] at h₂
  exact le_antisymm (by linarith) h₁

/-- Common points of the finite part and the smaller actual one-ideal triangle lie
on their original common geodesic line; both sides of the vertical first edge are covered. -/
theorem finite_vertical_inter_line (p q r : ℍ) (hp : p.re = 0) (hq : q.re = 0)
    (hh : p.im < q.im) (hr : r.re ≠ 0) :
    convexHull ℝ {klein p, klein q, klein r} ∩
      convexHull ℝ {Complex.I, klein q, klein r} ⊆
        {z | orient (klein q) (klein r) z = 0} := by
  have hp0 : (klein p).re = 0 := by simp [klein, hp]
  have hq0 : (klein q).re = 0 := by simp [klein, hq]
  have hheight := finite_vertical_klein_height p q hp hq hh
  have hqI : (klein q).im < 1 := (Complex.im_le_norm _).trans_lt (klein_norm_lt_one q)
  have hr0 : (klein r).re ≠ 0 := by
    change 2 * r.re / kleinDenom r ≠ 0
    exact div_ne_zero (mul_ne_zero (by norm_num) hr) (kleinDenom_pos r).ne'
  have hap : orient (klein q) (klein r) (klein p) =
      (klein r).re * ((klein p).im - (klein q).im) := by
    simp [orient, cross, hq0, hp0]
  have hai : orient (klein q) (klein r) Complex.I =
      (klein r).re * (1 - (klein q).im) := by simp [orient, cross, hq0]
  rcases hr0.lt_or_gt with hn | hn
  · exact finite_opposite_triangles_inter_line _ _ _ _
      (by rw [hap]; exact mul_pos_of_neg_of_neg hn (sub_neg.mpr hheight))
      (by rw [hai]; exact mul_neg_of_neg_of_pos hn (sub_pos.mpr hqI))
  · intro z hz
    exact finite_opposite_triangles_inter_line Complex.I (klein p) (klein q) (klein r)
      (by rw [hai]; exact mul_pos hn (sub_pos.mpr hqI))
      (by rw [hap]; exact mul_neg_of_pos_of_neg hn (sub_neg.mpr hheight)) ⟨hz.2, hz.1⟩

/-- Actual Poincare nullity of the common finite geodesic, via its constructed real-centered
semicircle. No nullity is inferred from the Klein homeomorphism. -/
theorem volume_finite_klein_line (p q : ℍ) (hx : p.re ≠ q.re) :
    volume {z : ℍ | orient (klein p) (klein q) (klein z) = 0} = 0 := by
  obtain ⟨c, R, hR, hp, hq⟩ := finite_pair_real_circle p q hx
  apply measure_mono_null _ (volume_semicircle c R hR.le)
  intro z hz
  change orient (klein p) (klein q) (klein z) = 0 at hz
  have he := oneIdeal_circle_orient_identity p q z c R
  simp only [hp, hq, sub_self, mul_zero, add_zero, hz] at he
  have hc : 4 * (q.re - p.re) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hx.symm)
  exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left hc)

/-- This is the proved original geometric split and its genuine null common boundary. -/
theorem finite_vertical_volume_split (p q r : ℍ) (hp : p.re = 0) (hq : q.re = 0)
    (hh : p.im < q.im) (hr : r.re ≠ 0) :
    volume (oneIdealTriangle Complex.I p r) =
      volume (canonicalClosedDiskTriangle p (klein q) (klein r)) +
        volume (oneIdealTriangle Complex.I q r) := by
  have he := finite_triangle_split (klein p) (klein q) Complex.I (klein r)
    (finite_vertical_klein_between p q hp hq hh)
  rw [finite_hull_swap (klein p) Complex.I, finite_hull_swap (klein q) Complex.I] at he
  have he' := congrArg (fun s : Set ℂ => klein ⁻¹' s) he
  change oneIdealTriangle Complex.I p r =
    canonicalClosedDiskTriangle p (klein q) (klein r) ∪ oneIdealTriangle Complex.I q r at he'
  rw [he']
  apply measure_union₀
  · exact ((Set.Finite.isClosed_convexHull ℝ (by simp)).preimage
      continuous_klein).measurableSet.nullMeasurableSet
  · change volume (_ ∩ _) = 0
    have hx : q.re ≠ r.re := by rw [hq]; exact Ne.symm hr
    apply measure_mono_null _ (volume_finite_klein_line q r hx)
    exact fun z hz => finite_vertical_inter_line p q r hp hq hh hr ⟨hz.1, hz.2⟩

end WP.Geometry.HyperbolicGaussBonnet
