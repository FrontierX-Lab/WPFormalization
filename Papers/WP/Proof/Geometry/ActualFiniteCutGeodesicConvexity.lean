import Papers.WP.Proof.Geometry.ActualFiniteCutKleinConvexity
import Papers.WP.Proof.Geometry.FiniteTriangleSLNormalization
import Mathlib.Analysis.Convex.StrictConvexBetween

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge Axial ConvexDomain WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicDirichlet

/-- Equality in the log-height distance bound forces the genuine vertical geodesic. -/
lemma dist_log_height_eq_iff (p q : ℍ) :
    dist p q = dist (Real.log p.im) (Real.log q.im) ↔ p.re = q.re := by
  constructor
  · intro h
    let v : ℍ := ⟨⟨p.re, q.im⟩, q.im_pos⟩
    have hdist : dist p q = dist p v :=
      h.trans (UpperHalfPlane.dist_of_re_eq (z := p) (w := v) rfl).symm
    have hc := congrArg Real.cosh hdist
    rw [UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist'] at hc
    change ((p.re - q.re)^2 + p.im^2 + q.im^2) / (2*p.im*q.im) =
      ((p.re - p.re)^2 + p.im^2 + q.im^2) / (2*p.im*q.im) at hc
    have hh := (div_left_inj' (show 2*p.im*q.im ≠ 0 by positivity)).mp hc
    have hs : (p.re - q.re)^2 = 0 := by nlinarith only [hh]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  · exact UpperHalfPlane.dist_of_re_eq

/-- A point satisfying equality in the genuine metric triangle lies on the actual
vertical line through two vertical endpoints, with its height between theirs. -/
lemma vertical_metric_between (p q x : ℍ) (hp : p.re = 0) (hq : q.re = 0)
    (he : dist p x + dist x q = dist p q) :
    x.re = 0 ∧ Real.log x.im ∈ uIcc (Real.log p.im) (Real.log q.im) := by
  have hl := UpperHalfPlane.dist_log_im_le p x
  have hr := UpperHalfPlane.dist_log_im_le x q
  have ht := dist_triangle (Real.log p.im) (Real.log x.im) (Real.log q.im)
  have hv := UpperHalfPlane.dist_of_re_eq (hp.trans hq.symm)
  have hpx : dist p x = dist (Real.log p.im) (Real.log x.im) := by linarith
  have hxq : dist x q = dist (Real.log x.im) (Real.log q.im) := by linarith
  refine ⟨((dist_log_height_eq_iff p x).mp hpx).symm.trans hp, ?_⟩
  have habs : dist (Real.log p.im) (Real.log x.im) +
      dist (Real.log x.im) (Real.log q.im) =
      dist (Real.log p.im) (Real.log q.im) := by linarith
  simpa only [segment_eq_uIcc] using (dist_add_dist_eq_iff.mp habs).mem_segment

/-- The actual inverse-Klein chord covers every intermediate log-height on a vertical line. -/
lemma vertical_between_mem_klein_segment (p q x : ℍ)
    (hp : p.re = 0) (hq : q.re = 0) (hx : x.re = 0)
    (hb : Real.log x.im ∈ uIcc (Real.log p.im) (Real.log q.im)) :
    klein x ∈ segment ℝ (klein p) (klein q) := by
  let f := fun t : Icc (0 : ℝ) 1 => kleinSegment p q t
  have hf : Continuous f := (continuous_kleinSegment p).comp
    (continuous_const.prodMk continuous_id)
  have hl : Continuous (fun t => Real.log (f t).im) :=
    (UpperHalfPlane.continuous_im.comp hf).log (fun t => (f t).im_ne_zero)
  let t₀ : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let t₁ : Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have hlog : Real.log x.im ∈ range (fun t => Real.log (f t).im) := by
    rcases le_total (Real.log p.im) (Real.log q.im) with hle | hle
    · apply intermediate_value_univ t₀ t₁ hl
      simpa only [f, t₀, t₁, kleinSegment_zero, kleinSegment_one, uIcc_of_le hle] using hb
    · apply intermediate_value_univ t₁ t₀ hl
      simpa only [f, t₀, t₁, kleinSegment_zero, kleinSegment_one, uIcc_of_ge hle] using hb
  obtain ⟨t, ht⟩ := hlog
  have hvertical : (f t).re = 0 := by
    apply (kleinVerticalForm_zero_iff 0 _).mp
    rw [show klein (f t) = (1 - (t : ℝ)) • klein p + (t : ℝ) • klein q from
      klein_kleinSegment p q t]
    rw [kleinVerticalForm_combo _ _ _ _ _ (by ring),
      (kleinVerticalForm_zero_iff 0 p).mpr hp,
      (kleinVerticalForm_zero_iff 0 q).mpr hq]
    ring
  have hfe : f t = x := UpperHalfPlane.ext_re_im (hvertical.trans hx.symm)
    (Real.log_injOn_pos (f t).im_pos x.im_pos ht)
  rw [← hfe, show klein (f t) = (1 - (t : ℝ)) • klein p + (t : ℝ) • klein q from
    klein_kleinSegment p q t]
  exact ⟨1 - (t : ℝ), t, sub_nonneg.mpr t.property.2, t.property.1, by ring, rfl⟩

/-- Metric betweenness for the original hyperbolic metric implies genuine Klein betweenness. -/
theorem metric_between_mem_klein_segment (p q x : ℍ)
    (he : dist p x + dist x q = dist p q) :
    klein x ∈ segment ℝ (klein p) (klein q) := by
  obtain ⟨S, hp, hq⟩ := canonical_exists_pair_vertical p q
  have hi := isometry_smul ℍ S
  have hm : dist (S • p) (S • x) + dist (S • x) (S • q) = dist (S • p) (S • q) := by
    simpa only [hi.dist_eq] using he
  obtain ⟨hx, hb⟩ := vertical_metric_between _ _ _ hp hq hm
  have hv := vertical_between_mem_klein_segment _ _ _ hp hq hx hb
  let g := Matrix.SpecialLinearGroup.mapGL ℝ S⁻¹
  have hsub : {klein (S • p), klein (S • q)} ⊆ ball (0 : ℂ) 1 := by
    intro w hw
    simp only [mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl <;> simpa only [mem_ball, dist_zero_right] using klein_norm_lt_one _
  have himage := kleinAction_image_convexHull g {klein (S • p), klein (S • q)} hsub
  simp only [convexHull_pair, image_insert_eq, image_singleton] at himage
  have hh := himage.subset ⟨klein (S • x), hv, rfl⟩
  simp only [kleinAction_klein] at hh
  change klein (S⁻¹ • (S • x)) ∈
    segment ℝ (klein (S⁻¹ • (S • p))) (klein (S⁻¹ • (S • q))) at hh
  simpa only [inv_smul_smul] using hh

/-- The missing reverse bridge from actual Klein convexity to the existing isometric-line
predicate; every original real isometry and both parameter orders are retained. -/
theorem geodesicallyConvex_of_klein_convex (C : Set ℍ) (hC : Convex ℝ (klein '' C)) :
    GeodesicallyConvex C := by
  intro a ha s t hs ht r hr
  have hbt : Wbtw ℝ s r t := mem_segment_iff_wbtw.mp (by simpa only [segment_eq_uIcc] using hr)
  have he : dist (a s) (a r) + dist (a r) (a t) = dist (a s) (a t) := by
    simpa only [ha.dist_eq] using dist_add_dist_eq_iff.mpr hbt
  obtain ⟨y, hy, heq⟩ := hC.segment_subset ⟨a s, hs, rfl⟩ ⟨a t, ht, rfl⟩
    (metric_between_mem_klein_segment _ _ _ he)
  exact klein_injective heq ▸ hy

variable (Δ : Subgroup SL(2, ℝ)) [IsCancelSMul Δ ℍ]

/-- Genuine geodesic convexity of the real complement component, before closing it. -/
theorem cutComponent_geodesicallyConvex (F : Finset (Classes.Primitive Δ)) (z : ℍ) :
    GeodesicallyConvex (cutComponent Δ F z) :=
  geodesicallyConvex_of_klein_convex _ (component_klein_convex Δ F z)

/-- Genuine geodesic convexity of the actual closed domain for its actual stabilizer. -/
theorem pieceDomain_geodesicallyConvex (F : Finset (Classes.Primitive Δ)) (z : ℍ) :
    GeodesicallyConvex (pieceDomain Δ F z) :=
  geodesicallyConvex_of_klein_convex _ (pieceDomain_klein_convex Δ F z)

end WP.Geometry.HyperbolicModel.FiniteCut
