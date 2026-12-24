import Papers.WP.Proof.RandomGeometry.V5BCNative.DecorationPath.CommonRoute
import Papers.WP.Proof.Geometry.ActualCuspCutoff.BorelHyperbolicSegment
import Papers.WP.Proof.Geometry.ActualFiniteCutGeodesicConvexity

/-! Smooth original geodesic legs between the finite route's points. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Set MeasureTheory
open scoped UpperHalfPlane unitInterval
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicModel.FiniteCut WP.V5.Spectral.PlanarCutoffs

namespace WP.V5.Brownian.BC.DecorationPath

open WP.V5.Brownian.BC.Geometry

private theorem triangleRegion_klein_convex : Convex ℝ (klein '' triangleRegion) := by
  let S : Set ℂ :=
    {z | 0 ≤ kleinVerticalForm 0 z ∧ kleinVerticalForm 1 z ≤ 0 ∧
      0 ≤ kleinCircleForm (1/2) (1/2) z}
  have hTriangle : triangleRegion = klein ⁻¹' S := by
    ext z
    have h₀ : 0 ≤ kleinVerticalForm 0 (klein z) ↔ 0 ≤ z.re := by
      rw [←mul_nonneg_iff_of_pos_left (kleinDenom_pos z),kleinVerticalForm_identity,sub_zero,
        mul_nonneg_iff_of_pos_left (by norm_num : (0:ℝ)<2)]
    have h₁ : kleinVerticalForm 1 (klein z) ≤ 0 ↔ z.re ≤ 1 := by
      simpa only [not_lt] using not_congr (kleinVerticalForm_pos_iff 1 z)
    have hR := kleinCircleForm_nonneg_iff (1/2) (1/2) z
    change z ∈ closedSemiIdealTriangle (1/2) (1/2) 0 Real.pi ↔ _
    simp only [mem_preimage,S,mem_ofPred_eq,h₀,h₁,hR]
    norm_num [closedSemiIdealTriangle]
  have hBall : range klein = Metric.ball (0 : ℂ) 1 := by
    ext u
    constructor
    · rintro ⟨z,rfl⟩
      simpa only [Metric.mem_ball,dist_zero_right] using klein_norm_lt_one z
    · intro hu
      exact ⟨kleinHomeomorph.symm ⟨u,hu⟩,
        congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨u,hu⟩)⟩
  rw [hTriangle,image_preimage_eq_inter_range,hBall]
  refine Convex.inter ?_ (convex_ball (0:ℂ) 1)
  intro u hu v hv a b ha hb hab
  rcases hu with ⟨hu₀,hu₁,huR⟩
  rcases hv with ⟨hv₀,hv₁,hvR⟩
  refine ⟨?_,?_,?_⟩
  · rw [kleinVerticalForm_combo _ _ _ _ _ hab]
    exact add_nonneg (mul_nonneg ha hu₀) (mul_nonneg hb hv₀)
  · rw [kleinVerticalForm_combo _ _ _ _ _ hab]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hu₁)
      (mul_nonpos_of_nonneg_of_nonpos hb hv₁)
  · rw [kleinCircleForm_combo _ _ _ _ _ _ hab]
    exact add_nonneg (mul_nonneg ha huR) (mul_nonneg hb hvR)

private theorem actual_triangle_leg_inside (z w : Triangle) (γ : ℝ → ℍ)
    (h₀ : γ 0 = z.val) (h₁ : γ 1 = w.val)
    (hMetric : ∀ s t : ℝ, dist (γ s) (γ t) = |s-t| * dist z.val w.val) :
    ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ triangleRegion := by
  intro t ht
  have hBetween : dist z.val (γ t) + dist (γ t) w.val = dist z.val w.val := by
    rw [←h₀,←h₁,hMetric,hMetric,hMetric,zero_sub,abs_neg,
      abs_of_nonneg ht.1,abs_of_nonpos (sub_nonpos.mpr ht.2)]
    norm_num
    ring
  have hImg := triangleRegion_klein_convex.segment_subset
    (show klein z.val ∈ klein '' triangleRegion from ⟨z.val,z.property,rfl⟩)
    (show klein w.val ∈ klein '' triangleRegion from ⟨w.val,w.property,rfl⟩)
    (metric_between_mem_klein_segment z.val w.val (γ t) hBetween)
  obtain ⟨x,hx,he⟩ := hImg
  exact (klein_injective he) ▸ hx

/-- The canonical Borel geodesic leg inside the original triangle. -/
def borelTriangleRouteLeg (z w : Triangle) (t : unitInterval) : Triangle :=
  ⟨borelHyperbolicSegment z.val w.val t,
    actual_triangle_leg_inside z w (borelHyperbolicSegment z.val w.val)
      (borelHyperbolicSegment_spec z.val w.val).1
      (borelHyperbolicSegment_spec z.val w.val).2.1
      (borelHyperbolicSegment_spec z.val w.val).2.2.2.1 t t.property⟩

theorem measurable_borelTriangleRouteLeg :
    Measurable (fun q : (Triangle × Triangle) × unitInterval =>
      borelTriangleRouteLeg q.1.1 q.1.2 q.2) := by
  let f (q : (Triangle × Triangle) × unitInterval) : (ℍ × ℍ) × ℝ :=
    ((q.1.1.val,q.1.2.val),q.2.val)
  have hf : Measurable f := ((measurable_subtype_coe.comp measurable_fst.fst).prodMk
    (measurable_subtype_coe.comp measurable_fst.snd)).prodMk
    (measurable_subtype_coe.comp measurable_snd)
  have h := measurable_borelHyperbolicSegment.comp hf
  exact h.subtype_mk

theorem borelTriangleRouteLeg_zero (z w : Triangle) : borelTriangleRouteLeg z w 0 = z :=
  Subtype.ext (borelHyperbolicSegment_spec z.val w.val).1

theorem borelTriangleRouteLeg_one (z w : Triangle) : borelTriangleRouteLeg z w 1 = w :=
  Subtype.ext (borelHyperbolicSegment_spec z.val w.val).2.1

/-- A real within-triangle route leg is smooth in the hyperbolic chart,
remains inside the original closed triangle, and has exactly its
hyperbolic endpoint distance as speed. -/
theorem actual_triangle_route_leg (z w : Triangle) :
    ∃ γ : ℝ → ℍ, γ 0 = z.val ∧ γ 1 = w.val ∧
      ContDiff ℝ 1 (fun t => (γ t : ℂ)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ triangleRegion) ∧
      (∀ s t : ℝ, dist (γ s) (γ t) = |s-t| * dist z.val w.val) ∧
      ∀ t : ℝ, ‖fderiv ℝ (fun s => (γ s : ℂ)) t 1‖ = (γ t).im * dist z.val w.val := by
  obtain ⟨h₀,h₁,hSmooth,hMetric,hSpeed⟩ := borelHyperbolicSegment_spec z.val w.val
  exact ⟨borelHyperbolicSegment z.val w.val,h₀,h₁,hSmooth,
    actual_triangle_leg_inside z w _ h₀ h₁ hMetric,hMetric,hSpeed⟩

end WP.V5.Brownian.BC.DecorationPath
