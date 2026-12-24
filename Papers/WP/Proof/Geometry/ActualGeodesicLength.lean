import Papers.WP.Proof.External.ShortFillingGeometry
import Papers.WP.Proof.Geometry.SourceQuotientMetricBalls
import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import Mathlib.Topology.LocallyConstant.Basic

/-! Actual metric length of the quotient geodesic representative,
including its full period and original geodesic boundary components. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

open Set Metric Filter
open scoped UpperHalfPlane ENNReal

namespace WP.External.ShortFillingGeometry

open WP.External.HyperbolicPacking
universe u v

/-- The original quotient geodesic is parametrized by metric arc length,
even across the seams of a bordered quotient. -/
theorem actual_geodesic_arc_variation (B : BorderedGeometry.{u,v}) (p : B.curves.Primitive)
    (a b : ℝ) (hab : a ≤ b) :
    (eVariationOn (curveParam B p) (Icc a b)).toReal = b-a := by
  let A := B.curves.representative p
  let f := curveParam B p
  have hf : LipschitzWith 1 f := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    change dist (B.surface.project (A.axis s)) (B.surface.project (A.axis t)) ≤
      (↑(1 : NNReal) : ℝ) * dist s t
    simpa only [NNReal.coe_one,one_mul] using
      (B.surface.project_dist_le_on_domain (A.in_domain s) (A.in_domain t)).trans_eq
        (A.isometry.dist_eq s t)
  have hBV := hf.locallyBoundedVariationOn univ
  let F (t : ℝ) := variationOnFromTo f univ 0 t - t
  have hLocally : IsLocallyConstant F := by
    apply (IsLocallyConstant.iff_eventually_eq F).mpr
    intro s
    obtain ⟨r,hr,hIso⟩ := B.surface.exists_project_isometry_on_domain_ball (A.axis s)
    have hSegment (x y : ℝ) (hxy : x ≤ y) (hx : dist x s < r) (hy : dist y s < r) :
        variationOnFromTo f univ x y = y-x := by
      have hIcc : Icc x y ⊆ ball s r := by
        intro z hz
        rw [Real.dist_eq,abs_lt] at hx hy
        rw [mem_ball,Real.dist_eq,abs_lt]
        exact ⟨hx.1.trans_le (sub_le_sub_right hz.1 _),
          (sub_le_sub_right hz.2 _).trans_lt hy.2⟩
      have hDist (w z : ℝ) (hw : w ∈ Icc x y) (hz : z ∈ Icc x y) :
          edist (f w) (f z) = edist w z := by
        rw [edist_dist,edist_dist]
        have hLift (t : ℝ) (ht : t ∈ Icc x y) : A.axis t ∈ ball (A.axis s) r ∩ B.surface.domain :=
          ⟨by simpa only [mem_ball,A.isometry.dist_eq] using hIcc ht,A.in_domain t⟩
        have he := hIso (A.axis w) (hLift w hw) (A.axis z) (hLift z hz)
        change ENNReal.ofReal (dist (B.surface.project (A.axis w)) (B.surface.project (A.axis z))) =
          ENNReal.ofReal (dist w z)
        rw [he,A.isometry.dist_eq]
      have hv : eVariationOn f (Icc x y) = eVariationOn id (Icc x y) := by
        dsimp only [eVariationOn,id]
        congr 1 with q : 1
        apply Finset.sum_congr rfl
        intro i _
        exact hDist _ _ (q.2.prop.2 (i+1)) (q.2.prop.2 i)
      rw [variationOnFromTo.eq_of_le _ _ hxy,univ_inter,hv,eVariationOn_id_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)]
    filter_upwards [Metric.ball_mem_nhds s hr] with t ht
    change dist t s < r at ht
    have hs : dist s s < r := by simpa only [dist_self] using hr
    have hvar : variationOnFromTo f univ s t = t-s := by
      rcases le_total s t with h | h
      · exact hSegment s t h hs ht
      · rw [variationOnFromTo.eq_neg_swap f univ, hSegment t s h ht hs]
        ring
    have hAdd := variationOnFromTo.add hBV (mem_univ (0:ℝ)) (mem_univ s) (mem_univ t)
    dsimp only [F]
    linarith
  have hSub := variationOnFromTo.sub_right hBV (mem_univ (0:ℝ)) (mem_univ b) (mem_univ a)
  have hEq := hLocally.apply_eq_of_preconnectedSpace a b
  change (eVariationOn f (Icc a b)).toReal = b-a
  rw [←univ_inter (Icc a b),←variationOnFromTo.eq_of_le _ _ hab,←hSub]
  dsimp only [F] at hEq
  linarith

/-- One genuine circuit of a primitive representative has its original
length in the intrinsic ambient metric. -/
theorem original_geodesic_period_eq_metric_length (B : BorderedGeometry.{u,v})
    (p : B.curves.Primitive) :
    (eVariationOn (curveParam B p) (Icc 0 (B.curves.length p))).toReal = B.curves.length p := by
  simpa only [sub_zero] using actual_geodesic_arc_variation B p 0 (B.curves.length p)
    (B.curves.representative p).period_pos.le

/-- The formal boundary length is the sum of the actual arc lengths of
its original intrinsic boundary circles, including separately recorded
circles that project onto the same ambient geodesic after gluing. -/
theorem original_boundaryLength_eq_metric_length {B : BorderedGeometry.{u,v}}
    (R : BoundaryRealization B) :
    boundaryLength R = ∑ j, (eVariationOn (curveParam B (R.curve j))
      (Icc 0 (B.curves.length (R.curve j)))).toReal := by
  unfold boundaryLength
  simp only [original_geodesic_period_eq_metric_length]

end WP.External.ShortFillingGeometry
