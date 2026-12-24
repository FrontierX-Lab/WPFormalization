import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteContourRootGeodesic
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.SourceMarginals

/-! The original proper plane metric is geodesic from its coded root.
The proof splits the same interval label legs that define its distances. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Metric WP.V5.MeasuredGeometry WP.V5.MeasuredGeometry.CompactBallRestriction
open scoped ENNReal

namespace WP.V5.Brownian.TangentCoding

/-- The actual plane quotient has exact splits along every distance. -/
theorem actual_planeContour_exact_split (w : ProperPlanePaths) (x y : labelledPlane w)
    (a : ℝ) (ha : 0 ≤ a) (haD : a ≤ dist x y) :
    ∃ v : labelledPlane w, dist x v ≤ a ∧ dist v y ≤ dist x y - a := by
  let X := w.val.1
  let z := w.val.2
  let f := planeCodeProjection X z
  let _ : ProperSpace (PlaneCodeSpace X z) := (labelledPlane w).proper
  have hEdge (s t : ℝ) (u : ℝ) (hu : 0 ≤ u) (huD : u ≤ (planeCost z s t).toReal) :
      ∃ v : PlaneCodeSpace X z, dist (f s) v ≤ u ∧ dist v (f t) ≤ (planeCost z s t).toReal - u := by
    have hCost (s t : ℝ) : (planeCost z s t).toReal = intervalLabelCost z s t :=
      ENNReal.toReal_ofReal (intervalLabelCost_nonneg z z.continuous s t)
    have hLeg (s t : ℝ) : dist (f s) (f t) ≤ intervalLabelCost z s t :=
      (codeProjection_dist_le (planeTreeSame X) (planeCost z) (fun _ _ => ENNReal.ofReal_ne_top) s t).trans_eq
        (hCost s t)
    rw [hCost] at huD ⊢
    obtain ⟨v, _, hL, hR⟩ := intervalLabelCost_original_split z z.continuous s t u hu huD
    exact ⟨f v, (hLeg s v).trans hL, (hLeg v t).trans hR⟩
  obtain ⟨s, rfl⟩ := planeCodeProjection_surjective X z x
  obtain ⟨t, rfl⟩ := planeCodeProjection_surjective X z y
  exact split_code_quotient (planeTreeSame X) (planeCost z) (fun _ _ => ENNReal.ofReal_ne_top)
    hEdge s t a ha haD

/-- Every point of the actual proper plane admits a geodesic from the
original contour root, in the same metric used by the area law. -/
theorem actual_planeContour_root_geodesic (w : ProperPlanePaths) :
    RootGeodesic (labelledPlane w).toPointedMeasured := by
  let Y := labelledPlane w
  let _ : ProperSpace Y.toPointedMeasured := Y.proper
  intro y
  exact proper_geodesic_of_exact_radial_split (actual_planeContour_exact_split w) Y.root y

end WP.V5.Brownian.TangentCoding
