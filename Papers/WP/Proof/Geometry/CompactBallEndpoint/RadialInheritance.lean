import Papers.WP.Proof.Geometry.CompactBallRestriction.Inward

/-! Genuine radial inheritance in the SAME ambient root ball. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory
open scoped NNReal
namespace WP.V5.MeasuredGeometry.BallEndpoint

theorem nullRadialBoundary_closedBall (X : PointedMeasured) (R r : ℝ≥0)
    (hr : NullRadialBoundary X r) :
    NullRadialBoundary (closedBallSpace X R) r := by
  change (X.measure.comap (Subtype.val : closedBall X.root (R : ℝ) → X))
    (sphere (closedBallSpace X R).root (r : ℝ)) = 0
  rw [comap_subtype_coe_apply isClosed_closedBall.measurableSet]
  apply measure_mono_null _ hr
  rintro x ⟨y,hy,rfl⟩
  exact hy

theorem rooted_geodesic_proper_ball (X : ProperPointedMeasured)
    (hX : Geodesic X.toPointedMeasured) (R : ℝ≥0) :
    CompactBallRestriction.RootGeodesic (X.closedBall R).toPointedMeasured :=
  CompactBallRestriction.rootGeodesic_closedBall X.toPointedMeasured
    (CompactBallRestriction.geodesic_implies_rootGeodesic X.toPointedMeasured hX) R

end WP.V5.MeasuredGeometry.BallEndpoint
