import Papers.WP.Proof.Geometry.ConformalMetricConstruction.Specification
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.CompactPathTopology
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.GeodesicUniqueness

noncomputable section
set_option autoImplicit false

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction.Classical

/-- The original path distance and original geodesic equation form the
compact smooth conformal metric dictionary. -/
theorem smooth_compact_metric_dictionary :
    WP.V5.Geometry.ConformalNormal.MetricConstruction.SmoothCompactMetricTarget := by
  intro M _ _ _ _ _ _ A w hw
  exact ⟨original_intrinsicEDist_comm w, original_intrinsicEDist_triangle w,
    original_intrinsicEDist_nhds_basis w, original_geodesicallyComplete w hw⟩

end WP.V5.Geometry.ConformalNormal.MetricConstruction.Classical
