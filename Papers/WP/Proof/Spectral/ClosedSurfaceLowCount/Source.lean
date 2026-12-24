import Papers.WP.Proof.Spectral.ClosedSurfaceNetLowCount.Count
import Papers.WP.Proof.External.Classical.ClosedSurfaceLocalAnalysis

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory Finset
open scoped NNReal ENNReal Topology
namespace WP.V5.Spectral.NetLowCount
open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal

/-- Source-facing appO Step1: the exact approved ordinary local analysis is
supplied internally; all no-additive-count geometry is genuine OWN proof.
Normal metric/area/atlas/curvature/injectivity are still the SAME objects. -/
theorem bounded_geometry_positive_low_count
    (K eps : ℝ) (hK : 0 ≤ K) (heps : 0 < eps) :
    ∃ C s0 : ℝ, 0 < C ∧ 0 < s0 ∧
      ∀ (X : ProperPointedMeasured) [CompactSpace X] [ConnectedSpace X]
        (G : SmoothRealization X),
        (∀ i z, letI := G.charts
          z∈(G.atlas.chart i).target → |localCurvature G.weight i z| ≤ K) →
        (letI := G.charts; ENNReal.ofReal eps < globalInjectivityRadius G.weight) →
        ∀ s∈Ioc (0:ℝ) s0,
          positiveEigenCount X G.toConformalRealization s ≠ ⊤ ∧
          ((positiveEigenCount X G.toConformalRealization s).toNat:ℝ) ≤
            C*(X.measure univ).toReal*Real.sqrt s := by
  exact normal_positive_low_count WP.Geometry.Classical.closed_surface_local_analysis.1
    WP.Geometry.Classical.closed_surface_local_analysis.2 K eps hK heps

end WP.V5.Spectral.NetLowCount
