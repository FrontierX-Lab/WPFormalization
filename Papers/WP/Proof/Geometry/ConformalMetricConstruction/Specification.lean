import Papers.WP.Proof.Geometry.ConformalMetricConstruction.Elementary

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ENNReal ContDiff Manifold
namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

/-- UNINHABITED ordinary dictionary target. No theorem or axiom asserting
this target is supplied. Its metric is the original computed global-C1
path-length infimum, and its last clause is the original explicit ODE. -/
def SmoothCompactMetricTarget : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (A : CountableAtlas M) (w : AtlasWeight M A), SmoothWeight M w →
    (∀ p q : M, intrinsicEDist w p q = intrinsicEDist w q p) ∧
    (∀ p q r : M, intrinsicEDist w p r ≤ intrinsicEDist w p q + intrinsicEDist w q r) ∧
    (∀ p : M, (𝓝 p).HasBasis (fun ε : ℝ≥0∞ => 0 < ε)
      (fun ε => {q : M | intrinsicEDist w p q < ε})) ∧
    GeodesicallyComplete w

end WP.V5.Geometry.ConformalNormal.MetricConstruction
