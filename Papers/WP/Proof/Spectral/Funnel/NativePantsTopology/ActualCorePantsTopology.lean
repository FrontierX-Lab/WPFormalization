import Papers.WP.Proof.Spectral.Funnel.NativePantsTopology.CorePantsBoundaryChart
import Papers.WP.Proof.Topology.Classical.RetainedStandardPantsChart

/-! Actual boundary-aware HP is an OWN composition on the SAME explicit
finite-seam core factory. It is NOT supplied by the ordinary chart leaf. -/
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Topology ENNReal
namespace WP.V5.Spectral.NativePantsTopologyProof
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.V5.Stage1 WP.External.PantsCluster WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.NativePantsBoundaryProof

theorem actual_core_hasPantsTopology (Gamma : Subgroup SL(2,ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (K : Set ℍ) (hi : Invariant Gamma K) (hc : IsClosed K) (hconv : GeodesicallyConvex K)
    (hgeo : LocallyGeodesicBoundary K) (o : ℍ) (ho : o ∈ interior K)
    (hB : IsCompact (boundary Gamma K))
    (hf : OrbitSurface.area Gamma (imageDomain Gamma K)≠⊤)
    (hCusps : Nat.card (ParabolicCuspClass Gamma)=2)
    (hBoundary : Nat.card (BoundaryPrimitiveClass Gamma K)=1)
    (hArea : OrbitSurface.area Gamma (imageDomain Gamma K)=ENNReal.ofReal (2*Real.pi)) :
    HasPantsTopology (CoreDoubleSeam.borderedGeometry Gamma K hi hc hconv hgeo o ho hB hf) := by
  obtain ⟨physical,_,_,hiff⟩ := actual_core_pants_boundary_chart Gamma K hi hc hconv hgeo
    o ho hB hf hCusps hBoundary hArea
  exact hiff.mpr (WP.Topology.Classical.retained_standard_pants_boundary_chart physical)

end WP.V5.Spectral.NativePantsTopologyProof
