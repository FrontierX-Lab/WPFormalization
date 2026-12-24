import Papers.WP.Proof.Geometry.ActualCorePI1.Topology
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Connected.LocallyConnected

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.RelativeIncidence
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet

/-- The ACTUAL closed convex quotient, including its physical boundary,
is locally connected by the convex Klein image and its genuine covering.
No manifold, Jordan collar or one-exterior-side field is assumed. -/
theorem convexQuotient_locallyConnected (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Set ℍ)
    (hi : Invariant Γ C) (hc : GeodesicallyConvex C) :
    LocallyConnectedSpace (Space Γ C) := by
  let : LocallyPathConnectedSpace (klein '' C) :=
    (convex_klein_image C hc).locallyPathConnectedSpace
  let : LocallyConnectedSpace C :=
    (klein_chart_openEmbedding.isEmbedding.homeomorphImage C).locallyConnectedSpace
  exact ((CorePI1.restrictedProjection_covering Γ C hi).isQuotientMap
    (restrictedProjection_surjective Γ C)).isCoinducing.locallyConnectedSpace

end WP.V5.Stage1.RelativeIncidence
