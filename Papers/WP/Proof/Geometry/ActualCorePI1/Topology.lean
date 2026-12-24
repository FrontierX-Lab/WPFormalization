import Papers.WP.Proof.Geometry.CompactConvexTrueFaces
import Papers.WP.Proof.Geometry.ActualConvexDomainQuotientSurface
import Papers.WP.Proof.Geometry.HyperbolicLoops
import Mathlib.Analysis.Convex.Contractible

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.CorePI1
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet

/-- Every nonempty actual hyperbolically convex domain is contractible,
through its actual convex Klein image. No regularity or finite-area
hypothesis, nor a target group identification, is assumed. -/
theorem domain_contractible (C : Set ℍ) (hC : GeodesicallyConvex C) (hne : C.Nonempty) :
    ContractibleSpace C := by
  let : ContractibleSpace (klein '' C) :=
    (convex_klein_image C hC).contractibleSpace (hne.image klein)
  exact (klein_chart_openEmbedding.isEmbedding.homeomorphImage C).contractibleSpace

theorem domain_simplyConnected (C : Set ℍ) (hC : GeodesicallyConvex C) (hne : C.Nonempty) :
    SimplyConnectedSpace C := by
  let := domain_contractible C hC hne
  infer_instance

/-- The actual restricted orbit projection remains a genuine covering
map, including the physical boundary points of a closed convex core. -/
theorem restrictedProjection_covering (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Set ℍ) (hi : Invariant Γ C) :
    IsCoveringMap (restrictedProjection Γ C) := by
  have h := (Loops.projection_isQuotientCoveringMap Γ).isCoveringMap.restrictPreimage (imageDomain Γ C)
  exact h.comp_homeomorph (saturationHomeomorph Γ C hi)

end WP.V5.Stage1.CorePI1
