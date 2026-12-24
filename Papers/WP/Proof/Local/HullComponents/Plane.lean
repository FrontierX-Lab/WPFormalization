import Papers.WP.Proof.Local.HullComponents.Chains
import Papers.WP.Proof.Local.ClusterHulls.PlaneOnly

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.HullComponents
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut
open WP.V5.Local.ClusterHulls
open WP.External.ShortSupportingPieceGeometry

/-- Distinct genuine CONNECTED components of the actual finite lifted graph
have disjoint hull interiors. Their actual full-line/intersection-chain
hypotheses are PROVED. The only external input is the approved independent
plane convex-hull theorem, with no covering/component dictionary admission. -/
theorem distinct_component_hull_interiors_disjoint (Delta : Subgroup SL(2,ℝ))
    [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
    (F : Finset (Classes.Primitive Delta)) (p q : ℍ)
    (hne : connectedComponentIn (upstairsCut Delta F) p ≠ connectedComponentIn (upstairsCut Delta F) q) :
    Disjoint (interior (closedGeodesicHull (connectedComponentIn (upstairsCut Delta F) p)))
      (interior (closedGeodesicHull (connectedComponentIn (upstairsCut Delta F) q))) := by
  have hDisj : Disjoint (connectedComponentIn (upstairsCut Delta F) p)
      (connectedComponentIn (upstairsCut Delta F) q) := by
    rw [Set.disjoint_left]
    intro z hzP hzQ
    exact hne ((connectedComponentIn_eq hzP).trans (connectedComponentIn_eq hzQ).symm)
  have hh := (Classical.line_hull_geometry (nativeComponentLines Delta F p)
    (fun L hL => nativeComponentLine_isLine Delta F p ⟨L,hL⟩)
    (nativeComponentLines_intersectionConnected Delta F p)).1
    (nativeComponentLines Delta F q)
    (fun L hL => nativeComponentLine_isLine Delta F q ⟨L,hL⟩)
    (nativeComponentLines_intersectionConnected Delta F q)
    (by rwa [nativeComponentLines_union,nativeComponentLines_union])
  rwa [nativeComponentLines_union,nativeComponentLines_union] at hh

end WP.V5.Local.HullComponents
