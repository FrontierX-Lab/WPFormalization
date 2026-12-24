import Papers.WP.Proof.Local.HullComponents.Convex
import Papers.WP.Proof.Local.GraphOrbits.Orbits
import Papers.WP.Proof.Local.CoreSL.TraceCut

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.HullComponents
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.GraphOrbits WP.V5.Local.ClusterHulls
open WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

/-- The actual original source inherits the proved native connected-line
hull dichotomy from the SAME given coherent lift and exact upstairs cut. -/
theorem original_distinct_component_hull_interiors_disjoint (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (l : SL2Lift (sourceDeck B.surface))
    (F : Finset B.curves.Primitive)
    (c d : ConnectedComponents (B.surface.project ⁻¹' carrier B F)) (hne : c ≠ d) :
    Disjoint (interior (closedGeodesicHull (liftedCarrierComponent B F c)))
      (interior (closedGeodesicHull (liftedCarrierComponent B F d))) := by
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  let FS := CoreSL.cutClasses B.surface hc B.curves l F
  have hPre : upstairsCut l.group FS=B.surface.project ⁻¹' carrier B F :=
    CoreSL.upstairsCut_eq B.surface hc B.curves l F
  obtain ⟨x,hxc⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨y,hyd⟩ := ConnectedComponents.surjective_coe d
  have hC : liftedCarrierComponent B F c=connectedComponentIn (upstairsCut l.group FS) x.val := by
    rw [hPre]
    exact carrier_component_eq_componentIn B F c x hxc
  have hD : liftedCarrierComponent B F d=connectedComponentIn (upstairsCut l.group FS) y.val := by
    rw [hPre]
    exact carrier_component_eq_componentIn B F d y hyd
  have hCC : connectedComponentIn (upstairsCut l.group FS) x.val ≠
      connectedComponentIn (upstairsCut l.group FS) y.val := by
    intro he
    have hCD := hC.trans (he.trans hD.symm)
    have hxD : x.val ∈ liftedCarrierComponent B F d := hCD.subset ⟨x.property,hxc⟩
    exact hne (hxc.symm.trans hxD.2)
  rw [hC,hD]
  exact distinct_component_hull_interiors_disjoint l.group FS x.val y.val hCC

end WP.V5.Local.HullComponents
