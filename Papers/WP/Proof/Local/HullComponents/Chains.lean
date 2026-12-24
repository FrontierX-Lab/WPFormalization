import Papers.WP.Proof.Local.HullComponents.NativeLines
import Papers.WP.Proof.Geometry.ActualCarrierChains.Topology

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.HullComponents
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut
open WP.V5.Local.ClusterHulls WP.V5.Stage1.CarrierChains

/-- The actual line family in a true CONNECTED lift component is connected
by finite nonempty-intersection chains. Local finiteness/closedness are
proved by the canonical actual lift-lines implementation; no path-component
identification or deferred covering dictionary is used. -/
theorem nativeComponentLines_intersectionConnected (Delta : Subgroup SL(2,ℝ))
    [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
    (F : Finset (Classes.Primitive Delta)) (p : ℍ) :
    IntersectionConnected (nativeComponentLines Delta F p) := by
  have hUnion : (⋃ L : nativeComponentLines Delta F p, L.val)=
      connectedComponentIn (upstairsCut Delta F) p := by
    simpa only [lineUnion,iUnion_subtype] using nativeComponentLines_union Delta F p
  intro L hL K hK
  have hChain := finite_intersection_chains_of_locallyFinite_closed
    (fun M : nativeComponentLines Delta F p => M.val)
    (nativeComponentLines_locallyFinite Delta F p)
    (nativeComponentLine_closed Delta F p) (nativeComponentLine_nonempty Delta F p)
    (by rw [hUnion]; exact isPreconnected_connectedComponentIn) ⟨L,hL⟩ ⟨K,hK⟩
  exact Relation.ReflTransGen.lift
    (r := fun U V : nativeComponentLines Delta F p => (U.val ∩ V.val).Nonempty)
    (fun U : nativeComponentLines Delta F p => U.val)
    (by intro U V hUV; exact ⟨U.property,V.property,hUV⟩) _ _ hChain

end WP.V5.Local.HullComponents
