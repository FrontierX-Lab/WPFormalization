import Papers.WP.Proof.Geometry.ActualFiniteCutComponents
import Papers.WP.Proof.Geometry.CoherentSL.Lift

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set
open scoped UpperHalfPlane MatrixGroups Pointwise
namespace WP.V5.Local.PositiveGenusScreen
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut WP.V5.Local.Representation
open WP.V5.Local WP.V5.Stage1.CoherentLift

/-- A genuine covering-component stabilizer inside the actual cut complement
maps into that SAME cut's matrix stabilizer. This uses the actual component,
not equality of an independently chosen subgroup with the carrier pi1. -/
theorem actual_component_stabilizer_mem_pieceGroup
    (Delta : Subgroup SL(2,ℝ)) (F : Finset (Classes.Primitive Delta))
    (U : Set ℍ) (z : ℍ) (hz : z∈U) (hU : U⊆cutOpen Delta F)
    (gamma : Delta)
    (hgamma : (fun x:ℍ=>gamma • x) '' connectedComponentIn U z=connectedComponentIn U z) :
    (gamma:SL(2,ℝ))∈pieceGroup Delta F z := by
  have hsub : connectedComponentIn U z⊆cutComponent Delta F z:=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hz) ((connectedComponentIn_subset U z).trans hU)
  have hgz : gamma • z∈cutComponent Delta F z:=
    hsub (hgamma.subset ⟨z,mem_connectedComponentIn hz,rfl⟩)
  exact Subgroup.mem_map.mpr ⟨gamma,
    mem_pieceStabilizer_of_point Delta F z gamma z (mem_cutComponent Delta F z (hU hz)) hgz,rfl⟩

/-- The original effective PSL stabilizer is transported through the SAME
supplied coherent lift, preserving the literal original matrix. -/
theorem actual_psl_component_stabilizer_mem_pieceGroup
    (Gamma : SurfaceGroup) (l : SL2Lift Gamma.val.group)
    (F : Finset (Classes.Primitive l.group)) (U : Set ℍ) (z : ℍ)
    (hz : z∈U) (hU : U⊆cutOpen l.group F) (gamma : l.group)
    (hgamma : (l.equivalence gamma:PSL2)∈
      (MulAction.stabilizer (Deck Gamma) (connectedComponentIn U z)).map Gamma.val.group.subtype) :
    (gamma:SL(2,ℝ))∈pieceGroup l.group F z := by
  obtain ⟨d,hd,he⟩:=Subgroup.mem_map.mp hgamma
  have hdg : d=l.equivalence gamma:=Subtype.ext he
  subst d
  apply actual_component_stabilizer_mem_pieceGroup l.group F U z hz hU gamma
  change (fun x:ℍ=>(l.equivalence gamma:PSL2) • x) '' connectedComponentIn U z=
    connectedComponentIn U z at hd
  simpa only [lift_action,Subgroup.smul_def] using hd

end WP.V5.Local.PositiveGenusScreen
