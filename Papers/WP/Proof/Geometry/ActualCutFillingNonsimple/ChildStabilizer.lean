import Papers.WP.Proof.Geometry.ActualCutFillingNonsimple.NestedCuts
import Papers.WP.Proof.Geometry.ActualCutFillingNonsimple.FaceStabilizer
import Papers.WP.Proof.Geometry.ActualNativeCyclicMetric.ComponentGroup

/-! Actual new cut-group injection into the stabilizer of a genuine
complement face. Containment is proved from a true continuous projection,
not postulated as an abstract compatible subgroup field. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set _root_.Topology
open scoped UpperHalfPlane MatrixGroups Classical Pointwise
namespace WP.V5.CutFillingNonsimple
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Stage1.CyclicFaces WP.V5.Stage1.CyclicMetric

/-- A smaller real cut chamber in a genuine quotient subregion has its
actual group inject into that region's true lift stabilizer. -/
theorem child_group_cyclic_of_region (Delta:Subgroup SL(2,ℝ))
    [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
    (F E:Finset (Classes.Primitive Delta)) (hFE:F⊆E)
    (z w:ℍ) (hw:w∈cutComponent Delta F z) (hwE:w∈cutOpen Delta E)
    (U:Set (OrbitSurface (pieceGroup Delta F z)))
    (hSub:cutComponent Delta E w⊆OrbitSurface.projection (pieceGroup Delta F z) ⁻¹' U)
    [IsCyclic (MulAction.stabilizer (pieceGroup Delta F z)
      (connectedComponentIn (OrbitSurface.projection (pieceGroup Delta F z) ⁻¹' U) w))] :
    IsCyclic (pieceGroup Delta E w) :=by
  let K:=pieceGroup Delta F z
  let H:=MulAction.stabilizer K
    (connectedComponentIn (OrbitSurface.projection K ⁻¹' U) w)
  let i:(pieceGroup Delta E w)→*K:=Subgroup.inclusion (actual_group_mono_at Delta hFE z w hw hwE)
  have hc:cutComponent Delta E w⊆connectedComponentIn (OrbitSurface.projection K ⁻¹' U) w:=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_cutComponent Delta E w hwE) hSub
  have hi (g:pieceGroup Delta E w):i g∈H:=by
    obtain ⟨a,ha,he⟩:=Subgroup.mem_map.mp g.property
    have hwa:=mem_cutComponent Delta E w hwE
    have hga:(i g) • w∈cutComponent Delta E w:=by
      have hh:a • w∈cutComponent Delta E w:=
        (show (fun x:ℍ=>a • x) '' cutComponent Delta E w=cutComponent Delta E w from ha).subset ⟨w,hwa,rfl⟩
      change (g:SL(2,ℝ)) • w∈_
      rw [←he]
      exact hh
    exact mem_component_stabilizer_of_point K U w (i g) w (hc hwa) (hc hga)
  let j:(pieceGroup Delta E w)→*H:=i.codRestrict H hi
  exact isCyclic_of_injective j (fun a b hab=>Subtype.ext (congrArg (fun g:H=>(g:K).val) hab))

end WP.V5.CutFillingNonsimple
