import Papers.WP.Proof.Geometry.IntrinsicUniverseLift.Factory
import Papers.WP.Proof.Topology.ActualFiniteCutGlobalComponentFactory

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.ConnectedCut
open Set _root_.Topology
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge

/-- An actual connected carrier avoiding the actual finite cut lies in ONE
actual projected chamber. Neither a support piece nor a creator is assumed. -/
theorem preconnected_subset_ambientComponent
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (F : Finset (Classes.Primitive Γ)) (z : ℍ) (hz : z ∈ FiniteCut.cutOpen Γ F)
    (K : Set (OrbitSurface Γ)) (hK : IsPreconnected K)
    (hsub : K ⊆ FiniteCut.GlobalFactory.complement Γ F)
    (hbase : OrbitSurface.projection Γ z ∈ K) :
    K ⊆ FiniteCut.ambientComponentImage Γ F z := by
  let C := FiniteCut.GlobalFactory.complement Γ F
  let p : C := ⟨OrbitSurface.projection Γ z, hz⟩
  have hrel : IsPreconnected ((Subtype.val : C → OrbitSurface Γ) ⁻¹' K) := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [Subtype.image_preimage_coe, Set.inter_eq_right.mpr hsub]
    exact hK
  have hp : p ∈ (Subtype.val : C → OrbitSurface Γ) ⁻¹' K := hbase
  have hc := hrel.subset_connectedComponent hp
  have hu : p ∈ (Subtype.val : C → OrbitSurface Γ) ⁻¹'
      FiniteCut.ambientComponentImage Γ F z :=
    ⟨z, FiniteCut.mem_cutComponent Γ F z hz, rfl⟩
  have hcomp := (FiniteCut.GlobalFactory.relative_image_clopen Γ F z hz).connectedComponent_subset hu
  intro q hq
  exact hcomp (hc (show (⟨q, hsub hq⟩ : C) ∈ (Subtype.val : C → OrbitSurface Γ) ⁻¹' K from hq))

end WP.V5.Stage1.ConnectedCut
