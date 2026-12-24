import Papers.WP.Proof.Geometry.ActualDoubleClosedCarrier
import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Group
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeActualRootEuler

/-! If every essential frontier of an actual doubled contact spine is
an original seam, the original cut component has negative Euler one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open PrimitiveAxisBridge FiniteCut CompleteFiniteType
open WP.External.ShortRegularNeighborhoodGeometry
open WP.Critical.ShortConfiguration
open WP.V5.Stage1.CoreDoubleSeam WP.V5.Stage1.CarrierMonodromy
open WP.V5.Stage1.LeafNeighborhood WP.V5.Stage1.CoherentLift WP.V5.Stage1.StrongTrace
open WP.V5.Stage1.SourceLoops

variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ] [DiscreteTopology Γ]
variable (C : Set ℍ) (hInv : Invariant Γ C) (hClosed : IsClosed C)
variable (hConv : GeodesicallyConvex C) (hGeo : LocallyGeodesicBoundary C)
variable (o : ℍ) (ho : o ∈ interior C) (hB : IsCompact (boundary Γ C))

local notation "E" => wallEvenSL Γ C o ho
local notation "πD" => OrbitSurface.projection E
local notation "ι" => wallLeftMap Γ C o ho
local notation "T" => seamClasses Γ C hInv hClosed hConv hGeo o ho hB

section

include hInv hClosed hConv hGeo hB

set_option maxHeartbeats 1100000 in
-- Retaining the actual complete source and opaque geometric area witnesses through the core comparison.
/-- An actual two-vertex three-edge contact spine with only original seam
classes bounds the chosen component's negative Euler characteristic by one. -/
theorem actual_double_three_edge_euler_le_one_of_essential_seams :
    letI : DiscreteTopology E := wallEvenSL_discrete Γ C hInv hClosed hConv hGeo o ho
    letI : IsCancelSMul E ℍ := wallEvenSL_free Γ C hInv hClosed hConv hGeo o ho
    ∀ (hFinite : OrbitSurface.area E univ ≠ ⊤)
      (N : EmbeddedNetwork.{0,0} (OrbitSurface E)) (D : NeighborhoodData N),
      IsPreconnected N.support → SpineCollars D → N.vertices.card = 2 → Nat.card N.Edge = 3 →
      N.support ⊆ range ι → ∀ (z : ℍ), ∀ hzI : z ∈ interior C, ∀ hzN : πD z ∈ N.support,
        let B := completeBorderedGeometry E hFinite
        let l := completeBorderedGeometry_originalMatrixLift E hFinite
        let hzD : B.surface.project z ∈ D.region := interior_subset (D.support_interior hzN)
        let H := carrierSubgroup B.surface rfl l D.region z hzD
        ¬ IsCyclic H →
        (∀ b ∈ essentialGeodesics B N D WP.Topology.FiniteCyclicInterval.classics rfl
          (sourceLoopStraightening B rfl l), primitiveEquiv B.surface rfl B.curves l b ∈ T) →
        let hZ := interior_subset_cutOpen Γ C hInv hClosed hConv hGeo o ho hB hzI
        let hS := seamClasses_simple Γ C hInv hClosed hConv hGeo o ho hB
        let hD := seamClasses_disjoint Γ C hInv hClosed hConv hGeo o ho hB
        (FiniteCut.OriginalBD.borderedGeometry E T z hZ hFinite hS hD).negativeEuler ≤ 1 := by
  let : DiscreteTopology E := wallEvenSL_discrete Γ C hInv hClosed hConv hGeo o ho
  let : IsCancelSMul E ℍ := wallEvenSL_free Γ C hInv hClosed hConv hGeo o ho
  intro hFinite N D hConn hC hV hE hU z hzI hzN B l hzD H hNC hOld hZ hS hD
  let : PreconnectedSpace N.support := isPreconnected_iff_preconnectedSpace.mp hConn
  obtain ⟨hIncl,t,ht,hCard⟩ := actual_double_closed_chamber_three_edge_carrier
    Γ C hInv hClosed hConv hGeo o ho hFinite N D hConn hV hE hU z (interior_subset hzI) hzN
  have hComp : cutComponent E T z = cutComponent E T o := by
    symm
    apply cutComponent_eq_of_mem E T o z
    rw [cutComponent_eq_interior Γ C hInv hClosed hConv hGeo o ho hB]
    exact hzI
  have hPiece : pieceGroup E T z = Γ := by
    have hO := pieceGroup_eq Γ C hInv hClosed hConv hGeo o ho hB
    have hEq : pieceGroup E T z = pieceGroup E T o := by
      unfold pieceGroup pieceStabilizer
      rw [hComp]
    exact hEq.trans hO
  have hSub : H ≤ pieceGroup E T z := hPiece.symm ▸ hIncl
  have hEuler := actual_refined_root_negativeEuler_add_one_le_matrix_generators B rfl l N D
    WP.Topology.FiniteCyclicInterval.classics z hzD hC hzN t ht hNC T hZ hS hD hSub hOld
  exact Nat.le_of_add_le_add_right (hEuler.trans hCard)

end

end WP.Geometry.HyperbolicModel.ConvexDomain
