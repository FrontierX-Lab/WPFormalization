import Papers.WP.Proof.Topology.ActualMarkedCoreLoopDeck
import Papers.WP.Proof.Geometry.CompactPhysicalCoreBoundary.Catalogue

/-! The marked physical circle and its original primitive boundary class coincide. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut.PhysicalCuspLabels

open ConvexDomain PrimitiveAxisBridge WP.External.HyperbolicPacking

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "D" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "hi" => pieceDomain_invariant Δ F z
local notation "hc" => pieceDomain_closed Δ F z
local notation "K" => ConnectedComponents (boundary D C)
local notation "A" => markedBoundaryPrimitiveAxis Δ F hs hd z hz

theorem markedBoundaryPrimitiveAxis_range (k : K) : range (A k).axis ⊆ frontier C := by
  let v := boundaryComponentLift Δ F hs hd z hz k
  change range (cutLiftAxis Δ v.val.1.val v.val.2) ⊆ frontier C
  rw [cutLiftAxis_range]
  exact v.property

/-- Literal primitive class of the original period generator of this
physical boundary component. -/
def markedBoundaryPrimitiveClass (k : K) : BoundaryPrimitiveClass D C :=
  ⟨Classes.classOf D (A k),by
    rw [Classes.trace_classOf]
    rintro _ ⟨p,hp,rfl⟩
    rw [←mem_preimage,preimage_frontier D C hi]
    exact markedBoundaryPrimitiveAxis_range Δ F hs hd z hz k hp⟩

/-- The actual native boundary-component/class correspondence sends this
very same original geometric primitive axis to its own marked component. -/
theorem markedBoundaryPrimitiveClass_component (k : K) :
    boundaryClassComponent D C hi hc (markedBoundaryPrimitiveClass Δ F hs hd z hz k) = k := by
  let c := markedBoundaryPrimitiveClass Δ F hs hd z hz k
  let q : boundary D C := physicalCircleSumMap Δ F hs hd z hz ⟨k,0⟩
  have hq : ConnectedComponents.mk q = k :=
    physicalCircleSumMap_component Δ F hs hd z hz ⟨k,0⟩
  have hTrace : q.val.val ∈ Classes.trace D c.val := by
    change q.val.val ∈ Classes.trace D (Classes.classOf D (A k))
    rw [Classes.trace_classOf]
    refine ⟨(A k).axis 0,mem_range_self _,?_⟩
    have he := physicalCircle_parameter Δ F hs hd z hz k 0
    exact he.symm
  have hcq : q ∈ connectedComponent (boundaryClassPoint D C hi hc c) := by
    rw [← boundaryClassTrace_component D C hi hc
      (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz) c]
    exact hTrace
  exact (ConnectedComponents.coe_eq_coe'.mpr hcq).symm.trans hq

/-- The actual marked physical primitives cover every genuine convex
boundary primitive class on the same cut group. -/
theorem markedBoundaryPrimitiveClass_surjective :
    Function.Surjective (markedBoundaryPrimitiveClass Δ F hs hd z hz) := by
  intro c
  refine ⟨boundaryClassComponent D C hi hc c,?_⟩
  apply boundaryClassComponent_injective D C hi hc (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz)
  exact markedBoundaryPrimitiveClass_component Δ F hs hd z hz _

end WP.Geometry.HyperbolicModel.FiniteCut.PhysicalCuspLabels
