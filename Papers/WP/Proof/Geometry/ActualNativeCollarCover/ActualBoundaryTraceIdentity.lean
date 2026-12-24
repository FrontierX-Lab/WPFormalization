import Papers.WP.Proof.Geometry.ActualNativeCollarFamily.ActualNativeCollarsDisjoint
import Papers.WP.Proof.Geometry.ActualPieceCollarIncidence.ActualMeetingCollarFrontier

/-! A boundary lift and the canonical lift of its SAME actual physical
component have equal WHOLE projected traces. No catalogue labels, area or
numerical genus are substituted for equality of the actual point sets. -/

noncomputable section

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain Axial

theorem actual_boundary_projected_axis_eq_trace (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (C : Set ℍ) (hInv : Invariant Gamma C) (hC : IsClosed C)
    (P : SL(2, ℝ)) (hP : range (conjugateAxis P) ⊆ frontier C) :
    OrbitSurface.projection Gamma '' range (conjugateAxis P) =
      (fun b : boundary Gamma C => b.val.val) '' boundaryLineTrace Gamma C hInv hC P := by
  apply Subset.antisymm
  · rintro q ⟨_, ⟨t, rfl⟩, rfl⟩
    let b := boundaryProjection Gamma C hInv hC ⟨conjugateAxis P t, hP (mem_range_self t)⟩
    exact ⟨b, (boundaryLineTrace_mem_iff Gamma C hInv hC P hP b).mpr ⟨t, rfl⟩, rfl⟩
  · rintro q ⟨b, hb, rfl⟩
    obtain ⟨t, ht⟩ := (boundaryLineTrace_mem_iff Gamma C hInv hC P hP b).mp hb
    exact ⟨conjugateAxis P t, mem_range_self t, ht⟩

theorem actual_boundary_lift_trace_eq_chosen (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F) (i : BoundaryCutLift Gamma F z) :
    let k := boundaryCutLiftComponent Gamma F z i
    let j := boundaryComponentLift Gamma F hs hd z hz k
    OrbitSurface.projection (pieceGroup Gamma F z) '' axisLift Gamma i.val.1.val i.val.2 =
      OrbitSurface.projection (pieceGroup Gamma F z) '' axisLift Gamma j.val.1.val j.val.2 := by
  let K := pieceGroup Gamma F z
  let C := pieceDomain Gamma F z
  let k := boundaryCutLiftComponent Gamma F z i
  let j := boundaryComponentLift Gamma F hs hd z hz k
  let P := liftFrame Gamma i.val.1.val i.val.2
  let Q := liftFrame Gamma j.val.1.val j.val.2
  have hP : range (conjugateAxis P) ⊆ frontier C := by
    rw [← axisLift_eq_normalized]
    exact i.property
  have hQ : range (conjugateAxis Q) ⊆ frontier C := by
    rw [← axisLift_eq_normalized]
    exact j.property
  have ht : boundaryLineTrace K C (pieceDomain_invariant Gamma F z)
      (pieceDomain_closed Gamma F z) P = {b : boundary K C | ConnectedComponents.mk b = k} := by
    rw [boundaryLineTrace_eq_component K C (pieceDomain_invariant Gamma F z)
      (pieceDomain_closed Gamma F z) (pieceDomain_locallyGeodesicBoundary Gamma F hs hd z hz)
      P hP (boundaryCutLiftPoint Gamma F z i) (boundaryCutLiftPoint_mem_trace Gamma F z i)]
    ext b
    rw [← ConnectedComponents.coe_eq_coe']
    rfl
  have hu := finiteCutBoundaryTrace_component Gamma F hs hd z hz k
  change boundaryLineTrace K C (pieceDomain_invariant Gamma F z)
    (pieceDomain_closed Gamma F z) Q = {b : boundary K C | ConnectedComponents.mk b = k} at hu
  change OrbitSurface.projection K '' axisLift Gamma i.val.1.val i.val.2 =
    OrbitSurface.projection K '' axisLift Gamma j.val.1.val j.val.2
  rw [axisLift_eq_normalized Gamma i.val.1.val i.val.2,
    axisLift_eq_normalized Gamma j.val.1.val j.val.2]
  change OrbitSurface.projection K '' range (conjugateAxis P) =
    OrbitSurface.projection K '' range (conjugateAxis Q)
  rw [actual_boundary_projected_axis_eq_trace K C (pieceDomain_invariant Gamma F z)
      (pieceDomain_closed Gamma F z) P hP,
    actual_boundary_projected_axis_eq_trace K C (pieceDomain_invariant Gamma F z)
      (pieceDomain_closed Gamma F z) Q hQ, ht, hu]

end WP.V5.Stage1.FermiCollar
