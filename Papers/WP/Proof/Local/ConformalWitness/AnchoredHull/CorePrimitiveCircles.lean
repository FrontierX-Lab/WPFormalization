import Papers.WP.Proof.Geometry.CompactPhysicalCoreBoundary.Simplicity
import Papers.WP.Proof.Geometry.ActualFiniteCutCuspSeparation
import Papers.WP.Proof.Geometry.ActualCutTrimmedMass.ActualTrimmedPrimitiveCollars
import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.Definitions
import Papers.WP.Proof.Critical.PantsClusterJordan

/-! Exact once-traversed primitive circles on the actual native convex
core boundary, for the ordinary compact-subsurface complement theorem. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open PrimitiveAxisBridge FreeLoops
open WP.V5.Stage1.CompactCoreBoundary WP.V5.Stage1.FermiCollar WP.V5.Stage1.SubsurfaceCandidate
open WP.External.ShortLoopStraighteningGeometry
open WP.Critical.ShortConfiguration WP.Critical.PantsCluster

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) (hgeo : LocallyGeodesicBoundary C)
  (hB : IsCompact (boundary Γ C))

local notation "N" => boundaryClasses Γ C hInv hc hgeo hB

/-- The true native primitive class of each physical boundary slot. -/
def actualCoreBoundaryClass (i : Fin (N).card) : Classes.Primitive Γ :=
  ((N).equivFin.symm i).val

/-- The slot is one of the actual geometric boundary classes. -/
theorem actualCoreBoundaryClass_mem (i : Fin (N).card) :
    actualCoreBoundaryClass Γ C hInv hc hgeo hB i ∈ N :=
  ((N).equivFin.symm i).property

/-- The catalogue keeps the actual once-traversed primitive parametrization
of every physical boundary circle in the native convex quotient. -/
def actualCorePrimitiveCircleSystem :
    (Fin (N).card × LoopCircle) ≃ₜ physicalBoundary Γ C := by
  let c := actualCoreBoundaryClass Γ C hInv hc hgeo hB
  let u := fun i => Classes.representative Γ (c i)
  let f := fun i => primitiveLoop Γ (u i)
  let D := imageDomain Γ C
  have hWall (i : Fin (N).card) : Classes.trace Γ (c i) ⊆ frontier D :=
    (mem_boundaryClasses Γ C hInv hc hgeo hB (c i)).mp
      (actualCoreBoundaryClass_mem Γ C hInv hc hgeo hB i)
  have hPrimitiveTrace (i : Fin (N).card) : (f i).trace = Classes.trace Γ (c i) := by
    rw [FiniteCut.trace_eq_projection_fundamentalSegment]
    let v := u i
    change range (fun t : unitInterval => OrbitSurface.projection Γ (v.axis ((t : ℝ) * v.period))) =
      OrbitSurface.projection Γ '' (v.axis '' Icc 0 v.period)
    rw [image_image]
    ext p
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨(t : ℝ) * v.period, ⟨mul_nonneg t.property.1 v.period_pos.le, ?_⟩, rfl⟩
      simpa only [one_mul] using mul_le_mul_of_nonneg_right t.property.2 v.period_pos.le
    · rintro ⟨t, ht, rfl⟩
      let s : unitInterval := ⟨t / v.period, div_nonneg ht.1 v.period_pos.le,
        (div_le_iff₀ v.period_pos).mpr (by simpa only [one_mul] using ht.2)⟩
      refine ⟨s, ?_⟩
      change OrbitSurface.projection Γ (v.axis (t / v.period * v.period)) =
        OrbitSurface.projection Γ (v.axis t)
      rw [div_mul_cancel₀ _ v.period_pos.ne']
  have hCircleTrace (i : Fin (N).card) :
      range (f i).circleMap = Classes.trace Γ (c i) :=
    (loop_circleMap_range_eq_trace (f i)).trans (hPrimitiveTrace i)
  have hPt (i : Fin (N).card) (z : LoopCircle) : (f i).circleMap z ∈ frontier D := by
    apply hWall i
    rw [← hCircleTrace i]
    exact mem_range_self z
  have hD := imageDomain_closed Γ C hInv hc
  let F : Fin (N).card × LoopCircle → physicalBoundary Γ C := fun p =>
    ⟨⟨(f p.1).circleMap p.2, hD.frontier_subset (hPt p.1 p.2)⟩, hPt p.1 p.2⟩
  have hcont : Continuous F := continuous_prod_of_discrete_left.mpr fun i =>
    ((f i).circleMap.continuous.subtype_mk _).subtype_mk _
  have hi : Function.Injective F := by
    rintro ⟨i,z⟩ ⟨j,w⟩ he
    have hh : (f i).circleMap z = (f j).circleMap w :=
      congrArg (fun p : physicalBoundary Γ C => p.val.val) he
    by_cases hij : i = j
    · subst j
      have hu : range (u i).axis ⊆ frontier C := by
        intro p hp
        rw [← preimage_frontier Γ C hInv]
        exact hWall i ⟨p,hp,rfl⟩
      exact Prod.ext rfl (simple_loop_circleMap_injective (f i)
        (primitiveLoop_simple_of_period_inj Γ (u i) (boundary_axis_injOn Γ C hInv hgeo (u i) hu)) hh)
    have hne : c i ≠ c j := fun h => hij ((N).equivFin.symm.injective (Subtype.ext h))
    have hd := boundary_class_traces_disjoint Γ C hInv hgeo
      ⟨c i, hWall i⟩ ⟨c j, hWall j⟩ (fun h => hne (congrArg (fun d : BoundaryPrimitiveClass Γ C => d.val) h))
    have hl : (f i).circleMap z ∈ Classes.trace Γ (c i) := hCircleTrace i ▸ mem_range_self z
    have hr : (f j).circleMap w ∈ Classes.trace Γ (c j) := hCircleTrace j ▸ mem_range_self w
    exact False.elim (Set.disjoint_left.mp hd hl (hh.symm ▸ hr))
  have hs : Function.Surjective F := by
    intro q
    have hq : q.val.val ∈ frontier D := q.property
    rw [← boundaryClasses_union Γ C hInv hc hgeo hB] at hq
    obtain ⟨j, hj, hq⟩ := mem_iUnion₂.mp hq
    let i := (N).equivFin ⟨j, hj⟩
    have hcj : c i = j := congrArg Subtype.val ((N).equivFin.symm_apply_apply ⟨j, hj⟩)
    rw [← hcj, ← hCircleTrace i] at hq
    obtain ⟨z, hz⟩ := hq
    exact ⟨⟨i,z⟩, Subtype.ext (Subtype.ext hz)⟩
  exact hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hi, hs⟩)

theorem actualCorePrimitiveCircleSystem_apply (i : Fin (N).card) (z : LoopCircle) :
    (actualCorePrimitiveCircleSystem Γ C hInv hc hgeo hB (i,z)).val.val =
      (primitiveLoop Γ (Classes.representative Γ
        (actualCoreBoundaryClass Γ C hInv hc hgeo hB i))).circleMap z := rfl

/-- The marked physical loop becomes the actual primitive loop pointwise
under the inclusion of the native convex core in its complete surface. -/
theorem actualCorePrimitiveCircleSystem_loop (i : Fin (N).card) :
    ClosedLoop.postcompose
      (boundaryCircleLoop (actualCorePrimitiveCircleSystem Γ C hInv hc hgeo hB) i)
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Space Γ C, OrbitSurface Γ)) =
      primitiveLoop Γ (Classes.representative Γ (actualCoreBoundaryClass Γ C hInv hc hgeo hB i)) := by
  apply ClosedLoop.ext_map
  ext t
  rfl

end WP.V5.Local.ConformalWitness.AnchoredHull
