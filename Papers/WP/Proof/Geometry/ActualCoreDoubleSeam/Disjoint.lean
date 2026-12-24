import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Seam

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.CoreDoubleSeam
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open PrimitiveAxisBridge

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
  (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)

/-- Distinct true native boundary classes remain disjoint as ENTIRE
geodesic traces in the actual even quotient. -/
theorem promoted_boundary_classes_disjoint (c d : BoundaryPrimitiveClass Γ C) (hne : c ≠ d) :
    Disjoint
      (Classes.trace (wallEvenSL Γ C o ho) (promotePrimitiveClass Γ C hi hc hconv hgeo o ho c.val))
      (Classes.trace (wallEvenSL Γ C o ho) (promotePrimitiveClass Γ C hi hc hconv hgeo o ho d.val)) := by
  let := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  let := wallEvenSL_free Γ C hi hc hconv hgeo o ho
  have hP : Function.Injective (wallLeftMap Γ C o ho) :=
    (wallOrbitMap_isometry Γ C o ho hi hc hconv hgeo 1 (wallGeneratedGroup Γ C o ho).one_mem).injective
  rw [promoted_trace_eq, promoted_trace_eq]
  apply Set.disjoint_left.mpr
  rintro p ⟨q, hq, hqp⟩ ⟨r, hr, hrp⟩
  have he : q = r := hP (hqp.trans hrp.symm)
  rw [he] at hq
  exact Set.disjoint_left.mp (CompactCoreBoundary.boundary_class_traces_disjoint Γ C hi hgeo c d hne) hq hr

/-- The exact finite seam satisfies the full pairwise-disjoint-cut
hypothesis of the existing SAME-source finite-cut geometry factories. -/
theorem seamClasses_disjoint (hB : IsCompact (boundary Γ C))
    (a : Classes.Primitive (wallEvenSL Γ C o ho)) (ha : a ∈ seamClasses Γ C hi hc hconv hgeo o ho hB)
    (b : Classes.Primitive (wallEvenSL Γ C o ho)) (hb : b ∈ seamClasses Γ C hi hc hconv hgeo o ho hB)
    (hne : a ≠ b) :
    Disjoint (Classes.trace (wallEvenSL Γ C o ho) a) (Classes.trace (wallEvenSL Γ C o ho) b) := by
  obtain ⟨c, hcB, rfl⟩ := (mem_seamClasses Γ C hi hc hconv hgeo o ho hB a).mp ha
  obtain ⟨d, hdB, rfl⟩ := (mem_seamClasses Γ C hi hc hconv hgeo o ho hB b).mp hb
  let cB : BoundaryPrimitiveClass Γ C :=
    ⟨c, (CompactCoreBoundary.mem_boundaryClasses Γ C hi hc hgeo hB c).mp hcB⟩
  let dB : BoundaryPrimitiveClass Γ C :=
    ⟨d, (CompactCoreBoundary.mem_boundaryClasses Γ C hi hc hgeo hB d).mp hdB⟩
  apply promoted_boundary_classes_disjoint Γ C hi hc hconv hgeo o ho cB dB
  intro he
  apply hne
  exact congrArg (promotePrimitiveClass Γ C hi hc hconv hgeo o ho) (congrArg Subtype.val he)

end WP.V5.Stage1.CoreDoubleSeam
