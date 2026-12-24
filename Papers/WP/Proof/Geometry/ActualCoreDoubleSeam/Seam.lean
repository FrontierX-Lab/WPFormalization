import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Image

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.CoreDoubleSeam
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open PrimitiveAxisBridge

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
  (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)

/-- The actual native class trace in the SAME domain quotient. -/
def domainClassTrace (c : Classes.Primitive Γ) : Set (Space Γ C) :=
  Subtype.val ⁻¹' Classes.trace Γ c

/-- Every native primitive's ENTIRE double trace is the actual point-map
image of its entire intrinsic trace. This is not only a length identity. -/
theorem promoted_trace_eq (c : Classes.Primitive Γ) :
    Classes.trace (wallEvenSL Γ C o ho) (promotePrimitiveClass Γ C hi hc hconv hgeo o ho c) =
      wallLeftMap Γ C o ho '' domainClassTrace Γ C c := by
  rw [promotePrimitiveClass_whole_trace]
  have hAxis := primitiveAxis_range_subset Γ C hi hc hconv ⟨o, interior_subset ho⟩
    (Classes.representative Γ c)
  apply Subset.antisymm
  · rintro p ⟨x, hx, rfl⟩
    let q : C := ⟨x, hAxis hx⟩
    refine ⟨restrictedProjection Γ C q, ?_, wallLeftMap_restricted Γ C o ho q⟩
    exact ⟨x, hx, rfl⟩
  · rintro p ⟨q, hq, rfl⟩
    obtain ⟨x, hx, he⟩ := hq
    let w : C := ⟨x, hAxis hx⟩
    have hw : restrictedProjection Γ C w = q := Subtype.ext he
    rw [← hw, wallLeftMap_restricted]
    exact ⟨x, hx, rfl⟩

theorem native_boundary_trace_union (hB : IsCompact (boundary Γ C)) :
    (⋃ c ∈ CompactCoreBoundary.boundaryClasses Γ C hi hc hgeo hB, domainClassTrace Γ C c) = boundary Γ C := by
  ext p
  have he := congrArg (fun A : Set (OrbitSurface Γ) => p.val ∈ A)
    (CompactCoreBoundary.boundaryClasses_union Γ C hi hc hgeo hB)
  simpa only [mem_iUnion, domainClassTrace, mem_preimage, boundary] using Iff.of_eq he

/-- The true finite seam catalogue exhausts exactly the original physical
boundary image in the SAME even quotient. -/
theorem seam_trace_union (hB : IsCompact (boundary Γ C)) :
    (⋃ d ∈ seamClasses Γ C hi hc hconv hgeo o ho hB, Classes.trace (wallEvenSL Γ C o ho) d) =
      wallLeftMap Γ C o ho '' boundary Γ C := by
  apply Subset.antisymm
  · intro p hp
    obtain ⟨d, hd, hp⟩ := mem_iUnion₂.mp hp
    obtain ⟨c, hcB, rfl⟩ := (mem_seamClasses Γ C hi hc hconv hgeo o ho hB d).mp hd
    rw [promoted_trace_eq] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    refine ⟨q, ?_, rfl⟩
    rw [← native_boundary_trace_union Γ C hi hc hgeo hB]
    exact mem_iUnion₂.mpr ⟨c, hcB, hq⟩
  · rintro p ⟨q, hq, rfl⟩
    rw [← native_boundary_trace_union Γ C hi hc hgeo hB] at hq
    obtain ⟨c, hcB, hq⟩ := mem_iUnion₂.mp hq
    apply mem_iUnion₂.mpr
    refine ⟨promotePrimitiveClass Γ C hi hc hconv hgeo o ho c,
      (mem_seamClasses Γ C hi hc hconv hgeo o ho hB _).mpr ⟨c, hcB, rfl⟩, ?_⟩
    rw [promoted_trace_eq]
    exact ⟨q, hq, rfl⟩

end WP.V5.Stage1.CoreDoubleSeam
