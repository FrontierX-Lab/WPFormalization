import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Chamber

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.CoreDoubleSeam
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open PrimitiveAxisBridge

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
  (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
  (hB : IsCompact (boundary Γ C))
local notation "E" => wallEvenSL Γ C o ho
local notation "F" => seamClasses Γ C hi hc hconv hgeo o ho hB

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
include hi in
/-- Original deck elements preserve the actual interior, by the quotient's
proved preimage-interior identity. -/
theorem original_smul_mem_interior (γ : Γ) (x : ℍ) (hx : x ∈ interior C) :
    γ • x ∈ interior C := by
  rw [← preimage_interior Γ C hi] at hx ⊢
  change OrbitSurface.projection Γ (γ • x) ∈ interior (imageDomain Γ C)
  rwa [OrbitSurface.projection_smul]

/-- The literal stabilizer image of the actual seam component is exactly
the original matrix subgroup. Neither an abstract group isomorphism nor a
same-core stabilizer equality is supplied as a premise. -/
theorem pieceGroup_eq : FiniteCut.pieceGroup E F o = Γ := by
  apply le_antisymm
  · intro g hg
    obtain ⟨η, hη, rfl⟩ := Subgroup.mem_map.mp hg
    have hoU : o ∈ FiniteCut.cutComponent E F o := by
      rw [cutComponent_eq_interior Γ C hi hc hconv hgeo o ho hB]
      exact ho
    have hηU : η • o ∈ FiniteCut.cutComponent E F o := by
      change (fun x : ℍ => η • x) '' FiniteCut.cutComponent E F o =
        FiniteCut.cutComponent E F o at hη
      exact hη.subset ⟨o, hoU, rfl⟩
    rw [cutComponent_eq_interior Γ C hi hc hconv hgeo o ho hB] at hηU
    exact even_element_mem_old Γ C hi hc hconv hgeo o ho η o
      (interior_subset ho) (interior_subset hηU)
  · intro g hg
    let γ : Γ := ⟨g, hg⟩
    let η : E := wallEvenSLInclusion Γ C o ho γ
    refine Subgroup.mem_map.mpr ⟨η, ?_, rfl⟩
    apply FiniteCut.mem_pieceStabilizer_of_point E F o η o
    · rw [cutComponent_eq_interior Γ C hi hc hconv hgeo o ho hB]
      exact ho
    · rw [cutComponent_eq_interior Γ C hi hc hconv hgeo o ho hB]
      exact original_smul_mem_interior Γ C hi γ o ho

end WP.V5.Stage1.CoreDoubleSeam
