import Papers.WP.Proof.Geometry.ActualEvenCanonicalArea

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.CoreCatalogue
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
  (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
/-- The actual generic convex-domain even quotient has at most twice the
original canonical core area. Empty boundary uses the single-copy branch. -/
theorem even_area_le :
    letI := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
    letI := wallEvenSL_free Γ C hi hc hconv hgeo o ho
    OrbitSurface.area (wallEvenSL Γ C o ho) univ ≤ 2 * canonicalArea Γ C univ := by
  let := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  let := wallEvenSL_free Γ C hi hc hconv hgeo o ho
  by_cases hB : (boundary Γ C).Nonempty
  · let : Nonempty (boundary Γ C) := hB.to_subtype
    obtain ⟨i⟩ := exists_wall_of_boundary_nonempty Γ C hi hgeo hB
    exact (wallMaps_area_univ Γ C o ho hi hc hconv hgeo i).le
  · have hB0 : boundary Γ C = ∅ := not_nonempty_iff_eq_empty.mp hB
    rw [wallEmpty_area_univ Γ C o ho hi hc hconv hgeo hB0, two_mul]
    exact le_add_of_nonneg_right (by positivity)

/-- Finite CORE area suffices; the original complete quotient need not
have finite area and is never assumed to have it. -/
theorem even_finite_area (hf : OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤) :
    letI := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
    letI := wallEvenSL_free Γ C hi hc hconv hgeo o ho
    OrbitSurface.area (wallEvenSL Γ C o ho) univ ≠ ⊤ := by
  let := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  let := wallEvenSL_free Γ C hi hc hconv hgeo o ho
  have hcore : canonicalArea Γ C univ ≠ ⊤ := by
    rwa [canonicalArea_univ Γ C hi hc]
  have htwo : 2 * canonicalArea Γ C univ ≠ ⊤ := by
    rw [two_mul]
    exact ENNReal.add_ne_top.mpr ⟨hcore, hcore⟩
  exact ne_top_of_le_ne_top htwo (even_area_le Γ C hi hc hconv hgeo o ho)

end WP.V5.Stage1.CoreCatalogue
