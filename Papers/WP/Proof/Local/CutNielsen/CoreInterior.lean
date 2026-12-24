import Papers.WP.Proof.Local.CutNielsen.SupportingExterior

/-! Equality of the cofinite cut chamber and its axial hull when
that hull has nonempty interior. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane

namespace WP.V5.Local.CutNielsen

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.CoreCover WP.V5.Local.BasedCarrier
open WP.V5.Local.ClusterHulls WP.External.ShortSupportingPieceGeometry
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicModel.ConvexDomain

theorem axialUnion_covered_by_complete_lines (H : Subgroup PSL2) :
    ∀ z ∈ axialUnion H, ∃ L : Set ℍ, IsLine L ∧ z ∈ L ∧ L ⊆ axialUnion H := by
  intro z hz
  obtain ⟨g,hz'⟩ := mem_iUnion.mp hz
  obtain ⟨hax,hzG⟩ := mem_iUnion.mp hz'
  obtain ⟨a,ha,T,hT,hTr⟩ := hax
  have he := axisSet_eq_range (g : PSL2) a ha T hT hTr
  exact ⟨axisSet (g : PSL2),⟨a,ha,he.symm⟩,hzG,
    fun _ hy => mem_iUnion.mpr ⟨g,mem_iUnion.mpr ⟨⟨a,ha,T,hT,hTr⟩,hy⟩⟩⟩

variable (Gamma : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Gamma)
  (c : Vertex Gamma cut)

theorem coreDomain_eq_componentClosure_of_nonempty_interior (hs : IsSimpleCut Gamma cut)
    (hCo : IsCofinite Gamma) (QG : QuotientGeometrySpecification Gamma)
    (hInt : (interior (coreDomain (componentSurface Gamma cut c).val.group)).Nonempty) :
    coreDomain (componentSurface Gamma cut c).val.group = componentClosure Gamma cut c := by
  let H := (componentSurface Gamma cut c).val.group
  let W := axialUnion H
  let K := coreDomain H
  refine Subset.antisymm (componentCore_subset_componentClosure Gamma cut c hs) ?_
  intro x hx
  by_contra hOut
  obtain ⟨y,hy⟩ := hInt
  have hLine := axialUnion_covered_by_complete_lines H
  have hMap : klein y ∈ interior (klein '' K) := by
    change y ∈ klein ⁻¹' interior (klein '' K)
    rwa [preimage_interior_klein_image]
  have hEq := klein_closedGeodesicHull_eq_ideal W hLine
  have hMap' : klein y ∈ interior (closedIdealHull W) := by
    change klein y ∈ interior (klein '' closedGeodesicHull W) at hMap
    rw [hEq] at hMap
    exact interior_mono inter_subset_left hMap
  obtain ⟨f,P,_,hp,hNeg,hZero,hWall⟩ :=
    outside_ideal_hull_supporting_affine W hLine hMap' hOut
  exact no_cut_chamber_point_beyond_core_support Gamma cut c hs QG hCo f P
    hNeg hZero hWall hx hp

end WP.V5.Local.CutNielsen
