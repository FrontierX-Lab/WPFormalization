import Papers.WP.Proof.Local.CutNielsen.CoreDegenerateLine
import Papers.WP.Proof.Local.CutNielsen.CofiniteAxialExistence

/-! The original cut completion is its actual axial hull, including the
case of an empty cut in a cofinite ambient quotient. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane

namespace WP.V5.Local.CutNielsen

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.CoreCover WP.V5.Local.BasedCarrier
open WP.V5.Local.CosetUnfolding WP.External.ShortSupportingPieceGeometry

variable (Gamma : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Gamma)
  (c : Vertex Gamma cut)

theorem cofinite_cut_axialUnion_nonempty (hs : IsSimpleCut Gamma cut)
    (hCo : IsCofinite Gamma) (QG : QuotientGeometrySpecification Gamma) :
    (axialUnion (componentSurface Gamma cut c).val.group).Nonempty := by
  let H := (componentSurface Gamma cut c).val.group
  let C := componentClosure Gamma cut c
  by_contra hEmpty
  have hW : axialUnion H = ∅ := Set.not_nonempty_iff_eq_empty.mp hEmpty
  have hK : coreDomain H = ∅ := by
    change closedGeodesicHull (axialUnion H) = ∅
    rw [hW]
    apply subset_empty_iff.mp
    exact hull_minimal ∅ ∅ isClosed_empty (by intro a ha s t hs; exact hs.elim) Subset.rfl
  have hFront : frontier C = ∅ := subset_empty_iff.mp
    (hK ▸ componentClosure_frontier_subset_core Gamma cut c hs)
  have hUniv : C = univ :=
    (isClopen_iff_frontier_eq_empty.mpr hFront).eq_univ (componentClosure_nonempty Gamma cut c)
  have hU : componentRegion Gamma cut c = univ := by
    rw [← (Complement.Classical.cut_component_geometry Gamma cut hs c).2]
    change interior C = univ
    rw [hUniv,interior_univ]
  have hFull (g : Deck Gamma) : g ∈ componentStabilizer Gamma cut c := by
    rw [mem_componentStabilizer_iff_region, hU]
    apply Subset.antisymm (subset_univ _)
    intro y _
    exact ⟨(g : PSL2)⁻¹ • y, mem_univ _, smul_inv_smul (g : PSL2) y⟩
  obtain ⟨g,hG⟩ := cofinite_exists_axial_deck Gamma QG hCo
  have hg : (g : PSL2) ∈ H := Subgroup.mem_map.mpr ⟨g,hFull g,rfl⟩
  obtain ⟨a,ha,T,hT,hShift⟩ := hG
  have hA : a 0 ∈ axisSet (g : PSL2) := by
    rw [axisSet_eq_range _ a ha T hT hShift]
    exact mem_range_self 0
  exact hEmpty ⟨a 0,mem_iUnion.mpr ⟨⟨g,hg⟩,
    mem_iUnion.mpr ⟨⟨a,ha,T,hT,hShift⟩,hA⟩⟩⟩

/-- Equality of the original actual cofinite cut chamber and the actual
full closed hull of all axes of its native stabilizer. -/
theorem coreDomain_eq_componentClosure (hs : IsSimpleCut Gamma cut)
    (hCo : IsCofinite Gamma) (QG : QuotientGeometrySpecification Gamma) :
    coreDomain (componentSurface Gamma cut c).val.group = componentClosure Gamma cut c :=
  coreDomain_eq_componentClosure_of_nonempty_interior Gamma cut c hs hCo QG
    (cut_core_interior_nonempty_of_axial Gamma cut c hs hCo QG
      (cofinite_cut_axialUnion_nonempty Gamma cut c hs hCo QG))

end WP.V5.Local.CutNielsen
