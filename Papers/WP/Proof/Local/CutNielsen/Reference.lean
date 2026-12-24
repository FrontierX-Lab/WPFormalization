import Papers.WP.Proof.Local.CutNielsen.Classical
import Papers.WP.Proof.Local.SupportCosets.Orbit

/-! Own deductions for the actual word-graph reference carrier. The new
classical theorem is only the generic actual finite-area geodesic-cut one. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane Classical Pointwise
namespace WP.V5.Local.CutNielsen
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.CoreCover WP.V5.Local.CosetUnfolding
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FullWordCut
open WP.V5.Local.FilledComponent WP.V5.Local.SupportCosets WP.V5.Local.SupportCut
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ) (h : DeckRegularity B.surface)
  (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W) (P : SupportingPieceClassics B hc)
  (QG : QuotientGeometrySpecification (sourceGroup B.surface h))
include QG

/-- The actual reference lift projects ONTO the same whole physical filled
interior, not merely into it. The one simultaneous deck translate is proved
from the already established cut/filled component dictionary. -/
theorem projection_referenceLift_eq (s : SupportCluster B hc h W D) :
    projection (sourceGroup B.surface h) '' referenceLift B hc h W D P s =
      sourceRead B.surface hc h '' filledInterior B hc h W D P s := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    have hzU : z ∈ liftedInterior B hc h W D P s := connectedComponentIn_subset _ _ hz
    exact ⟨B.surface.project z,hzU,sourceRead_project B.surface hc h z⟩
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨z,_,he⟩ := B.surface.surjective_on_domain p
    have hzU : z ∈ liftedInterior B hc h W D P s := by
      change B.surface.project z ∈ filledInterior B hc h W D P s
      rw [he]; exact hp
    have hzCut := liftedInterior_subset_cutOpen B hc h W D P s hzU
    let c : Vertex (sourceGroup B.surface h) (fullCutAxes B hc h W D P) := ConnectedComponents.mk ⟨z,hzCut⟩
    have hzR : z ∈ componentRegion (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c := ⟨hzCut,rfl⟩
    obtain ⟨g,hg⟩ := support_component_is_reference_translate B hc h W D P QG s c ⟨z,hzR,hzU⟩
    have hzTranslate : z ∈ g • referenceLift B hc h W D P s := hg.symm ▸ hzR
    obtain ⟨y,hy,hyz⟩ := hzTranslate
    refine ⟨y,hy,?_⟩
    rw [← he,sourceRead_project]
    calc
      projection (sourceGroup B.surface h) y = projection (sourceGroup B.surface h) ((g : PSL2) • y) := (projection_smul _ g y).symm
      _ = projection (sourceGroup B.surface h) z := congrArg (projection _) hyz

/-- The ACTUAL ambient reference subgroup's Nielsen core is the closure of
its independently defined actual filled lift. No native metric map is silently
promoted to a PSL developing map. -/
theorem reference_core_domain (hCo : IsCofinite (sourceGroup B.surface h))
    (s : SupportCluster B hc h W D)
    (QH : QuotientGeometrySpecification (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D P s))) :
    coreDomain (subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D P s)) =
      closure (referenceLift B hc h W D P s) := by
  have hCut := liftedInterior_subset_cutOpen B hc h W D P s (referencePoint_mem B hc h W D P s)
  let c := cutReferenceVertex B hc h W D P s hCut
  have hS := referenceStabilizer_eq_cut B hc h W D P s hCut
  have hQ : QuotientGeometrySpecification (componentSurface (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c) := by
    change QuotientGeometrySpecification (subgroupSurface _ _)
    rw [← hS]
    exact QH
  have he := (Classical.finite_area_cut_core _ _ (WP.V5.Local.CutSimplicity.fullCut_isSimple B hc h W D P) c hCo QG hQ).1
  change coreDomain (subgroupPSL _ _) = _ at he
  rw [← hS] at he
  simpa only [c,componentClosure,reference_region_eq_filled_component] using he

/-- The same core has exactly the actual chosen filled lift as its interior. -/
theorem interior_reference_core (hCo : IsCofinite (sourceGroup B.surface h))
    (s : SupportCluster B hc h W D)
    (QH : QuotientGeometrySpecification (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D P s))) :
    interior (coreDomain (subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D P s))) =
      referenceLift B hc h W D P s := by
  rw [reference_core_domain B hc h W D P QG hCo s QH]
  have hCut := liftedInterior_subset_cutOpen B hc h W D P s (referencePoint_mem B hc h W D P s)
  have he := (Complement.Classical.cut_component_geometry _ _
    (WP.V5.Local.CutSimplicity.fullCut_isSimple B hc h W D P) (cutReferenceVertex B hc h W D P s hCut)).2
  simpa only [componentClosure,reference_region_eq_filled_component] using he

end WP.V5.Local.CutNielsen
