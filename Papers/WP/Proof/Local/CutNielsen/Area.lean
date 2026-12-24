import Papers.WP.Proof.Local.CutNielsen.Reference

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

theorem reference_core_area_pushforward (hCo : IsCofinite (sourceGroup B.surface h))
    (s : SupportCluster B hc h W D)
    (QH : QuotientGeometrySpecification (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D P s))) :
    Measure.map (subgroupCover (sourceGroup B.surface h) (referenceStabilizer B hc h W D P s))
      ((area (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D P s))).restrict
        (projection (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D P s)) ''
          coreDomain (subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D P s)))) =
      (area (sourceGroup B.surface h)).restrict (sourceRead B.surface hc h '' filledInterior B hc h W D P s) := by
  have hCut := liftedInterior_subset_cutOpen B hc h W D P s (referencePoint_mem B hc h W D P s)
  let c := cutReferenceVertex B hc h W D P s hCut
  have hS := referenceStabilizer_eq_cut B hc h W D P s hCut
  have hQ : QuotientGeometrySpecification (componentSurface (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c) := by
    change QuotientGeometrySpecification (subgroupSurface _ _)
    rw [← hS]; exact QH
  have he := (Classical.finite_area_cut_core _ _ (WP.V5.Local.CutSimplicity.fullCut_isSimple B hc h W D P) c hCo QG hQ).2
  simp only [componentCover,componentCoreRegion,componentSurface] at he
  change Measure.map (subgroupCover _ _) ((area (subgroupSurface _ _)).restrict
    (projection (subgroupSurface _ _) '' coreDomain (subgroupPSL _ _))) = _ at he
  rw [← hS] at he
  simp only [c,reference_region_eq_filled_component] at he
  rw [projection_referenceLift_eq B hc h W D P QG s] at he
  exact he

theorem reference_core_area (hCo : IsCofinite (sourceGroup B.surface h))
    (s : SupportCluster B hc h W D)
    (QH : QuotientGeometrySpecification (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D P s))) :
    area (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D P s))
      (projection (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D P s)) ''
        coreDomain (subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D P s))) =
      area (sourceGroup B.surface h) (sourceRead B.surface hc h '' filledInterior B hc h W D P s) := by
  have he := congrArg (fun mu : Measure (OrbitSurface (sourceGroup B.surface h)) => mu univ)
    (reference_core_area_pushforward B hc h W D P QG hCo s QH)
  simpa only [Measure.map_apply (measurable_subgroupCover _ _) MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter] using he

/-- The actual COMPLETE subgroup cover need not have finite area; only its
literal convex core is finite, as required by the auxiliary bordered slice. -/
theorem reference_core_finite (hCo : IsCofinite (sourceGroup B.surface h))
    (s : SupportCluster B hc h W D)
    (QH : QuotientGeometrySpecification (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D P s))) :
    area (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D P s))
      (projection (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D P s)) ''
        coreDomain (subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D P s))) ≠ ⊤ := by
  rw [reference_core_area B hc h W D P QG hCo s QH]
  exact ne_top_of_le_ne_top hCo.2 (measure_mono (subset_univ _))

/-- The literal actual core has nonempty interior, without selecting another
convex region or assuming this as a carrier field. -/
theorem reference_core_interior_nonempty (hCo : IsCofinite (sourceGroup B.surface h))
    (s : SupportCluster B hc h W D)
    (QH : QuotientGeometrySpecification (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D P s))) :
    (interior (coreDomain (subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D P s)))).Nonempty := by
  rw [interior_reference_core B hc h W D P QG hCo s QH]
  exact ⟨referencePoint B hc h W D P s,mem_connectedComponentIn (referencePoint_mem B hc h W D P s)⟩

/-- The source-area compatibility remains EXPLICIT. This transfers ACTUAL
area, not a Gauss–Bonnet numerical replacement or an inferred PSL orientation. -/
theorem reference_core_area_eq_native (hCo : IsCofinite (sourceGroup B.surface h))
    (hArea : SourceAreaCompatibility B.surface hc h QG)
    (s : SupportCluster B hc h W D)
    (QH : QuotientGeometrySpecification (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D P s))) :
    area (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D P s))
      (projection (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D P s)) ''
        coreDomain (subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D P s))) =
      (clusterSupport B hc h W D P s.val s.property).piece.model.surface.area univ := by
  rw [reference_core_area B hc h W D P QG hCo s QH]
  rcases QG with ⟨hsy,htr,hsep,htop,hD,hi,hs,ha⟩
  let geom : QuotientGeometrySpecification (sourceGroup B.surface h) := ⟨hsy,htr,hsep,htop,hD,hi,hs,ha⟩
  let _ := metricSpaceFromSpecification (sourceGroup B.surface h) geom
  have hMP : MeasurePreserving (sourceRead B.surface hc h) B.surface.area (area (sourceGroup B.surface h)) := hArea
  have hEmb : MeasurableEmbedding (sourceRead B.surface hc h) :=
    (sourceIsometry B.surface hc h geom).toHomeomorph.measurableEmbedding
  have he := hMP.measure_preimage_emb hEmb (sourceRead B.surface hc h '' filledInterior B hc h W D P s)
  rw [Set.preimage_image_eq _ (sourceRead B.surface hc h).injective] at he
  exact he.symm.trans (clusterSupport B hc h W D P s.val s.property).region.area_image

end WP.V5.Local.CutNielsen
