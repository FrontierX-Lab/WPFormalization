import Papers.WP.Proof.Topology.RetainedPantsChart.CappedRegion
import Papers.WP.Proof.Topology.RetainedPantsChart.PlanarNormalization
import Mathlib.Geometry.Manifold.Instances.Sphere

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Metric Function Topology

namespace WP.Topology.RetainedPantsChart
open WP.Topology.CanonicalOrientableBoundary
open LeanEval.Topology.ClassificationOfSurfaces (SphereRepresentative)

private def spherePlane (q : SphereRepresentative) : ({q}ᶜ : Set SphereRepresentative) ≃ₜ ℂ := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) := ⟨by simp⟩
  let e := stereographic' 2 q
  let E : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  exact ((Homeomorph.setCongr (stereographic'_source q).symm).trans e.toHomeomorphSourceTarget).trans
    ((Homeomorph.setCongr (stereographic'_target q)).trans
      ((Homeomorph.Set.univ _).trans (E.toHomeomorph.trans Complex.equivRealProdCLM.symm.toHomeomorph)))

private abbrev sphereChartDomain (j : Fin 3) : Set SphereRepresentative := {originalCapCenter j}ᶜ

private theorem region_in_chart (j : Fin 3) : retainedSphereRegion j ⊆ sphereChartDomain j := by
  intro x hx h
  have he := mem_singleton_iff.mp h
  exact hx (he.symm ▸ originalCapCenter_mem_removedCap j)

private abbrev stereo (j : Fin 3) : sphereChartDomain j ≃ₜ ℂ := spherePlane (originalCapCenter j)

private def regionToSphereChart (j : Fin 3) (p : retainedSphereRegion j) : sphereChartDomain j :=
  ⟨p.val,region_in_chart j p.property⟩

private def regionToPlane (j : Fin 3) (p : retainedSphereRegion j) : ℂ :=
  stereo j (regionToSphereChart j p)

private theorem regionToPlane_continuous (j : Fin 3) : Continuous (regionToPlane j) :=
  (stereo j).continuous.comp (continuous_subtype_val.subtype_mk _)

private theorem regionToPlane_injective (j : Fin 3) : Injective (regionToPlane j) := by
  intro x y h
  exact Subtype.ext (congrArg (fun w : sphereChartDomain j => w.val) ((stereo j).injective h))

private def planarRegion (j : Fin 3) : Set ℂ := range (regionToPlane j)

private def sphereRegionToPlanar (j : Fin 3) : retainedSphereRegion j ≃ₜ planarRegion j := by
  letI : CompactSpace (retainedSphereRegion j) := isCompact_iff_compactSpace.mp (retainedSphereRegion_compact j)
  exact ((regionToPlane_continuous j).isClosedEmbedding (regionToPlane_injective j)).isEmbedding.toHomeomorph

private theorem planarRegion_compact (j : Fin 3) : IsCompact (planarRegion j) := by
  letI : CompactSpace (retainedSphereRegion j) := isCompact_iff_compactSpace.mp (retainedSphereRegion_compact j)
  exact isCompact_range (regionToPlane_continuous j)

private theorem stereo_preimage_region (j : Fin 3) :
    stereo j ⁻¹' planarRegion j = Subtype.val ⁻¹' retainedSphereRegion j := by
  ext x
  constructor
  · rintro ⟨y,hy⟩
    have he : regionToSphereChart j y = x := (stereo j).injective hy
    change x.val ∈ retainedSphereRegion j
    rw [← he]
    exact y.property
  · intro hx
    change ∃ y : retainedSphereRegion j, regionToPlane j y = stereo j x
    exact ⟨⟨x.val,hx⟩,rfl⟩

private theorem stereo_preimage_frontier (j : Fin 3) :
    stereo j ⁻¹' frontier (planarRegion j) = Subtype.val ⁻¹' capBoundary j := by
  have hO : IsOpenMap (Subtype.val : sphereChartDomain j → SphereRepresentative) :=
    (isOpen_compl_singleton : IsOpen (sphereChartDomain j)).isOpenMap_subtype_val
  rw [(stereo j).isOpenMap.preimage_frontier_eq_frontier_preimage (stereo j).continuous,
    stereo_preimage_region, ← hO.preimage_frontier_eq_frontier_preimage continuous_subtype_val,
    frontier_retainedSphereRegion]

private theorem stereo_preimage_interior (j : Fin 3) :
    stereo j ⁻¹' interior (planarRegion j) = Subtype.val ⁻¹' interior (retainedSphereRegion j) := by
  have hO : IsOpenMap (Subtype.val : sphereChartDomain j → SphereRepresentative) :=
    (isOpen_compl_singleton : IsOpen (sphereChartDomain j)).isOpenMap_subtype_val
  rw [(stereo j).isOpenMap.preimage_interior_eq_interior_preimage (stereo j).continuous,
    stereo_preimage_region, ← hO.preimage_interior_eq_interior_preimage continuous_subtype_val]

private def planarBoundaryMap (j : Fin 3) : C(UnitCircle,ℂ) :=
  ⟨fun s => stereo j ⟨capBoundaryPoint j s,region_in_chart j (capBoundary_subset_region j (mem_range_self s))⟩,
    (stereo j).continuous.comp ((continuous_capBoundaryPoint j).subtype_mk _)⟩

private theorem planarBoundaryMap_injective (j : Fin 3) : Injective (planarBoundaryMap j) := by
  intro x y h
  exact capBoundaryPoint_injective j (congrArg (fun w : sphereChartDomain j => w.val) ((stereo j).injective h))

private theorem planarBoundaryMap_range (j : Fin 3) : range (planarBoundaryMap j) = frontier (planarRegion j) := by
  ext z
  obtain ⟨x,rfl⟩ := (stereo j).surjective z
  change (∃ y, planarBoundaryMap j y = stereo j x) ↔
    x ∈ stereo j ⁻¹' frontier (planarRegion j)
  rw [stereo_preimage_frontier]
  change (∃ y, planarBoundaryMap j y = stereo j x) ↔ x.val ∈ capBoundary j
  constructor
  · rintro ⟨s,hs⟩
    exact ⟨s,congrArg Subtype.val ((stereo j).injective hs)⟩
  · rintro ⟨s,h⟩
    exact ⟨s,congrArg (stereo j) (Subtype.ext h)⟩

private theorem planarRegion_interior_nonempty (j : Fin 3) : (interior (planarRegion j)).Nonempty := by
  have h := originalCapCenter_mem_region_interior (nextBoundary_ne j)
  let q : sphereChartDomain j := ⟨originalCapCenter (nextBoundary j),region_in_chart j (interior_subset h)⟩
  refine ⟨stereo j q,?_⟩
  change q ∈ stereo j ⁻¹' interior (planarRegion j)
  rw [stereo_preimage_interior]
  exact h

/-- The retained spherical region has a closed disk chart matching its true frontier. -/
theorem exists_sphere_region_disk_chart (j : Fin 3) :
    ∃ e : retainedSphereRegion j ≃ₜ ClosedPantsDisk,
      ∀ p, p.val ∈ capBoundary j ↔ ‖(e p).val‖ = 1 := by
  obtain ⟨e,he⟩ := exists_planar_frontier_disk_chart (planarRegion j)
    (planarRegion_compact j) (planarRegion_interior_nonempty j) (planarBoundaryMap j)
    (planarBoundaryMap_injective j) (planarBoundaryMap_range j)
  refine ⟨(sphereRegionToPlanar j).trans e, fun p => ?_⟩
  rw [Homeomorph.trans_apply, ← he]
  change p.val ∈ capBoundary j ↔ regionToSphereChart j p ∈ stereo j ⁻¹' frontier (planarRegion j)
  rw [stereo_preimage_frontier]
  rfl

end WP.Topology.RetainedPantsChart
