import Papers.WP.Proof.Local.BorderedSource.BoundaryCatalogueLocalGeodesics
import Papers.WP.Proof.Local.BorderedSource.OneCuffCoreInvariance
import Papers.WP.Proof.Critical.PantsClusterBoundaryCard
import Papers.WP.Proof.Geometry.CompactPhysicalCoreBoundary.Actual
import Papers.WP.Proof.Spectral.CriticalMatching.FiniteCutPantsModel.LiftedCoreArea

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal

namespace WP.V5.Local.BorderedSource
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BorderedWP
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.Task2.CriticalMoving.Joint
open WP.Geometry.HyperbolicModel ConvexDomain Axial

private theorem locallyGeodesicBoundary_preimage_sl2
    (C : Set ℍ) (hC : LocallyGeodesicBoundary C) (P : SL(2, ℝ)) :
    LocallyGeodesicBoundary ((Homeomorph.smul P) ⁻¹' C) := by
  let e : ℍ ≃ₜ ℍ := Homeomorph.smul P
  intro z hz
  have hzC : e z ∈ frontier C := by
    change z ∈ e ⁻¹' frontier C
    rwa [e.preimage_frontier]
  obtain ⟨Q, U, hU, hzU, hEq⟩ := hC (e z) hzC
  refine ⟨P⁻¹ * Q, e ⁻¹' U, hU.preimage e.continuous, hzU, ?_⟩
  have hLine : e ⁻¹' range (conjugateAxis Q) = range (conjugateAxis (P⁻¹ * Q)) := by
    ext x
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨t, ?_⟩
      change (P⁻¹ * Q) • axis t = x
      change Q • axis t = P • x at ht
      rw [mul_smul, ht, inv_smul_smul]
    · rintro ⟨t, rfl⟩
      refine ⟨t, ?_⟩
      change Q • axis t = P • ((P⁻¹ * Q) • axis t)
      simp only [mul_smul, smul_inv_smul]
  rw [← e.preimage_frontier, ← preimage_inter, hEq, preimage_inter, hLine]

/-- The original physical boundary catalogue, the original coordinate
realization and the actual marked core's existing interior and finite area
supply the precise conditions for its even double. -/
theorem nativeCore_geometry_from_boundary {Γ : SurfaceGroup} {N : BorderedGeometry.{u,v}}
    (C : CoreCoordinateRealization N.surface Γ) (R : BoundaryRealization N) (l : SL2Lift (Deck Γ))
    (hI : (interior (CoreCover.coreDomain (Deck Γ))).Nonempty) (hFinite : convexCoreArea Γ ≠ ⊤) :
    letI := native_free_of_torsionFree (Deck Γ) Γ.property.2
    letI := lift_discrete (Deck Γ) l
    letI := lift_free (Deck Γ) l
    let K := CoreCover.coreDomain (Deck Γ)
    LocallyGeodesicBoundary K ∧ IsCompact (boundary l.group K) ∧
      OrbitSurface.area l.group (imageDomain l.group K) ≠ ⊤ := by
  let := native_free_of_torsionFree (Deck Γ) Γ.property.2
  let := lift_discrete (Deck Γ) l
  let := lift_free (Deck Γ) l
  dsimp only
  let K := CoreCover.coreDomain (Deck Γ)
  obtain ⟨P, hP⟩ := QuotientGroup.mk_surjective C.coordinate
  let T : ℍ ≃ₜ ℍ := Homeomorph.smul P
  have hDomain : T '' K = N.surface.domain := by
    rw [C.domain_eq, ← hP]
    rfl
  have hPre : T ⁻¹' N.surface.domain = K := by
    rw [← hDomain, preimage_image_eq _ T.injective]
  obtain ⟨o, ho⟩ := hI
  have hInt : T o ∈ interior N.surface.domain := by
    rw [← hDomain, ← T.image_interior]
    exact mem_image_of_mem T ho
  have hGeo := boundaryRealization_locallyGeodesic N R (T o) hInt
  have hGeoK : LocallyGeodesicBoundary K := hPre ▸ locallyGeodesicBoundary_preimage_sl2 _ hGeo P
  have hCompactN : IsCompact (intrinsicBoundary N) := by
    rw [← R.cover]
    exact isCompact_iUnion (fun j => WP.Critical.PantsCluster.primitive_trace_isCompact N (R.curve j))
  have hTop (h : QuotientGeometrySpecification Γ) :
      (inferInstance : TopologicalSpace (WP.V5.Local.Representation.OrbitSurface Γ)) =
        (metricSpaceFromSpecification Γ h).toUniformSpace.toTopologicalSpace := by
    rcases h with ⟨_, _, _, _, _, _, _, _⟩
    rfl
  let _ : MetricSpace (WP.V5.Local.Representation.OrbitSurface Γ) :=
    (metricSpaceFromSpecification Γ C.geometry).replaceTopology (hTop C.geometry)
  let I : CorePoint Γ ≃ᵢ N.surface.Point := ⟨C.point, C.point_isometry⟩
  let F : Set (CorePoint Γ) := {p | ∃ z ∈ frontier K, projection Γ z = p.val}
  have hImage : C.point.symm '' intrinsicBoundary N = F := by
    rw [← C.image_marked_core_boundary, image_image]
    simp
    rfl
  have hFrontierPSL : IsCompact (projection Γ '' frontier K) := by
    have hEq : Subtype.val '' F = projection Γ '' frontier K := by
      ext x
      constructor
      · rintro ⟨p, ⟨z, hz, hEq⟩, rfl⟩
        exact ⟨z, hz, hEq⟩
      · rintro ⟨z, hz, rfl⟩
        have hzK : z ∈ K := (CoreCover.coreDomain_closed (Deck Γ)).closure_subset
          (frontier_subset_closure hz)
        exact ⟨⟨projection Γ z, ⟨z, hzK, rfl⟩⟩, ⟨z, hz, rfl⟩, rfl⟩
    rw [← hEq, ← hImage, image_image]
    exact hCompactN.image (isometry_subtype_coe.comp I.symm.isometry).continuous
  let e := liftHomeomorph Γ l
  have hLift : e '' (OrbitSurface.projection l.group '' frontier K) = projection Γ '' frontier K := by
    rw [image_image]
    rfl
  have hFrontierSL : IsCompact (OrbitSurface.projection l.group '' frontier K) := by
    have he : e ⁻¹' (projection Γ '' frontier K) = OrbitSurface.projection l.group '' frontier K := by
      rw [← hLift, preimage_image_eq _ e.injective]
    rw [← he]
    exact e.isCompact_preimage.mpr hFrontierPSL
  refine ⟨hGeoK, CompactCoreBoundary.boundary_compact_of_projected_frontier l.group K
    (FGCore.core_invariant (Deck Γ) l) (CoreCover.coreDomain_closed (Deck Γ)) hFrontierSL, ?_⟩
  exact (FiniteCutPantsModel.lifted_core_area_eq Γ l).symm.trans_ne hFinite

end WP.V5.Local.BorderedSource
