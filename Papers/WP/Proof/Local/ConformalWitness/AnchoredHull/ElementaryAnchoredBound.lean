import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.ElementaryOriginalDomain
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.DomainRegularSlices

/-! The elementary alternative of (X.6) on the original surface: every
smooth precompact connected domain has area at most perimeter. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.CyclicMetric
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

/-- On an elementary original quotient, (X.6) holds with constant one
for all smooth connected precompact domains. No large-area cutoff is needed. -/
theorem actual_elementary_anchored_perimeter_ge_area
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hElementary : IsCyclic Γ)
    (D : Set (OrbitSurface Γ)) (hD : IsOpen D) (hConn : IsConnected D)
    (hK : IsCompact (closure D)) (hSmooth : HasNativeSmoothBoundary Γ D) :
    (OrbitSurface.area Γ D).toReal ≤
      (Measure.hausdorffMeasure 1 (frontier D)).toReal := by
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace (OrbitSurface Γ) :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.locallyPathConnectedSpace
  let : PathConnectedSpace D := isPathConnected_iff_pathConnectedSpace.mp
    (hD.isConnected_iff_isPathConnected.mp hConn)
  let : IsCyclic Γ := hElementary
  obtain ⟨p,hp⟩ := hConn.nonempty
  obtain ⟨x,rfl⟩ := OrbitSurface.projection_surjective Γ p
  have hCyclic : IsCyclic (componentGroup Γ D x) :=
    isCyclic_of_injective (Subgroup.inclusion (componentGroup_le Γ D x))
      (Subgroup.inclusion_injective _)
  have hFinite : OrbitSurface.area Γ D ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt hK.measure_lt_top).ne
  have hPerimeter := (actual_precompact_smooth_domain_perimeter_finite Γ D hK hSmooth).ne
  exact ENNReal.toReal_mono hPerimeter (actual_original_elementary_area_le_frontier Γ D x
    hD hp (actual_smooth_domain_preconnected_boundary_slices Γ D hSmooth)
    hFinite (actual_smooth_domain_upstairs_frontier_locally_finite Γ D hSmooth) hCyclic)

end WP.V5.Local.ConformalWitness.AnchoredHull
