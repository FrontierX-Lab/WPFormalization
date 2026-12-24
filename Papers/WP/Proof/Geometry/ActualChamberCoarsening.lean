import Papers.WP.Proof.Geometry.ActualNativeCutCoarsening
import Papers.WP.Proof.Critical.ShortConfigurationRecordingRegionIdentification

/-! Coarsening a true cut preserves its actual chamber and label
incidence when the chamber frontier consists of retained cuffs. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Set
open scoped UpperHalfPlane MatrixGroups Topology Classical

namespace WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory
open PrimitiveAxisBridge WP.Geometry.HyperbolicCusps

variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- Every actual fine open chamber lies in its geometric coarse image. -/
theorem native_coarse_chamber_contains_fine
    (F E : Finset (Classes.Primitive Δ)) (hEF : E ⊆ F) (v : Components Δ F) :
    componentImage Δ F v ⊆ componentImage Δ E (nativeCoarsenVertex Δ F E hEF v) := by
  intro q hq
  have hqF : q ∈ complement Δ F := ambient_image_subset Δ F _ hq
  have hqE : q ∈ complement Δ E := by
    intro h
    obtain ⟨c,hc,ht⟩ := h
    exact hqF ⟨c,hEF hc,ht⟩
  let p : complement Δ F := ⟨q,hqF⟩
  have hv : ConnectedComponents.mk p = v := (componentImage_iff Δ F v p).mp hq
  refine (componentImage_iff Δ E (nativeCoarsenVertex Δ F E hEF v) ⟨q,hqE⟩).mpr ?_
  rw [←hv,nativeCoarsenVertex_of_point]

/-- A true chamber bounded only by retained cuffs survives regluing
without gaining any interior points. All sets are in the same quotient. -/
theorem native_coarse_chamber_eq_of_frontier
    (F E : Finset (Classes.Primitive Δ)) (hEF : E ⊆ F) (v : Components Δ F)
    (hFront : frontier (componentImage Δ F v) ⊆ cutTrace Δ E) :
    componentImage Δ E (nativeCoarsenVertex Δ F E hEF v) = componentImage Δ F v := by
  let V := componentImage Δ F v
  let U := componentImage Δ E (nativeCoarsenVertex Δ F E hEF v)
  have hSub := native_coarse_chamber_contains_fine Δ F E hEF v
  refine subset_antisymm ?_ hSub
  apply WP.Critical.ShortConfiguration.preconnected_subset_open_of_frontier_avoid V U
    (componentImage_open Δ F v)
  · exact isPreconnected_connectedComponentIn.image _ (OrbitSurface.continuous_projection Δ).continuousOn
  · apply Set.disjoint_left.mpr
    intro q hqU hqF
    exact (ambient_image_subset Δ E _ hqU) (hFront hqF)
  · let p := (representative Δ F v)
    have hp : p.val ∈ V := (componentImage_iff Δ F v p).mpr (representative_spec Δ F v)
    exact ⟨p.val,hSub hp,hp⟩

/-- A retained chamber has exactly one fine chamber over it. This gives
both directions of the cusp and signed-halfside identifications. -/
theorem native_coarsen_vertex_eq_iff_of_retained_frontier
    (F E : Finset (Classes.Primitive Δ)) (hEF : E ⊆ F) (v w : Components Δ F)
    (hFront : frontier (componentImage Δ F v) ⊆ cutTrace Δ E) :
    nativeCoarsenVertex Δ F E hEF w = nativeCoarsenVertex Δ F E hEF v ↔ w = v := by
  constructor
  · intro h
    by_contra hne
    let p := representative Δ F w
    have hp : p.val ∈ componentImage Δ F w :=
      (componentImage_iff Δ F w p).mpr (representative_spec Δ F w)
    have hq := native_coarse_chamber_contains_fine Δ F E hEF w hp
    rw [h,native_coarse_chamber_eq_of_frontier Δ F E hEF v hFront] at hq
    exact (Set.disjoint_left.mp (componentImages_disjoint Δ F hne)) hp hq
  · rintro rfl
    rfl

/-- No original cusp label is gained or lost by taking a retained chamber
in the smaller actual cut. -/
theorem native_retained_chamber_cusp_vertex_iff
    (F E : Finset (Classes.Primitive Δ)) (hEF : E ⊆ F) (v : Components Δ F)
    (hFront : frontier (componentImage Δ F v) ⊆ cutTrace Δ E) (j : ParabolicCuspClass Δ) :
    cuspVertex Δ E j = nativeCoarsenVertex Δ F E hEF v ↔ cuspVertex Δ F j = v := by
  rw [←native_coarsen_cuspVertex Δ F E hEF j]
  exact native_coarsen_vertex_eq_iff_of_retained_frontier Δ F E hEF v (cuspVertex Δ F j) hFront

/-- Distinct true fine leaves remain disjoint when read through their
individual cut surfaces, even when those surfaces use different cuffs. -/
theorem native_coarse_chambers_pairwise_disjoint
    (F : Finset (Classes.Primitive Δ)) {k : ℕ} (E : Fin k → Finset (Classes.Primitive Δ))
    (hEF : ∀ i, E i ⊆ F) (v : Fin k → Components Δ F) (hv : Function.Injective v)
    (hFront : ∀ i, frontier (componentImage Δ F (v i)) ⊆ cutTrace Δ (E i)) :
    Pairwise fun i j => Disjoint (componentImage Δ (E i) (nativeCoarsenVertex Δ F (E i) (hEF i) (v i)))
      (componentImage Δ (E j) (nativeCoarsenVertex Δ F (E j) (hEF j) (v j))) := by
  intro i j hij
  rw [native_coarse_chamber_eq_of_frontier Δ F (E i) (hEF i) (v i) (hFront i),
    native_coarse_chamber_eq_of_frontier Δ F (E j) (hEF j) (v j) (hFront j)]
  exact componentImages_disjoint Δ F (hv.ne hij)

end WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory
