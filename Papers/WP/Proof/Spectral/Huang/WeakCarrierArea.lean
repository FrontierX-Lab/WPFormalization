import Papers.WP.Proof.Geometry.SourceBorderedClassics.SourceOrbitEmbedding
import Papers.WP.Proof.Geometry.CompactPhysicalCoreBoundary.Catalogue
import Papers.WP.Proof.Critical.PantsClusterBoundaryCard
import Papers.WP.Proof.Spectral.Huang.WeakCarrierBoundary

/-! Comparison with the area of the actual orbit domain, allowing extra
mass on the boundary of the input surface. The interior argument follows
the local measure comparison in SourceBorderedArea. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open WP.V5.Stage1.BorderedClassics WP.V5.Stage1.CompactCoreBoundary
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.RecordsProof
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain

variable (B : BorderedGeometry.{u, v}) (l : SL2Lift (sourceDeck B.surface))

local instance physicalDeckDiscrete : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance physicalDeckFree : IsCancelSMul l.group ℍ := source_lift_free B.surface l
local notation "S" => B.surface

include l in
private theorem source_area_interior_of_injOn
    (hInt : (interior B.surface.domain).Nonempty) {D : Set ℍ} (hD : MeasurableSet D)
    (hDI : D ⊆ interior B.surface.domain) (hInj : InjOn B.surface.project D) :
    B.surface.area (B.surface.project '' D) = volume D := by
  let U := interior B.surface.domain
  let f : U → B.surface.Point := fun z => B.surface.project z.val
  let μ : Measure U := (volume : Measure ℍ).comap Subtype.val
  let DU : Set U := Subtype.val ⁻¹' D
  let : Nonempty U := hInt.to_subtype
  let : PolishSpace U := isOpen_interior.polishSpace
  let j : U → B.surface.domain := fun z => ⟨z.val, interior_subset z.property⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have he (p : U) : f p = (sourceOrbitEquiv S l).symm
      (restrictedProjection l.group B.surface.domain (j p)) := by
    rw [← sourceOrbitEquiv_project S l (j p).property]
    exact ((sourceOrbitEquiv S l).symm_apply_apply _).symm
  have hf : Continuous f := by
    rw [show f = _ from funext he]
    exact (sourceOrbitEquiv S l).symm.continuous.comp
      ((continuous_restrictedProjection l.group B.surface.domain).comp hj)
  have hLocal (z : U) : ∃ V : Set U, IsOpen V ∧ z ∈ V ∧
      ∀ A ⊆ V, MeasurableSet A → B.surface.area (f '' A) = μ A := by
    obtain ⟨r, hr, _, _, hArea⟩ := B.surface.local_area z z.property
    let V : Set U := Subtype.val ⁻¹' ball z.val r
    refine ⟨V, isOpen_ball.preimage continuous_subtype_val, mem_ball_self hr, ?_⟩
    intro A hA hm
    rw [show f '' A = B.surface.project '' (Subtype.val '' A) from (image_image _ _ _).symm,
      comap_subtype_coe_apply isOpen_interior.measurableSet]
    exact hArea _ (by rintro _ ⟨a, ha, rfl⟩; exact hA ha)
      ((MeasurableEmbedding.subtype_coe isOpen_interior.measurableSet).measurableSet_image.mpr hm)
  have hInj' : InjOn f DU := by
    intro p hp q hq heq
    exact Subtype.ext (hInj hp hq heq)
  have hEqD : (Subtype.val : U → ℍ) '' DU = D := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hz
      exact ⟨⟨z, hDI hz⟩, hz, rfl⟩
  have heq := WP.Geometry.HyperbolicArea.measure_image_of_locally_measure_image
    μ B.surface.area f hf hLocal
    (measurable_subtype_coe hD) hInj'
  rw [show f '' DU = B.surface.project '' (Subtype.val '' DU) from (image_image _ _ _).symm,
    comap_subtype_coe_apply isOpen_interior.measurableSet, hEqD] at heq
  exact heq

/-- The physical area is controlled by the prescribed total mass even
when the given measure also charges boundary arcs. -/
theorem physical_area_le (h : (interior B.surface.domain).Nonempty) :
    OrbitSurface.area l.group (imageDomain l.group B.surface.domain) ≤ B.surface.area univ := by
  obtain ⟨o, ho⟩ := h
  let X := imageDomain l.group B.surface.domain
  let T := OrbitSurface.fundamentalDomain l.group
  have hI : Invariant l.group B.surface.domain := source_invariant S l
  have hX : IsClosed X := imageDomain_closed l.group B.surface.domain hI B.surface.domain_closed
  have hT : MeasurableSet T := OrbitSurface.measurable_fundamentalDomain l.group
  have hInj : InjOn B.surface.project (interior B.surface.domain ∩ T) := by
    intro p hp q hq he
    exact OrbitSurface.injOn_fundamentalDomain l.group hp.2 hq.2
      ((source_projection_eq_iff S l (interior_subset hp.1) (interior_subset hq.1)).mp he)
  have hInt : OrbitSurface.area l.group (interior X) ≤ B.surface.area univ := by
    rw [OrbitSurface.area_apply l.group isOpen_interior.measurableSet,
      preimage_interior l.group B.surface.domain hI,
      ← source_area_interior_of_injOn B l ⟨o, ho⟩ (isOpen_interior.measurableSet.inter hT)
        inter_subset_left hInj]
    exact measure_mono (subset_univ _)
  have hBd : OrbitSurface.area l.group (frontier X) = 0 := by
    rw [OrbitSurface.area_apply l.group isClosed_frontier.measurableSet,
      preimage_frontier l.group B.surface.domain hI]
    exact measure_mono_null inter_subset_left
      (frontier_volume_zero _ (surface_local_boundary B.surface ⟨o, ho⟩))
  have hCover : X ⊆ interior X ∪ frontier X := by
    intro x hx
    by_cases hi : x ∈ interior X
    · exact Or.inl hi
    · exact Or.inr ⟨hX.closure_eq.symm ▸ hx, hi⟩
  have hh := (measure_mono hCover).trans (measure_union_le (μ := OrbitSurface.area l.group)
    (interior X) (frontier X))
  rw [hBd, add_zero] at hh
  exact hh.trans hInt

/-- The finite collection of marked boundaries makes the actual physical
boundary in the orbit space compact. -/
theorem physical_boundary_compact (R : BoundaryRealization B) :
    IsCompact (boundary l.group B.surface.domain) := by
  have hcomp : IsCompact (intrinsicBoundary B) := by
    rw [← R.cover]
    exact isCompact_iUnion (fun i =>
      WP.Critical.PantsCluster.primitive_trace_isCompact B (R.curve i))
  apply boundary_compact_of_projected_frontier _ _ (source_invariant S l) B.surface.domain_closed
  have he : sourceOrbit S l '' intrinsicBoundary B =
      OrbitSurface.projection l.group '' frontier B.surface.domain := by
    rw [intrinsicBoundary, image_image]
    exact EqOn.image_eq fun _ hx =>
      sourceOrbit_project S l (B.surface.domain_closed.frontier_subset hx)
  rw [← he]
  exact hcomp.image (sourceOrbit_isometry S l).continuous

end WP.V5.Spectral.RecordsProof
