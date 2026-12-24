import Papers.WP.Proof.Geometry.HyperbolicMeasure
import Papers.WP.Proof.Geometry.HyperbolicSubgroupLoops
import Papers.WP.Proof.Spectral.CriticalMatching.MarkedQuotientTransport.QuotientRange

/-! The elementary model and the actual end use the same hyperbolic
area on every Borel set represented by their common open lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel
open WP.V5.Stage1.MarkedQuotientTransport

variable (H G : Subgroup SL(2, ℝ)) (hHG : H ≤ G)
  [DiscreteTopology H] [IsCancelSMul H ℍ] [DiscreteTopology G] [IsCancelSMul G ℍ]

/-- A model-invariant open lift of an embedded actual end has exactly
the same area after either original quotient projection. -/
theorem end_inclusion_area_image (V : Set ℍ)
    (hV : OrbitSurface.projection H ⁻¹' (OrbitSurface.projection H '' V) = V)
    (hLift : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection G x = OrbitSurface.projection G y →
      OrbitSurface.projection H x = OrbitSurface.projection H y)
    (A : Set (OrbitSurface H)) (hA : MeasurableSet A) (hAV : A ⊆ OrbitSurface.projection H '' V) :
    OrbitSurface.area G (SubgroupLoops.inclusion H G hHG '' A) = OrbitSurface.area H A := by
  let D := OrbitSurface.projection H ⁻¹' A ∩ OrbitSurface.fundamentalDomain H
  have hD : MeasurableSet D := ((OrbitSurface.measurable_projection H) hA).inter
    (OrbitSurface.measurable_fundamentalDomain H)
  have hDV : D ⊆ V := by
    intro x hx
    rw [← hV]
    exact hAV hx.1
  have hInj : InjOn (OrbitSurface.projection G) D := by
    intro x hx y hy hxy
    apply OrbitSurface.injOn_fundamentalDomain H hx.2 hy.2
    exact hLift x (hDV hx) y (hDV hy) hxy
  have hIm : OrbitSurface.projection G '' D = SubgroupLoops.inclusion H G hHG '' A := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,hx.1,SubgroupLoops.inclusion_projection H G hHG x⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨y,hy,he⟩ := (show x ∈ OrbitSurface.projection H '' OrbitSurface.fundamentalDomain H by
        rw [OrbitSurface.image_fundamentalDomain]; exact mem_univ x)
      refine ⟨y,⟨?_,hy⟩,?_⟩
      · change OrbitSurface.projection H y ∈ A
        rwa [he]
      · rw [← he,SubgroupLoops.inclusion_projection]
  rw [OrbitSurface.area_apply H hA,← hIm,OrbitSurface.area_image G hD hInj]

/-- The original cyclic-to-surface inclusion preserves the entire
restricted hyperbolic measure of such an embedded end. -/
theorem end_inclusion_measurePreserving (V : Set ℍ) (hOpen : IsOpen V)
    (hV : OrbitSurface.projection H ⁻¹' (OrbitSurface.projection H '' V) = V)
    (hLift : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection G x = OrbitSurface.projection G y →
      OrbitSurface.projection H x = OrbitSurface.projection H y) :
    MeasurePreserving (SubgroupLoops.inclusion H G hHG)
      ((OrbitSurface.area H).restrict (OrbitSurface.projection H '' V))
      ((OrbitSurface.area G).restrict (OrbitSurface.projection G '' V)) := by
  let e := SubgroupLoops.inclusion H G hHG
  let B := OrbitSurface.projection H '' V
  let C := OrbitSurface.projection G '' V
  have hI : e '' B = C := by
    ext p
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,rfl⟩
  have hB : MeasurableSet B := ((OrbitSurface.isOpenQuotientMap_projection H).isOpenMap V hOpen).measurableSet
  have hC : MeasurableSet C := ((OrbitSurface.isOpenQuotientMap_projection G).isOpenMap V hOpen).measurableSet
  refine ⟨e.continuous.measurable,?_⟩
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply e.continuous.measurable hA,
    Measure.restrict_apply (e.continuous.measurable hA),Measure.restrict_apply hA]
  have hEq : e '' (e ⁻¹' A ∩ B) = A ∩ C := by
    rw [image_preimage_inter,hI]
  rw [← hEq]
  exact (end_inclusion_area_image H G hHG V hV hLift _ ((e.continuous.measurable hA).inter hB)
    inter_subset_right).symm

/-- The common lift realizes the actual original inclusion as an open
homeomorphism between the two end subsets. -/
theorem end_inclusion_homeomorph (V : Set ℍ) (hOpen : IsOpen V)
    (hLift : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection G x = OrbitSurface.projection G y →
      OrbitSurface.projection H x = OrbitSurface.projection H y) :
    ∃ E : (OrbitSurface.projection H '' V) ≃ₜ (OrbitSurface.projection G '' V),
      ∀ x, (E x).val = SubgroupLoops.inclusion H G hHG x.val := by
  have hFib (x y : V) : OrbitSurface.projection H x.val = OrbitSurface.projection H y.val ↔
      OrbitSurface.projection G (id x.val) = OrbitSurface.projection G (id y.val) :=
    ⟨fun he => congrArg (SubgroupLoops.inclusion H G hHG) he,
      hLift _ x.property _ y.property⟩
  obtain ⟨E,hE⟩ := quotient_image_homeomorph (OrbitSurface.projection H) (OrbitSurface.projection G)
    (OrbitSurface.isOpenQuotientMap_projection H) (OrbitSurface.isOpenQuotientMap_projection G)
    V hOpen id hOpen.isOpenEmbedding_subtypeVal hFib
  let e := E.trans (Homeomorph.setCongr (congrArg (fun W => OrbitSurface.projection G '' W) (Set.image_id V)))
  refine ⟨e,?_⟩
  rintro ⟨_,x,hx,rfl⟩
  exact hE ⟨x,hx⟩

end WP.V5.Spectral.SchulzeExact
