import Papers.WP.Proof.Geometry.ActualFiniteCutBoundaryCatalog

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric MeasureTheory

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain

variable (Δ : Subgroup SL(2, ℝ))

/-- The literal subgroup stabilizer preserves U itself, before taking any closure. -/
lemma pieceComponent_invariant (F : Finset (Classes.Primitive Δ)) (z : ℍ) :
    Invariant (pieceGroup Δ F z) (cutComponent Δ F z) := by
  intro δ x hx
  obtain ⟨γ, hγ, he⟩ := Subgroup.mem_map.mp δ.property
  have hp : (fun y : ℍ => γ • y) '' cutComponent Δ F z = cutComponent Δ F z := hγ
  change (δ : SL(2, ℝ)) • x ∈ cutComponent Δ F z
  rw [← he]
  exact hp.subset ⟨x, hx, rfl⟩

lemma preimage_componentOrbitImage (F : Finset (Classes.Primitive Δ)) (z : ℍ) :
    OrbitSurface.projection (pieceGroup Δ F z) ⁻¹' componentOrbitImage Δ F z =
      cutComponent Δ F z :=
  preimage_imageDomain _ _ (pieceComponent_invariant Δ F z)

variable [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

lemma componentOrbitImage_open (F : Finset (Classes.Primitive Δ)) (z : ℍ) :
    IsOpen (componentOrbitImage Δ F z) :=
  (OrbitSurface.isOpenQuotientMap_projection (pieceGroup Δ F z)).isOpenMap _
    (cutComponent_open Δ F z)

lemma ambientComponentImage_open (F : Finset (Classes.Primitive Δ)) (z : ℍ) :
    IsOpen (ambientComponentImage Δ F z) :=
  (OrbitSurface.isOpenQuotientMap_projection Δ).isOpenMap _ (cutComponent_open Δ F z)

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
lemma ambientMap_image_component (F : Finset (Classes.Primitive Δ)) (z : ℍ) :
    ambientMap Δ F z '' componentOrbitImage Δ F z = ambientComponentImage Δ F z := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨x, hx, hqx⟩ := hq
    refine ⟨x, hx, ?_⟩
    rw [← hqx, ambientMap_project]
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, ambientMap_project Δ F z x⟩

/-- Every Borel interior piece has exactly its original ambient quotient area. The proof
uses the constructed intrinsic transversal, not finiteness of its whole orbit surface. -/
theorem ambientMap_area_image (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (A : Set (OrbitSurface (pieceGroup Δ F z))) (hA : MeasurableSet A)
    (hAI : A ⊆ componentOrbitImage Δ F z) :
    OrbitSurface.area Δ (ambientMap Δ F z '' A) = OrbitSurface.area (pieceGroup Δ F z) A := by
  let Γ := pieceGroup Δ F z
  let D := OrbitSurface.projection Γ ⁻¹' A ∩ OrbitSurface.fundamentalDomain Γ
  have hD : MeasurableSet D := ((OrbitSurface.measurable_projection Γ) hA).inter
    (OrbitSurface.measurable_fundamentalDomain Γ)
  have hDU : D ⊆ cutComponent Δ F z := by
    intro x hx
    rw [← preimage_componentOrbitImage]
    exact hAI hx.1
  have hinj : Set.InjOn (OrbitSurface.projection Δ) D := by
    intro x hx y hy hxy
    apply OrbitSurface.injOn_fundamentalDomain Γ hx.2 hy.2
    exact (component_projection_eq_iff Δ F z x y (hDU hx) (hDU hy)).mpr hxy
  have him : OrbitSurface.projection Δ '' D = ambientMap Δ F z '' A := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, hx.1, ambientMap_project Δ F z x⟩
    · rintro ⟨q, hq, rfl⟩
      have hqFD : q ∈ OrbitSurface.projection Γ '' OrbitSurface.fundamentalDomain Γ := by
        rw [OrbitSurface.image_fundamentalDomain]
        exact mem_univ q
      obtain ⟨x, hx, he⟩ := hqFD
      refine ⟨x, ⟨?_, hx⟩, ?_⟩
      · change OrbitSurface.projection Γ x ∈ A
        rwa [he]
      · rw [← he, ambientMap_project]
  rw [OrbitSurface.area_apply Γ hA, ← him, OrbitSurface.area_image Δ hD hinj]

/-- The same pointwise ambient map genuinely preserves the two restricted interior areas. -/
theorem ambientMap_measurePreserving_interior (F : Finset (Classes.Primitive Δ)) (z : ℍ) :
    MeasurePreserving (ambientMap Δ F z)
      ((OrbitSurface.area (pieceGroup Δ F z)).restrict (componentOrbitImage Δ F z))
      ((OrbitSurface.area Δ).restrict (ambientComponentImage Δ F z)) := by
  have hm := (ambientMap_continuous Δ F z).measurable
  refine ⟨hm, ?_⟩
  ext T hT
  rw [Measure.map_apply hm hT, Measure.restrict_apply (hm hT), Measure.restrict_apply hT]
  have hA := (hm hT).inter (componentOrbitImage_open Δ F z).measurableSet
  rw [← ambientMap_area_image Δ F z _ hA inter_subset_right,
    image_preimage_inter, ambientMap_image_component]

/-- The actual open intrinsic piece has no more area than the complete original quotient. -/
theorem interior_area_le_ambient (F : Finset (Classes.Primitive Δ)) (z : ℍ) :
    OrbitSurface.area (pieceGroup Δ F z) (componentOrbitImage Δ F z) ≤
      OrbitSurface.area Δ univ := by
  rw [← ambientMap_area_image Δ F z _ (componentOrbitImage_open Δ F z).measurableSet subset_rfl,
    ambientMap_image_component]
  exact measure_mono (subset_univ _)

end WP.Geometry.HyperbolicModel.FiniteCut
