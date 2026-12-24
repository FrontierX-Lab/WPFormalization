import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.RestrictedCover

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.LiteralCutTransplant
open Set MeasureTheory
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open scoped UpperHalfPlane MatrixGroups

/-- Actual quotient area on ANY injective Borel part of the complete cut
cover. Unlike the older interior-only theorem, this permits a neighborhood
crossing the physical cut boundary, whenever the actual cover is injective. -/
theorem cutCover_area_image (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (A : Set (OrbitSurface (FiniteCut.pieceGroup Δ F z))) (hA : MeasurableSet A)
    (hinj : Set.InjOn (FiniteCut.ambientMap Δ F z) A) :
    OrbitSurface.area Δ (FiniteCut.ambientMap Δ F z '' A)=
      OrbitSurface.area (FiniteCut.pieceGroup Δ F z) A := by
  let Γ := FiniteCut.pieceGroup Δ F z
  let D := OrbitSurface.projection Γ ⁻¹' A ∩ OrbitSurface.fundamentalDomain Γ
  have hD : MeasurableSet D := ((OrbitSurface.measurable_projection Γ) hA).inter
    (OrbitSurface.measurable_fundamentalDomain Γ)
  have hdi : Set.InjOn (OrbitSurface.projection Δ) D := by
    intro x hx y hy hxy
    apply OrbitSurface.injOn_fundamentalDomain Γ hx.2 hy.2
    apply hinj hx.1 hy.1
    rw [FiniteCut.ambientMap_project,FiniteCut.ambientMap_project]
    exact hxy
  have him : OrbitSurface.projection Δ '' D=FiniteCut.ambientMap Δ F z '' A := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,hx.1,FiniteCut.ambientMap_project Δ F z x⟩
    · rintro ⟨q,hq,rfl⟩
      have hqFD : q∈OrbitSurface.projection Γ '' OrbitSurface.fundamentalDomain Γ := by
        rw [OrbitSurface.image_fundamentalDomain]
        exact mem_univ q
      obtain ⟨x,hx,he⟩ := hqFD
      refine ⟨x,⟨?_,hx⟩,?_⟩
      · change OrbitSurface.projection Γ x∈A
        rwa [he]
      · rw [←he,FiniteCut.ambientMap_project]
  rw [OrbitSurface.area_apply Γ hA,←him,OrbitSurface.area_image Δ hD hdi]

theorem cutCover_measurePreserving_restrict (Δ : Subgroup SL(2,ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (U : Set (OrbitSurface (FiniteCut.pieceGroup Δ F z))) (hU : MeasurableSet U)
    (hinj : Set.InjOn (FiniteCut.ambientMap Δ F z) U) :
    MeasurePreserving (FiniteCut.ambientMap Δ F z)
      ((OrbitSurface.area (FiniteCut.pieceGroup Δ F z)).restrict U)
      ((OrbitSurface.area Δ).restrict (FiniteCut.ambientMap Δ F z '' U)) := by
  have hm := (FiniteCut.ambientMap_continuous Δ F z).measurable
  refine ⟨hm,?_⟩
  ext T hT
  rw [Measure.map_apply hm hT,Measure.restrict_apply (hm hT),Measure.restrict_apply hT]
  have hA := (hm hT).inter hU
  rw [←cutCover_area_image Δ F z _ hA (hinj.mono inter_subset_right),image_preimage_inter]

/-- FULL actual area on the two open subtypes. Area compatibility is a
proved conclusion of the actual subgroup map and injectivity, not a source
field or an independently chosen surface measure. -/
theorem cutCoverHomeomorph_measurePreserving (Δ : Subgroup SL(2,ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (U : Set (OrbitSurface (FiniteCut.pieceGroup Δ F z))) (hU : IsOpen U)
    (hinj : Set.InjOn (FiniteCut.ambientMap Δ F z) U) :
    MeasurePreserving (cutCoverHomeomorph Δ F z U hU hinj)
      ((OrbitSurface.area (FiniteCut.pieceGroup Δ F z)).comap Subtype.val)
      ((OrbitSurface.area Δ).comap Subtype.val) := by
  let e := cutCoverHomeomorph Δ F z U hU hinj
  have hV := (FiniteCut.ambientMap_open Δ F z U hU).measurableSet
  refine ⟨e.continuous.measurable,?_⟩
  apply (MeasurableEmbedding.subtype_coe hV).map_injective
  rw [Measure.map_map (MeasurableEmbedding.subtype_coe hV).measurable e.continuous.measurable,
    map_comap_subtype_coe hV]
  change Measure.map (FiniteCut.ambientMap Δ F z ∘ (Subtype.val : U → _))
    ((OrbitSurface.area (FiniteCut.pieceGroup Δ F z)).comap Subtype.val)=_
  rw [←Measure.map_map (FiniteCut.ambientMap_continuous Δ F z).measurable
    measurable_subtype_coe,map_comap_subtype_coe hU.measurableSet]
  exact (cutCover_measurePreserving_restrict Δ F z U hU.measurableSet hinj).map_eq

end WP.V5.Stage1.LiteralCutTransplant
