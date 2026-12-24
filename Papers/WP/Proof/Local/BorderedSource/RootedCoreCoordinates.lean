import Papers.WP.Proof.Local.BorderedSource.PrimitiveCoordinates

/-! The actual rooted selector of a fixed positive cap can be read in a
single family marking, with the native area on the same connected sides. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane

namespace WP.V5.Local.BorderedSource

open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Representation WP.V5.Local.CoreCover WP.V5.Local.Joint

universe u v

variable {B : BorderedGeometry.{u,v}} {Γ : SurfaceGroup}
  (C : CoreCoordinateRealization B.surface Γ)

private theorem quotientMetric_topology (h : QuotientGeometrySpecification Γ) :
    (inferInstance : TopologicalSpace (OrbitSurface Γ)) =
      (metricSpaceFromSpecification Γ h).toUniformSpace.toTopologicalSpace := by
  rcases h with ⟨hsym,htri,hsep,htop,_,_,_,_⟩
  rfl

/-- The coordinates are those of the actual interior of the same convex
core, including the distinction between an inherited cuff and an interior cut. -/
theorem CoreCoordinateRealization.image_marked_core_interior :
    C.point '' {p : CorePoint Γ | ∃ z ∈ interior (coreDomain Γ.val.group),
      projection Γ z = p.val} = intrinsicInterior B := by
  have hDomain : interior B.surface.domain =
      (fun z : ℍ => C.coordinate • z) '' interior (coreDomain Γ.val.group) := by
    rw [C.domain_eq]
    exact ((Homeomorph.smul C.coordinate).image_interior _).symm
  rw [WP.External.ShortFillingGeometry.intrinsicInterior,hDomain]
  apply Subset.antisymm
  · rintro _ ⟨p,⟨z,hz,hp⟩,rfl⟩
    have hCore : z ∈ coreDomain Γ.val.group := interior_subset hz
    have hPoint : (⟨projection Γ z,⟨z,hCore,rfl⟩⟩ : CorePoint Γ) = p := Subtype.ext hp
    exact ⟨C.coordinate • z,⟨z,hz,rfl⟩,(C.point_projection z hCore).symm.trans (congrArg C.point hPoint)⟩
  · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    have hCore : z ∈ coreDomain Γ.val.group := interior_subset hz
    exact ⟨⟨projection Γ z,⟨z,hCore,rfl⟩⟩,⟨z,hz,rfl⟩,C.point_projection z hCore⟩

/-- The literal area away from the root agrees on the two realizations.
The closed positive cuff may be used as the root. -/
theorem CoreCoordinateRealization.marked_away_root_area
    (T : Set (CorePoint Γ)) (p : CorePoint Γ) :
    B.surface.area ((C.point '' T)ᶜ \
      connectedComponentIn (C.point '' T)ᶜ (C.point p)) =
    coreArea Γ (Tᶜ \ connectedComponentIn Tᶜ p) := by
  let : MetricSpace (OrbitSurface Γ) :=
    (metricSpaceFromSpecification Γ C.geometry).replaceTopology (quotientMetric_topology C.geometry)
  let I : CorePoint Γ ≃ᵢ B.surface.Point := ⟨C.point,C.point_isometry⟩
  let e : CorePoint Γ ≃ₜ B.surface.Point := I.toHomeomorph
  have hMap : e '' connectedComponentIn Tᶜ p = connectedComponentIn (e '' T)ᶜ (e p) := by
    by_cases h : p ∈ Tᶜ
    · rw [e.image_connectedComponentIn h,e.image_compl]
    · have hp : e p ∉ (e '' T)ᶜ := by
        rwa [←e.image_compl,e.injective.mem_set_image]
      rw [connectedComponentIn_eq_empty h,image_empty,connectedComponentIn_eq_empty hp]
  have hAway : e '' (Tᶜ \ connectedComponentIn Tᶜ p) =
      (e '' T)ᶜ \ connectedComponentIn (e '' T)ᶜ (e p) := by
    rw [image_sdiff e.injective,e.image_compl,hMap]
  have hMP : MeasurePreserving e (coreArea Γ) B.surface.area := C.area_preserving
  have hEmb : MeasurableEmbedding e := e.toMeasurableEquiv.measurableEmbedding
  change B.surface.area ((e '' T)ᶜ \ connectedComponentIn (e '' T)ᶜ (e p)) = _
  rw [←hAway,←hMP.map_eq,hEmb.map_apply,e.injective.preimage_image]

/-- At every finite cut-off, the marked primitive classes are exactly the
actual finite classes used by the native bordered count. -/
theorem CoreCoordinateRealization.marked_axis_mem_short
    (a : PSLAxis Γ) (δ : ℝ) :
    B.curves.classOf (C.markedAxisEquiv a) ∈ B.curves.short δ ↔ a.period ≤ δ := by
  rw [B.curves.mem_short,B.curves.period_class]
  rfl

/-- The complete native attachment filter, at a fixed positive cuff, is
tested on the same marked trace, primitive period, and physical root side. -/
theorem CoreCoordinateRealization.marked_rooted_attachment_iff
    (γ : B.curves.Primitive) (q : B.surface.Point) (δ A : ℝ) :
    let a := C.markedAxisEquiv.symm (B.curves.representative γ)
    let T := range (markedAxisCorePoint a)
    γ ∈ B.curves.short δ ∧ SimpleTrace B γ ∧ B.curves.trace γ ⊆ intrinsicInterior B ∧
      (B.surface.area ((B.curves.trace γ)ᶜ \
        connectedComponentIn (B.curves.trace γ)ᶜ q)).toReal = A ↔
    a.period ≤ δ ∧ InjOn (markedAxisCorePoint a) (Ico 0 a.period) ∧
      T ⊆ {p : CorePoint Γ | ∃ z ∈ interior (coreDomain Γ.val.group),
        projection Γ z = p.val} ∧
      (coreArea Γ (Tᶜ \ connectedComponentIn Tᶜ (C.point.symm q))).toReal = A := by
  let a := C.markedAxisEquiv.symm (B.curves.representative γ)
  have hClass : B.curves.classOf (C.markedAxisEquiv a) = γ :=
    (congrArg B.curves.classOf (C.markedAxisEquiv.apply_symm_apply _)).trans
      (B.curves.class_representative γ)
  have hLen := (C.marked_axis_class_length_trace B.curves a).1
  have hTrace := (C.marked_axis_class_length_trace B.curves a).2
  rw [hClass] at hLen hTrace
  have hCut := C.marked_axis_mem_short a δ
  rw [hClass] at hCut
  have hSimple := CoreCoordinateRealization.native_simple_iff_marked B C γ
  change SimpleTrace B γ ↔ InjOn (markedAxisCorePoint a) (Ico 0 (B.curves.length γ)) at hSimple
  rw [hLen] at hSimple
  have hArea := C.marked_away_root_area (range (markedAxisCorePoint a)) (C.point.symm q)
  rw [C.point.apply_symm_apply,←hTrace] at hArea
  have hInside : B.curves.trace γ ⊆ intrinsicInterior B ↔
      range (markedAxisCorePoint a) ⊆ {p : CorePoint Γ |
        ∃ z ∈ interior (coreDomain Γ.val.group), projection Γ z = p.val} := by
    rw [hTrace,←C.image_marked_core_interior,image_subset_image_iff C.point.injective]
  dsimp only
  rw [hCut,hSimple,hArea,hInside]

end WP.V5.Local.BorderedSource
