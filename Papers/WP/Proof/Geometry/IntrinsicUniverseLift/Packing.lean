import Papers.WP.Proof.Geometry.IntrinsicUniverseLift.Primitive

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.IntrinsicULift
open Set Metric MeasureTheory
open WP.External.HyperbolicPacking

theorem liftThick_iff (S : QuotientSurface.{0}) (p : S.Point) :
    Thick (liftSurface.{u} S) (ULift.up p) ↔ Thick S p := by
  constructor
  · intro h z hz
    exact h z (congrArg ULift.up hz)
  · intro h z hz
    exact h z (ULift.up_injective hz)

theorem mem_lift_thinCores {S : QuotientSurface.{0}} (C : PrimitiveGeometry.{0, 0} S)
    (γ : C.Primitive) :
    ULift.up γ ∈ thinCores (liftCurves.{u, v} C) ↔ γ ∈ thinCores C := by
  simp only [thinCores, Finset.mem_filter, liftCurves_length]
  exact and_congr (liftCurves_mem_short.{u, v} C γ _) Iff.rfl

theorem liftCoreCollar {S : QuotientSurface.{0}} (C : PrimitiveGeometry.{0, 0} S)
    (γ : C.Primitive) :
    coreCollar (liftCurves.{u, v} C) (ULift.up γ) = ULift.up '' coreCollar C γ := by
  ext q
  rcases q with ⟨q⟩
  have hd : Metric.infDist (ULift.up q : ULift.{u} S.Point) (ULift.up '' C.trace γ) =
      Metric.infDist q (C.trace γ) :=
    Metric.infDist_image (pointEquiv.{u} S.Point).symm.isometry (x := q) (t := C.trace γ)
  simp only [coreCollar, liftCurves_trace, liftCurves_length, Set.mem_ofPred_eq]
  rw [hd]
  constructor
  · intro h
    exact ⟨q, h, rfl⟩
  · rintro ⟨p, hp, he⟩
    have heq : p = q := ULift.up_injective he
    subst p
    exact hp

/-- The original local classical-geometry properties are TRANSPORTED from
the existing double, with unchanged real distances, collars and physical
areas. None of them is an additional interface assumption. -/
theorem liftPacking {S : QuotientSurface.{0}} {C : PrimitiveGeometry.{0, 0} S}
    (P : PackingClassics S C) : PackingClassics (liftSurface.{u} S) (liftCurves.{u, v} C) where
  complete_domain := P.complete_domain
  plane_disk_area := P.plane_disk_area
  embedded_disk_area p hp r hr he := by
    rcases p with ⟨p⟩
    rw [ball_up, liftSurface_area_image]
    exact P.embedded_disk_area p ((liftThick_iff S p).mp hp) r hr he
  thin_classification γ hγ := by
    rcases γ with ⟨γ⟩
    have hn : γ ∉ thinCores C := fun hm => hγ ((mem_lift_thinCores C γ).mpr hm)
    obtain ⟨p, hp, ht⟩ := P.thin_classification γ hn
    refine ⟨ULift.up p, ?_, (liftThick_iff S p).mpr ht⟩
    rw [liftCurves_trace]
    exact ⟨p, hp, rfl⟩
  collars_measurable γ hγ := by
    rcases γ with ⟨γ⟩
    rw [liftCoreCollar]
    have hm := P.collars_measurable γ ((mem_lift_thinCores C γ).mp hγ)
    exact MeasurableEquiv.ulift.symm.measurableSet_image.mpr hm
  collars_disjoint γ hγ δ hδ hne := by
    rcases γ with ⟨γ⟩
    rcases δ with ⟨δ⟩
    rw [liftCoreCollar, liftCoreCollar]
    apply Set.disjoint_image_of_injective ULift.up_injective
    exact P.collars_disjoint γ ((mem_lift_thinCores C γ).mp hγ)
      δ ((mem_lift_thinCores C δ).mp hδ) (fun he => hne (congrArg ULift.up he))
  collar_area γ hγ := by
    rcases γ with ⟨γ⟩
    rw [liftCoreCollar, liftSurface_area_image]
    exact P.collar_area γ ((mem_lift_thinCores C γ).mp hγ)

end WP.V5.Stage1.IntrinsicULift
