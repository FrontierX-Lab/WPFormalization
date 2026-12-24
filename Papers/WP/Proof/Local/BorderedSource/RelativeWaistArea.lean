import Papers.WP.Proof.Local.BorderedSource.RelativeWaistComponent
import Papers.WP.Proof.Local.BorderedSource.RootedCoreCoordinates

/-! An original bordered cut's rooted area is the same measure of the
actual complement component after restricting to its marked convex core. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane

namespace WP.V5.Local.BorderedSource

open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CoreCover
open WP.V5.Local.BorderedWP (convexCoreRegion)
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap (waistOpenSide)

universe u v

/-- The entire physical shore away from the chosen root in the original
bordered model is read, including its area, on the same full marked
quotient restricted to its actual core. -/
theorem native_rooted_waist_area_core_restriction {B : BorderedGeometry.{u,v}}
    {Γ : SurfaceGroup} (l : SL2Lift (Deck Γ)) (C : CoreCoordinateRealization B.surface Γ)
    (γ : B.curves.Primitive) (q : B.surface.Point) (hq : q ∉ B.curves.trace γ) :
    let a := C.markedAxisEquiv.symm (B.curves.representative γ)
    let W := projection Γ '' axisSet (a.deck : PSL2)
    ∃ (x : ℍ) (hx : x ∈ coreDomain Γ.val.group),
      C.point ⟨projection Γ x,⟨x,hx,rfl⟩⟩ = q ∧
      B.surface.area ((B.curves.trace γ)ᶜ \ connectedComponentIn (B.curves.trace γ)ᶜ q) =
        ((area Γ).restrict (convexCoreRegion Γ)) (Wᶜ \ waistOpenSide Γ (a.deck : PSL2) x) := by
  let a := C.markedAxisEquiv.symm (B.curves.representative γ)
  let W := projection Γ '' axisSet (a.deck : PSL2)
  let P := C.point.symm q
  obtain ⟨x,hx,hLift⟩ := P.property
  let p : CorePoint Γ := ⟨projection Γ x,⟨x,hx,rfl⟩⟩
  have hp : p = P := Subtype.ext hLift
  have hpq : C.point p = q := (congrArg C.point hp).trans (C.point.apply_symm_apply q)
  have hClass : B.curves.classOf (C.markedAxisEquiv a) = γ :=
    (congrArg B.curves.classOf (C.markedAxisEquiv.apply_symm_apply _)).trans
      (B.curves.class_representative γ)
  have hTrace := (C.marked_axis_class_length_trace B.curves a).2
  rw [hClass] at hTrace
  have hSet : range (markedAxisCorePoint a) = Subtype.val ⁻¹' W := by
    dsimp only [W]
    rw [axisSet_eq_range _ _ a.isometry _ a.period_pos a.translates]
    ext z
    constructor
    · rintro ⟨t,ht⟩
      exact ⟨a.axis t,mem_range_self t,congrArg Subtype.val ht⟩
    · rintro ⟨_,⟨t,rfl⟩,ht⟩
      exact ⟨t,Subtype.ext ht⟩
  have hRoot : projection Γ x ∉ W := by
    intro h
    apply hq
    rw [hTrace,hSet]
    exact ⟨p,h,hpq⟩
  have hComponent : connectedComponentIn (Subtype.val ⁻¹' W)ᶜ p =
      Subtype.val ⁻¹' waistOpenSide Γ (a.deck : PSL2) x :=
    relative_core_waist_component Γ l a x hx hRoot
  have hArea := C.marked_away_root_area (range (markedAxisCorePoint a)) p
  rw [←hTrace,hpq,hSet,hComponent,←preimage_compl,←preimage_sdiff] at hArea
  refine ⟨x,hx,hpq,hArea.trans ?_⟩
  have hEmbed : MeasurableEmbedding (Subtype.val : CorePoint Γ → OrbitSurface Γ) :=
    MeasurableEmbedding.subtype_coe C.core_measurable
  rw [←coreArea_map Γ C.core_measurable,hEmbed.map_apply]

end WP.V5.Local.BorderedSource
