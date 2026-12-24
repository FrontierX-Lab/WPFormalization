import Papers.WP.Proof.Local.BorderedSource.FiniteAreaCutModel
import Papers.WP.Proof.Local.BorderedSource.OneCuffPositiveShore
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.NativeSideReconstruction
import Papers.WP.Proof.Local.ConformalWitness.CuspDiskFamily.NativePointArea

/-! The actual opposite shore of the fixed-positive bordered parent
has a closed geometric model with the same physical area. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.BorderedSource

open WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CoreCover WP.V5.Stage1
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicModel.ConvexDomain WP.Geometry.HyperbolicCusps

local notation "SLOrbit" => WP.Geometry.HyperbolicModel.OrbitSurface
local notation "slProjection" => WP.Geometry.HyperbolicModel.OrbitSurface.projection
local notation "slArea" => WP.Geometry.HyperbolicModel.OrbitSurface.area

universe u v

/-- The finite actual component picked by the positive-area test can be
closed in its own true matrix stabilizer.  Its genus is that of this
geometric model, and its boundary count is of actual connected circles. -/
theorem actual_one_cuff_positive_away_model_geometry
    {B : BorderedGeometry.{u,v}} {Γ : SurfaceGroup}
    (l : SL2Lift (Deck Γ)) (C : CoreCoordinateRealization B.surface Γ)
    (R : BoundaryRealization B) (hb : B.boundaries = 1) (j : Fin B.boundaries)
    (γ : B.curves.Primitive) (hs : SimpleTrace B γ) (hInt : B.curves.trace γ ⊆ intrinsicInterior B) :
    let root := curveParam B (R.curve j) 0
    let U := (B.curves.trace γ)ᶜ \ connectedComponentIn (B.curves.trace γ)ᶜ root
    let a := C.markedAxisEquiv.symm (B.curves.representative γ)
    let W := projection Γ '' axisSet (a.deck : PSL2)
    letI := CoherentLift.lift_discrete (Deck Γ) l
    letI := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
    letI := CoherentLift.lift_free (Deck Γ) l
    0 < B.surface.area U →
    ∃ (x y : ℍ) (c : Classes.Primitive l.group) (P : BorderedGeometry.{0,0}),
      projection Γ y ∈ Wᶜ \ waistOpenSide Γ (a.deck : PSL2) x ∧
      Classes.trace l.group c = slProjection l.group '' axisSet (a.deck : PSL2) ∧
      P.surface.domain = pieceDomain l.group {c} y ∧
      P.surface.area univ = B.surface.area U ∧
      P.cusps = Nat.card (ParabolicCuspClass (pieceGroup l.group {c} y)) ∧
      P.boundaries = Nat.card (ConnectedComponents
        (boundary (pieceGroup l.group {c} y) (pieceDomain l.group {c} y))) ∧
      (∃ hx : x ∈ coreDomain Γ.val.group,
        C.point ⟨projection Γ x,⟨x,hx,rfl⟩⟩ = root) ∧
      x ∈ cutOpen l.group {c} ∧ y ∈ cutOpen l.group {c} ∧
      slProjection l.group x ∉ ambientComponentImage l.group {c} y ∧
      cutComponent l.group {c} y ⊆ interior (coreDomain Γ.val.group) ∧
      InjOn (slProjection l.group ∘ (Classes.representative l.group c).axis)
        (Ico 0 (Classes.length l.group c)) ∧
      slArea l.group (ambientComponentImage l.group {c} y) = B.surface.area U := by
  dsimp only
  intro hPos
  let a := C.markedAxisEquiv.symm (B.curves.representative γ)
  let := CoherentLift.lift_discrete (Deck Γ) l
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  let := CoherentLift.lift_free (Deck Γ) l
  obtain ⟨x,hx,y,hRead,hy,hArea,hF⟩ :=
    actual_one_cuff_positive_away_side_component l C R hb j γ hs hInt hPos
  obtain ⟨x₀,hx₀,hRead₀,hX₀,hFront₀,_⟩ :=
    actual_one_cuff_away_area_and_frontier l C R hb j γ hInt
  have hSame : projection Γ x = projection Γ x₀ :=
    congrArg Subtype.val (C.point.injective (hRead.trans hRead₀.symm))
  have hX : projection Γ x ∉ projection Γ '' axisSet (a.deck : PSL2) := hSame.symm ▸ hX₀
  have hFront (z : ℍ) (hz : z ∈ frontier (coreDomain Γ.val.group)) :
      projection Γ z ∈ waistOpenSide Γ (a.deck : PSL2) x := by
    change projection Γ z ∈ connectedComponentIn _ (projection Γ x)
    rw [hSame]
    exact hFront₀ z hz
  have hClass : B.curves.classOf (C.markedAxisEquiv a) = γ :=
    (congrArg B.curves.classOf (C.markedAxisEquiv.apply_symm_apply _)).trans
      (B.curves.class_representative γ)
  have hLength := (C.marked_axis_class_length_trace B.curves a).1
  rw [hClass] at hLength
  have hNative : InjOn (markedAxisCorePoint a) (Ico 0 (B.curves.length γ)) :=
    (CoreCoordinateRealization.native_simple_iff_marked B C γ).mp hs
  rw [hLength] at hNative
  have hSimplePeriod : InjOn (projection Γ ∘ a.axis) (Ico 0 a.period) :=
    fun _ hu _ hv he => hNative hu hv (Subtype.ext he)
  have hSimple : hasSimpleWaistTrace Γ (a.deck : PSL2) :=
    (hasSimpleWaistTrace_iff_proj_injective Γ a.deck a.deck.property
      a.axis a.isometry a.period a.period_pos a.translates).mpr hSimplePeriod
  have hAx : IsAxial (a.deck : PSL2) := ⟨a.axis,a.isometry,a.period,a.period_pos,a.translates⟩
  have hPrim : IsPrimitiveIn Γ.val.group (a.deck : PSL2) :=
    ⟨a.deck.property,axial_ne_one hAx,fun b hb n hn h => a.primitive ⟨b,hb⟩ n hn (Subtype.ext h)⟩
  obtain ⟨c,hTrace,hS,_,_⟩ := exists_SL_class_of_native_simple_waist Γ l a.deck hPrim hAx hSimple
  let π := slProjection l.group
  let F : Finset (Classes.Primitive l.group) := {c}
  let e := liftHomeomorph Γ l
  have he (z : ℍ) : e (π z) = projection Γ z := rfl
  have hCut : cutTrace l.group F = π '' axisSet (a.deck : PSL2) := by
    rw [← hTrace]
    ext z
    simp [F,cutTrace]
  have hY : y ∈ cutOpen l.group F := by
    change π y ∉ cutTrace l.group F
    rw [hCut]
    rintro ⟨w,hw,hwY⟩
    exact hy.1 ⟨w,hw,congrArg e hwY⟩
  have hImage : e '' ambientComponentImage l.group F y = waistOpenSide Γ a.deck y := by
    rw [ambientComponentImage_eq_connectedComponentIn _ _ _ hY]
    have hY' : π y ∈ (cutTrace l.group F)ᶜ := hY
    rw [e.image_connectedComponentIn hY',e.image_compl,hCut,image_image,he]
    rfl
  have hM : MeasurePreserving e (slArea l.group) (area Γ) := actual_lift_area_preserving Γ l
  have hMeas : MeasurableSet (waistOpenSide Γ a.deck y) :=
    waistOpenSide_measurableSet Γ l a.deck a.deck.property hAx y
  have hArea' := hM.measure_preimage hMeas.nullMeasurableSet
  rw [← hImage,preimage_image_eq _ e.injective,hImage] at hArea'
  have hS' (d : Classes.Primitive l.group) (hd : d ∈ F) :
      InjOn (π ∘ (Classes.representative l.group d).axis) (Ico 0 (Classes.length l.group d)) :=
    (Finset.mem_singleton.mp hd).symm ▸ hS
  have hD (d : Classes.Primitive l.group) (hd : d ∈ F) (b : Classes.Primitive l.group)
      (hbf : b ∈ F) (hdb : d ≠ b) : Disjoint (Classes.trace l.group d) (Classes.trace l.group b) :=
    (hdb ((Finset.mem_singleton.mp hd).trans (Finset.mem_singleton.mp hbf).symm)).elim
  obtain ⟨P,hDom,hPA,hCusp,hBd⟩ :=
    exists_finite_area_component_borderedGeometry l.group F y hY hS' hD (fun heq => hF (hArea'.symm.trans heq))
  have hxS : x ∈ cutOpen l.group F := by
    change π x ∉ cutTrace l.group F
    rw [hCut]
    rintro ⟨w,hw,heq⟩
    exact hX ⟨w,hw,congrArg e heq⟩
  have hOpposite := singleton_waist_away_eq_component Γ a hSimplePeriod x y hX hy.1 hy.2
  have hSep : π x ∉ ambientComponentImage l.group F y := by
    intro hx'
    have he' : e (π x) ∈ e '' ambientComponentImage l.group F y := mem_image_of_mem e hx'
    rw [he,hImage,←hOpposite] at he'
    exact he'.2 (mem_connectedComponentIn hX)
  have hInside : cutComponent l.group F y ⊆ interior (coreDomain Γ.val.group) := by
    intro z hz
    apply away_projective_preimage_subset_marked_interior Γ a x hFront
    have he' : e (π z) ∈ e '' ambientComponentImage l.group F y :=
      mem_image_of_mem e ⟨z,hz,rfl⟩
    rwa [he,hImage,←hOpposite] at he'
  exact ⟨x,y,c,P,hy,hTrace,hDom,hPA.trans (hArea'.trans hArea.symm),hCusp,hBd,
    ⟨hx,hRead⟩,hxS,hY,hSep,hInside,hS,hArea'.trans hArea.symm⟩

/-- The finite actual component picked by the positive-area test can be
closed in its own true matrix stabilizer.  Its genus is that of this
geometric model, and its boundary count is of actual connected circles. -/
theorem actual_one_cuff_positive_away_closed_model
    {B : BorderedGeometry.{u,v}} {Γ : SurfaceGroup}
    (l : SL2Lift (Deck Γ)) (C : CoreCoordinateRealization B.surface Γ)
    (R : BoundaryRealization B) (hb : B.boundaries = 1) (j : Fin B.boundaries)
    (γ : B.curves.Primitive) (hs : SimpleTrace B γ) (hInt : B.curves.trace γ ⊆ intrinsicInterior B) :
    let root := curveParam B (R.curve j) 0
    let U := (B.curves.trace γ)ᶜ \ connectedComponentIn (B.curves.trace γ)ᶜ root
    let a := C.markedAxisEquiv.symm (B.curves.representative γ)
    let W := projection Γ '' axisSet (a.deck : PSL2)
    letI := CoherentLift.lift_discrete (Deck Γ) l
    letI := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
    letI := CoherentLift.lift_free (Deck Γ) l
    0 < B.surface.area U →
    ∃ (x y : ℍ) (c : Classes.Primitive l.group) (P : BorderedGeometry.{0,0}),
      projection Γ y ∈ Wᶜ \ waistOpenSide Γ (a.deck : PSL2) x ∧
      Classes.trace l.group c = slProjection l.group '' axisSet (a.deck : PSL2) ∧
      P.surface.domain = pieceDomain l.group {c} y ∧
      P.surface.area univ = B.surface.area U ∧
      P.cusps = Nat.card (ParabolicCuspClass (pieceGroup l.group {c} y)) ∧
      P.boundaries = Nat.card (ConnectedComponents
        (boundary (pieceGroup l.group {c} y) (pieceDomain l.group {c} y))) := by
  dsimp only
  intro hPos
  obtain ⟨x,y,c,P,hy,hTrace,hDom,hArea,hCusp,hBoundary,_⟩ :=
    actual_one_cuff_positive_away_model_geometry l C R hb j γ hs hInt hPos
  exact ⟨x,y,c,P,hy,hTrace,hDom,hArea,hCusp,hBoundary⟩

end WP.V5.Local.BorderedSource
