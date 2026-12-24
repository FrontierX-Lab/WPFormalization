import Papers.WP.Proof.Local.BorderedSource.PlanarAwayGaussBonnet
import Papers.WP.Proof.Geometry.ActualCollisionCoreEscape.Area

/-! For the actual native one-cuff selector, a shore opposite the inherited
cuff has positive physical area. This supplies the original Gauss–Bonnet
readout on the same shore, rather than a positivity assumption. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
open Set Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.BorderedSource

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CoreCover WP.V5.Local.FN WP.V5.Local.CuspLabels WP.V5.Local.WPSource
open WP.V5.Local.CutTree WP.V5.Stage1
open WP.V5.Spectral (carrierBoundaryLengths)
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap (waistOpenSide)
open WP.V5.Local.ConformalWitness.CuspDiskFamily (actual_lift_area_preserving)

universe u v w

theorem downstairs_component_eq_iff_proj_mem {Γ : SurfaceGroup} {m : ℕ}
    (cut : Fin m → PSLAxis Γ) (x y : CutPoint Γ cut) :
    downstairsComponent Γ cut (ConnectedComponents.mk y) =
        downstairsComponent Γ cut (ConnectedComponents.mk x) ↔
      projection Γ y.val ∈ connectedComponentIn (downstairsCut Γ cut)ᶜ (projection Γ x.val) := by
  let U := (downstairsCut Γ cut)ᶜ
  have hx : projection Γ x.val ∈ U := x.property
  have hy : projection Γ y.val ∈ U := y.property
  rw [connectedComponentIn_eq_image hx]
  change ConnectedComponents.mk (⟨projection Γ y.val,hy⟩ : U) =
      ConnectedComponents.mk (⟨projection Γ x.val,hx⟩ : U) ↔
    (↑(⟨projection Γ y.val,hy⟩ : U) : OrbitSurface Γ) ∈
      Subtype.val '' connectedComponent (⟨projection Γ x.val,hx⟩ : U)
  rw [Subtype.val_injective.mem_set_image,ConnectedComponents.coe_eq_coe']

private theorem positive_native_projection_open (Γ : SurfaceGroup)
    (l : SL2Lift (Deck Γ)) (U : Set ℍ) (hOpen : IsOpen U) (hne : U.Nonempty) :
    0 < area Γ (projection Γ '' U) := by
  let _ := CoherentLift.lift_discrete (Deck Γ) l
  let _ := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  let _ := CoherentLift.lift_free (Deck Γ) l
  let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
  let E := liftHomeomorph Γ l
  have hImage : E '' (π '' U) = projection Γ '' U := by
    rw [image_image]
    rfl
  have hPre : E ⁻¹' (projection Γ '' U) = π '' U := by
    rw [←hImage,preimage_image_eq _ E.injective]
  have hMeas := ((isOpenQuotientMap_projection Γ).isOpenMap U hOpen).measurableSet
  have hMeasure := (actual_lift_area_preserving Γ l).measure_preimage hMeas.nullMeasurableSet
  change WP.Geometry.HyperbolicModel.OrbitSurface.area l.group
    (E ⁻¹' (projection Γ '' U)) = area Γ (projection Γ '' U) at hMeasure
  rw [hPre] at hMeasure
  rw [←hMeasure]
  exact WP.V5.Stage1.CollisionCoreEscape.actual_open_projection_area_positive l.group U hOpen hne

/-- Distinct actual components of the marked complement, with the
inherited physical cuff selecting the root, give a strictly positive
area in the original native selector. -/
theorem actual_one_cuff_away_area_pos_of_opposite_cuff
    {B : BorderedGeometry.{u,v}} {Γ : SurfaceGroup}
    (l : SL2Lift (Deck Γ)) (C : CoreCoordinateRealization B.surface Γ)
    (R : BoundaryRealization B) (hb : B.boundaries = 1) (j : Fin B.boundaries)
    (γ : B.curves.Primitive) (hInt : B.curves.trace γ ⊆ intrinsicInterior B) :
    let a := C.markedAxisEquiv.symm (B.curves.representative γ)
    let cut : Fin 1 → PSLAxis Γ := fun _ => a
    let root := curveParam B (R.curve j) 0
    ∀ (c : Vertex Γ cut) (r : CutPoint Γ cut),
      r.val ∈ frontier (coreDomain Γ.val.group) →
      downstairsComponent Γ cut (ConnectedComponents.mk r) ≠ downstairsComponent Γ cut c →
      0 < B.surface.area ((B.curves.trace γ)ᶜ \ connectedComponentIn (B.curves.trace γ)ᶜ root) := by
  dsimp only
  let a := C.markedAxisEquiv.symm (B.curves.representative γ)
  let cut : Fin 1 → PSLAxis Γ := fun _ => a
  let W := projection Γ '' axisSet (a.deck : PSL2)
  have hTrace : downstairsCut Γ cut = W := by
    rw [show W = projection Γ '' axisSet (a.deck : PSL2) from rfl,
      axisSet_eq_range _ _ a.isometry _ a.period_pos a.translates]
    simp only [downstairsCut,cut,pslAxisTrace,iUnion_const]
  intro c r hr hAway
  obtain ⟨x,hx,_,hxW,hFront,hArea⟩ :=
    actual_one_cuff_away_area_and_frontier l C R hb j γ hInt
  have hxCut : x ∈ cutOpen Γ cut := by
    change projection Γ x ∉ downstairsCut Γ cut
    rwa [hTrace]
  let xCut : CutPoint Γ cut := ⟨x,hxCut⟩
  have hRoot : downstairsComponent Γ cut (ConnectedComponents.mk r) =
      downstairsComponent Γ cut (ConnectedComponents.mk xCut) := by
    apply (downstairs_component_eq_iff_proj_mem cut xCut r).mpr
    change projection Γ r.val ∈ connectedComponentIn (downstairsCut Γ cut)ᶜ (projection Γ x)
    rw [hTrace]
    exact hFront r.val hr
  let O := componentRegion Γ cut c
  have hSub : projection Γ '' O ⊆ Wᶜ \ waistOpenSide Γ (a.deck : PSL2) x := by
    rintro _ ⟨z,⟨hz,hzc⟩,rfl⟩
    have hZ : projection Γ z ∉ W := by
      rw [←hTrace]
      exact hz
    refine ⟨hZ,fun h => hAway ?_⟩
    have hzRoot : downstairsComponent Γ cut (ConnectedComponents.mk ⟨z,hz⟩) =
        downstairsComponent Γ cut (ConnectedComponents.mk xCut) := by
      apply (downstairs_component_eq_iff_proj_mem cut xCut ⟨z,hz⟩).mpr
      change projection Γ z ∈ connectedComponentIn (downstairsCut Γ cut)ᶜ (projection Γ x)
      rwa [hTrace]
    rw [hRoot,←hzc]
    exact hzRoot.symm
  rw [hArea]
  exact (positive_native_projection_open Γ l O (componentRegion_isOpen Γ cut c)
    (componentRegion_nonempty Γ cut c)).trans_le (measure_mono hSub)

end WP.V5.Local.BorderedSource
