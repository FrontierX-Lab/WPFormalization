import Papers.WP.Proof.Local.ConformalWitness.RootedGeodesics.NativeReframing
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.WaistComponentArea
import Papers.WP.Proof.Local.QuotientMassTransport.Conjugacy

/-! A complete actual waist side has the same area after the one original
frame change, including all its noncompact parts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Local.TupleIntegral WP.V5.Local.Statements WP.V5.Local.QuotientMassTransport
open WP.V5.Local.ConformalWitness.ShortNetwork WP.V5.Local.ConformalWitness.RootedGeodesics

/-- The actual reframe identifies the whole open component, including
when the chosen point is on the waist and the component is empty. -/
theorem actual_waist_open_side_image_from_frame (Γ : SurfaceGroup) (g a b : PSL2)
    (hAxis : axisSet b = (fun z : ℍ => g • z) '' axisSet a) (z : ℍ) :
    letI := nativeMetric Γ
    letI := nativeMetric (reframedSurface Γ g)
    (nativeReframe Γ g).symm '' waistOpenSide (reframedSurface Γ g) a z =
      waistOpenSide Γ b (g • z) := by
  let := nativeMetric Γ
  let Δ := reframedSurface Γ g
  let := nativeMetric Δ
  let e := (nativeReframe Γ g).symm.toHomeomorph
  have he (x : ℍ) : e (projection Δ x) = projection Γ (g • x) :=
    nativeReframe_symm_projection Γ g x
  have hTrace : e '' (projection Δ '' axisSet a) = projection Γ '' axisSet b := by
    rw [image_image, hAxis, image_image]
    congr 1
    exact funext he
  change e '' connectedComponentIn (projection Δ '' axisSet a)ᶜ (projection Δ z) =
    connectedComponentIn (projection Γ '' axisSet b)ᶜ (projection Γ (g • z))
  by_cases h : projection Δ z ∈ (projection Δ '' axisSet a)ᶜ
  · have hMap := e.image_connectedComponentIn h
    rw [e.image_compl, hTrace, he] at hMap
    exact hMap
  · have h' : projection Γ (g • z) ∉ (projection Γ '' axisSet b)ᶜ := by
      rwa [← hTrace, ← he, ← e.image_compl, e.injective.mem_set_image]
    rw [connectedComponentIn_eq_empty h, image_empty, connectedComponentIn_eq_empty h']

/-- The finite-window certificates may therefore be bounded by the full
original side area on the same unrooted source surface. -/
theorem actual_waist_open_side_area_eq_from_frame (C : QuotientClassicalGeometry)
    (Γ : SurfaceGroup) (g a b : PSL2)
    (hAxis : axisSet b = (fun z : ℍ => g • z) '' axisSet a) (z : ℍ) :
    area (reframedSurface Γ g) (waistOpenSide (reframedSurface Γ g) a z) =
      area Γ (waistOpenSide Γ b (g • z)) := by
  let := nativeMetric Γ
  let Δ := reframedSurface Γ g
  let := nativeMetric Δ
  let e := (nativeReframe Γ g).toHomeomorph
  have hMP : MeasurePreserving e (area Γ) (area Δ) :=
    reframePointEquiv_measurePreserving C Γ g
  have hi : MeasurePreserving e.symm (area Δ) (area Γ) :=
    MeasurePreserving.symm e.toMeasurableEquiv hMP
  have hEmb : MeasurableEmbedding e.symm := e.symm.toMeasurableEquiv.measurableEmbedding
  have heq := actual_waist_open_side_image_from_frame Γ g a b hAxis z
  change e.symm '' waistOpenSide Δ a z = waistOpenSide Γ b (g • z) at heq
  change area Δ (waistOpenSide Δ a z) = area Γ (waistOpenSide Γ b (g • z))
  rw [← heq, ← hi.map_eq, hEmb.map_apply, e.symm.injective.preimage_image]

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
