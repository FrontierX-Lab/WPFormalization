import Papers.WP.Proof.Local.SurfaceRooting.SourceLaw
import Papers.WP.Proof.Local.Targets.MeasuredQuotientBaseProofs

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
namespace WP.V5.Local.AreaRootedClasses
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements
open WP.V5.Local.SurfaceRooting WP.V5.MeasuredGeometry WP.External WP.External.HyperbolicPacking

/-- Actual complete measured quotient class, rooted at I AFTER the true
area/frame subgroup read. This forgets orientation/frame, never recovers it. -/
def surfaceGHPLaw (C : QuotientClassicalGeometry) (Gamma : CofiniteSurfaceGroup) : Measure ProperGHP :=
  (surfaceFrameLaw Gamma).map (quotientClass C)

/-- Uses the EXISTING ordinary deferred quotientClass Borel theorem explicitly. -/
theorem measurable_surfaceGHPLaw (C : QuotientClassicalGeometry) :
    Measurable (surfaceGHPLaw C) :=
  (Measure.measurable_map (quotientClass C) (measurable_quotientClass C)).comp measurable_surfaceFrameLaw

instance surfaceGHPLaw_isProbability (C : QuotientClassicalGeometry) (Gamma : CofiniteSurfaceGroup) :
    IsProbabilityMeasure (surfaceGHPLaw C Gamma) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_quotientClass C).aemeasurable).mpr inferInstance

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hcomplete : CompleteAmbient A}

/-- SAME original WP bind and full actual area-rooted subgroup law, pushed
through the existing measured quotient class. No new measurable law field. -/
def wpGHPLaw (C : QuotientClassicalGeometry) (B : SourceBundle A hcomplete)
    (g n : ℕ) (hs : WP.Stable g n) : Measure ProperGHP :=
  (surfaceRootedWPLaw B g n hs).map (quotientClass C)

theorem wpGHPLaw_isProbability (C : QuotientClassicalGeometry) (B : SourceBundle A hcomplete)
    (g n : ℕ) (hs : WP.Stable g n) (hpos : G.wpMeasure g n (fun _ => 0) univ ≠ 0) :
    IsProbabilityMeasure (wpGHPLaw C B g n hs) := by
  let := surfaceRootedWPLaw_isProbability B g n hs hpos
  exact (Measure.isProbabilityMeasure_map_iff (measurable_quotientClass C).aemeasurable).mpr inferInstance

end WP.V5.Local.AreaRootedClasses
