import Papers.WP.Proof.Local.AreaRootedBalls.SurfaceLaw
import Papers.WP.Proof.Local.Targets.WPBallDefinitions

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
universe v w
open Set MeasureTheory
open scoped UpperHalfPlane NNReal
namespace WP.V5.Local.AreaRootedBalls
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements
open WP.V5.Local.SurfaceRooting WP.V5.Local.AreaRootedClasses WP.V5.MeasuredGeometry
open WP.External WP.External.HyperbolicPacking
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G}
  {A : AmbientRealization H} {hcomplete : CompleteAmbient A}

/-- The original source point/area law equals actual area/frame reading;
no fixed-frame law or alternate source is substituted. -/
theorem sourceBallLaw_eq_surfaceBallLaw (B : SourceBundle A hcomplete)
    (C : QuotientClassicalGeometry) (g n : ℕ) (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) (r : ℝ≥0) :
    sourceBallLaw B C g n hs X r = surfaceBallLaw C (B.cofiniteGroup g n hs X) r := by
  rw [surfaceBallLaw_eq_areaRoot]
  change _ = (areaRootLaw (B.group g n hs X)).map
    (fun p : OrbitSurface (B.group g n hs X) => quotientBallAt C (B.group g n hs X) p r)
  rw [← originalAreaRootLaw_map B g n hs X]
  have hArea := B.areaCompatibility g n hs X
  change MeasurePreserving (B.pointIsometry g n hs X) _ _ at hArea
  rw [Measure.map_map (measurable_quotientBallAt_proved C (B.group g n hs X) r) hArea.measurable]
  rfl

theorem measurable_sourceBallLaw_proved (B : SourceBundle A hcomplete)
    (C : QuotientClassicalGeometry) (g n : ℕ) (hs : WP.Stable g n) (r : ℝ≥0) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => sourceBallLaw B C g n hs X r) := by
  simp_rw [sourceBallLaw_eq_surfaceBallLaw]
  exact (measurable_surfaceBallLaw C r).comp (measurable_sourceCofinite B g n hs)

/-- Original WP law equals the original area/frame-rooted subgroup mixture
followed by the same measured ball. No limit or Brownian identification. -/
theorem wpBallLaw_eq_rooted_surface_pushforward (B : SourceBundle A hcomplete)
    (C : QuotientClassicalGeometry) (g n : ℕ) (hs : WP.Stable g n) (r : ℝ≥0) :
    wpBallLaw B C g n hs r = (surfaceRootedWPLaw B g n hs).map
      (fun Gamma => quotientBall C Gamma r) := by
  apply Measure.ext
  intro s hsmeas
  rw [wpBallLaw, Measure.bind_apply hsmeas (measurable_sourceBallLaw_proved B C g n hs r).aemeasurable,
    Measure.map_apply (measurable_quotientBall C r) hsmeas,
    surfaceRootedWPLaw, Measure.bind_apply (hsmeas.preimage (measurable_quotientBall C r))
      (measurable_sourceSurfaceLaw B g n hs).aemeasurable]
  apply lintegral_congr
  intro X
  rw [sourceBallLaw_eq_surfaceBallLaw, surfaceBallLaw,
    Measure.map_apply (measurable_quotientBall C r) hsmeas]

end WP.V5.Local.AreaRootedBalls
