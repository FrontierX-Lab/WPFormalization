import Papers.WP.Proof.Local.AreaRootedClasses.SourceArea

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types true
universe u v w
open Set MeasureTheory
namespace WP.V5.Local.AreaRootedClasses
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements
open WP.V5.Local.SurfaceRooting WP.V5.MeasuredGeometry WP.External WP.External.HyperbolicPacking
variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hcomplete : CompleteAmbient A}

theorem measurable_sourceGHPLaw (C : QuotientClassicalGeometry) (B : SourceBundle A hcomplete)
    (g n : ℕ) (hs : WP.Stable g n) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => surfaceGHPLaw C (B.cofiniteGroup g n hs X)) :=
  (measurable_surfaceGHPLaw C).comp (measurable_sourceCofinite B g n hs)

/-- Exact original WP mixture of the SAME area-rooted surfaces. All class
measurability is derived with the listed normal dictionary dependency. -/
theorem wpGHPLaw_eq_bind (C : QuotientClassicalGeometry) (B : SourceBundle A hcomplete)
    (g n : ℕ) (hs : WP.Stable g n) :
    wpGHPLaw C B g n hs=(wpProbability G g n).bind
      (fun X => surfaceGHPLaw C (B.cofiniteGroup g n hs X)) := by
  apply Measure.ext
  intro s hmeas
  rw [wpGHPLaw,Measure.map_apply (measurable_quotientClass C) hmeas,surfaceRootedWPLaw,
    Measure.bind_apply (hmeas.preimage (measurable_quotientClass C))
      (measurable_sourceSurfaceLaw B g n hs).aemeasurable,
    Measure.bind_apply hmeas (measurable_sourceGHPLaw C B g n hs).aemeasurable]
  apply lintegral_congr
  intro X
  exact (Measure.map_apply (measurable_quotientClass C) hmeas).symm

end WP.V5.Local.AreaRootedClasses
