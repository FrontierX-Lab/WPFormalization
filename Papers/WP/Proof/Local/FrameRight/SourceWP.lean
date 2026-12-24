import Papers.WP.Proof.Local.FrameRight.SurfaceLaw
import Papers.WP.Proof.Local.SurfaceRooting.SourceLaw

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
namespace WP.V5.Local.FrameRight
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.SurfaceRooting
open WP.V5.Local.Joint WP.External WP.External.HyperbolicPacking
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hcomplete : CompleteAmbient A}

/-- True invariance of the ORIGINAL same-source WP/physical area-angle bind.
No incoming invariance, alternative root law or extra WP measurability field. -/
theorem actual_surfaceRootedWPLaw_conjugation_invariant (B : SourceBundle A hcomplete)
    (g n : ℕ) (hs : WP.Stable g n) (h : PSL2) :
    (surfaceRootedWPLaw B g n hs).map (fun Γ : SurfaceGroup => reframedSurface Γ h)=
      surfaceRootedWPLaw B g n hs := by
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply (measurable_fixed_reframe h) hS,surfaceRootedWPLaw,
    Measure.bind_apply (hS.preimage (measurable_fixed_reframe h))
      (measurable_sourceSurfaceLaw B g n hs).aemeasurable,
    Measure.bind_apply hS (measurable_sourceSurfaceLaw B g n hs).aemeasurable]
  apply lintegral_congr
  intro X
  have he := congrArg (fun μ : Measure SurfaceGroup => μ S)
    (actual_surfaceFrameLaw_conjugation_invariant (B.cofiniteGroup g n hs X) h)
  rw [Measure.map_apply (measurable_fixed_reframe h) hS] at he
  exact he

end WP.V5.Local.FrameRight
