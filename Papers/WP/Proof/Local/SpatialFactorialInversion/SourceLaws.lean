import Papers.WP.Proof.Local.SpatialFactorialInversion.BallDecoder
import Papers.WP.Proof.Local.SurfaceRooting.SourceLaw
import Papers.WP.Proof.Local.SamplingFamily.Source
import Papers.WP.Proof.Local.AreaRootedBalls.SourceLaw

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false
universe v w
open Set MeasureTheory
open scoped NNReal
namespace WP.V5.Local.SpatialInversion
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.Factorial
open WP.V5.Local.SurfaceRooting WP.V5.Local.SamplingFamily WP.V5.Local.AreaRootedBalls
open WP.V5.Local.Statements WP.V5.MeasuredGeometry WP.V5.Local.Joint
open WP.External WP.External.HyperbolicPacking

theorem surfaceFrameLaw_primitive_pushforward (Γ : CofiniteSurfaceGroup) (R : ℝ) :
    (surfaceFrameLaw Γ).map (fun G => primitiveConfigurationExact G R)=surfaceConfigurationLaw Γ R := by
  have hp := measurable_primitiveConfigurationExact R
  have hf := WP.V5.Local.SamplingBorel.measurable_frameConfiguration Γ.val R
  rw [surfaceFrameLaw,Measure.map_smul _ hp.aemeasurable,
    Measure.map_map hp (measurable_fixed_coordinateSurface Γ.val),surfaceConfigurationLaw,
    normalizedFrameMeasure,Measure.map_smul _ hf.aemeasurable,frameMeasure,
    Measure.map_map hf ((continuous_frameProjection Γ.val).comp continuous_modelFrame).measurable]
  rfl

/-- Same physical area/root/angle on both sides; no Haar or new source input. -/
theorem surface_ball_integral_eq_primitive_decoder (C : QuotientClassicalGeometry)
    (Γ : CofiniteSurfaceGroup) (r : ℝ≥0) (F : CompactGHP → ℝ) (hF : Measurable F)
    (N : ℕ) (hN : 4*(r : ℝ)≤(N : ℝ)) :
    (∫ b, F b ∂surfaceBallLaw C Γ r)=
      ∫ q, primitiveBallDecoder C r F q ∂surfaceConfigurationLaw Γ (N : ℝ) := by
  rw [surfaceBallLaw,integral_map_of_stronglyMeasurable
    (measurable_quotientBall C r) hF.stronglyMeasurable,
    ←surfaceFrameLaw_primitive_pushforward,
    integral_map_of_stronglyMeasurable (measurable_primitiveConfigurationExact (N : ℝ))
      (measurable_primitiveBallDecoder C r F hF).stronglyMeasurable]
  apply integral_congr_ae
  exact ae_of_all _ fun G => (primitiveBallDecoder_actual C r F G N hN).symm

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
    {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H}
    {hcomplete : CompleteAmbient A}

/-- The actual group-valued WP bind has precisely the ORIGINAL configuration
law marginal used by the paper's prelimit factorial statistics. -/
theorem surfaceRootedWPLaw_primitive_pushforward (B : SourceBundle A hcomplete)
    (g n : ℕ) (hs : WP.Stable g n) (R : ℝ) :
    (surfaceRootedWPLaw B g n hs).map (fun Γ => primitiveConfigurationExact Γ R)=
      wpConfigurationLaw B g n hs R := by
  have hp := measurable_primitiveConfigurationExact R
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply hp hS,surfaceRootedWPLaw,
    Measure.bind_apply (hS.preimage hp) (measurable_sourceSurfaceLaw B g n hs).aemeasurable,
    wpConfigurationLaw,Measure.bind_apply hS
      ((primitiveSamplingMeasurability B).family g n hs R).aemeasurable]
  apply lintegral_congr
  intro X
  have he := congrArg (fun μ : Measure (Configuration PSL2) => μ S)
    (surfaceFrameLaw_primitive_pushforward (B.cofiniteGroup g n hs X) R)
  rw [Measure.map_apply hp hS] at he
  exact he

theorem source_expected_factorial_eq_prelimit (B : SourceBundle A hcomplete)
    (g n : ℕ) (hs : WP.Stable g n) (R : ℝ) (j : ℕ) :
    expectedFactorialMeasure ((surfaceRootedWPLaw B g n hs).map
      (fun Γ => primitiveConfigurationExact Γ R)) j=prelimitFactorialMeasure B g n hs R j := by
  rw [surfaceRootedWPLaw_primitive_pushforward]
  rfl

end WP.V5.Local.SpatialInversion
