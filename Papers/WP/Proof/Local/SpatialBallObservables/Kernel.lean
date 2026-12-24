import Papers.WP.Proof.Local.AreaRootedBalls.SourceLaw
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! The original physical source average as an integral against its actual
area-rooted ball law. All measurability is derived from the same source. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
universe v w
open Set MeasureTheory ProbabilityTheory
open scoped UpperHalfPlane NNReal
namespace WP.V5.Local.SpatialBall
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements
open WP.V5.Local.AreaRootedBalls WP.V5.MeasuredGeometry WP.External WP.External.HyperbolicPacking
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H}
  {hcomplete : CompleteAmbient A}

def sourceBallKernel (B : SourceBundle A hcomplete) (C : QuotientClassicalGeometry)
    (g n : ℕ) (hs : WP.Stable g n) (r : ℝ≥0) : Kernel (G.Moduli g n (fun _ => 0)) CompactGHP where
  toFun X := sourceBallLaw B C g n hs X r
  measurable' := measurable_sourceBallLaw_proved B C g n hs r

instance sourceBallKernel_isMarkov (B : SourceBundle A hcomplete) (C : QuotientClassicalGeometry)
    (g n : ℕ) (hs : WP.Stable g n) (r : ℝ≥0) :
    IsMarkovKernel (sourceBallKernel B C g n hs r) where
  isProbabilityMeasure X := by
    change IsProbabilityMeasure (sourceBallLaw B C g n hs X r)
    rw [sourceBallLaw_eq_surfaceBallLaw]
    infer_instance

theorem sourcePointBall_measurable (B : SourceBundle A hcomplete) (C : QuotientClassicalGeometry)
    (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0)) (r : ℝ≥0) :
    Measurable (sourcePointBall B C g n hs X r) := by
  have hArea := B.areaCompatibility g n hs X
  change MeasurePreserving (B.pointIsometry g n hs X) _ _ at hArea
  exact (measurable_quotientBallAt_proved C (B.group g n hs X) r).comp hArea.measurable

theorem spatialAverage_eq_ball_integral (B : SourceBundle A hcomplete)
    (C : QuotientClassicalGeometry) (g n : ℕ) (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) (r : ℝ≥0)
    (F : CompactGHP → ℝ) (hF : Measurable F) :
    spatialAverage B C g n hs X r F = ∫ b, F b ∂sourceBallLaw B C g n hs X r := by
  rw [sourceBallLaw, integral_map_of_stronglyMeasurable
    (sourcePointBall_measurable B C g n hs X r) hF.stronglyMeasurable,
    SourceBundle.sourceAreaRootLaw, integral_smul_measure, ENNReal.toReal_inv]
  rfl

end WP.V5.Local.SpatialBall
