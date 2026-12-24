import Papers.WP.Proof.Local.AreaRootedBalls.SourceLaw
import Papers.WP.Proof.Local.SurfaceRooting.FrickeRootKernel

/-! Exact descent of the area-rooted ball law from the same ordinary
zero-slice Fricke data. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v w
open Set MeasureTheory
open scoped NNReal

namespace WP.V5.Local.AreaRootedBalls
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.SurfaceRooting
open WP.V5.MeasuredGeometry

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {g n : ℕ} {hs : WP.Stable g n}
  {S : ClassicalWPTypeSource B g n hs} (D : ClassicalBorderedTypeSource S)

/-- The same Fricke-rooted surface kernel gives the actual physical
area-rooted ball law at every radius. -/
theorem sourceBallLaw_eq_fricke (C : QuotientClassicalGeometry)
    (X : G.Moduli g n (fun _ => 0)) (r : ℝ≥0) :
    sourceBallLaw B C g n hs X r =
      (zeroFrickeRootLaw S.referencePeripheral D.family.zero
        ((D.toOriginal (fun _ => 0) (fun _ => le_rfl)).symm X)).map
        (fun Γ => quotientBall C Γ r) := by
  rw [zeroFrickeRootLaw_eq_source D, sourceBallLaw_eq_surfaceBallLaw, surfaceBallLaw]

include D in
/-- Borel dependence follows from the zero-slice rooted law, independently
of the measurable-group field for the originally chosen unrooted gauge. -/
theorem measurable_sourceBallLaw_of_fricke (C : QuotientClassicalGeometry) (r : ℝ≥0) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => sourceBallLaw B C g n hs X r) := by
  simp_rw [sourceBallLaw_eq_surfaceBallLaw, surfaceBallLaw]
  exact (Measure.measurable_map _ (measurable_quotientBall C r)).comp
    (measurable_sourceSurfaceLaw_of_fricke D)

/-- One original normalized WP draw followed by the physical area root and
the Borel closed ball. Both descriptions use the same moduli measure. -/
theorem wpBallLaw_eq_fricke_bind (C : QuotientClassicalGeometry) (r : ℝ≥0) :
    wpBallLaw B C g n hs r =
      (wpProbability G g n).bind (fun X =>
        (zeroFrickeRootLaw S.referencePeripheral D.family.zero
          ((D.toOriginal (fun _ => 0) (fun _ => le_rfl)).symm X)).map
          (fun Γ => quotientBall C Γ r)) := by
  unfold wpBallLaw
  simp_rw [sourceBallLaw_eq_fricke D]

end WP.V5.Local.AreaRootedBalls
