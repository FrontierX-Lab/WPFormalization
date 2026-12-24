import Papers.WP.Proof.Critical.OriginalComplex.Companions
import Papers.WP.Proof.Critical.OriginalIntersections.Whole
import Papers.WP.Proof.Critical.ShortConfigurationRecordingNonsimpleMajorant
import Papers.WP.Proof.Critical.ComplexShortConfigurationsFullStatement

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v w z
namespace WP.V5.Stage1.OriginalComplex
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.Critical
open WP.V5.Stage1.NonsimpleArea
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
include A AC Cuts

/-- The complete original support-count configuration conclusion for the
SAME actual family. Its completion companion is internally constructed. -/
theorem original_support_conclusion
    (MI : MirzakhaniIntegration G H T) (c : ℝ) (hc : 0<c) :
    ComplexShortConfigurationsConclusion A T (originalSingleCurvePieces A T AC) c := by
  apply complexShortConfigurationsConclusion_of_majorants A T
    (originalSingleCurvePieces A T AC) MI c hc
  · intro r L hL
    exact OriginalIntersections.original_intersecting_majorant A T AC Cuts MI r L hL c hc
  · intro L hL
    exact ShortConfiguration.nonsimpleNonPants_uniform_measurable_half_majorant A T AC
      (originalSingleCurvePieces A T AC) Cuts (original_companions A T AC Cuts) MI L hL c hc

/-- Exact original critical_complex_without_global_segment conclusion and
context: literal nonfilling-pants count, intersecting tuples, separating
nonpants decay and both genuine measurable-majorant certificates. -/
theorem original_critical_complex
    (MI : MirzakhaniIntegration G H T) (c : ℝ) (hc : 0<c) :
    FullComplexShortConfigurationsConclusion A T c := by
  exact fullComplexShortConfigurationsConclusion_of_support_conclusion A T AC
    (originalSingleCurvePieces A T AC) (originalSingleCurveFullFilling A T AC) c
    (original_support_conclusion A T AC Cuts MI c hc)

end WP.V5.Stage1.OriginalComplex
