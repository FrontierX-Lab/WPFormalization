import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryPath.AdjacentPairs
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualPoissonAdapter.ConditionalCorrector

/-! Exact full-chain pair to original angle/whole-step parent law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.StationaryPath
open Common TerminalDictionary SpineKernel StationaryLabelPair StationaryNoncoboundary StationaryFullStep
open StationaryConditionalMean ActualPoissonAdapter

def parentProjection (p : SpineStep×SpineStep) : SpineType×SpineStep := (nextAngle p.1,p.2)
lemma measurable_parentProjection : Measurable parentProjection :=
  (measurable_nextAngle.comp measurable_fst).prodMk measurable_snd

theorem actual_adjacent_parent_projection :
    stationaryAdjacentLaw.map parentProjection=parentStepLaw := by
  let := stationaryStepLaw_probability
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf measurable_parentProjection]
  change (∫⁻ p, (f ∘ parentProjection) p ∂(stationaryStepLaw ⊗ₘ fullStepKernel))=_
  rw [Measure.lintegral_compProd (hf.comp measurable_parentProjection)]
  change (∫⁻ s, ∫⁻ t, f (nextAngle s,t) ∂actualStepKernel (nextAngle s) ∂stationaryStepLaw)=
    ∫⁻ p, f p ∂(actualStationaryMeasure ⊗ₘ actualStepKernel)
  rw [Measure.lintegral_compProd hf,←stationary_step_nextAngle_map]
  exact (lintegral_map hf.lintegral_kernel_prod_right' measurable_nextAngle).symm

lemma parentProjection_preserving :
    MeasurePreserving parentProjection stationaryAdjacentLaw parentStepLaw :=
  ⟨measurable_parentProjection,actual_adjacent_parent_projection⟩

end WP.V5.Brownian.BC.StationaryPath
