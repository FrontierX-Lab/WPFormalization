import Papers.WP.Proof.RandomGeometry.V5BCNative.FixedStartDomination.FullStep
import Papers.WP.Proof.RandomGeometry.V5BCNative.Common.ClassicalSpine
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryPath.Trajectory

/-! Literal IT trajectory kernel, with Markov proof separated from DATA as in
the existing checkedTrajectoryLaw. Every actual use is its proved true branch. -/
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
open MeasureTheory ProbabilityTheory Set Preorder
namespace WP.V5.Brownian.BC.FixedStartTail
open Common SpineKernel StationaryLabelPair StationaryFullStep StationaryPath FixedStartDomination
open WP.V5.Brownian.TerminalDictionary

abbrev singletonHistory : SpineStep → (Finset.Iic 0 → SpineStep) :=
  (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => SpineStep)).symm

def checkedFullPathKernel : Kernel SpineStep Trajectory := by
  classical
  exact if h : ∀ n, IsMarkovKernel (SourceConstruction.historyKernel n) then
    letI : ∀ n, IsMarkovKernel (SourceConstruction.historyKernel n) := h
    (Kernel.traj SourceConstruction.historyKernel 0).comap singletonHistory
      (MeasurableEquiv.piUnique _).symm.measurable
  else 0

lemma checkedFullPathKernel_eq [h : ∀ n, IsMarkovKernel (SourceConstruction.historyKernel n)] : checkedFullPathKernel=
    (Kernel.traj SourceConstruction.historyKernel 0).comap singletonHistory
      (MeasurableEquiv.piUnique _).symm.measurable := by
  classical
  simp only [checkedFullPathKernel,dite_eq_left h]

instance checkedFullPathKernel_markov : IsMarkovKernel checkedFullPathKernel := by
  rw [checkedFullPathKernel_eq]
  infer_instance

lemma checkedFullPathKernel_comp (μ : Measure SpineStep) :
    checkedFullPathKernel ∘ₘ μ=checkedTrajectoryLaw μ SourceConstruction.historyKernel := by
  rw [checkedFullPathKernel_eq,checkedTrajectoryLaw_eq,Kernel.trajMeasure]
  rw [← Kernel.comp_deterministic_eq_comap,
    ← Measure.comp_assoc,Measure.deterministic_comp_eq_map]

/-- The actual initial-angle-to-entire-full-trajectory kernel. -/
def actualAnglePathKernel : Kernel SpineType Trajectory := checkedFullPathKernel ∘ₖ actualStepKernel

instance actualAnglePathKernel_markov : IsMarkovKernel actualAnglePathKernel := by
  unfold actualAnglePathKernel
  infer_instance

lemma actualAnglePathKernel_apply (θ : SpineType) :
    actualAnglePathKernel θ=checkedTrajectoryLaw (actualStepKernel θ) SourceConstruction.historyKernel := by
  change checkedFullPathKernel ∘ₘ actualStepKernel θ=_
  exact checkedFullPathKernel_comp _

lemma actual_stationary_mixture :
    actualAnglePathKernel ∘ₘ actualStationaryMeasure=stationaryRawLaw := by
  rw [actualAnglePathKernel,← Measure.comp_assoc,checkedFullPathKernel_comp]
  rfl

lemma actualAnglePathKernel_prefix (h : ℕ) :
    actualAnglePathKernel.map (takePrefix h)=orderedPrefixKernel h := by
  apply Kernel.ext
  intro θ
  rw [Kernel.map_apply _ (Common.measurable_takePrefix h),actualAnglePathKernel_apply,
    checkedTrajectoryLaw_eq]
  exact (SourceConstruction.rawLaw_cylinders θ h).trans (orderedPrefixKernel_eq_actual h θ).symm

end WP.V5.Brownian.BC.FixedStartTail
