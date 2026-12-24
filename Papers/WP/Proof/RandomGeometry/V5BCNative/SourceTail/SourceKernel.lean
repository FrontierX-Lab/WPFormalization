import Papers.WP.Proof.RandomGeometry.V5BCNative.RootCone.SourceCone
import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.ActualKernels
import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.Results
import Mathlib.Probability.Kernel.Composition.Prod

noncomputable section
namespace WP.V5.Brownian.BC.SourceTail
open Common Common.Followup RootCone MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

/-- Only the ORIGINAL already-constructed three-field actual BC source at
all ordinary initial types. No conditional law or independence field. -/
abbrev SourceFamily := (θ : SpineType) → ClassicalSpineSource θ

theorem measurable_sourceTrajectoryLaw (S : SourceFamily) :
    Measurable (fun θ => sourceTrajectoryLaw θ (S θ)) := by
  have hp : ∀ θ, IsProbabilityMeasure (sourceTrajectoryLaw θ (S θ)) := fun θ =>
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr (S θ).isProbability
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  intro C hC
  obtain ⟨s,A,hA,rfl⟩ := (mem_measurableCylinders C).mp hC
  let h := s.sup id + 1
  let r : PrefixData h → (i : s) → SpineStep := fun p i =>
    p ⟨i.val,by have := Finset.le_sup (f := id) i.property;dsimp only [id_eq] at this;dsimp [h];omega⟩
  have hr : Measurable r := by
    apply Measurable.of_eval
    intro i
    exact measurable_pi_apply _
  have he : cylinder s A = (takePrefix h) ⁻¹' (r ⁻¹' A) := by ext ω;rfl
  have hm : Measurable (fun θ : SpineType => mappedPrefixKernel h θ.val (r ⁻¹' A)) :=
    ((mappedPrefixKernel h).measurable_coe (hr hA)).comp measurable_subtype_coe
  have heq (θ : SpineType) : sourceTrajectoryLaw θ (S θ) (cylinder s A) =
      mappedPrefixKernel h θ.val (r ⁻¹' A) := by
    rw [he,←Measure.map_apply (measurable_takePrefix h) (hr hA),sourceTrajectoryLaw_cylinders,
      mappedPrefixKernel_apply,local_product_markov_cylinders]
  simpa only [heq] using hm

/-- The full trajectory kernel is forced by the literal original cylinders;
its Giry measurability is proved above, not assumed of the family. -/
def sourceKernel (S : SourceFamily) : Kernel SpineType Trajectory where
  toFun θ := sourceTrajectoryLaw θ (S θ)
  measurable' := measurable_sourceTrajectoryLaw S

instance sourceKernel_markov (S : SourceFamily) : IsMarkovKernel (sourceKernel S) where
  isProbabilityMeasure θ :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr (S θ).isProbability

/-- Literal future after the current step. Off support the existing validAngle
retraction is used; all actual steps have a valid continuation type. -/
def continuationKernel (S : SourceFamily) : Kernel SpineStep Trajectory :=
  (sourceKernel S).comap (fun s => WP.V5.Brownian.TerminalDictionary.validAngle (continuationType s))
    (WP.V5.Brownian.TerminalDictionary.measurable_validAngle.comp measurable_snd.fst.snd)

instance continuationKernel_markov (S : SourceFamily) : IsMarkovKernel (continuationKernel S) := by
  unfold continuationKernel
  infer_instance

def consTrajectory (s : SpineStep) (ω : Trajectory) : Trajectory := Nat.rec s (fun n _ => ω n)

theorem measurable_consTrajectory :
    Measurable (fun q : SpineStep × Trajectory => consTrajectory q.1 q.2) := by
  apply Measurable.of_eval
  intro n
  cases n with
  | zero => exact measurable_fst
  | succ n => exact (measurable_pi_apply n).comp measurable_snd

def shiftTrajectory (ω : Trajectory) : Trajectory := fun n => ω (n+1)

theorem measurable_shiftTrajectory : Measurable shiftTrajectory := by
  apply Measurable.of_eval
  intro n
  exact measurable_pi_apply (n+1)

def consKernel (S : SourceFamily) : Kernel SpineStep Trajectory :=
  ((Kernel.id : Kernel SpineStep SpineStep) ×ₖ continuationKernel S).map
    (fun q => consTrajectory q.1 q.2)

instance consKernel_markov (S : SourceFamily) : IsMarkovKernel (consKernel S) := by
  unfold consKernel
  exact Kernel.IsMarkovKernel.map _ measurable_consTrajectory

theorem consKernel_apply (S : SourceFamily) (s : SpineStep) :
    consKernel S s = (continuationKernel S s).map (consTrajectory s) := by
  rw [consKernel,Kernel.map_apply _ measurable_consTrajectory,Kernel.prod_apply,
    Kernel.id_apply,Measure.dirac_prod,
    Measure.map_map measurable_consTrajectory measurable_prodMk_left]
  rfl

end WP.V5.Brownian.BC.SourceTail
