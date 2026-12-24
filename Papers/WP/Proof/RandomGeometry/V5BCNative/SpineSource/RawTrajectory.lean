import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineSource.FullSupport
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-! Ionescu--Tulcea on the SAME full decorated steps. The initial type is an
external parameter; no initial-angle coordinate is appended to a trajectory. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.SourceConstruction
open MeasureTheory ProbabilityTheory Set Preorder
open Common Common.Followup
open WP.V5.Brownian.TerminalDictionary

def historyKernel (n : ℕ) : Kernel (Finset.Iic n → SpineStep) SpineStep :=
  actualStepKernel.comap
    (fun p => validAngle (continuationType (p ⟨n,by simp⟩)))
    (measurable_validAngle.comp (measurable_snd.fst.snd.comp (measurable_pi_apply (⟨n,by simp⟩ : Finset.Iic n))))

instance historyKernel_markov (n : ℕ) : IsMarkovKernel (historyKernel n) := by
  unfold historyKernel
  infer_instance

lemma historyKernel_apply (n : ℕ) (p : Finset.Iic n → SpineStep) :
    historyKernel n p = spineStepMeasure (validAngle (continuationType (p ⟨n,by simp⟩))).val := rfl

def rawLaw (θ : SpineType) : Measure Trajectory :=
  Kernel.trajMeasure (actualStepKernel θ) historyKernel

instance rawLaw_probability (θ : SpineType) : IsProbabilityMeasure (rawLaw θ) := by
  unfold rawLaw
  infer_instance

lemma rawLaw_eval_zero (θ : SpineType) :
    (rawLaw θ).map (fun ω => ω 0) = spineStepMeasure θ.val := by
  have hk : (Kernel.traj historyKernel 0).map (fun ω : Trajectory => ω 0) =
      Kernel.deterministic (fun p : Finset.Iic 0 → SpineStep => p ⟨0,by simp⟩)
        (measurable_pi_apply (⟨0,by simp⟩ : Finset.Iic 0)) := by
    have he : (fun ω : Trajectory => ω 0) =
        (fun p : Finset.Iic 0 → SpineStep => p ⟨0,by simp⟩) ∘ frestrictLe 0 := rfl
    rw [he,Kernel.map_comp_right _ (measurable_frestrictLe 0) (measurable_pi_apply _),
      Kernel.traj_map_frestrictLe,Kernel.partialTraj_self,Kernel.id]
    rw [Kernel.deterministic_map measurable_id (measurable_pi_apply _)]
    rfl
  rw [rawLaw,Kernel.trajMeasure,Measure.map_comp _ _ (measurable_pi_apply 0),hk,
    Measure.deterministic_comp_eq_map,Measure.map_map (measurable_pi_apply _)
      (MeasurableEquiv.piUnique _).symm.measurable]
  change (spineStepMeasure θ.val).map (fun s : SpineStep => s) = _
  exact Measure.map_id

lemma rawLaw_pair_ae (θ : SpineType) (n : ℕ)
    {p : (Finset.Iic n → SpineStep) × SpineStep → Prop}
    (hp : MeasurableSet {q | p q})
    (h : ∀ a, ∀ᵐ b ∂historyKernel n a,p (a,b)) :
    ∀ᵐ ω ∂rawLaw θ,p (frestrictLe n ω,ω (n+1)) := by
  have hh : ∀ᵐ q ∂((rawLaw θ).map (frestrictLe n) ⊗ₘ historyKernel n),p q :=
    Measure.ae_compProd_of_ae_ae hp (ae_of_all _ h)
  rw [show (rawLaw θ).map (frestrictLe n) ⊗ₘ historyKernel n =
      (rawLaw θ).map (fun ω => (frestrictLe n ω,ω (n+1))) from
      Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure] at hh
  exact ae_of_ae_map ((measurable_frestrictLe n).prodMk (measurable_pi_apply (n+1))).aemeasurable hh

lemma rawLaw_continuation_valid (θ : SpineType) (n : ℕ) :
    ∀ᵐ ω ∂rawLaw θ,continuationType (ω n)∈Ico 0 Real.pi := by
  cases n with
  | zero =>
    have h := step_continuation_ae_valid θ
    rw [←rawLaw_eval_zero θ] at h
    exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable h
  | succ n =>
    apply rawLaw_pair_ae θ n
      ((measurableSet_Ico.preimage measurable_snd.fst.snd).preimage measurable_snd)
    intro a
    exact step_continuation_ae_valid _

lemma measurable_incomingType (θ : ℝ) (n : ℕ) :
    Measurable (fun ω : Trajectory => incomingType θ ω n) := by
  cases n with
  | zero => exact measurable_const
  | succ n => exact measurable_snd.fst.snd.comp (measurable_pi_apply n)

lemma measurableSet_validTrajectory (θ : ℝ) : MeasurableSet {ω | ValidTrajectory θ ω} := by
  apply measurableSet_setOfPred.mpr
  apply Measurable.forall
  intro n
  exact (measurableSet_validStep_joint.preimage
    ((measurable_incomingType θ n).prodMk (measurable_pi_apply n))).mem

lemma rawLaw_valid (θ : SpineType) : ∀ᵐ ω ∂rawLaw θ,ValidTrajectory θ.val ω := by
  rw [show (fun ω => ValidTrajectory θ.val ω) =
    (fun ω => ∀ n,ValidStep (incomingType θ.val ω n) (ω n)) from rfl,ae_all_iff]
  intro n
  cases n with
  | zero =>
    have h := spineStep_ae_valid θ.val
    rw [←rawLaw_eval_zero θ] at h
    exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable h
  | succ n =>
    have hm : Measurable (fun a : Finset.Iic n → SpineStep =>
        (validAngle (continuationType (a ⟨n,by simp⟩))).val) :=
      measurable_subtype_coe.comp (measurable_validAngle.comp
        (measurable_snd.fst.snd.comp (measurable_pi_apply _)))
    have hp : MeasurableSet {q : (Finset.Iic n → SpineStep) × SpineStep |
        ValidStep (validAngle (continuationType (q.1 ⟨n,by simp⟩))).val q.2} :=
      measurableSet_validStep_joint.preimage ((hm.comp measurable_fst).prodMk measurable_snd)
    have h := rawLaw_pair_ae θ n hp (fun a => spineStep_ae_valid _)
    filter_upwards [h,rawLaw_continuation_valid θ n] with ω hω hn
    change ValidStep (validAngle (continuationType (ω n))).val (ω (n+1)) at hω
    simpa only [validAngle_of_valid _ hn,incomingType] using hω

def strictLaw (θ : SpineType) : Measure (Spine θ.val) :=
  (rawLaw θ).comap Subtype.val

lemma strictLaw_map (θ : SpineType) :
    (strictLaw θ).map Subtype.val = rawLaw θ := by
  change ((rawLaw θ).comap ((↑) : {ω : Trajectory | ValidTrajectory θ.val ω} → Trajectory)).map
    ((↑) : {ω : Trajectory | ValidTrajectory θ.val ω} → Trajectory) = rawLaw θ
  rw [map_comap_subtype_coe (measurableSet_validTrajectory θ.val)]
  exact Measure.restrict_eq_self_of_ae_mem (rawLaw_valid θ)

instance strictLaw_probability (θ : SpineType) : IsProbabilityMeasure (strictLaw θ) := by
  have h : IsProbabilityMeasure ((strictLaw θ).map Subtype.val) := by
    rw [strictLaw_map]
    infer_instance
  let := h
  exact Measure.isProbabilityMeasure_of_map measurable_subtype_coe.aemeasurable

end WP.V5.Brownian.BC.SourceConstruction
