import Papers.WP.Proof.RandomGeometry.V5BCNative.SourceTail.SourceKernel

noncomputable section
namespace WP.V5.Brownian.BC.SourceTail
open Common Common.Followup RootCone MeasureTheory ProbabilityTheory Set
open WP.V5.Brownian.TerminalDictionary
open scoped ENNReal ProbabilityTheory

theorem consKernel_prefix (S : SourceFamily) (s : SpineStep) (h : ℕ) :
    (consKernel S s).map (takePrefix (h+1)) =
      (prefixMeasure h (validAngle (continuationType s)).val).map (Fin.cons s) := by
  have hc : Measurable (consTrajectory s) :=
    measurable_consTrajectory.comp (measurable_const.prodMk measurable_id)
  have hf : Measurable (fun p : PrefixData h => (Fin.cons s p : PrefixData (h+1))) := by
    apply Measurable.of_eval
    intro i
    exact Fin.cases measurable_const (fun j => measurable_pi_apply j) i
  rw [consKernel_apply,Measure.map_map (measurable_takePrefix (h+1)) hc]
  change (sourceTrajectoryLaw _ (S _)).map _ = _
  have he : (takePrefix (h+1)) ∘ consTrajectory s =
      (fun p : PrefixData h => (Fin.cons s p : PrefixData (h+1))) ∘ takePrefix h := by
    funext ω i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  rw [he,←Measure.map_map hf (measurable_takePrefix h),sourceTrajectoryLaw_cylinders]

/-- Actual head/future factorization. The only source parameter consists of
original literal cylinders; the future law is derived, never a Source field. -/
theorem source_head_disintegration (S : SourceFamily) (θ : SpineType)
    (T : ClassicalSpineSource θ) :
    sourceTrajectoryLaw θ T = (spineStepMeasure θ.val).bind (consKernel S) := by
  have hp : IsProbabilityMeasure (sourceTrajectoryLaw θ T) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr T.isProbability
  apply trajectory_measure_ext
  intro k hk
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [sourceTrajectoryLaw_cylinders,prefixMeasure]
  have he : (fun s : SpineStep => (prefixMeasure h (continuationType s)).map (Fin.cons s)) =ᵐ[spineStepMeasure θ.val]
      (fun s => (consKernel S s).map (takePrefix (h+1))) := by
    filter_upwards [spineStep_ae_type θ.val] with s hs
    rw [consKernel_prefix,validAngle_of_valid _ hs]
  rw [Measure.bind_congr_right he]
  ext A hA
  have hm : Measurable (fun s => (consKernel S s).map (takePrefix (h+1))) :=
    (Measure.measurable_map _ (measurable_takePrefix (h+1))).comp (consKernel S).measurable
  rw [Measure.bind_apply hA hm.aemeasurable,
    Measure.map_apply (measurable_takePrefix (h+1)) hA,
    Measure.bind_apply ((measurable_takePrefix (h+1)) hA) (consKernel S).measurable.aemeasurable]
  apply lintegral_congr
  intro s
  exact Measure.map_apply (measurable_takePrefix (h+1)) hA

/-- Probability of the actual full step follows from any genuine Source's
cylinders and normalized continuation. This is not used to construct Source38. -/
theorem step_probability_of_source (S : SourceFamily) (θ : SpineType)
    (T : ClassicalSpineSource θ) : IsProbabilityMeasure (spineStepMeasure θ.val) := by
  have hp : IsProbabilityMeasure (sourceTrajectoryLaw θ T) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr T.isProbability
  have he := congrArg (fun μ : Measure Trajectory => μ univ) (source_head_disintegration S θ T)
  rw [measure_univ,Measure.bind_apply MeasurableSet.univ (consKernel S).measurable.aemeasurable] at he
  have hm : (∫⁻ s, consKernel S s univ ∂spineStepMeasure θ.val) = spineStepMeasure θ.val univ := by
    simp only [measure_univ,lintegral_one]
  exact ⟨he.trans hm |>.symm⟩

/-- Use the supplied actual probability proof, without selecting an unrelated
specialized global s-finiteness producer. -/
theorem probability_sfinite {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (hp : IsProbabilityMeasure μ) : SFinite μ := by
  have hf : IsFiniteMeasure μ := ⟨by rw [hp.measure_univ];exact ENNReal.one_lt_top⟩
  have hsf : SigmaFinite μ := @IsFiniteMeasure.toSigmaFinite α _ μ hf
  infer_instance

theorem cons_bind_restrict_head (S : SourceFamily) (μ : Measure SpineStep)
    (A : Set SpineStep) (hA : MeasurableSet A) :
    (μ.bind (consKernel S)).restrict {ω | ω 0 ∈ A} =
      (μ.restrict A).bind (consKernel S) := by
  have hC : MeasurableSet {ω : Trajectory | ω 0 ∈ A} := hA.preimage (measurable_pi_apply 0)
  ext B hB
  rw [Measure.restrict_apply hB,
    Measure.bind_apply (hB.inter hC) (consKernel S).measurable.aemeasurable,
    Measure.bind_apply hB (consKernel S).measurable.aemeasurable,
    ←lintegral_indicator hA]
  apply lintegral_congr
  intro s
  have hc : Measurable (consTrajectory s) :=
    measurable_consTrajectory.comp (measurable_const.prodMk measurable_id)
  rw [consKernel_apply,Measure.map_apply hc (hB.inter hC)]
  by_cases hs : s ∈ A
  · rw [Set.indicator_of_mem hs,consKernel_apply,Measure.map_apply hc hB]
    congr 1
    ext ω
    change ((consTrajectory s ω∈B ∧ s∈A)) ↔ consTrajectory s ω∈B
    exact and_iff_left hs
  · rw [Set.indicator_of_notMem hs]
    have he : consTrajectory s ⁻¹' (B ∩ {ω | ω 0 ∈ A}) = ∅ := by
      ext ω
      change ((consTrajectory s ω∈B ∧ s∈A)) ↔ False
      simp only [hs,and_false]
    rw [he,measure_empty]

/-- The SAME closed root-cone identity, now deduced directly from the full
source head decomposition and exact raw step restriction. No old normalized
prefix-probability producer is needed in this given-Source consumer. -/
theorem source_root_restriction (S : SourceFamily) (θ φ : SpineType)
    (hθφ : θ.val ≤ φ.val) :
    (sourceTrajectoryLaw θ (S θ)).restrict (trajectoryCone φ.val) =
      coneFactor θ.val φ.val • sourceTrajectoryLaw φ (S φ) := by
  rw [source_head_disintegration S θ (S θ),source_head_disintegration S φ (S φ)]
  change ((spineStepMeasure θ.val).bind (consKernel S)).restrict {ω | ω 0∈closedStepCone φ.val} = _
  rw [cons_bind_restrict_head S _ _ (measurableSet_closedStepCone φ.val),
    spineStepMeasure_restrict_closed_cone θ φ hθφ,
    Measure.bind_smul _ _ (consKernel S).measurable.aemeasurable]

/-- Whole stored head plus WHOLE subsequent trajectory, not merely the
angle chain. No one-step claim about firstCut is involved. -/
theorem source_head_tail_joint (S : SourceFamily) (θ : SpineType)
    (T : ClassicalSpineSource θ) :
    (sourceTrajectoryLaw θ T).map (fun ω => (ω 0,shiftTrajectory ω)) =
      (spineStepMeasure θ.val) ⊗ₘ continuationKernel S := by
  have hJ : Measurable (fun ω : Trajectory => (ω 0,shiftTrajectory ω)) :=
    (measurable_pi_apply 0).prodMk measurable_shiftTrajectory
  have hp : IsProbabilityMeasure (spineStepMeasure θ.val) :=
    step_probability_of_source S θ T
  let : SFinite (spineStepMeasure θ.val) := probability_sfinite _ hp
  rw [source_head_disintegration S θ T]
  ext B hB
  rw [Measure.map_apply hJ hB,
    Measure.bind_apply (hJ hB) (consKernel S).measurable.aemeasurable,Measure.compProd_apply hB]
  apply lintegral_congr
  intro s
  have hc : Measurable (consTrajectory s) :=
    measurable_consTrajectory.comp (measurable_const.prodMk measurable_id)
  rw [consKernel_apply,Measure.map_apply hc (hJ hB)]
  congr 1

end WP.V5.Brownian.BC.SourceTail
