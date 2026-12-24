import Papers.WP.Proof.RandomGeometry.V5BCNative.SourceTail.HeadDisintegration

noncomputable section
namespace WP.V5.Brownian.BC.SourceTail
open Common Common.Followup RootCone MeasureTheory ProbabilityTheory Set
open WP.V5.Brownian.TerminalDictionary
open scoped ENNReal ProbabilityTheory

/-- Parent's actual continuation half, and child's actual incoming half.
The stored future has no extra initial-angle coordinate. -/
def continuationCone (φ : SpineType) : Set (SpineStep × Trajectory) :=
  {q | continuationType q.1 ≤ φ.val ∧ q.2 ∈ trajectoryCone φ.val}

def continuationConeWeight (φ : SpineType) (s : SpineStep) : ℝ≥0∞ :=
  if continuationType s ≤ φ.val then coneFactor (validAngle (continuationType s)).val φ.val else 0

def cutHeadMeasure (θ φ : SpineType) : Measure SpineStep :=
  (spineStepMeasure θ.val).withDensity (continuationConeWeight φ)

theorem measurableSet_continuationCone (φ : SpineType) : MeasurableSet (continuationCone φ) :=
  (measurableSet_le measurable_fst.snd.fst.snd measurable_const).inter
    ((measurableSet_trajectoryCone φ.val).preimage measurable_snd)

theorem measurable_continuationConeWeight (φ : SpineType) : Measurable (continuationConeWeight φ) := by
  unfold continuationConeWeight coneFactor
  apply Measurable.ite (measurableSet_le measurable_snd.fst.snd measurable_const) _ measurable_const
  exact (measurable_const.div (measurable_H.comp
    (measurable_subtype_coe.comp (measurable_validAngle.comp measurable_snd.fst.snd)))).ennreal_ofReal

/-- Exact product fibre for the SAME full head step and whole surviving
infinite child. This is unnormalized actual restriction, not an assumed
independence law and not a firstCut strong-Markov statement. -/
theorem source_head_tail_cone_product (S : SourceFamily) (θ φ : SpineType)
    (T : ClassicalSpineSource θ) :
    ((sourceTrajectoryLaw θ T).map (fun ω => (ω 0,shiftTrajectory ω))).restrict
      (continuationCone φ) =
        (cutHeadMeasure θ φ).prod (sourceTrajectoryLaw φ (S φ)) := by
  have hp : IsProbabilityMeasure (spineStepMeasure θ.val) :=
    step_probability_of_source S θ T
  let : SFinite (spineStepMeasure θ.val) := probability_sfinite _ hp
  have hν : IsProbabilityMeasure (sourceTrajectoryLaw φ (S φ)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr (S φ).isProbability
  rw [source_head_tail_joint S θ T]
  ext B hB
  rw [Measure.restrict_apply hB,
    Measure.compProd_apply (hB.inter (measurableSet_continuationCone φ)),
    Measure.prod_apply hB,cutHeadMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_continuationConeWeight φ)
      (measurable_measure_prodMk_left hB)]
  apply lintegral_congr_ae
  filter_upwards [spineStep_ae_type θ.val] with s hs
  have hv : (validAngle (continuationType s)).val = continuationType s :=
    congrArg Subtype.val (validAngle_of_valid _ hs)
  change continuationKernel S s (Prod.mk s ⁻¹' (B ∩ continuationCone φ)) =
    continuationConeWeight φ s * (sourceTrajectoryLaw φ (S φ)) (Prod.mk s ⁻¹' B)
  by_cases hc : continuationType s ≤ φ.val
  · have hle : (validAngle (continuationType s)).val ≤ φ.val := by rw [hv];exact hc
    have hr := source_root_restriction S (validAngle (continuationType s)) φ hle
    have hmB : MeasurableSet (Prod.mk s ⁻¹' B) := measurable_prodMk_left hB
    have he := congrArg (fun μ : Measure Trajectory => μ (Prod.mk s ⁻¹' B)) hr
    rw [Measure.restrict_apply hmB,Measure.smul_apply,smul_eq_mul] at he
    change (sourceTrajectoryLaw _ (S _)) (Prod.mk s ⁻¹' (B ∩ continuationCone φ)) = _
    rw [continuationConeWeight,ite_eq_left hc]
    convert he using 1
    congr 1
    ext ω
    change (((s,ω)∈B ∧ (continuationType s≤φ.val ∧ ω∈trajectoryCone φ.val))) ↔ _
    simp only [hc,true_and,mem_inter_iff,mem_preimage]
  · rw [continuationConeWeight,ite_eq_right hc,zero_mul]
    have he : Prod.mk s ⁻¹' (B ∩ continuationCone φ) = ∅ := by
      ext ω
      change (((s,ω)∈B ∧ (continuationType s≤φ.val ∧ ω∈trajectoryCone φ.val))) ↔ False
      simp only [hc,false_and,and_false]
    rw [he,measure_empty]

/-- Source families exist from the already-proved genuine Source38 tuple;
no new family law/conditional-measurability premise is requested. -/
theorem sourceFamily_nonempty : Nonempty SourceFamily := by
  classical
  exact ⟨fun θ => Classical.choice (classical_spine_source_exists θ)⟩

theorem sourceKernel_independent_family (S T : SourceFamily) : sourceKernel S = sourceKernel T := by
  apply Kernel.ext
  intro θ
  have hp : IsProbabilityMeasure (sourceTrajectoryLaw θ (S θ)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr (S θ).isProbability
  apply trajectory_measure_ext
  intro h _
  exact (sourceTrajectoryLaw_cylinders θ (S θ) h).trans
    (sourceTrajectoryLaw_cylinders θ (T θ) h).symm

end WP.V5.Brownian.BC.SourceTail
