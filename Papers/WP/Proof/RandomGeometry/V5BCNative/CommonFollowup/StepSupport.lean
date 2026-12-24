import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.ComponentFubini

/-! The true split support, needed for the cylinder induction restricted to
incoming types in [0,pi). No normalization hypothesis is used. -/
noncomputable section
namespace WP.V5.Brownian.BC.Common.Followup
open MeasureTheory Set
open scoped ENNReal

theorem splitAngle_ae_types (θ : ℝ) :
    ∀ᵐ ab ∂splitAngleMeasure θ, ab.1 ∈ Ico 0 Real.pi ∧ ab.2 ∈ Ico 0 Real.pi := by
  rw [splitAngleMeasure, ae_withDensity_iff (measurable_splitDensity θ)]
  apply ae_of_all
  intro ab hn
  have hd : 0 ≤ ab.1 ∧ 0 ≤ ab.2 ∧ θ < ab.1 + ab.2 ∧ ab.1 + ab.2 < Real.pi := by
    by_contra h
    exact hn (by simp only [orientedSplitDensity, ite_eq_right h, ENNReal.ofReal_zero])
  exact ⟨⟨hd.1, by linarith [hd.2.1, hd.2.2.2]⟩,
    ⟨hd.2.1, by linarith [hd.1, hd.2.2.2]⟩⟩

theorem attachedSide_ae_type (θ : ℝ) :
    ∀ᵐ q ∂((splitAngleMeasure θ).bind (fun ab =>
      (criticalTreeMeasure ab.1).map (fun t => (ab, t)))), q.1.2 ∈ Ico 0 Real.pi := by
  rw [ae_iff]
  have hbad : MeasurableSet {q : (ℝ × ℝ) × FiniteTree | ¬ q.1.2 ∈ Ico 0 Real.pi} :=
    ((measurableSet_Ico.preimage measurable_fst.snd).compl)
  rw [Measure.bind_apply hbad measurable_attachSideTree.aemeasurable]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [splitAngle_ae_types θ] with ab hab
  have hm : Measurable (fun t : FiniteTree => (ab, t)) := measurable_const.prodMk measurable_id
  rw [Measure.map_apply hm hbad]
  have heq : (fun t : FiniteTree => (ab, t)) ⁻¹'
      {q : (ℝ × ℝ) × FiniteTree | ¬ q.1.2 ∈ Ico 0 Real.pi} = ∅ := by
    ext t
    simp only [mem_preimage, mem_setOf_eq, hab.2, not_true_eq_false, mem_empty_iff_false]
  rw [heq, measure_empty]
  rfl

/-- Exact continuation-type support of the actual two-orientation step kernel. -/
theorem spineStep_ae_type (θ : ℝ) :
    ∀ᵐ s ∂spineStepMeasure θ, continuationType s ∈ Ico 0 Real.pi := by
  rw [ae_iff]
  have hbad : MeasurableSet {s : SpineStep | ¬ continuationType s ∈ Ico 0 Real.pi} :=
    ((measurableSet_Ico.preimage measurable_snd.fst.snd).compl)
  rw [spineStepMeasure, Measure.prod_def,
    Measure.bind_apply hbad (measurable_of_countable _).aemeasurable]
  apply lintegral_eq_zero_of_ae_eq_zero
  apply ae_of_all
  intro b
  have hm : Measurable (Prod.mk b : ((ℝ × ℝ) × FiniteTree) → SpineStep) :=
    measurable_prodMk_left
  change (Measure.map (Prod.mk b) ((splitAngleMeasure θ).bind (fun ab =>
    (criticalTreeMeasure ab.1).map (fun t => (ab, t)))))
      {s : SpineStep | ¬ continuationType s ∈ Ico 0 Real.pi} = 0
  rw [Measure.map_apply hm hbad]
  exact ae_iff.mp (attachedSide_ae_type θ)

end WP.V5.Brownian.BC.Common.Followup
