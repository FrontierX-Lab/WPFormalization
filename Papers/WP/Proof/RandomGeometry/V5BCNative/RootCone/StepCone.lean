import Papers.WP.Proof.RandomGeometry.V5BCNative.RootCone.AngleCone

noncomputable section
namespace WP.V5.Brownian.BC.RootCone
open Common Common.Followup MeasureTheory Set
open scoped ENNReal

def tailCone (φ : ℝ) : Set ((ℝ × ℝ) × FiniteTree) := Prod.fst ⁻¹' angleCone φ
def stepCone (φ : ℝ) : Set SpineStep := {s | φ < finiteType s+continuationType s}

theorem measurableSet_tailCone (φ : ℝ) : MeasurableSet (tailCone φ) :=
  (measurableSet_angleCone φ).preimage measurable_fst

theorem measurableSet_stepCone (φ : ℝ) : MeasurableSet (stepCone φ) :=
  measurableSet_lt measurable_const (measurable_snd.fst.fst.add measurable_snd.fst.snd)

theorem attached_angles_restrict (θ φ : ℝ) :
    ((splitAngleMeasure θ).bind (fun ab =>
      (criticalTreeMeasure ab.1).map (fun t => (ab,t)))).restrict (tailCone φ) =
    ((splitAngleMeasure θ).restrict (angleCone φ)).bind (fun ab =>
      (criticalTreeMeasure ab.1).map (fun t => (ab,t))) := by
  ext B hB
  rw [Measure.restrict_apply hB,Measure.bind_apply (hB.inter (measurableSet_tailCone φ))
    measurable_attachSideTree.aemeasurable,
    Measure.bind_apply hB (measurable_attachSideTree.aemeasurable),
    ← lintegral_indicator (measurableSet_angleCone φ)]
  apply lintegral_congr
  intro ab
  have hm : Measurable (fun t : FiniteTree => (ab,t)) := measurable_const.prodMk measurable_id
  rw [Measure.map_apply hm (hB.inter (measurableSet_tailCone φ))]
  by_cases hc : ab ∈ angleCone φ
  · rw [Set.indicator_of_mem hc,Measure.map_apply hm hB]
    congr 1
    ext t
    change ((ab,t) ∈ B ∧ ab ∈ angleCone φ) ↔ (ab,t) ∈ B
    exact and_iff_left hc
  · rw [Set.indicator_of_notMem hc]
    have he : (fun t : FiniteTree => (ab,t)) ⁻¹' (B ∩ tailCone φ) = ∅ := by
      ext t
      change ((ab,t) ∈ B ∧ ab ∈ angleCone φ) ↔ False
      simp only [hc,and_false]
    rw [he,measure_empty]

theorem countBool_prod_eq_sum {A : Type*} [MeasurableSpace A] (μ : Measure A) :
    (Measure.count : Measure Bool).prod μ = Measure.sum (fun b : Bool => μ.map (Prod.mk b)) := by
  ext B hB
  rw [Measure.prod_def,Measure.bind_apply hB (measurable_of_countable _).aemeasurable,
    lintegral_count,Measure.sum_apply _ hB]

/-- Root-cone change of the SAME full step measure. The Bool counting
measure still supplies both orientations, and all finite side trees remain.
No probability/source normalization is used in this identity. -/
theorem spineStepMeasure_restrict_cone (θ φ : SpineType) (hθφ : θ.val ≤ φ.val) :
    (spineStepMeasure θ.val).restrict (stepCone φ.val) =
      coneFactor θ.val φ.val • spineStepMeasure φ.val := by
  ext B hB
  rw [spineStepMeasure,countBool_prod_eq_sum,Measure.restrict_sum _ (measurableSet_stepCone φ.val),
    Measure.sum_apply _ hB,Measure.smul_apply,spineStepMeasure,countBool_prod_eq_sum,
    Measure.sum_apply _ hB,smul_eq_mul,← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro b
  rw [Measure.restrict_map measurable_prodMk_left (measurableSet_stepCone φ.val)]
  have he : Prod.mk b ⁻¹' stepCone φ.val = tailCone φ.val := rfl
  rw [he,attached_angles_restrict,splitAngleMeasure_restrict_cone θ φ hθφ,
    Measure.bind_smul _ _ measurable_attachSideTree.aemeasurable,
    Measure.map_smul _ measurable_prodMk_left.aemeasurable,Measure.smul_apply,smul_eq_mul]

end WP.V5.Brownian.BC.RootCone
